(* SPDX-License-Identifier: MIT *)
(** * GzAH.HarnessCase4 — the switch's case 4, gzseek(file, off, whence), on gzio_fuzzer's PATCHED ASan harness

    The operation is GzioHarness's [GSeek off w]: [w] is [whences[b mod 5]] for the input's next byte [b] (SEEK_CUR
    with none left), [off] the byte after it plus 1 when 8 bytes follow [b], else 1; its model calls gzseek and ends
    the call on a negative result.
    - [c4_walk_0] / [c4_walk_w] / [c4_walk_wo]: from the case's target (0x866bc) to gzseek's entry (0x88a14): with no
      byte left [a1 = 1, a2 = SEEK_CUR]; with one, its inline shadow check, [b mod 5] by the multiply-shift, the
      table's shadow check (4 bytes at 0x21040 + 4 (b mod 5)) and its load; then with fewer than 8 bytes after it
      [a1 = 1], else the 8-byte shadow check (its first and last byte) and [a1 = byte + 1]; the handle loaded from the
      frame's cell at sp1 + 80.
    - [c4_walk_ret]: from gzseek's return (0x8698c), [bltz a0]: the exit with -1 in s9 (0x87200), or the join. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_defs D_kit I_lift I_lkit Zh_kit ZA_kit
  R_cache_defs R_isPoisoned.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzLib.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import KitA ImplMA GzContractsA WalkA GzLibContractsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAW Require Import GzPotA GzSzA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAH Require Import HarnessA HarnessProP HarnessDefsP HarnessKitA HarnessKitEA
  HarnessCase16.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].

(** Closed literal arithmetic under [Z_to_bv 64] computed to a numeral (HarnessCaseZE's). *)
Local Ltac zlit_norm1 :=
  match goal with
  | |- context [Z_to_bv 64 ?e] =>
      tryif is_Zlit e then fail
      else tryif (match e with context [?x] => is_var x end) then fail
      else (let v := eval vm_compute in e in is_Zlit v; change e with v)
  end.
Local Ltac zlit_norm := repeat zlit_norm1.

(** gzseek's entry, the return address of the harness's call, and the whence table. *)
Definition ZA_GZSEEK_P : Z := 0x88c08.
Definition C4_RA : Z := 0x86a78.
Definition WH_A : Z := 0x21020.

(** The whence table's shadow check for the entry at [WH_A + i - 3] ([i] = 4 j + 3; its shadow byte at [shv]):
    shadow 0, or a partial count above the entry's last byte, which the slow path at 0x870e0 accepts. *)
Local Ltac c4_tab WACC i shv :=
  let wsh := fresh "wsh" in let WSH := fresh "WSH" in let WOK := fresh "WOK" in let SRW := fresh "SRW" in
  let W0 := fresh "W0" in let W1 := fresh "W1" in let W2 := fresh "W2" in
  destruct (WACC i ltac:(lia)) as (wsh & WSH & WOK);
  change (shad (WH_A + i)) with shv in WSH;
  unfold sh_ok in WOK;
  let r := eval vm_compute in ((WH_A + i) mod 8) in change ((WH_A + i) mod 8) with r in WOK;
  assert (SRW : ro_cells asegs _ shv [C1 wsh])
    by (unfold ro_cells, cells_at; cbn [cells_wf cell_wf cells_bytes cbytes app]; split; [repeat split | exact WSH]);
  zlit_norm; zstep; zlit_norm; zstep; zlit_norm; zstep; rewrite (sxb_small wsh) by lia; zstep;
  destruct WOK as [W0 | (W1 & W2)];
  [rewrite W0; if_false | ifT; zstep; zlit_norm; zstep; zlit_norm; zstep; ifF_s; zstep].

(** The harness's [b % 5] (a multiply by 205 and a shift by 10), times 4, for a byte. *)
Lemma c4_idx : forall w, 0 <= w < 256 ->
  Z.land (bv_swrap 32 (bv_swrap 32 (w - (w * 205) ≫ 10) mod 18446744073709551616
                       - ((w * 205) ≫ 10) ≪ 2 mod 18446744073709551616) mod 18446744073709551616) 255 ≪ 2
  = 4 * (w mod 5).
Proof.
  intros w Hw.
  assert (Hall : forallb (fun x => Z.eqb (Z.land (bv_swrap 32 (bv_swrap 32 (x - (x * 205) ≫ 10) mod 18446744073709551616
                       - ((x * 205) ≫ 10) ≪ 2 mod 18446744073709551616) mod 18446744073709551616) 255 ≪ 2)
                                         (4 * (x mod 5)))
                   (map Z.of_nat (seq 0 256)) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in Hall.
  assert (Hk : In w (map Z.of_nat (seq 0 256))).
  { apply in_map_iff. exists (Z.to_nat w). split; [lia|]. apply in_seq. lia. }
  specialize (Hall w Hk). apply Z.eqb_eq in Hall. exact Hall.
Qed.

Lemma c4_walk_0 : forall (sp1 usp f dp k file : Z) (b : Z) (j0 j1 j2 : list byte)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9v t3 t4 t5 t6 : word) F fc (m : mem),
  rw_cells asegs m sp1 (c16_frame sp1 f j0 j1 j2) -> mem_inv asegs m -> 0 <= sp1 -> sp1 + 136 <= 2 ^ 47 ->
  evt asegs
    (eq (MS (mkR (wz C4_RA) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz file) (wz 1) (wz 1) a3 a4 a5 a6 a7
                 (wz (zlen (@nil Z))) (wz (f ≫ 3 + 2147450880)) (wz k) (wz (zlen [b])) (wz JT_P) (wz (dp + 1)) (wz dp)
                 s9v (wz file) (wz 2147450880) t3 t4 t5 t6)
            F (wz ZA_GZSEEK_P) fc None m (seg_rom asegs)))
    (MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (zlen (@nil Z))) (wz (f ≫ 3 + 2147450880)) (wz k) (wz (zlen [b])) (wz JT_P) (wz (dp + 1)) (wz dp)
             s9v (wz file) (wz 2147450880) t3 t4 t5 t6)
        F (wz 0x8679c) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros FR MI S0 SH. unfold c16_frame in FR. unfold ZA_GZSEEK_P, C4_RA.
  assert (EU : bv_unsigned (wz sp1) = sp1) by (apply unsigned_lit; lia).
  change (zlen (@nil Z)) with 0. change (zlen [b]) with 1.
  zstep. if_true. zstep. zstep. zstep. zstep. apply evt_done. reflexivity.
Qed.

(** The five table entries, by [b mod 5]: each one's shadow check and its load. *)
Local Ltac c4_tab5 w WACC :=
  let J := fresh "J" in
  assert (J5 : w mod 5 = 0 \/ w mod 5 = 1 \/ w mod 5 = 2 \/ w mod 5 = 3 \/ w mod 5 = 4)
    by (pose proof (Z.mod_pos_bound w 5 ltac:(lia)); lia);
  destruct J5 as [J|[J|[J|[J|J]]]]; rewrite J;
  [ c4_tab WACC 3 2147467780 | c4_tab WACC 7 2147467780 | c4_tab WACC 11 2147467781
  | c4_tab WACC 15 2147467781 | c4_tab WACC 19 2147467782 ];
  zstep.

(** From the case's target, with a byte [w] left at [dp + 1], to after the table load (0x86714): the byte's shadow
    check, [w mod 5], the entry's shadow check and the load of [whences[w mod 5]] into a2. *)
Local Ltac c4_pre bsh w WACC E3 EL SHOK RE EB :=
  let H0 := fresh "H0" in let H1 := fresh "H1" in let H2 := fresh "H2" in
  zstep;
  let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K];
  zstep; rewrite E3; zstep; zstep; rewrite (sxb_small bsh) by lia; zstep;
  destruct SHOK as [H0 | (H1 & H2)]; [rewrite H0; if_false | ifT; zstep; rewrite EL; zstep; ifF_s; zstep];
  zstep; zstep; zstep; zstep; zstep; zstep; zstep; zstep; zstep; zstep; zstep; zstep;
  rewrite ?EB; rewrite (c4_idx w RE);
  c4_tab5 w WACC.

Lemma c4_walk_w : forall (sp1 usp f dp k file b w : Z) (d1 : list Z) (bsh : byte) (j0 j1 j2 : list byte)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9v t3 t4 t5 t6 : word) F fc (m : mem),
  rw_cells asegs m sp1 (c16_frame sp1 f j0 j1 j2) -> mem_inv asegs m -> 0 <= sp1 -> sp1 + 136 <= 2 ^ 47 ->
  0 <= w < 256 -> 0 < dp -> dp + zlen (b :: w :: d1) <= 2 ^ 47 -> zlen (b :: w :: d1) < 2 ^ 31 -> zlen d1 < 8 ->
  bytes_at asegs m (dp + 1) [Z_to_bv 8 w] -> bytes_at asegs m (shad (dp + 1)) [bsh] -> sh_ok bsh (dp + 1) ->
  acc asegs m WH_A 20 ->
  evt asegs
    (eq (MS (mkR (wz C4_RA) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz file) (wz 1)
                 (wz (nth (Z.to_nat (w mod 5)) whences 0)) a3 a4 a5 a6 a7
                 (wz (zlen d1)) (wz (f ≫ 3 + 2147450880)) (wz k) (wz (zlen (b :: w :: d1))) (wz JT_P)
                 (wz (dp + zlen [b; w])) (wz dp) s9v (wz file) (wz 2147450880) t3 t4 t5 t6)
            F (wz ZA_GZSEEK_P) fc None m (seg_rom asegs)))
    (MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (zlen (w :: d1))) (wz (f ≫ 3 + 2147450880)) (wz k) (wz (zlen (b :: w :: d1))) (wz JT_P)
             (wz (dp + 1)) (wz dp) s9v (wz file) (wz 2147450880) t3 t4 t5 t6)
        F (wz 0x8679c) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros FR MI S0 SH RE DP DLO DLEN D8 BY SHB0 SHOK WACC. unfold c16_frame in FR.
  assert (EU : bv_unsigned (wz sp1) = sp1) by (apply unsigned_lit; lia).
  assert (ZL : zlen (b :: w :: d1) = zlen d1 + 2) by (unfold zlen; cbn [length]; lia).
  assert (ZL1 : zlen (w :: d1) = zlen d1 + 1) by (unfold zlen; cbn [length]; lia).
  assert (ZL0 : 0 <= zlen d1) by (unfold zlen; lia).
  assert (DPB : dp + 2 <= 2 ^ 47) by lia.
  assert (E3 : (dp + 1) ≫ 3 = (dp + 1) / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  unfold shad, SHB in SHB0.
  assert (SR : ro_cells asegs m ((dp + 1) / 8 + 2147450880) [C1 bsh]).
  { unfold ro_cells, cells_at. cbn [cells_wf cell_wf cells_bytes cbytes app]. split; [repeat split| exact SHB0]. }
  assert (DR : ro_cells asegs m (dp + 1) [C1 (Z_to_bv 8 w)]).
  { unfold ro_cells, cells_at. cbn [cells_wf cell_wf cells_bytes cbytes app]. split; [repeat split| exact BY]. }
  clear SHB0 BY.
  assert (EB : bv_unsigned (Z_to_bv 8 w) = w) by (apply Z_to_bv_small; unfold bv_modulus; cbn; lia).
  assert (BB : bv_unsigned bsh < 8) by (destruct SHOK as [H|H]; lia).
  assert (EL : Z.land (dp + 1) 7 = (dp + 1) mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  pose proof (Z.mod_pos_bound (dp + 1) 8 ltac:(lia)) as RB8.
  rewrite ZL1.
  c4_pre bsh w WACC E3 EL SHOK RE EB.
  all: zstep; zstep; zstep; zstep.
  all: let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [clear K | exfalso; lia].
  all: zstep; zstep; zstep.
  all: replace (zlen (b :: w :: d1) + -2) with (zlen d1) by lia; change (zlen [b; w]) with 2.
  all: apply evt_done; reflexivity.
Qed.

Lemma c4_walk_wo : forall (sp1 usp f dp k file b w o : Z) (d2 : list Z) (bsh bsh2 bsh9 : byte) (j0 j1 j2 : list byte)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9v t3 t4 t5 t6 : word) F fc (m : mem),
  rw_cells asegs m sp1 (c16_frame sp1 f j0 j1 j2) -> mem_inv asegs m -> 0 <= sp1 -> sp1 + 136 <= 2 ^ 47 ->
  0 <= w < 256 -> 0 <= o < 256 -> 0 < dp -> dp + zlen (b :: w :: o :: d2) <= 2 ^ 47 ->
  zlen (b :: w :: o :: d2) < 2 ^ 31 -> 8 <= zlen (o :: d2) ->
  bytes_at asegs m (dp + 1) [Z_to_bv 8 w] -> bytes_at asegs m (shad (dp + 1)) [bsh] -> sh_ok bsh (dp + 1) ->
  bytes_at asegs m (dp + 2) [Z_to_bv 8 o] -> bytes_at asegs m (shad (dp + 2)) [bsh2] -> sh_ok bsh2 (dp + 2) ->
  bytes_at asegs m (shad (dp + 9)) [bsh9] -> sh_ok bsh9 (dp + 9) ->
  acc asegs m WH_A 20 ->
  evt asegs
    (fun ms => exists a3' : word,
       ms = MS (mkR (wz C4_RA) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz file) (wz (o + 1))
                    (wz (nth (Z.to_nat (w mod 5)) whences 0)) a3' a4 a5 a6 a7
                    (wz (zlen (o :: d2))) (wz (f ≫ 3 + 2147450880)) (wz k) (wz (zlen (b :: w :: o :: d2))) (wz JT_P)
                    (wz (dp + zlen [b; w])) (wz dp) s9v (wz file) (wz 2147450880) t3 t4 t5 t6)
               F (wz ZA_GZSEEK_P) fc None m (seg_rom asegs))
    (MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (zlen (w :: o :: d2))) (wz (f ≫ 3 + 2147450880)) (wz k) (wz (zlen (b :: w :: o :: d2))) (wz JT_P)
             (wz (dp + 1)) (wz dp) s9v (wz file) (wz 2147450880) t3 t4 t5 t6)
        F (wz 0x8679c) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros FR MI S0 SH RE RO DP DLO DLEN D8 BY SHB0 SHOK BY2 SHB2 SHOK2 SHB9 SHOK9 WACC.
  unfold c16_frame in FR.
  assert (EU : bv_unsigned (wz sp1) = sp1) by (apply unsigned_lit; lia).
  assert (ZL : zlen (b :: w :: o :: d2) = zlen d2 + 3) by (unfold zlen; cbn [length]; lia).
  assert (ZL1 : zlen (w :: o :: d2) = zlen d2 + 2) by (unfold zlen; cbn [length]; lia).
  assert (ZL2 : zlen (o :: d2) = zlen d2 + 1) by (unfold zlen; cbn [length]; lia).
  assert (ZL0 : 0 <= zlen d2) by (unfold zlen; lia).
  assert (DPB : dp + 10 <= 2 ^ 47) by lia.
  assert (E3 : (dp + 1) ≫ 3 = (dp + 1) / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  unfold shad, SHB in SHB0, SHB2, SHB9.
  assert (SR : ro_cells asegs m ((dp + 1) / 8 + 2147450880) [C1 bsh]).
  { unfold ro_cells, cells_at. cbn [cells_wf cell_wf cells_bytes cbytes app]. split; [repeat split| exact SHB0]. }
  assert (SR2 : ro_cells asegs m ((dp + 2) / 8 + 2147450880) [C1 bsh2]).
  { unfold ro_cells, cells_at. cbn [cells_wf cell_wf cells_bytes cbytes app]. split; [repeat split| exact SHB2]. }
  assert (SR9 : ro_cells asegs m ((dp + 9) / 8 + 2147450880) [C1 bsh9]).
  { unfold ro_cells, cells_at. cbn [cells_wf cell_wf cells_bytes cbytes app]. split; [repeat split| exact SHB9]. }
  assert (DR : ro_cells asegs m (dp + 1) [C1 (Z_to_bv 8 w)]).
  { unfold ro_cells, cells_at. cbn [cells_wf cell_wf cells_bytes cbytes app]. split; [repeat split| exact BY]. }
  assert (DR2 : ro_cells asegs m (dp + 2) [C1 (Z_to_bv 8 o)]).
  { unfold ro_cells, cells_at. cbn [cells_wf cell_wf cells_bytes cbytes app]. split; [repeat split| exact BY2]. }
  clear SHB0 SHB2 SHB9 BY BY2.
  assert (EB : bv_unsigned (Z_to_bv 8 w) = w) by (apply Z_to_bv_small; unfold bv_modulus; cbn; lia).
  assert (EO : bv_unsigned (Z_to_bv 8 o) = o) by (apply Z_to_bv_small; unfold bv_modulus; cbn; lia).
  assert (BB : bv_unsigned bsh < 8) by (destruct SHOK as [H|H]; lia).
  assert (BB2 : bv_unsigned bsh2 < 8) by (destruct SHOK2 as [H|H]; lia).
  assert (BB9 : bv_unsigned bsh9 < 8) by (destruct SHOK9 as [H|H]; lia).
  assert (EL : Z.land (dp + 1) 7 = (dp + 1) mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  pose proof (Z.mod_pos_bound (dp + 1) 8 ltac:(lia)) as RB8.
  assert (E32 : (dp + 2) ≫ 3 = (dp + 2) / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (EL2 : Z.land (dp + 2) 7 = (dp + 2) mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  pose proof (Z.mod_pos_bound (dp + 2) 8 ltac:(lia)) as RB82.
  assert (E9 : (dp + 9) ≫ 3 = (dp + 9) / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (EL9 : Z.land (dp + 9) 7 = (dp + 9) mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  pose proof (Z.mod_pos_bound (dp + 9) 8 ltac:(lia)) as RB89.
  rewrite ZL1.
  c4_pre bsh w WACC E3 EL SHOK RE EB.
  all: zstep; zstep; zstep; zstep.
  all: let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
  all: zstep; zstep; rewrite E32; zstep; rewrite (sxb_small bsh2) by lia; zstep.
  all: destruct SHOK2 as [H20 | (H21 & H22)]; [rewrite H20; if_false | ifT; zstep; rewrite EL2; zstep; ifF_s; zstep].
  all: zstep; zstep; rewrite E9; zstep; zstep; rewrite (sxb_small bsh9) by lia; zstep.
  all: destruct SHOK9 as [H90 | (H91 & H92)]; [rewrite H90; if_false | ifT; zstep; rewrite EL9; zstep; ifF_s; zstep].
  all: zstep; zstep; zstep; zstep; zstep; rewrite ?EO.
  all: replace (zlen (b :: w :: o :: d2) + -2) with (zlen (o :: d2)) by lia; change (zlen [b; w]) with 2.
  all: apply evt_done; eexists; reflexivity.
Qed.

(** gzseek's return: a negative result goes to the exit with -1 in s9, any other to the join. *)
Lemma c4_walk_ret : forall (rr : Z) (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 : word) F fc (m : mem),
  - 2 ^ 63 <= rr < 2 ^ 63 ->
  evt asegs
    (eq (if rr <? 0
         then MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz rr) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 (wz (-1)) s10 s11
                      t3 t4 t5 t6) F (wz loopP_exit) fc None m (seg_rom asegs)
         else MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz rr) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                      t3 t4 t5 t6) F (wz loopP_join) fc None m (seg_rom asegs)))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz rr) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz C4_RA) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros RR. unfold C4_RA, loopP_exit, loopP_join.
  zstep.
  destruct (Z.ltb_spec0 rr 0) as [N|N].
  - let K := fresh "K" in if_cases K; zify_cond K; rewrite ?signed_wz in K by lia; [clear K | exfalso; lia].
    zstep. apply evt_done. reflexivity.
  - let K := fresh "K" in if_cases K; zify_cond K; rewrite ?signed_wz in K by lia; [exfalso; lia | clear K].
    zstep. apply evt_done. reflexivity.
Qed.

(** The whence table's 20 bytes are addressable at every ART state: its ACC_LITS row. *)
Lemma wh_accA : forall (RT : rt_sig), art_facts RT -> forall (Σ : rts RT) (m : mem), ART RT Σ m -> acc asegs m WH_A 20.
Proof.
  intros RT AF Σ m HA. pose proof (af_acc_lits RT AF Σ m HA) as L. rewrite Forall_forall in L.
  apply (L (0x21020, 20)). unfold ACC_LITS. repeat (first [left; reflexivity | right]).
Qed.

(** Each whence the table holds is an int. *)
Lemma c4_whence_int : forall w, in_int (nth (Z.to_nat (w mod 5)) whences 0).
Proof.
  intros w.
  assert (J5 : w mod 5 = 0 \/ w mod 5 = 1 \/ w mod 5 = 2 \/ w mod 5 = 3 \/ w mod 5 = 4)
    by (pose proof (Z.mod_pos_bound w 5 ltac:(lia)); lia).
  unfold in_int. destruct J5 as [J|[J|[J|[J|J]]]]; rewrite J; split; vm_compute; congruence.
Qed.

Section Case4.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Variable hops : h_ops (@M St).
Variable gfuel : nat.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable cl_push : Cl -> Z * nat -> Cl.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variables (fk_of : gz_fn -> nat) (cr_of : gz_fn -> Z) (lv_of : gz_fn -> nat).
Variable hpot : option G -> Z.
Variables (pc_of stack_of : gz_fn -> Z).
Hypothesis GBIND : forall A B (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Hypothesis GRET : forall A (a : A), gret gops a = mret a.
Hypothesis LAWS : env_laws asegs addr env frame client.
Hypothesis CLAWS : client_laws env frame client.
Hypothesis PUSH : cl_push_laws addr env frame client cl_live cl_frames cl_push.
Hypothesis L_csub : forall c s sp a n a' n',
  client c s sp a n -> a <= a' -> 0 <= n' -> a' + n' <= a + n -> client c s sp a' n'.
Hypothesis CRED : credit_budget fk_of cr_of.
Hypothesis LV24 : forall fn, (lv_of fn <= 24)%nat.
Hypothesis STKB : forall fn, 0 <= stack_of fn /\ stack_of fn + 368 <= FUZZ_STACK_GZ.
Hypothesis HPOT0 : forall (s : St) (m : mem) (file : Z) (r : option G),
  gzf asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m file r -> api_ok r -> 0 <= hpot r.
(** The write side's credit constants and the handle's potential at the instance ([hpot] is GzAW/GzPotA's
    [cr_potw]). *)
Variables (crC crK : Z) (crphi : DS -> Z).
Hypothesis HPOT_POTW : forall f, hpot f = cr_potw crC crK crphi f.
Hypothesis PC4 : pc_of FGzseek = ZA_GZSEEK_P.
Hypothesis GZS : gzseek_stmtA gops pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
  cl_live cl_frames RT nstep fk_of cr_of lv_of crC crK crphi.
Hypothesis CR_CK : 0 <= crC + crK.
Hypothesis CR_SEEK_A : cr_of FGzrewind + (crC + crK) * 256 <= cr_of FGzseek.

Local Notation hworldA :=
  (hworldA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT cr_of
     hpot).
Local Notation case_stmtA :=
  (case_stmtA gops hops gfuel addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
     cl_push RT nstep cr_of hpot).

Lemma case4A : case_stmtA 4.
Proof.
  intros k fs c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh s m Σ r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9v
    t3 t4 t5 t6 F fc PMc cf HK HB HW FRM ROOM FDO MST HA.
  change (wz (jtP 4)) with (wz 0x8679c) in HA.
  pose proof (hw_call_preA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
                cl_push RT fk_of cr_of lv_of hpot stack_of CRED LV24 STKB HPOT0 (1 - k) fs c s0st m00 Σ0 lo usp tp rsav
                sp1 f vsh
                s m Σ r file dp (b :: d') FGzseek ltac:(lia) HW)
    as (EN & GZF & MOK & API & SKB & AL & AR & COK & BF & BC & BL).
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & HC & DATA & DRNG & ACC & _ & DPOS & DLO & DLEN & S1 & S2 & S3 & S4
                    & S5 & _ & _ & _ & _ & _ & MI & STK & _).
  destruct HC as ((j0 & j1 & j2 & FR1) & _ & _ & _ & _ & _ & _ & _ & _ & _ & ERRC0).
  change (rw_cells asegs m sp1 (c16_frame sp1 f j0 j1 j2)) in FR1.
  pose proof STK as (LO0 & _ & _).
  pose proof (wh_accA RT AF Σ m AR) as WACC.
  unfold FUZZ_STACK_GZ, USTACK_TOP in S4, S5.
  (* the model's operation and the walk to gzseek's entry, for each input shape *)
  assert (MAIN : forall (pre rest : list Z) (off wh : Z),
    b :: d' = pre ++ rest -> 0 <= off <= 256 -> in_int wh ->
    evt asegs (fun ms => exists a3' a4' a5' a6' a7' t0' t1' t2' t3' t4' t5' t6' : word,
       ms = MS (mkR (wz C4_RA) (wz (sp1 - 96)) gp tp t0' t1' t2' (wz usp) (wz sp1) (wz file) (wz off) (wz wh) a3' a4'
                    a5' a6' a7' (wz (zlen rest)) (wz (f ≫ 3 + 2147450880)) (wz (Z.of_nat k)) (wz (zlen (b :: d')))
                    (wz JT_P) (wz (dp + zlen pre)) (wz dp) s9v (wz file) (wz 2147450880) t3' t4' t5' t6')
                F (wz ZA_GZSEEK_P) fc None m (seg_rom asegs))
      (MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
               (wz (zlen d')) (wz (f ≫ 3 + 2147450880)) (wz (Z.of_nat k)) (wz (zlen (b :: d'))) (wz JT_P)
               (wz (dp + 1)) (wz dp) s9v (wz file) (wz 2147450880) t3 t4 t5 t6)
          F (wz 0x8679c) fc None m (seg_rom asegs)) ->
    implMA asegs node nstep obsF
      (gbind gops (gzseek gops r off wh) (fun x => let (f0, r0) := x in gret gops (f0, r0 <? 0))) s
      (at_joinA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT
         cr_of hpot k (fs ++ [FGzseek]) c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh (dp + zlen pre) rest) cf).
  { intros pre rest off wh EPR HOFF HWH WALK.
    rewrite GBIND. rewrite EPR in HW.
    assert (ROOMO : gz_room r (Z.max off 0)).
    { destruct ROOM as (RM & _). eapply gz_room_monoA; [| exact RM].
      assert (E61 : 2 ^ 61 = 2305843009213693952) by reflexivity. rewrite E61. lia. }
    assert (LOWO : forall g, r = Some g -> - POS_MAX < x_pos (g_x g)).
    { destruct ROOM as (_ & LW & _). intros g Hg. specialize (LW g Hg).
      assert (E61 : 2 ^ 61 = 2305843009213693952) by reflexivity. rewrite E61 in LW. lia. }
    assert (ABS : Z.abs off <= POS_MAX) by (unfold POS_MAX; lia).
    pose proof (hw_szA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
                  cl_push RT cr_of hpot _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HW) as SZ.
    eapply (call_branchEAr addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
              cl_push RT AF nstep Hnobs fk_of cr_of lv_of hpot pc_of stack_of LAWS CLAWS PUSH L_csub CRED LV24 STKB
              HPOT0 FGzseek _ _
              (gzseek gops r off wh) _ fst (fun x => snd x <? 0) _ _ _ (Z.max off 0) k fs c s0st m00 Σ0 lo usp gp tp
              rsav sp1 f vsh s m Σ r file dp pre rest C4_RA (wz (zlen (b :: d'))) (wz dp) s9v F fc PMc _ cf HK HW FRM
              ROOM FDO MST HA (GZS r file off wh ABS HWH ROOMO API LOWO SZ)).
    - (* the charge: within the handle's potential and the table's entry *)
      rewrite HPOT_POTW.
      assert (CKM : (crC + crK) * Z.max off 0 <= (crC + crK) * 256) by (apply Z.mul_le_mono_nonneg_l; lia).
      lia.
    - exact (fun GZ _ x s' m' a0' H =>
               res_api_afterA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m s' m' file r (Z.max off 0) x
                 a0' GZ (proj1 H)).
    - exact (fun x s' m' a0' H => proj1 (proj2 H)).
    - (* the refund: the result's potential *)
      intros x s' m' a0' _. rewrite HPOT_POTW. lia.
    - exact (fun x s' m' a0' H => proj2 (proj2 H)).
    - lia.
    - intros [f0 r0]. apply GRET.
    - rewrite PC4. eapply evt_mono; [exact WALK |].
      intros ms (a3' & a4' & a5' & a6' & a7' & t0' & t1' & t2' & t3' & t4' & t5' & t6' & ->).
      exists t0', t1', t2', (wz off), (wz wh), a3', a4', a5', a6', a7', t3', t4', t5', t6'.
      split; [reflexivity |]. split; [| constructor].
      split; [split; [exact GZF | reflexivity] |].
      split; [rewrite gzw_wz; reflexivity |]. split; [rewrite gzw_wz; reflexivity | exact ERRC0].
    - apply bv_eq; vm_compute; reflexivity.
    - intros [r' rr] s' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F' fc' m' (((A0E & _) & RNG & _) & _).
      cbn [fst snd] in A0E, RNG |- *. subst a0'. rewrite gzw_wz.
      apply (c4_walk_ret rr). exact RNG. }
  destruct d' as [|w d1].
  - (* no byte left: SEEK_CUR, offset 1 *)
    cbn [dec_op_body byte_or byte_map fst snd run_op_p run_op calls_of].
    replace (dp + zlen [b] - zlen (@nil Z)) with (dp + zlen [b]) by (change (zlen (@nil Z)) with 0; lia).
    apply (MAIN [b] [] 1 1); [reflexivity | lia | unfold in_int; lia |].
    eapply evt_mono; [apply (c4_walk_0 sp1 usp f dp (Z.of_nat k) file b j0 j1 j2); try assumption; lia |].
    intros ms' <-. do 12 eexists. reflexivity.
  - pose proof (Forall_inv (Forall_inv_tail DRNG)) as WR. cbv beta in WR.
    assert (Z1 : 0 < zlen (b :: w :: d1)) by (unfold zlen; cbn [length]; lia).
    destruct (ACC Z1 1 ltac:(unfold zlen; cbn [length]; lia)) as (bsh & SHB0 & SHOK).
    pose proof (bytes_at_nth1 asegs m dp (gz_bytes (b :: w :: d1)) 1 (Z_to_bv 8 w) DATA eq_refl) as BY.
    change (Z.of_nat 1) with 1 in BY.
    destruct (Z_lt_le_dec (zlen d1) 8) as [D8 | D8].
    + (* fewer than 8 bytes after the whence byte: offset 1 *)
      cbn [dec_op_body byte_or byte_map fst snd run_op_p run_op calls_of].
      replace (8 <=? zlen d1) with false by (symmetry; apply Z.leb_gt; lia).
      replace (dp + zlen (b :: w :: d1) - zlen d1) with (dp + zlen [b; w]) by (unfold zlen; cbn [length]; lia).
      apply (MAIN [b; w] d1 1 (nth (Z.to_nat (w mod 5)) whences 0));
        [reflexivity | lia | apply c4_whence_int |].
      eapply evt_mono; [apply (c4_walk_w sp1 usp f dp (Z.of_nat k) file b w d1 bsh j0 j1 j2); try assumption;
                        unfold zlen in *; cbn [length] in *; lia |].
      intros ms' <-. do 12 eexists. reflexivity.
    + (* 8 bytes or more after it: offset = the next byte + 1, not consumed *)
      destruct d1 as [|o d2]; [exfalso; change (zlen (@nil Z)) with 0 in D8; lia |].
      cbn [dec_op_body byte_or byte_map fst snd run_op_p run_op calls_of].
      replace (8 <=? zlen (o :: d2)) with true by (symmetry; apply Z.leb_le; lia).
      cbn [nth].
      replace (dp + zlen (b :: w :: o :: d2) - zlen (o :: d2)) with (dp + zlen [b; w])
        by (unfold zlen; cbn [length]; lia).
      pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail DRNG))) as OR. cbv beta in OR.
      assert (ZL : zlen (b :: w :: o :: d2) = zlen (o :: d2) + 2) by (unfold zlen; cbn [length]; lia).
      destruct (ACC Z1 2 ltac:(lia)) as (bsh2 & SHB2 & SHOK2).
      destruct (ACC Z1 9 ltac:(lia)) as (bsh9 & SHB9 & SHOK9).
      pose proof (bytes_at_nth1 asegs m dp (gz_bytes (b :: w :: o :: d2)) 2 (Z_to_bv 8 o) DATA eq_refl) as BY2.
      change (Z.of_nat 2) with 2 in BY2.
      apply (MAIN [b; w] (o :: d2) (o + 1) (nth (Z.to_nat (w mod 5)) whences 0));
        [reflexivity | lia | apply c4_whence_int |].
      eapply evt_mono; [apply (c4_walk_wo sp1 usp f dp (Z.of_nat k) file b w o d2 bsh bsh2 bsh9 j0 j1 j2); try assumption;
                        unfold zlen in *; cbn [length] in *; lia |].
      intros ms' (a3' & ->). do 12 eexists. reflexivity.
Qed.

End Case4.
