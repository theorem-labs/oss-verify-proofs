(* SPDX-License-Identifier: MIT *)
                                                  
(* reloc_lits: moved to the unpatched link (gzA2gzB-a2) *)
(** * GzBH.HarnessCase4 — the switch's case 4, gzseek(file, off, whence), on gzio_fuzzer's PATCHED ASan+UBSan harness
    (the both image; the B twin of GzAH/HarnessCase4: a NEW walk, the both code is
    not the ASan code's shape; listing 0x86a1c..0x86ae4, 0x86d54..0x86d78, 0x8750c.., 0x87584..0x875a8)

    The operation is GzioHarness's [GSeek off w]: [w] is [whences[b mod 5]] for the input's next byte [b] (SEEK_CUR
    with none left), [off] the byte after it plus 1 when 8 bytes follow [b], else 1; its model calls gzseek and ends
    the call on a negative result.

    On the both image the table [whences] is a local of the harness: the case makes its 20 bytes in the fake frame
    (at f + 64) addressable (shadow bytes 8..10 := 0, 0, 4), copies the constant table there with __asan_memcpy,
    reads [whences[b mod 5]] from the copy, calls gzseek, and poisons the three shadow bytes again.
    - [c4_open]: from the case's target (0x86a1c) to __asan_memcpy's entry: the three shadow stores.
    - [c4_walk_0] / [c4_walk_w] / [c4_walk_wo]: from the copy's return (0x86a40) to gzseek's entry (0x88fac): with
      no byte left [a1 = 1, a2 = SEEK_CUR]; with one, the UBSan pointer check on its address (`li a0,-1; beq s8,a0`
      to the trap at 0x877b8: walked, not taken), its inline shadow check, [b mod 5] by the multiply-shift, the UBSan
      pointer check on the entry's address (`ld a1,8(s1); bltu a1,a0` to the trap: walked, not taken: the frame's
      cell at sp1 + 8 holds ~(f + 64)), the entry's shadow check (its slow path at 0x87584 for the last entry) and
      its load from the frame's copy; then with fewer than 8 bytes after it [a1 = 1], else the 8-byte shadow check
      (its first and last byte) and [a1 = byte + 1]; the handle is read from the frame's cell at sp1 + 72.
    - [c4_ret]: from gzseek's return (0x86d64): the three shadow bytes := -8, then [bltz a0]: the exit with -1 in
      s10 (0x8763c, 0x87640), or the join. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac
  Image.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface D_defs D_kit I_lift I_lkit Zh_kit ZA_kit R_cache_defs R_isPoisoned.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzLib.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import KitB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsB WalkB GzKeepB GzLibContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzAW Require Import GzPotA GzSzA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBH Require Import HarnessB HarnessProP HarnessDefsP HarnessKitB HarnessKitEB
  HarnessWalkS HarnessCaseZ.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].

(** gzseek's entry, the return address of the harness's call, the constant whence table, and the copy's return. *)
Definition ZA_GZSEEK_P : Z := 0x88f6c.
Definition C4_RA : Z := 0x86d64.
Definition WH_A : Z := 0x21020.
Definition C4_RA_CP : Z := 0x86a40.

(** The fake frame's shadow while [whences] (f + 64, 20 bytes) is in scope: [hw_sh] with its bytes 8..10 at 0, 0, 4. *)
Definition hw_shW : list cell :=
  [C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 0);
   C1 (Z_to_bv 8 4); C1 (Z_to_bv 8 (-14)); C1 (Z_to_bv 8 (-14)); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0);
   C1 (Z_to_bv 8 4); C1 (Z_to_bv 8 (-14)); C1 (Z_to_bv 8 (-14)); C1 (Z_to_bv 8 (-14)); C1 (Z_to_bv 8 (-14));
   C1 (Z_to_bv 8 (-14)); C1 (Z_to_bv 8 (-8)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13))].

(** The table's copy in the frame: five 4-byte entries, [GzioDecode.whences]. *)
Definition wh_cells : list cell := [C4 (wz 1); C4 (wz 0); C4 (wz 2); C4 (wz 18); C4 (wz 0)].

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

(** From the case's target to __asan_memcpy's entry: `li a0,4; sb zero,8(s2); sb zero,9(s2); sb a0,10(s2)` (the
    table's 20 bytes in the frame addressable), then a1 the constant table, a2 = 20, a0 = f + 64 from the frame's
    cell at sp1 + 56. *)
Lemma c4_open : forall (lo sp1 usp f : Z) (hd w8 : word) (j0 j16 j1 : list byte)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  hframe m sp1 f hd w8 j0 j16 j1 -> rw_cells bsegs m (f ≫ 3 + 2147450880) hw_sh -> mem_inv bsegs m ->
  lo <= sp1 - 96 -> 0x7fff7f800000 <= lo -> sp1 + 136 <= USTACK_TOP -> 0 < f -> f + 256 < 2 ^ 47 ->
  evt bsegs (fun ms => exists m1 : mem,
      ms = entry_st (wz C4_RA_CP) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz (f + 64)) (wz WH_A) (wz 20)
             a3 a4 a5 a6 a7 s2 (wz (f ≫ 3 + 2147450880)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_asan_memcpy m1
      /\ munch [(f ≫ 3 + 2147450888, f ≫ 3 + 2147450891)] m m1 /\ wmono bsegs m m1 /\ mem_inv bsegs m1
      /\ rw_cells bsegs m1 (f ≫ 3 + 2147450880) hw_shW /\ hframe m1 sp1 f hd w8 j0 j16 j1)
    (case_st 0x86a1c sp1 usp ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz (f ≫ 3 + 2147450880)) s4 s5 s6 s7 s8 s9
       s10 s11 t3 t4 t5 t6 F fc m).
Proof.
  intros until m. intros HF HS MI LO LOS SPH F0 F47. unfold hframe in HF |- *.
  unfold case_st, entry_st, hw_sh, hw_shW, C4_RA_CP, WH_A, e_asan_memcpy in *.
  unfold USTACK_TOP in SPH.
  pose proof (munch_refl [(f ≫ 3 + 2147450888, f ≫ 3 + 2147450891)] m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  assert (Hsh : 0 <= f ≫ 3 < 2 ^ 44)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
  zstep. ls. ls. ls. zstep. zstep. zstep. lstep. zstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact HS| exact HF].
Qed.

(** From the copy's return with no byte left: `beqz s3` to `li a2,1; li a1,1`, the handle from the frame, the call. *)
Lemma c4_walk_0 : forall (lo sp1 usp f dp k b : Z) (hd w8 : word) (j0 j16 j1 : list byte)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6v s10v s11v t3 t4 t5 t6 : word) F fc (m : mem),
  hframe m sp1 f hd w8 j0 j16 j1 -> mem_inv bsegs m ->
  lo <= sp1 - 96 -> 0x7fff7f800000 <= lo -> sp1 + 136 <= USTACK_TOP ->
  evt bsegs
    (eq (entry_st (wz C4_RA) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) hd (wz 1) (wz 1) a3 a4 a5 a6 a7
           (wz (zlen (@nil Z))) (wz (f ≫ 3 + 2147450880)) (wz k) (wz (zlen [b])) s6v (wz JT_P) (wz (dp + 1)) (wz dp)
           s10v s11v t3 t4 t5 t6 F fc ZA_GZSEEK_P m))
    (case_st C4_RA_CP sp1 usp ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz (zlen (@nil Z))) (wz (f ≫ 3 + 2147450880))
       (wz k) (wz (zlen [b])) s6v (wz JT_P) (wz (dp + 1)) (wz dp) s10v s11v t3 t4 t5 t6 F fc m).
Proof.
  intros until m. intros HF MI LO LOS SPH. unfold hframe in HF.
  unfold case_st, entry_st, C4_RA_CP, C4_RA, ZA_GZSEEK_P. unfold USTACK_TOP in SPH.
  change (zlen (@nil Z)) with 0.
  zstep. if_true. zstep. zstep. lstep. zstep. apply evt_done. reflexivity.
Qed.

(** The shadow address of a table entry in the frame: [(f + 64 + 4 j) ≫ 3 = f ≫ 3 + v] for a 64-aligned frame. *)
Local Ltac c4_sh3 f v :=
  match goal with
  | |- context [?e ≫ 3] =>
      replace (e ≫ 3) with (f ≫ 3 + v) by (rewrite !Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia)
  end.
(** The low three bits of the last entry's address are 0. *)
Local Ltac c4_land0 :=
  match goal with
  | |- context [Z.land ?e 7] =>
      replace (Z.land e 7) with 0
        by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; Z.div_mod_to_equations; lia)
  end.

(** One table entry [j] (its offset [4 j], its shadow byte at offset [v] of the frame's shadow): the UBSan pointer
    check on its address (not taken), its address from the frame's cell at sp1 + 56, its shadow check, its load. *)
Local Ltac c4_ent f v :=
  lstep;
  zstep;
  (let K := fresh "K" in if_cases K; [exfalso; zify_cond K; rewrite ?unsigned_lit in K by lia; lia | clear K]);
  lstep; zstep; zstep; c4_sh3 f v; zstep; zstep; zstep.

(** From the copy's return with a byte [w] left and fewer than 8 bytes after it. *)
Lemma c4_walk_w : forall (lo sp1 usp f dp k b w : Z) (d1 : list Z) (bsh : byte) (hd : word) (j0 j16 j1 : list byte)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6v s10v s11v t3 t4 t5 t6 : word) F fc (m : mem),
  hframe m sp1 f hd (wz (18446744073709551615 - (f + 64))) j0 j16 j1 ->
  rw_cells bsegs m (f + 64) wh_cells -> rw_cells bsegs m (f ≫ 3 + 2147450880) hw_shW -> mem_inv bsegs m ->
  lo <= sp1 - 96 -> 0x7fff7f800000 <= lo -> sp1 + 136 <= USTACK_TOP -> 0 < f -> f mod 64 = 0 -> f + 256 < 2 ^ 47 ->
  0 <= w < 256 -> 0 < dp -> dp + zlen (b :: w :: d1) <= lo -> zlen (b :: w :: d1) < 2 ^ 31 -> zlen d1 < 8 ->
  bytes_at bsegs m (dp + 1) [Z_to_bv 8 w] -> bytes_at bsegs m (shad (dp + 1)) [bsh] -> sh_ok bsh (dp + 1) ->
  evt bsegs
    (eq (entry_st (wz C4_RA) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) hd (wz 1)
           (wz (nth (Z.to_nat (w mod 5)) whences 0)) (wz 2147450880) a4 a5 a6 a7
           (wz (zlen d1)) (wz (f ≫ 3 + 2147450880)) (wz k) (wz (zlen (b :: w :: d1))) s6v (wz JT_P) (wz (dp + 2))
           (wz dp) s10v s11v t3 t4 t5 t6 F fc ZA_GZSEEK_P m))
    (case_st C4_RA_CP sp1 usp ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz (zlen (w :: d1)))
       (wz (f ≫ 3 + 2147450880)) (wz k) (wz (zlen (b :: w :: d1))) s6v (wz JT_P) (wz (dp + 1)) (wz dp) s10v s11v t3 t4 t5 t6
       F fc m).
Proof.
  intros until m. intros HF HW HS MI LO LOS SPH F0 F64 F47 RE DP DLO DLEN D8 BY SHB0 SHOK. unfold hframe in HF.
  unfold case_st, entry_st, C4_RA_CP, C4_RA, ZA_GZSEEK_P, wh_cells, hw_shW in *. unfold USTACK_TOP in SPH.
  assert (ZL : zlen (b :: w :: d1) = zlen d1 + 2) by (unfold zlen; cbn [length]; lia).
  assert (ZL1 : zlen (w :: d1) = zlen d1 + 1) by (unfold zlen; cbn [length]; lia).
  assert (ZL0 : 0 <= zlen d1) by (unfold zlen; lia).
  assert (E3 : (dp + 1) ≫ 3 = (dp + 1) / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  unfold shad, SHB in SHB0.
  assert (SR : ro_cells bsegs m ((dp + 1) / 8 + 2147450880) [C1 bsh]).
  { unfold ro_cells, cells_at. cbn [cells_wf cell_wf cells_bytes cbytes app]. split; [repeat split| exact SHB0]. }
  assert (DR : ro_cells bsegs m (dp + 1) [C1 (Z_to_bv 8 w)]).
  { unfold ro_cells, cells_at. cbn [cells_wf cell_wf cells_bytes cbytes app]. split; [repeat split| exact BY]. }
  clear SHB0 BY.
  assert (EB : bv_unsigned (Z_to_bv 8 w) = w) by (apply Z_to_bv_small; unfold bv_modulus; cbn; lia).
  assert (BB : bv_unsigned bsh < 8) by (destruct SHOK as [H|H]; lia).
  assert (EL : Z.land (dp + 1) 7 = (dp + 1) mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  pose proof (Z.mod_pos_bound (dp + 1) 8 ltac:(lia)) as RB8.
  assert (Hsh : 0 <= f ≫ 3 < 2 ^ 44)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
  assert (J5 : w mod 5 = 0 \/ w mod 5 = 1 \/ w mod 5 = 2 \/ w mod 5 = 3 \/ w mod 5 = 4)
    by (pose proof (Z.mod_pos_bound w 5 ltac:(lia)); lia).
  rewrite ZL1.
  zstep.
  let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
  (* `li a0,-1; ld a3,80(s1); beq s8,a0,877f8`: dp + 1 is not 2^64 - 1 *)
  zstep. lstep. zstep.
  let K2 := fresh "K" in if_cases K2; [exfalso; zify_cond K2; rewrite ?unsigned_lit in K2 by lia; lia | clear K2].
  zstep. rewrite E3. zstep. zstep. rewrite (sxb_small bsh) by lia. zstep.
  destruct SHOK as [H0 | (H1 & H2)];
    [rewrite H0; if_false | ifT; zstep; rewrite EL; zstep; ifF_s; zstep].
  all: zstep; zstep; zstep; zstep; zstep; zstep; zstep; zstep; zstep; rewrite ?EB; rewrite (c4_idx w RE).
  all: destruct J5 as [J|[J|[J|[J|J]]]]; rewrite J.
  all: [> c4_ent f 8; if_false | c4_ent f 8; if_false | c4_ent f 9; if_false | c4_ent f 9; if_false
        | c4_ent f 10; if_true; zstep; c4_land0; zstep; zstep; first [if_false | ifF_s]; zstep
        | c4_ent f 8; if_false | c4_ent f 8; if_false | c4_ent f 9; if_false | c4_ent f 9; if_false
        | c4_ent f 10; if_true; zstep; c4_land0; zstep; zstep; first [if_false | ifF_s]; zstep ].
  all: lstep; zstep; zstep; zstep; zstep.
  all: let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [clear K | exfalso; lia].
  all: zstep; lstep; zstep.
  all: replace (zlen (b :: w :: d1) + -2) with (zlen d1) by lia.
  all: apply evt_done; reflexivity.
Qed.

(** From the copy's return with a byte [w] left and 8 bytes or more after it: [a1 = byte + 1] (not consumed), behind
    the 8-byte load's shadow check (its first and last byte); the last byte's slow path clobbers a3. *)
Lemma c4_walk_wo : forall (lo sp1 usp f dp k b w o : Z) (d2 : list Z) (bsh bsh2 bsh9 : byte) (hd : word)
    (j0 j16 j1 : list byte)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6v s10v s11v t3 t4 t5 t6 : word) F fc (m : mem),
  hframe m sp1 f hd (wz (18446744073709551615 - (f + 64))) j0 j16 j1 ->
  rw_cells bsegs m (f + 64) wh_cells -> rw_cells bsegs m (f ≫ 3 + 2147450880) hw_shW -> mem_inv bsegs m ->
  lo <= sp1 - 96 -> 0x7fff7f800000 <= lo -> sp1 + 136 <= USTACK_TOP -> 0 < f -> f mod 64 = 0 -> f + 256 < 2 ^ 47 ->
  0 <= w < 256 -> 0 <= o < 256 -> 0 < dp -> dp + zlen (b :: w :: o :: d2) <= lo ->
  zlen (b :: w :: o :: d2) < 2 ^ 31 -> 8 <= zlen (o :: d2) ->
  bytes_at bsegs m (dp + 1) [Z_to_bv 8 w] -> bytes_at bsegs m (shad (dp + 1)) [bsh] -> sh_ok bsh (dp + 1) ->
  bytes_at bsegs m (dp + 2) [Z_to_bv 8 o] -> bytes_at bsegs m (shad (dp + 2)) [bsh2] -> sh_ok bsh2 (dp + 2) ->
  bytes_at bsegs m (shad (dp + 9)) [bsh9] -> sh_ok bsh9 (dp + 9) ->
  evt bsegs
    (fun ms => exists a3' : word,
       ms = entry_st (wz C4_RA) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) hd (wz (o + 1))
              (wz (nth (Z.to_nat (w mod 5)) whences 0)) a3' a4 a5 a6 a7
              (wz (zlen (o :: d2))) (wz (f ≫ 3 + 2147450880)) (wz k) (wz (zlen (b :: w :: o :: d2))) s6v (wz JT_P)
              (wz (dp + 2)) (wz dp) s10v s11v t3 t4 t5 t6 F fc ZA_GZSEEK_P m)
    (case_st C4_RA_CP sp1 usp ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz (zlen (w :: o :: d2)))
       (wz (f ≫ 3 + 2147450880)) (wz k) (wz (zlen (b :: w :: o :: d2))) s6v (wz JT_P) (wz (dp + 1)) (wz dp) s10v s11v
       t3 t4 t5 t6 F fc m).
Proof.
  intros until m. intros HF HW HS MI LO LOS SPH F0 F64 F47 RE RO DP DLO DLEN D8 BY SHB0 SHOK BY2 SHB2 SHOK2 SHB9 SHOK9.
  unfold hframe in HF.
  unfold case_st, entry_st, C4_RA_CP, C4_RA, ZA_GZSEEK_P, wh_cells, hw_shW in *. unfold USTACK_TOP in SPH.
  assert (ZL : zlen (b :: w :: o :: d2) = zlen d2 + 3) by (unfold zlen; cbn [length]; lia).
  assert (ZL1 : zlen (w :: o :: d2) = zlen d2 + 2) by (unfold zlen; cbn [length]; lia).
  assert (ZL2 : zlen (o :: d2) = zlen d2 + 1) by (unfold zlen; cbn [length]; lia).
  assert (ZL0 : 0 <= zlen d2) by (unfold zlen; lia).
  assert (E3 : (dp + 1) ≫ 3 = (dp + 1) / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (E32 : (dp + 2) ≫ 3 = (dp + 2) / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (E9 : (dp + 9) ≫ 3 = (dp + 9) / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (E9' : (dp + 2 + 7) ≫ 3 = (dp + 9) / 8)
    by (replace (dp + 2 + 7) with (dp + 9) by lia; exact E9).
  unfold shad, SHB in SHB0, SHB2, SHB9.
  assert (SR : ro_cells bsegs m ((dp + 1) / 8 + 2147450880) [C1 bsh]).
  { unfold ro_cells, cells_at. cbn [cells_wf cell_wf cells_bytes cbytes app]. split; [repeat split| exact SHB0]. }
  assert (SR2 : ro_cells bsegs m ((dp + 2) / 8 + 2147450880) [C1 bsh2]).
  { unfold ro_cells, cells_at. cbn [cells_wf cell_wf cells_bytes cbytes app]. split; [repeat split| exact SHB2]. }
  assert (SR9 : ro_cells bsegs m ((dp + 9) / 8 + 2147450880) [C1 bsh9]).
  { unfold ro_cells, cells_at. cbn [cells_wf cell_wf cells_bytes cbytes app]. split; [repeat split| exact SHB9]. }
  assert (DR : ro_cells bsegs m (dp + 1) [C1 (Z_to_bv 8 w)]).
  { unfold ro_cells, cells_at. cbn [cells_wf cell_wf cells_bytes cbytes app]. split; [repeat split| exact BY]. }
  assert (DR2 : ro_cells bsegs m (dp + 2) [C1 (Z_to_bv 8 o)]).
  { unfold ro_cells, cells_at. cbn [cells_wf cell_wf cells_bytes cbytes app]. split; [repeat split| exact BY2]. }
  clear SHB0 SHB2 SHB9 BY BY2.
  assert (EB : bv_unsigned (Z_to_bv 8 w) = w) by (apply Z_to_bv_small; unfold bv_modulus; cbn; lia).
  assert (EO : bv_unsigned (Z_to_bv 8 o) = o) by (apply Z_to_bv_small; unfold bv_modulus; cbn; lia).
  assert (BB : bv_unsigned bsh < 8) by (destruct SHOK as [H|H]; lia).
  assert (BB2 : bv_unsigned bsh2 < 8) by (destruct SHOK2 as [H|H]; lia).
  assert (BB9 : bv_unsigned bsh9 < 8) by (destruct SHOK9 as [H|H]; lia).
  assert (EL : Z.land (dp + 1) 7 = (dp + 1) mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  assert (EL2 : Z.land (dp + 2) 7 = (dp + 2) mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  assert (EL9 : Z.land (dp + 9) 7 = (dp + 9) mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  assert (EL9' : Z.land (dp + 2 + 7) 7 = (dp + 9) mod 8)
    by (replace (dp + 2 + 7) with (dp + 9) by lia; exact EL9).
  pose proof (Z.mod_pos_bound (dp + 1) 8 ltac:(lia)) as RB8.
  pose proof (Z.mod_pos_bound (dp + 2) 8 ltac:(lia)) as RB82.
  pose proof (Z.mod_pos_bound (dp + 9) 8 ltac:(lia)) as RB89.
  assert (Hsh : 0 <= f ≫ 3 < 2 ^ 44)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
  assert (J5 : w mod 5 = 0 \/ w mod 5 = 1 \/ w mod 5 = 2 \/ w mod 5 = 3 \/ w mod 5 = 4)
    by (pose proof (Z.mod_pos_bound w 5 ltac:(lia)); lia).
  rewrite ZL1.
  zstep.
  let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
  (* `li a0,-1; ld a3,80(s1); beq s8,a0,877f8`: dp + 1 is not 2^64 - 1 *)
  zstep. lstep. zstep.
  let K2 := fresh "K" in if_cases K2; [exfalso; zify_cond K2; rewrite ?unsigned_lit in K2 by lia; lia | clear K2].
  zstep. rewrite E3. zstep. zstep. rewrite (sxb_small bsh) by lia. zstep.
  destruct SHOK as [H0 | (H1 & H2)];
    [rewrite H0; if_false | ifT; zstep; rewrite EL; zstep; ifF_s; zstep].
  all: zstep; zstep; zstep; zstep; zstep; zstep; zstep; zstep; zstep; rewrite ?EB; rewrite (c4_idx w RE).
  all: destruct J5 as [J|[J|[J|[J|J]]]]; rewrite J.
  all: [> c4_ent f 8; if_false | c4_ent f 8; if_false | c4_ent f 9; if_false | c4_ent f 9; if_false
        | c4_ent f 10; if_true; zstep; c4_land0; zstep; zstep; first [if_false | ifF_s]; zstep
        | c4_ent f 8; if_false | c4_ent f 8; if_false | c4_ent f 9; if_false | c4_ent f 9; if_false
        | c4_ent f 10; if_true; zstep; c4_land0; zstep; zstep; first [if_false | ifF_s]; zstep ].
  all: lstep; zstep; zstep; zstep; zstep.
  all: let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
  (* the 8-byte load's shadow check: its first byte (dp + 2), then its last (dp + 9) *)
  all: zstep; rewrite E32; zstep; zstep; rewrite (sxb_small bsh2) by lia; zstep.
  all: destruct SHOK2 as [H20 | (H21 & H22)]; [rewrite H20; if_false | ifT; zstep; rewrite EL2; zstep; ifF_s; zstep].
  all: zstep; zstep; rewrite ?E9, ?E9'; zstep; zstep; rewrite (sxb_small bsh9) by lia; zstep.
  all: destruct SHOK9 as [H90 | (H91 & H92)];
    [rewrite H90; if_false | ifT; zstep; rewrite ?EL9, ?EL9'; zstep; ifF_s; zstep].
  all: zstep; zstep; zstep; lstep; zstep; rewrite ?EO.
  all: replace (zlen (b :: w :: o :: d2) + -2) with (zlen (o :: d2)) by lia.
  all: apply evt_done; eexists; reflexivity.
Qed.

(** gzseek's return: `li a1,-8; sb a1,8(s2); sb a1,9(s2); sb a1,10(s2)` (the table out of scope again), then a
    negative result goes to the exit with -1 in s10, any other to the join. *)
Lemma c4_ret : forall (lo sp1 usp f rr : Z)
    (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m1 : mem),
  rw_cells bsegs m1 (f ≫ 3 + 2147450880) hw_shW -> mem_inv bsegs m1 -> - 2 ^ 63 <= rr < 2 ^ 63 ->
  lo <= sp1 - 96 -> 0x7fff7f800000 <= lo -> sp1 + 136 <= USTACK_TOP -> 0 < f -> f + 256 < 2 ^ 47 ->
  evt bsegs (fun ms => exists m2 : mem,
      ms = (if rr <? 0
            then case_st loopP_exit sp1 usp ra gp tp t0 t1 t2 (wz rr) (wz (-8)) a2 a3 a4 a5 a6 a7
                   s2 (wz (f ≫ 3 + 2147450880)) s4 s5 s6 s7 s8 s9 (wz (-1)) s11 t3 t4 t5 t6 F fc m2
            else case_st loopP_join sp1 usp ra gp tp t0 t1 t2 (wz rr) (wz (-8)) a2 a3 a4 a5 a6 a7
                   s2 (wz (f ≫ 3 + 2147450880)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m2)
      /\ munch [(f ≫ 3 + 2147450888, f ≫ 3 + 2147450891)] m1 m2 /\ wmono bsegs m1 m2 /\ mem_inv bsegs m2
      /\ rw_cells bsegs m2 (f ≫ 3 + 2147450880) hw_sh)
    (case_st C4_RA sp1 usp ra gp tp t0 t1 t2 (wz rr) a1 a2 a3 a4 a5 a6 a7 s2 (wz (f ≫ 3 + 2147450880)) s4 s5 s6 s7 s8
       s9 s10 s11 t3 t4 t5 t6 F fc m1).
Proof.
  intros until m1. intros HS MI RR LO LOS SPH F0 F47.
  unfold case_st, C4_RA, loopP_exit, loopP_join, hw_sh, hw_shW in *. unfold USTACK_TOP in SPH.
  pose proof (munch_refl [(f ≫ 3 + 2147450888, f ≫ 3 + 2147450891)] m1) as MU.
  pose proof (wmono_refl bsegs m1) as WM.
  assert (Hsh : 0 <= f ≫ 3 < 2 ^ 44)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
  zstep. ls. ls. ls. zstep.
  destruct (Z.ltb_spec0 rr 0) as [N|N].
  - let K := fresh "K" in if_cases K; zify_cond K; rewrite ?signed_wz in K by lia; [clear K | exfalso; lia].
    zstep. apply evt_done. eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [exact MI| exact HS].
  - let K := fresh "K" in if_cases K; zify_cond K; rewrite ?signed_wz in K by lia; [exfalso; lia | clear K].
    zstep. apply evt_done. eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [exact MI| exact HS].
Qed.

(** Each whence the table holds is an int. *)
Lemma c4_whence_int : forall w, in_int (nth (Z.to_nat (w mod 5)) whences 0).
Proof.
  intros w.
  assert (J5 : w mod 5 = 0 \/ w mod 5 = 1 \/ w mod 5 = 2 \/ w mod 5 = 3 \/ w mod 5 = 4)
    by (pose proof (Z.mod_pos_bound w 5 ltac:(lia)); lia).
  unfold in_int. destruct J5 as [J|[J|[J|[J|J]]]]; rewrite J; split; vm_compute; congruence.
Qed.

(** The constant table's 20 bytes in .rodata are the frame copy's bytes. *)
Lemma c4_tab_bytes : forall m, mem_inv bsegs m -> bytes_at bsegs m WH_A (cells_bytes wh_cells).
Proof.
  intros m MI. apply ro_bytes_at; [exact MI | unfold WH_A; lia
                      | change (Z.of_nat (length (cells_bytes wh_cells))) with 20; unfold WH_A; lia |].
  apply ro_bytes_b_sound. vm_compute. reflexivity.
Qed.

(** The saved registers' cells: 8 bytes each. *)
Lemma cells_size_C8 : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|x l IH]; cbn [map cells_size csize length]; lia. Qed.

(** The fake frame [f] (class 2: 256 bytes, below the stack window's [lo]) and its shadow (HarnessCase17's
    [f_facts17]). *)
Lemma f_facts4 : forall f lo, 0 < f -> f + 256 <= lo -> (f + 256 <= 0x7fff7000 \/ 0x10007fff8000 <= f) ->
  0x7fff7f800000 <= lo -> f + 256 <= 0x800000000000 ->
  f ≫ 3 + 2147450880 = shad f /\ shad (f + 256) = shad f + 32 /\ shad f + 32 <= lo
  /\ (f + 256 <= shad f \/ shad f + 32 <= f).
Proof.
  intros f lo F0 FL F4 LOS F47.
  assert (FS : f ≫ 3 + 2147450880 = shad f) by (unfold shad, SHB; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  split; [exact FS|]. unfold shad, SHB. refine (conj _ (conj _ _)); Z.div_mod_to_equations; lia.
Qed.

(** The table's 20 bytes in the frame are addressable once their shadow is 0, 0, 4. *)
Lemma c4_acc_wh : forall m f, f mod 64 = 0 -> 0 <= f -> rw_cells bsegs m (f ≫ 3 + 2147450880) hw_shW ->
  acc bsegs m (f + 64) 20.
Proof.
  intros m f H64 H0 SH. apply acc_ushadow; [Z.div_mod_to_equations; lia | lia | lia |].
  destruct SH as [[_ B] _].
  change (cells_bytes hw_shW)
    with ([Z_to_bv 8 (-15); Z_to_bv 8 (-15); Z_to_bv 8 (-15); Z_to_bv 8 (-15); Z_to_bv 8 0; Z_to_bv 8 4;
           Z_to_bv 8 (-14); Z_to_bv 8 (-14)] ++ [Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 4]
          ++ [Z_to_bv 8 (-14); Z_to_bv 8 (-14); Z_to_bv 8 (-14); Z_to_bv 8 (-14); Z_to_bv 8 (-14); Z_to_bv 8 (-8);
              Z_to_bv 8 (-13); Z_to_bv 8 (-13); Z_to_bv 8 (-13)]) in B.
  apply bytes_at_app in B as [_ B]. apply bytes_at_app in B as [B _].
  cbn [length Z.of_nat Pos.of_succ_nat Pos.succ] in B.
  unfold shad, SHB. replace ((f + 64) / 8 + 2147450880) with (f ≫ 3 + 2147450880 + 8)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  exact B.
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
Hypothesis LAWS : env_laws bsegs addr env frame client.
Hypothesis CLAWS : client_laws env frame client.
Hypothesis PUSH : cl_push_laws addr env frame client cl_live cl_frames cl_push.
Hypothesis L_csub : forall c s sp a n a' n',
  client c s sp a n -> a <= a' -> 0 <= n' -> a' + n' <= a + n -> client c s sp a' n'.
Hypothesis CRED : credit_budget fk_of cr_of.
Hypothesis LV24 : forall fn, (lv_of fn <= 24)%nat.
Hypothesis STKB : forall fn, 0 <= stack_of fn /\ stack_of fn + 368 <= FUZZ_STACK_GZ.
Hypothesis HPOT0 : forall (s : St) (m : mem) (file : Z) (r : option G),
  gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m file r -> api_ok r -> 0 <= hpot r.
Hypothesis LAWK : law_A_keep addr env frame cl_live cl_frames RT.
Hypothesis ZRDK : zrd_keep_law bsegs addr zrd dblocks.
Hypothesis ZRIK : zri_keep_law bsegs addr zri iblocks.
Hypothesis MCP : memcpy_icontract RT e_asan_memcpy.
(** The write side's credit constants and the handle's potential at the instance ([hpot] is GzAW/GzPotA's
    [cr_potw]). *)
Variables (crC crK : Z) (crphi : DS -> Z).
Hypothesis HPOT_POTW : forall f, hpot f = cr_potw crC crK crphi f.
(** gzseek's entry at the instance's table, and its B contract in the refund form: the charge is gzrewind's, the
    handle's potential and [C + K] a byte of new pending zeros (at most 256 here), the refund the result's
    potential.  The table's entry covers gzrewind's and the zeros' (CR_SEEK_A). *)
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
Local Notation gzf := (gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation envA := (env_A addr env cl_live cl_frames RT).
Local Notation owned := (GzContracts.owned dblocks iblocks).
Local Notation hw_call_pre :=
  (hw_call_preA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT
     fk_of cr_of lv_of hpot stack_of CRED LV24 STKB HPOT0).

(** A store of the table's three shadow bytes ([shad f + 8 .. + 10]) by the harness, at a state [Σc] after the
    entry whose frames are the fake frame [f]'s on the entry's (HarnessCase17's [sh_store17] for this interval). *)
Lemma sh_store4 : forall (Σ0 Σc : rts RT) (c : Cl) (s0st s : St) (m00 mc mc' : mem) (O : list (ptr * Z))
    (lo usp sp1 f : Z) (tp : word),
  envA Σ0 c s0st m00 [] (wz usp) tp lo -> ART RT Σ0 m00 ->
  envA Σc (cl_push c (f, 2%nat)) s mc O (wz (sp1 - 96)) tp lo -> ART RT Σc mc ->
  rt_frames RT Σc = (f, 2%nat) :: rt_frames RT Σ0 -> rt_sp0 RT Σc = rt_sp0 RT Σ0 ->
  rt_sp0 RT Σ0 - STACK_WIN <= lo -> f + 256 <= rt_sp0 RT Σ0 - STACK_WIN -> 0 < f ->
  0 <= sp1 - 96 <= usp -> usp < 2 ^ 64 ->
  (forall x, f ≫ 3 + 2147450880 <= x < f ≫ 3 + 2147450880 + 32 ->
     ~ aclient (rt_live RT Σ0) (rt_frames RT Σ0) (sp1 - 96) x) ->
  munch [(f ≫ 3 + 2147450888, f ≫ 3 + 2147450891)] mc mc' -> wmono bsegs mc mc' -> mem_inv bsegs mc' ->
  stk bsegs mc' lo (sp1 - 96) ->
  envA Σc (cl_push c (f, 2%nat)) s mc' O (wz (sp1 - 96)) tp lo /\ frame c s s mc mc' (wz (sp1 - 96)) []
  /\ ART RT Σc mc'.
Proof.
  intros Σ0 Σc c s0st s m00 mc mc' O lo usp sp1 f tp E0 A0 EN ARc FRS SP0 LOW F3 F0 SPU USP NFA MU WM MI ST.
  pose proof PUSH as (P1 & P2 & P3 & P4 & _).
  destruct EN as (ENV & TP & OWN & ICL & IFR & LEN).
  assert (EUS : bv_unsigned (wz (sp1 - 96)) = sp1 - 96) by (apply unsigned_lit; lia).
  assert (EUU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  assert (FS : f ≫ 3 + 2147450880 = shad f) by (unfold shad, SHB; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (FS1 : shad (f + 256) = shad f + 32) by (unfold shad; Z.div_mod_to_equations; lia).
  assert (INF : In (f, 2%nat) (rt_frames RT Σc)) by (rewrite FRS; left; reflexivity).
  assert (ENc : envA Σc c s mc O (wz (sp1 - 96)) tp lo).
  { refine (conj (P4 c (f, 2%nat) s mc O _ tp lo ENV) (conj TP (conj OWN (conj _ (conj _ _))))).
    - rewrite P1 in ICL. exact ICL.
    - intros e He. apply IFR. rewrite P2. right. exact He.
    - rewrite P1 in LEN. exact LEN. }
  assert (KEEP : forall a : word,
             aclient (rt_live RT Σ0) (rt_frames RT Σ0) (bv_unsigned (wz (sp1 - 96))) (bv_unsigned a) ->
             aclient (rt_live RT Σc) (rt_frames RT Σc) (bv_unsigned (wz (sp1 - 96))) (bv_unsigned a) ->
             outside (fp_of addr O) (bv_unsigned a) -> mc' a = mc a).
  { intros a H0 _ _. apply MU. cbn [outside]. split; [| exact I]. intros Ha.
    rewrite EUS in H0. exact (NFA (bv_unsigned a) ltac:(lia) H0). }
  assert (SPLE : bv_unsigned (wz (sp1 - 96)) <= bv_unsigned (wz usp)) by (rewrite EUS, EUU; lia).
  assert (ST' : stk bsegs mc' lo (bv_unsigned (wz (sp1 - 96)))) by (rewrite EUS; exact ST).
  destruct (LAWK Σ0 Σc c s0st m00 [] (wz usp) tp lo s mc mc' O (wz (sp1 - 96)) E0 A0 SPLE ENc ARc KEEP WM MI ST')
    as [ENV1 FR1].
  pose proof (af_frames_range RT AF Σc mc f 2%nat ARc INF) as (_ & _ & _ & APF). rewrite fs_size_2 in APF.
  assert (ENV1' : env (cl_push c (f, 2%nat)) s mc' O (wz (sp1 - 96)) tp lo).
  { apply (P3 c (f, 2%nat) s mc' O (wz (sp1 - 96)) tp lo ENV1); cbn [fst snd]; rewrite ?fs_size_2;
      [lia| | exact (proj2 (af_frames_align RT AF Σc mc f 2%nat ARc INF))].
    unfold fp_of. apply Forall_map. eapply Forall_impl; [| exact OWN]. intros [p n] H. cbn [fst snd] in *.
    destruct (APF _ _ H); lia. }
  refine (conj (conj ENV1' (conj TP (conj OWN (conj ICL (conj IFR LEN))))) (conj FR1 _)).
  apply (ART_of_munch RT AF Σc mc mc' [(f ≫ 3 + 2147450888, f ≫ 3 + 2147450891)] lo ARc);
    [rewrite SP0; exact LOW | exact MU | exact WM |].
  apply wclient_cons; [| apply wclient_nil]. intros x Hx. unfold aclient. right; right; right; right.
  exists f, 2%nat. split; [exact INF |]. rewrite fs_size_2. lia.
Qed.

(** The handle across such a store: its blocks are live chunks, apart from the fake frame's shadow. *)
Lemma gzf_store4 : forall (Σc : rts RT) (c : Cl) (s : St) (mc mc' : mem) (r : option G) (file f : Z) (sp tp : word)
    (lo : Z),
  envA Σc c s mc (owned r) sp tp lo -> ART RT Σc mc -> In (f, 2%nat) (rt_frames RT Σc) -> api_ok r -> 0 < f ->
  gzf s mc file r -> munch [(f ≫ 3 + 2147450888, f ≫ 3 + 2147450891)] mc mc' -> wmono bsegs mc mc' ->
  gzf s mc' file r.
Proof.
  intros Σc c s mc mc' r file f sp tp lo EN ARc INF API F0 GZF MU WM.
  destruct r as [g|]; [| exact GZF].
  apply (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks ZRDK ZRIK s s mc mc' file g GZF).
  - exact (proj1 (API g eq_refl)).
  - apply (munch_keeps bsegs _ _ mc mc' MU WM).
    pose proof EN as (_ & _ & OWN & _).
    pose proof (af_fshadow_apart RT AF Σc mc f 2%nat ARc INF) as (APS & _). rewrite fs_size_2 in APS.
    assert (FS : f ≫ 3 + 2147450880 = shad f) by (unfold shad, SHB; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
    assert (FS1 : shad (f + 256) = shad f + 32) by (unfold shad; Z.div_mod_to_equations; lia).
    apply outside_one_of. unfold fp_of. apply Forall_map. eapply Forall_impl; [| exact OWN].
    intros [p n] H. cbn [fst snd] in *. destruct (APS _ _ H); lia.
Qed.

(** The table's copy by the interceptor, at a state [Σc] after the entry: it keeps every client byte but the 20 at
    f + 64, which were no client memory at the entry, so [law_A_keep] keeps env and gives the frame at [c]. *)
Lemma cp_store4 : forall (Σ0 Σc : rts RT) (c : Cl) (s0st s : St) (m00 mc mc' : mem) (O : list (ptr * Z))
    (lo usp sp1 f : Z) (tp : word),
  envA Σ0 c s0st m00 [] (wz usp) tp lo -> ART RT Σ0 m00 ->
  envA Σc (cl_push c (f, 2%nat)) s mc O (wz (sp1 - 96)) tp lo -> ART RT Σc mc ->
  rt_frames RT Σc = (f, 2%nat) :: rt_frames RT Σ0 ->
  rt_sp0 RT Σ0 - STACK_WIN <= lo -> f + 256 <= rt_sp0 RT Σ0 - STACK_WIN -> 0 < f ->
  0 <= sp1 - 96 <= usp -> usp < 2 ^ 64 ->
  (forall x, f <= x < f + 256 -> ~ aclient (rt_live RT Σ0) (rt_frames RT Σ0) (sp1 - 96) x) ->
  rt_after RT Σc (sp1 - 96) lo mc mc' ->
  rt_pres_ex (rt_live RT Σc) (rt_frames RT Σc) (sp1 - 96) (f + 64) 20 mc mc' ->
  envA Σc (cl_push c (f, 2%nat)) s mc' O (wz (sp1 - 96)) tp lo /\ frame c s s mc mc' (wz (sp1 - 96)) [].
Proof.
  intros Σ0 Σc c s0st s m00 mc mc' O lo usp sp1 f tp E0 A0 EN ARc FRS LOW F3 F0 SPU USP NFA (AR' & MI' & WM & ST) RP.
  pose proof PUSH as (P1 & P2 & P3 & P4 & _).
  destruct EN as (ENV & TP & OWN & ICL & IFR & LEN).
  assert (EUS : bv_unsigned (wz (sp1 - 96)) = sp1 - 96) by (apply unsigned_lit; lia).
  assert (EUU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  assert (INF : In (f, 2%nat) (rt_frames RT Σc)) by (rewrite FRS; left; reflexivity).
  assert (ENc : envA Σc c s mc O (wz (sp1 - 96)) tp lo).
  { refine (conj (P4 c (f, 2%nat) s mc O _ tp lo ENV) (conj TP (conj OWN (conj _ (conj _ _))))).
    - rewrite P1 in ICL. exact ICL.
    - intros e He. apply IFR. rewrite P2. right. exact He.
    - rewrite P1 in LEN. exact LEN. }
  assert (KEEP : forall a : word,
             aclient (rt_live RT Σ0) (rt_frames RT Σ0) (bv_unsigned (wz (sp1 - 96))) (bv_unsigned a) ->
             aclient (rt_live RT Σc) (rt_frames RT Σc) (bv_unsigned (wz (sp1 - 96))) (bv_unsigned a) ->
             outside (fp_of addr O) (bv_unsigned a) -> mc' a = mc a).
  { intros a H0 Hc _. rewrite EUS in H0, Hc. apply RP; [exact Hc |]. intros Hd.
    exact (NFA (bv_unsigned a) ltac:(lia) H0). }
  assert (SPLE : bv_unsigned (wz (sp1 - 96)) <= bv_unsigned (wz usp)) by (rewrite EUS, EUU; lia).
  assert (ST' : stk bsegs mc' lo (bv_unsigned (wz (sp1 - 96)))) by (rewrite EUS; exact ST).
  destruct (LAWK Σ0 Σc c s0st m00 [] (wz usp) tp lo s mc mc' O (wz (sp1 - 96)) E0 A0 SPLE ENc ARc KEEP WM MI' ST')
    as [ENV1 FR1].
  pose proof (af_frames_range RT AF Σc mc f 2%nat ARc INF) as (_ & _ & _ & APF). rewrite fs_size_2 in APF.
  assert (ENV1' : env (cl_push c (f, 2%nat)) s mc' O (wz (sp1 - 96)) tp lo).
  { apply (P3 c (f, 2%nat) s mc' O (wz (sp1 - 96)) tp lo ENV1); cbn [fst snd]; rewrite ?fs_size_2;
      [lia| | exact (proj2 (af_frames_align RT AF Σc mc f 2%nat ARc INF))].
    unfold fp_of. apply Forall_map. eapply Forall_impl; [| exact OWN]. intros [p n] H. cbn [fst snd] in *.
    destruct (APF _ _ H); lia. }
  exact (conj (conj ENV1' (conj TP (conj OWN (conj ICL (conj IFR LEN))))) FR1).
Qed.

(** The handle across the copy: its blocks are live chunks (client memory), apart from the fake frame. *)
Lemma gzf_cp4 : forall (Σc : rts RT) (c : Cl) (s : St) (mc mc' : mem) (r : option G) (file f sp1 : Z) (sp tp : word)
    (lo : Z),
  envA Σc c s mc (owned r) sp tp lo -> ART RT Σc mc -> In (f, 2%nat) (rt_frames RT Σc) -> api_ok r ->
  gzf s mc file r -> wmono bsegs mc mc' ->
  rt_pres_ex (rt_live RT Σc) (rt_frames RT Σc) (sp1 - 96) (f + 64) 20 mc mc' ->
  gzf s mc' file r.
Proof.
  intros Σc c s mc mc' r file f sp1 sp tp lo EN ARc INF API GZF WM RP.
  destruct r as [g|]; [| exact GZF].
  apply (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks ZRDK ZRIK s s mc mc' file g GZF).
  - exact (proj1 (API g eq_refl)).
  - pose proof EN as (_ & _ & OWN & _).
    pose proof (af_frames_range RT AF Σc mc f 2%nat ARc INF) as (_ & _ & _ & APF). rewrite fs_size_2 in APF.
    intros x Hx. split; [| apply WM].
    destruct (not_outside_in _ _ Hx) as (l & h & HIN & HR).
    unfold fp_of in HIN. apply in_map_iff in HIN. destruct HIN as ([p n] & E & HIN). cbn [fst snd] in E.
    injection E as <- <-.
    rewrite Forall_forall in OWN. specialize (OWN _ HIN). cbn [fst snd] in OWN.
    apply RP.
    + right; right; left. exists (addr p), n. split; [exact OWN | lia].
    + destruct (APF _ _ OWN); lia.
Qed.

(** The fake frame's shadow, the table in scope, across gzseek ([cl_push_laws]' frame-shadow law). *)
Lemma shW_after4 : forall (c : Cl) (s s' : St) (m2 m' : mem) (sp : word) (f : Z),
  frame (cl_push c (f, 2%nat)) s s' m2 m' sp ERRNO_IV -> 0 < f ->
  rw_cells bsegs m2 (f ≫ 3 + 2147450880) hw_shW -> rw_cells bsegs m' (f ≫ 3 + 2147450880) hw_shW.
Proof.
  intros c s s' m2 m' sp f FRM F0 SH.
  pose proof PUSH as (_ & P2 & _ & _ & _ & _ & _ & P8 & _).
  assert (INF : In (f, 2%nat) (cl_frames (cl_push c (f, 2%nat)))) by (rewrite P2; left; reflexivity).
  assert (FS : f ≫ 3 + 2147450880 = shad f) by (unfold shad, SHB; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (FS1 : shad (f + 256) = shad f + 32) by (unfold shad; Z.div_mod_to_equations; lia).
  assert (SF0 : 2147450880 <= shad f)
    by (unfold shad, SHB; pose proof (Z.div_pos f 8 ltac:(lia) ltac:(lia)); lia).
  rewrite FS in SH |- *.
  apply (rw_cells_agree_nw bsegs m2 m' (shad f) _ SH). intros x Hx. cbn in Hx.
  apply (P8 _ s s' m2 m' sp _ f 2%nat x FRM INF ltac:(lia));
    [right; rewrite fs_size_2, FS1; lia | apply errno_out; right; unfold D_defs.ERRNO_A, D_defs.TP_A; lia].
Qed.

(** After the three shadow stores, at [m1]: the world's pieces the copy needs (env, ART, [call_ok], the handle),
    the constant table's bytes, and the interceptor's source / destination premises. *)
Lemma hw_cp4 : forall (i : nat) (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z)
    (tp : word) (rsav : list word) (sp1 f : Z) (vsh : list byte) (s : St) (m : mem) (Σ : rts RT) (r : option G)
    (file dp : Z) (rest : list Z) (m1 : mem),
  (i <= 1)%nat ->
  hworldA i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest ->
  munch [(f ≫ 3 + 2147450888, f ≫ 3 + 2147450891)] m m1 -> wmono bsegs m m1 -> mem_inv bsegs m1 ->
  rw_cells bsegs m1 (f ≫ 3 + 2147450880) hw_shW ->
  envA Σ (cl_push c (f, 2%nat)) s m1 (owned r) (wz (sp1 - 96)) tp lo /\ ART RT Σ m1
  /\ call_ok RT Σ m1 (wz (sp1 - 96)) lo /\ gzf s m1 file r
  /\ bytes_at bsegs m1 WH_A (cells_bytes wh_cells)
  /\ checked_src RT Σ m1 (wz (sp1 - 96)) lo WH_A 20 /\ checked_dst RT Σ m1 (wz (sp1 - 96)) (f + 64) 20
  /\ WH_A + 20 <= f + 64.
Proof.
  intros i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest m1 HI HW MU WM MI1 SHW.
  pose proof (hw_call_pre i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest FGzseek HI HW)
    as (EN & GZF & _ & API & _ & _ & AR & COK & _).
  destruct HW as (E0 & A0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HW16).
  destruct HW16 as (S1 & S2 & S3 & S4 & S5 & F1 & F2 & F3 & F4 & _ & MI & STK & FRS & SP0 & _ & _ & _ & LOW & _ & _ & _
                    & _ & NFA & _).
  pose proof (af_sp0_win RT AF Σ m AR) as W0. rewrite SP0 in W0.
  pose proof (af_sp0_range RT AF Σ0 m00 A0) as R0.
  unfold STACK_WIN, SEGTOP_A, USTACK_TOP in LOW, F3, R0. unfold FUZZ_STACK_GZ, USTACK_TOP in S4, S5.
  destruct (f_facts4 f lo F1 ltac:(lia) F4 ltac:(lia) ltac:(lia)) as (FS & FS1 & SHL & SHR).
  assert (EUS : bv_unsigned (wz (sp1 - 96)) = sp1 - 96) by (apply unsigned_lit; lia).
  assert (INF : In (f, 2%nat) (rt_frames RT Σ)) by (rewrite FRS; left; reflexivity).
  pose proof (af_frames_align RT AF Σ m f 2%nat AR INF) as (_ & FA). unfold SEGTOP_A in FA.
  assert (STK1 : stk bsegs m1 lo (sp1 - 96)).
  { apply (stk_transport_disjoint bsegs _ m m1 lo (sp1 - 96) STK MU WM). cbn [disjoint_from]. split; [lia | exact I]. }
  destruct (sh_store4 Σ0 Σ c s0st s m00 m m1 (owned r) lo usp sp1 f tp E0 A0 EN AR FRS SP0 LOW F3 F1 ltac:(lia)
              ltac:(lia) (fun x Hx => NFA x (or_intror Hx)) MU WM MI1 STK1) as (EN1 & _ & AR1).
  pose proof (gzf_store4 Σ (cl_push c (f, 2%nat)) s m m1 r file f _ tp lo EN AR INF API F1 GZF MU WM) as GZF1.
  refine (conj EN1 (conj AR1 (conj _ (conj GZF1 (conj (c4_tab_bytes m1 MI1) (conj _ (conj _ _))))))).
  - destruct COK as (_ & C2). split; [rewrite EUS; exact STK1 | exact C2].
  - (* the source: .rodata, addressable (ART's ACC_LITS row) *)
    split; [intros _; split|].
    + pose proof (af_acc_lits RT AF Σ m1 AR1) as L. rewrite Forall_forall in L.
      apply (L (0x21020, 20)). unfold ACC_LITS. repeat (first [left; reflexivity | right]).
    + right; right; right. unfold WH_A, SEGTOP_A. lia.
    + left. unfold WH_A. lia.
  - (* the destination: the table's 20 bytes in the fake frame *)
    split; [intros _; split | split].
    + exact (c4_acc_wh m1 f F2 ltac:(lia) SHW).
    + right; left. exists f, 2%nat. split; [exact INF | rewrite fs_size_2; lia].
    + intros j Hj. right; right; right; left. exists f, 2%nat. split; [exact INF | rewrite fs_size_2; lia].
    + destruct (af_frames_wr RT AF Σ m1 f 2%nat AR1 INF) as [W _].
      exact (Zh_kit.wr_at_sub m1 f 248 (f + 64) 20 W ltac:(lia) ltac:(lia) ltac:(lia)).
  - unfold WH_A. lia.
Qed.

(** After the copy, at [m2]: the call's premises (env, ART, [call_ok], the handle, errno's cell), the frame's
    cells with the cell at sp1 + 8 known (the input is not empty), the table's copy, its shadow, the input. *)
Lemma hw_mid4 : forall (i : nat) (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z)
    (tp : word) (rsav : list word) (sp1 f : Z) (vsh : list byte) (s : St) (m : mem) (Σ : rts RT) (r : option G)
    (file dp : Z) (rest : list Z) (m1 m2 : mem),
  (i <= 1)%nat -> 0 < zlen rest ->
  hworldA i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest ->
  munch [(f ≫ 3 + 2147450888, f ≫ 3 + 2147450891)] m m1 -> wmono bsegs m m1 -> mem_inv bsegs m1 ->
  rw_cells bsegs m1 (f ≫ 3 + 2147450880) hw_shW ->
  rt_after RT Σ (sp1 - 96) lo m1 m2 ->
  rt_pres_ex (rt_live RT Σ) (rt_frames RT Σ) (sp1 - 96) (f + 64) 20 m1 m2 ->
  bytes_at bsegs m2 (f + 64) (cells_bytes wh_cells) ->
  envA Σ (cl_push c (f, 2%nat)) s m2 (owned r) (wz (sp1 - 96)) tp lo /\ ART RT Σ m2
  /\ call_ok RT Σ m2 (wz (sp1 - 96)) lo /\ gzf s m2 file r /\ errno_cellA m2
  /\ (exists j0 j16 j1, hframe m2 sp1 f (wz file) (wz (18446744073709551615 - (f + 64))) j0 j16 j1)
  /\ rw_cells bsegs m2 (f + 64) wh_cells /\ rw_cells bsegs m2 (f ≫ 3 + 2147450880) hw_shW
  /\ bytes_at bsegs m2 dp (gz_bytes rest) /\ acc bsegs m2 dp (zlen rest).
Proof.
  intros i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest m1 m2 HI ZR HW MU WM MI1 SHW
    (AR2 & MI2 & WM2 & ST2) RP BY.
  destruct (hw_cp4 i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest m1 HI HW MU WM MI1 SHW)
    as (EN1 & AR1 & COK1 & GZF1 & _).
  pose proof (hw_call_pre i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest FGzseek HI HW)
    as (EN & _ & _ & API & _ & _ & AR & _).
  destruct HW as (E0 & A0 & _ & _ & _ & _ & _ & HC & DATA & _ & ACC & _ & DPOS & DLO & DLEN & HW16).
  destruct HW16 as (S1 & S2 & S3 & S4 & S5 & F1 & F2 & F3 & F4 & _ & MI & STK & FRS & SP0 & _ & _ & _ & LOW & _ & _ & _
                    & INC & NFA & _).
  destruct HC as ((j0 & j16 & j1 & w8 & H1 & HL8) & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (ve & H10)).
  pose proof PUSH as (P1 & _).
  pose proof (af_sp0_win RT AF Σ m AR) as W0. rewrite SP0 in W0.
  pose proof (af_sp0_range RT AF Σ0 m00 A0) as R0.
  unfold STACK_WIN, SEGTOP_A, USTACK_TOP in LOW, F3, R0. unfold FUZZ_STACK_GZ, USTACK_TOP in S4, S5.
  destruct (f_facts4 f lo F1 ltac:(lia) F4 ltac:(lia) ltac:(lia)) as (FS & FS1 & SHL & SHR).
  assert (EUS : bv_unsigned (wz (sp1 - 96)) = sp1 - 96) by (apply unsigned_lit; lia).
  assert (INF : In (f, 2%nat) (rt_frames RT Σ)) by (rewrite FRS; left; reflexivity).
  pose proof (af_frames_align RT AF Σ m f 2%nat AR INF) as (_ & FA). unfold SEGTOP_A in FA.
  pose proof errno_below as EB. unfold SEGTOP_A in EB. pose proof errno_above as EA.
  assert (SF0 : 2147450880 <= shad f)
    by (unfold shad, SHB; pose proof (Z.div_pos f 8 ltac:(lia) ltac:(lia)); lia).
  (* the cell at sp1 + 8: the input is not empty *)
  assert (EW : w8 = wz (18446744073709551615 - (f + 64)))
    by (apply HL8; rewrite (proj2 (Z.ltb_lt 0 (zlen rest)) ZR); reflexivity).
  subst w8.
  assert (AG1 : forall x : word, ~ (f ≫ 3 + 2147450888 <= bv_unsigned x < f ≫ 3 + 2147450891) -> m1 x = m x).
  { intros x H. apply MU. cbn [outside]. split; [exact H | exact I]. }
  destruct (cp_store4 Σ0 Σ c s0st s m00 m1 m2 (owned r) lo usp sp1 f tp E0 A0 EN1 AR1 FRS LOW F3 F1 ltac:(lia)
              ltac:(lia) (fun x Hx => NFA x (or_introl Hx)) (conj AR2 (conj MI2 (conj WM2 ST2))) RP) as (EN2 & _).
  pose proof (gzf_cp4 Σ (cl_push c (f, 2%nat)) s m1 m2 r file f sp1 _ tp lo EN1 AR1 INF API GZF1 WM2 RP) as GZF2.
  (* the input: a live chunk, apart from the fake frame and its shadow *)
  destruct (INC ZR) as (p & n & IN & Q1 & Q2).
  pose proof EN as (_ & _ & _ & ICL & _).
  assert (INL : In (p, n) (rt_live RT Σ)) by (apply ICL; rewrite P1; exact IN).
  pose proof (af_frames_range RT AF Σ m f 2%nat AR INF) as (_ & _ & _ & APF).
  pose proof (af_fshadow_apart RT AF Σ m f 2%nat AR INF) as (APS & _).
  specialize (APF p n INL). specialize (APS p n INL). rewrite fs_size_2 in APF, APS.
  assert (KP : forall x : word, dp <= bv_unsigned x < dp + zlen rest -> m2 x = m x).
  { intros x Hx. rewrite <- (AG1 x) by lia.
    apply RP; [right; right; left; exists p, n; split; [exact INL | lia] | lia]. }
  destruct (input_afterA RT AF Σ m m2 dp rest p n DATA KP AR2 INL Q1 Q2) as (DATA2 & ACC2).
  refine (conj EN2 (conj AR2 (conj _ (conj GZF2 (conj _ (conj _ (conj _ (conj _ (conj DATA2 (ACC2 ZR)))))))))).
  - destruct COK1 as (_ & C2). split; [rewrite EUS; exact ST2 | exact C2].
  - (* errno's cell: client statics *)
    exists ve. apply (rw_cells_agree_nw bsegs m m2 D_defs.ERRNO_A _ H10). intros x Hx.
    cbn [cells_size csize Nat.add] in Hx.
    rewrite <- (AG1 x) by lia.
    apply RP; [| lia]. right; left. unfold D_defs.ERRNO_A, D_defs.TP_A in Hx. split.
    + exists 0x6043d0, 0x6265f8. split; [unfold CLIENT_STATIC; right; right; right; left; reflexivity | lia].
    + intros (l & h & Hin & Hr). unfold RT_STATIC in Hin.
      repeat (destruct Hin as [E|Hin]; [injection E as <- <-; lia|]). destruct Hin.
  - exists j0, j16, j1. unfold hframe.
    apply (rw_cells_agree_nw bsegs m m2 sp1 _ H1). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
    rewrite <- (AG1 x) by lia. apply RP; [left; unfold USTACK_TOP; lia | lia].
  - split; [split; [repeat split | exact BY] |].
    destruct (af_frames_wr RT AF Σ m2 f 2%nat AR2 INF) as [W _].
    exact (Zh_kit.wr_at_sub m2 f 248 (f + 64) 20 W ltac:(lia) ltac:(lia) ltac:(lia)).
  - apply (rw_cells_agree_nw bsegs m1 m2 _ _ SHW). intros x Hx.
    change (Z.of_nat (cells_size hw_shW)) with 20 in Hx.
    apply RP; [right; right; right; right; exists f, 2%nat; split; [exact INF | rewrite fs_size_2; lia] | lia].
Qed.

(** The world at one more operation done: the three shadow stores, the copy, gzseek at [m2], the three stores back.
    The frames at [c]: the stores' and the copy's by [law_A_keep], the call's from the pushed client's; the
    harness's cells above sp and in the fake frame kept, the table's cell with the copied bytes, the shadow [hw_sh]
    again; the handle, the credit and the live set as the kit's [hw_afterEAr]. *)
Lemma hw_after4 : forall (i : nat) (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z)
    (tp : word) (rsav : list word) (sp1 f : Z) (vsh : list byte) (s : St) (m : mem) (Σ : rts RT) (r : option G)
    (file dp : Z) (pre rest : list Z) (m1 m2 : mem) (s' : St) (m' : mem) (Σ' : rts RT) (r' : option G) (m3 : mem),
  (i <= 1)%nat -> 0 < zlen (pre ++ rest) ->
  hworldA i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp (pre ++ rest) ->
  munch [(f ≫ 3 + 2147450888, f ≫ 3 + 2147450891)] m m1 -> wmono bsegs m m1 -> mem_inv bsegs m1 ->
  rw_cells bsegs m1 (f ≫ 3 + 2147450880) hw_shW ->
  rt_after RT Σ (sp1 - 96) lo m1 m2 ->
  rt_pres_ex (rt_live RT Σ) (rt_frames RT Σ) (sp1 - 96) (f + 64) 20 m1 m2 ->
  bytes_at bsegs m2 (f + 64) (cells_bytes wh_cells) ->
  envA Σ' (cl_push c (f, 2%nat)) s' m' (owned r') (wz (sp1 - 96)) tp lo ->
  frame (cl_push c (f, 2%nat)) s s' m2 m' (wz (sp1 - 96)) ERRNO_IV ->
  (exists ve, rw_cells bsegs m' D_defs.ERRNO_A [C4 ve]) ->
  rt_after_f RT Σ' (bv_unsigned (wz (sp1 - 96))) lo m2 m' ->
  rt_frames RT Σ' = rt_frames RT Σ -> rt_credit RT Σ - (hpot r + cr_of FGzseek) + hpot r' <= rt_credit RT Σ' ->
  rt_sp0 RT Σ' = rt_sp0 RT Σ -> rt_vsh RT Σ' = rt_vsh RT Σ ->
  (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv_of FGzseek)%nat ->
  gzf s' m' file r' -> mode_ok r' -> api_ok r' -> sz_ok r' ->
  munch [(f ≫ 3 + 2147450888, f ≫ 3 + 2147450891)] m' m3 -> wmono bsegs m' m3 -> mem_inv bsegs m3 ->
  rw_cells bsegs m3 (f ≫ 3 + 2147450880) hw_sh ->
  hworldA (S i) (fs ++ [FGzseek]) c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s' m3 Σ' r' file (dp + zlen pre) rest.
Proof.
  intros i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp pre rest m1 m2 s' m' Σ' r' m3
    HI ZPR HW MU1 WM1 MI1 SHW1 AFT RP BY EN' FRM' (ve' & HE') RAF FRS' CR' SP0' VS' LV' GZF' MOK' API' SZ' MU3 WM3 MI3
    SH3.
  destruct (hw_cp4 i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp (pre ++ rest) m1 HI HW MU1 WM1 MI1
              SHW1) as (EN1 & AR1 & _ & GZF1 & _).
  pose proof (hw_call_pre i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp (pre ++ rest) FGzseek HI HW)
    as (EN & _ & _ & API & _ & _ & AR & _).
  destruct HW as (E0 & A0 & FR & _ & _ & _ & _ & HC & DATA & DRNG & ACC & CL & DPOS & DLO & DLEN & HW16).
  destruct HW16 as (S1 & S2 & S3 & S4 & S5 & F1 & F2 & F3 & F4 & _ & MI & STK & FRS & SP0 & LEN & CR & LV
                    & LOW & B2 & B3 & B4 & INC & NFA & VSH & LVS & C0 & _).
  pose proof PUSH as (P1 & P2 & _ & _ & P5 & _ & _ & P8 & _).
  pose proof LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & L_trans & L_mono & L_above & _ & _).
  pose proof CLAWS as (L_cfr & L_ckeep & _).
  destruct AFT as (AR2 & MI2 & WM2 & ST2).
  destruct RAF as (AR' & MI' & STK').
  pose proof (af_sp0_win RT AF Σ m AR) as W0. rewrite SP0 in W0.
  pose proof (af_sp0_range RT AF Σ0 m00 A0) as R0.
  unfold STACK_WIN, SEGTOP_A, USTACK_TOP in LOW, F3, R0. unfold FUZZ_STACK_GZ, USTACK_TOP in S4, S5.
  destruct (f_facts4 f lo F1 ltac:(lia) F4 ltac:(lia) ltac:(lia)) as (FS & FS1 & SHL & SHR).
  assert (EUS : bv_unsigned (wz (sp1 - 96)) = sp1 - 96) by (apply unsigned_lit; lia).
  assert (EUU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  rewrite EUS in STK'.
  assert (INF : In (f, 2%nat) (rt_frames RT Σ)) by (rewrite FRS; left; reflexivity).
  assert (INFc : In (f, 2%nat) (cl_frames (cl_push c (f, 2%nat)))) by (rewrite P2; left; reflexivity).
  assert (FRS2 : rt_frames RT Σ' = (f, 2%nat) :: rt_frames RT Σ0) by (rewrite FRS', FRS; reflexivity).
  assert (SP02 : rt_sp0 RT Σ' = rt_sp0 RT Σ0) by (rewrite SP0', SP0; reflexivity).
  assert (INF' : In (f, 2%nat) (rt_frames RT Σ')) by (rewrite FRS2; left; reflexivity).
  assert (NFS : forall x, f ≫ 3 + 2147450880 <= x < f ≫ 3 + 2147450880 + 32 ->
                  ~ aclient (rt_live RT Σ0) (rt_frames RT Σ0) (sp1 - 96) x)
    by (intros x Hx; apply NFA; right; exact Hx).
  assert (NFF : forall x, f <= x < f + 256 -> ~ aclient (rt_live RT Σ0) (rt_frames RT Σ0) (sp1 - 96) x)
    by (intros x Hx; apply NFA; left; exact Hx).
  pose proof (af_frames_align RT AF Σ m f 2%nat AR INF) as (_ & FA). unfold SEGTOP_A in FA.
  pose proof errno_below as EB. unfold SEGTOP_A in EB. pose proof errno_above as EA.
  assert (SF0 : 2147450880 <= shad f)
    by (unfold shad, SHB; pose proof (Z.div_pos f 8 ltac:(lia) ltac:(lia)); lia).
  (* the first stores *)
  assert (STK1 : stk bsegs m1 lo (sp1 - 96)).
  { apply (stk_transport_disjoint bsegs _ m m1 lo (sp1 - 96) STK MU1 WM1). cbn [disjoint_from]. split; [lia | exact I]. }
  destruct (sh_store4 Σ0 Σ c s0st s m00 m m1 (owned r) lo usp sp1 f tp E0 A0 EN AR FRS SP0 LOW F3 F1 ltac:(lia)
              ltac:(lia) NFS MU1 WM1 MI1 STK1) as (_ & FR1 & _).
  (* the copy *)
  destruct (cp_store4 Σ0 Σ c s0st s m00 m1 m2 (owned r) lo usp sp1 f tp E0 A0 EN1 AR1 FRS LOW F3 F1 ltac:(lia)
              ltac:(lia) NFF (conj AR2 (conj MI2 (conj WM2 ST2))) RP) as (_ & FRc).
  (* the last stores *)
  assert (STK3 : stk bsegs m3 lo (sp1 - 96)).
  { apply (stk_transport_disjoint bsegs _ m' m3 lo (sp1 - 96) STK' MU3 WM3). cbn [disjoint_from]. split; [lia | exact I]. }
  destruct (sh_store4 Σ0 Σ' c s0st s' m00 m' m3 (owned r') lo usp sp1 f tp E0 A0 EN' AR' FRS2 SP02 LOW F3 F1
              ltac:(lia) ltac:(lia) NFS MU3 WM3 MI3 STK3) as (EN3 & FR3 & AR3).
  pose proof (gzf_store4 Σ' (cl_push c (f, 2%nat)) s' m' m3 r' file f _ tp lo EN' AR' INF' API' F1 GZF' MU3 WM3)
    as GZF3.
  (* the frame since the entry, at c *)
  pose proof (P5 c (f, 2%nat) s s' m2 m' (wz (sp1 - 96)) ERRNO_IV FRM') as FRcl.
  assert (FRu : frame c s s' m2 m' (wz usp) ERRNO_IV).
  { apply (L_mono c s s' m2 m' (wz usp) (wz (sp1 - 96)) ERRNO_IV ERRNO_IV);
      [exact FRcl | rewrite EUS, EUU; lia | intros x H; exact H]. }
  assert (MONO : forall s1 s2 (ma mb : mem), frame c s1 s2 ma mb (wz (sp1 - 96)) [] ->
                   frame c s1 s2 ma mb (wz usp) ERRNO_IV).
  { intros s1 s2 ma mb H. apply (L_mono c s1 s2 ma mb (wz usp) (wz (sp1 - 96)) [] ERRNO_IV H);
      [rewrite EUS, EUU; lia | intros x _; exact I]. }
  pose proof (L_trans c s0st s s m00 m m1 (wz usp) ERRNO_IV FR (MONO _ _ _ _ FR1)) as FRa.
  pose proof (L_trans c s0st s s m00 m1 m2 (wz usp) ERRNO_IV FRa (MONO _ _ _ _ FRc)) as FRb.
  pose proof (L_trans c s0st s s' m00 m2 m' (wz usp) ERRNO_IV FRb FRu) as FRd.
  pose proof (L_trans c s0st s' s' m00 m' m3 (wz usp) ERRNO_IV FRd (MONO _ _ _ _ FR3)) as FR'.
  (* what changes where *)
  assert (AG1 : forall x : word, ~ (f ≫ 3 + 2147450888 <= bv_unsigned x < f ≫ 3 + 2147450891) -> m1 x = m x).
  { intros x H. apply MU1. cbn [outside]. split; [exact H | exact I]. }
  assert (AG3 : forall x : word, ~ (f ≫ 3 + 2147450888 <= bv_unsigned x < f ≫ 3 + 2147450891) -> m3 x = m' x).
  { intros x H. apply MU3. cbn [outside]. split; [exact H | exact I]. }
  assert (KHI : forall x : word, sp1 - 96 <= bv_unsigned x < usp -> m3 x = m x).
  { intros x Hx. rewrite AG3 by lia. rewrite <- (AG1 x) by lia. transitivity (m2 x).
    - apply (L_above _ s s' m2 m' (wz (sp1 - 96)) ERRNO_IV x FRM'); [rewrite EUS; lia | apply errno_out; right; lia].
    - apply RP; [left; unfold USTACK_TOP; lia | lia]. }
  assert (KF : forall x : word, f <= bv_unsigned x < f + 64 \/ f + 84 <= bv_unsigned x < f + 248 -> m3 x = m x).
  { intros x Hx. rewrite AG3 by lia. rewrite <- (AG1 x) by lia. transitivity (m2 x).
    - apply (P8 _ s s' m2 m' (wz (sp1 - 96)) ERRNO_IV f 2%nat x FRM' INFc ltac:(lia));
        [left; rewrite fs_size_2; lia | apply errno_out; right; lia].
    - apply RP; [right; right; right; left; exists f, 2%nat; split; [exact INF | rewrite fs_size_2; lia] | lia]. }
  assert (KW : forall x : word, f + 64 <= bv_unsigned x < f + 84 -> m3 x = m2 x).
  { intros x Hx. rewrite AG3 by lia.
    apply (P8 _ s s' m2 m' (wz (sp1 - 96)) ERRNO_IV f 2%nat x FRM' INFc ltac:(lia));
      [left; rewrite fs_size_2; lia | apply errno_out; right; lia]. }
  (* the table's copy at m2 *)
  assert (WH2 : rw_cells bsegs m2 (f + 64) wh_cells).
  { split; [split; [repeat split | exact BY] |].
    destruct (af_frames_wr RT AF Σ m2 f 2%nat AR2 INF) as [W _].
    exact (Zh_kit.wr_at_sub m2 f 248 (f + 64) 20 W ltac:(lia) ltac:(lia) ltac:(lia)). }
  (* the harness's cells; the [live8] flag was already true (the input before the operation was not empty) *)
  destruct HC as ((j0 & j16 & j1 & w8 & H1 & HL8) & (vb & HV & VB) & (jb & H2) & H3 & H4 & H5 & H6 & H7 & (jv & H8)
                  & (jw & H9w) & (je & H9) & (ve & H10)).
  assert (EQT : ((0 <? zlen (pre ++ rest)) || (0 <? Z.of_nat i))%bool = true)
    by (rewrite (proj2 (Z.ltb_lt 0 (zlen (pre ++ rest))) ZPR); reflexivity).
  assert (HC' : hcellsP m3 usp sp1 f file ((0 <? zlen rest) || (0 <? Z.of_nat (S i))) rsav).
  { refine (conj (ex_intro _ j0 (ex_intro _ j16 (ex_intro _ j1 (ex_intro _ w8 (conj _ (fun _ => HL8 EQT))))))
              (conj (ex_intro _ vb (conj _ VB)) (conj (ex_intro _ jb _) (conj _
              (conj H4 (conj _ (conj _ (conj SH3 (conj (ex_intro _ jv _) (conj (ex_intro _ (cells_bytes wh_cells) _)
              (conj (ex_intro _ je _) (ex_intro _ ve' _)))))))))))).
    - apply (rw_cells_agree_nw bsegs m m3 sp1 _ H1). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
      apply KHI. lia.
    - apply (rw_cells_agree_nw bsegs m m3 (sp1 + 128) _ HV). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
      apply KHI. lia.
    - apply (rw_cells_agree_nw bsegs m m3 (sp1 + 136) _ H2). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
      apply KHI. lia.
    - apply (rw_cells_agree_nw bsegs m m3 (usp - 104) _ H3). intros x Hx. rewrite cells_size_C8, H4 in Hx.
      apply KHI. lia.
    - apply (rw_cells_agree_nw bsegs m m3 f _ H5). intros x Hx. apply KF. cbn in Hx. lia.
    - apply (rw_cells_agree_nw bsegs m m3 (f + 32) _ H6). intros x Hx. apply KF. cbn in Hx. lia.
    - apply (rw_cells_agree_nw bsegs m m3 (sp1 - 96) _ H8). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
      apply KHI. lia.
    - apply (Zh_kit.rw_cells_recast m3 (f + 64) wh_cells [CB 20 (cells_bytes wh_cells)]);
        [| split; [reflexivity | exact I] | vm_compute; reflexivity].
      apply (rw_cells_agree_nw bsegs m2 m3 (f + 64) _ WH2). intros x Hx.
      change (Z.of_nat (cells_size wh_cells)) with 20 in Hx.
      apply KW. lia.
    - apply (rw_cells_agree_nw bsegs m m3 (f + 128) _ H9). intros x Hx. apply KF. cbn in Hx. lia.
    - apply (rw_cells_agree_nw bsegs m' m3 D_defs.ERRNO_A _ HE'). intros x Hx.
      cbn [cells_size csize Nat.add] in Hx. apply AG3. lia. }
  (* the input left: a client chunk, apart from the fake frame and its shadow *)
  assert (ZA : zlen (pre ++ rest) = zlen pre + zlen rest) by (unfold zlen; rewrite length_app; lia).
  assert (ZP : 0 <= zlen pre) by (unfold zlen; lia).
  assert (ZR : 0 <= zlen rest) by (unfold zlen; lia).
  rewrite ZA in ACC, CL, DLO, DLEN, INC.
  unfold gz_bytes in DATA. rewrite map_app in DATA. apply bytes_at_app in DATA. destruct DATA as [_ DATA].
  rewrite length_map in DATA. fold (gz_bytes rest) in DATA.
  apply Forall_app in DRNG. destruct DRNG as [_ DRNG].
  assert (CLs : client (cl_push c (f, 2%nat)) s (wz (sp1 - 96)) (dp + zlen pre) (zlen rest))
    by (apply (L_csub _ s (wz (sp1 - 96)) dp (zlen pre + zlen rest)); [exact CL | lia | lia | lia]).
  pose proof (L_cfr _ s s' m2 m' (wz (sp1 - 96)) ERRNO_IV (dp + zlen pre) (zlen rest) FRM' CLs) as CL'.
  assert (INC' : 0 < zlen rest -> exists p n, In (p, n) (cl_live c) /\ p <= dp + zlen pre
                                            /\ dp + zlen pre + zlen rest <= p + n).
  { intros Z1. destruct (INC ltac:(lia)) as (p & n & IN & Q1 & Q2). exists p, n. split; [exact IN | lia]. }
  assert (KP : forall x : word, dp + zlen pre <= bv_unsigned x < dp + zlen pre + zlen rest -> m3 x = m x).
  { intros x Hx. destruct (INC' ltac:(lia)) as (p & n & IN & Q1 & Q2).
    pose proof EN as (_ & _ & _ & ICL & _).
    assert (INL : In (p, n) (rt_live RT Σ)) by (apply ICL; rewrite P1; exact IN).
    pose proof (af_frames_range RT AF Σ m f 2%nat AR INF) as (_ & _ & _ & APF).
    pose proof (af_fshadow_apart RT AF Σ m f 2%nat AR INF) as (APS & _).
    pose proof (af_live_range RT AF Σ m p n AR INL) as (_ & _ & LR). pose proof errno_below as EB0.
    specialize (APF p n INL). specialize (APS p n INL). rewrite fs_size_2 in APF, APS.
    rewrite AG3 by lia. rewrite <- (AG1 x) by lia. transitivity (m2 x).
    - apply (L_ckeep _ s s' m2 m' (wz (sp1 - 96)) ERRNO_IV (dp + zlen pre) (zlen rest) x FRM' CLs); [lia |].
      apply errno_out. lia.
    - apply RP; [right; right; left; exists p, n; split; [exact INL | lia] | lia]. }
  assert (DA' : bytes_at bsegs m3 (dp + zlen pre) (gz_bytes rest)
                /\ (0 < zlen rest -> acc bsegs m3 (dp + zlen pre) (zlen rest))).
  { destruct (Z_lt_le_dec 0 (zlen rest)) as [Z1|Z1].
    - destruct (INC' Z1) as (p & n & IN & Q1 & Q2).
      pose proof EN3 as (_ & _ & _ & ICL3 & _).
      assert (IN' : In (p, n) (rt_live RT Σ')) by (apply ICL3; rewrite P1; exact IN).
      exact (input_afterA RT AF Σ' m m3 (dp + zlen pre) rest p n DATA KP AR3 IN' Q1 Q2).
    - split; [| intros; lia].
      apply (bytes_at_agree bsegs m m3 (dp + zlen pre) _ DATA). intros x Hx. apply KP.
      unfold gz_bytes in Hx. rewrite length_map in Hx. unfold zlen in *. lia. }
  destruct DA' as (DATA' & ACC').
  refine (conj E0 (conj A0 (conj FR' (conj EN3 (conj GZF3 (conj MOK' (conj API' (conj HC'
    (conj DATA' (conj DRNG (conj ACC' (conj CL' (conj _ (conj _ (conj _ (conj S1 (conj S2 (conj S3 (conj _
    (conj _ (conj F1 (conj F2 (conj F3 (conj F4 (conj AR3 (conj MI3 (conj STK3 (conj FRS2 (conj SP02 (conj _ (conj _
    (conj _ (conj LOW (conj B2 (conj B3 (conj B4 (conj INC' (conj NFA (conj _ (conj LVS (conj C0 SZ'))))))))))))))))))))
    ))))))))))))))))))))).
  - lia.
  - lia.
  - lia.
  - unfold FUZZ_STACK_GZ. lia.
  - unfold USTACK_TOP. lia.
  - rewrite length_app. cbn [length]. lia.
  - rewrite map_app, fold_right_app. cbn [map fold_right].
    rewrite (fold_add_acc (map cr_of fs) (cr_of FGzseek + 0)). lia.
  - pose proof (LV24 FGzseek). unfold live_used in *. lia.
  - rewrite VS'. exact VSH.
Qed.

Lemma case4A : case_stmtA 4.
Proof.
  intros k fs c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh s m Σ r file dp b d' ra t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 s6v s10v
    s11v t3 t4 t5 t6 F fc PMc cf HK HB HW FRM ROOM FDO MST HA.
  change (wz (jtP 4)) with (wz 0x86a1c) in HA.
  pose proof (hw_call_pre (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp (b :: d') FGzseek
                ltac:(lia) HW) as (EN & GZF & MOK & API & SKB & S16 & AR & COK & FKB & CRB & LVB).
  pose proof (hw_szA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
                cl_push RT cr_of hpot _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HW) as SZ0.
  pose proof (hw_call_preAr addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
                cl_push RT fk_of cr_of hpot CRED (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp
                (b :: d') FGzseek ltac:(lia) HW) as BCr.
  pose proof HW as (_ & A0 & _ & _ & _ & _ & _ & HC & _ & DRNG & _ & _ & DPOS & DLO & DLEN & S1 & S2 & S3 & S4 & S5
                    & F1 & F2 & F3 & F4 & _ & MI & STK & FRS & SP0 & _ & _ & _ & LOW & _).
  destruct HC as ((j0 & j16 & j1 & w8 & HF & _) & _ & _ & _ & _ & _ & _ & HSH & _).
  change (hframe m sp1 f (wz file) w8 j0 j16 j1) in HF.
  pose proof (af_sp0_win RT AF Σ m AR) as W0. rewrite SP0 in W0.
  pose proof (af_sp0_range RT AF Σ0 m00 A0) as R0.
  unfold STACK_WIN, SEGTOP_A, USTACK_TOP in LOW, F3, R0. unfold FUZZ_STACK_GZ, USTACK_TOP in S4, S5.
  (* the walks' side facts, in the forms the walk lemmas state them *)
  assert (LOc : lo <= sp1 - 96) by lia.
  assert (LOSc : 0x7fff7f800000 <= lo) by lia.
  assert (SPHc : sp1 + 136 <= USTACK_TOP) by (unfold USTACK_TOP; lia).
  assert (F47c : f + 256 < 2 ^ 47) by lia.
  assert (EUS : bv_unsigned (wz (sp1 - 96)) = sp1 - 96) by (apply unsigned_lit; lia).
  (* the kit's premise, from the case's own operation byte *)
  assert (ZPOS : 0 < zlen (b :: d')) by (unfold zlen; cbn [length]; lia).
  assert (RAEcp : ret_pc (wz C4_RA_CP) = wz C4_RA_CP) by (apply bv_eq; vm_compute; reflexivity).
  assert (RAE : ret_pc (wz C4_RA) = wz C4_RA) by (apply bv_eq; vm_compute; reflexivity).
  (* the model's operation, for each input shape, from its walk between the copy's return and gzseek's entry *)
  assert (MAIN : forall (pre rest : list Z) (off wh : Z),
    b :: d' = pre ++ rest -> 0 <= off <= 256 -> in_int wh ->
    (forall (m2 : mem) (j0' j16' j1' : list byte) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word)
            (FF : bvmap 5 word),
       hframe m2 sp1 f (wz file) (wz (18446744073709551615 - (f + 64))) j0' j16' j1' ->
       rw_cells bsegs m2 (f + 64) wh_cells -> rw_cells bsegs m2 (f ≫ 3 + 2147450880) hw_shW -> mem_inv bsegs m2 ->
       bytes_at bsegs m2 dp (gz_bytes (b :: d')) -> acc bsegs m2 dp (zlen (b :: d')) ->
       evt bsegs (fun ms => exists a3'' : word,
           ms = entry_st (wz C4_RA) (wz (sp1 - 96)) gp tp t0' t1' t2' (wz usp) (wz sp1) (wz file) (wz off) (wz wh)
                  a3'' a4' a5' a6' a7' (wz (zlen rest)) (wz (f ≫ 3 + 2147450880)) (wz (Z.of_nat k))
                  (wz (zlen (b :: d'))) s6v (wz JT_P) (wz (dp + zlen pre)) (wz dp) s10v s11v t3' t4' t5' t6' FF fc
                  ZA_GZSEEK_P m2)
         (case_st C4_RA_CP sp1 usp (wz C4_RA_CP) gp tp t0' t1' t2' (wz (f + 64)) a1' a2' a3' a4' a5' a6' a7'
            (wz (zlen d')) (wz (f ≫ 3 + 2147450880)) (wz (Z.of_nat k)) (wz (zlen (b :: d'))) s6v (wz JT_P)
            (wz (dp + 1)) (wz dp) s10v s11v t3' t4' t5' t6' FF fc m2)) ->
    implMA bsegs node nstep obsF
      (gbind gops (gzseek gops r off wh) (fun x => let (f0, r0) := x in gret gops (f0, r0 <? 0))) s
      (at_joinA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT
         cr_of hpot k (fs ++ [FGzseek]) c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh (dp + zlen pre) rest) cf).
  { intros pre rest off wh EPR HOFF HWH WALK.
    assert (ZPR : 0 < zlen (pre ++ rest)) by (rewrite <- EPR; exact ZPOS).
    rewrite GBIND.
    assert (ROOMO : gz_room r (Z.max off 0)).
    { destruct ROOM as (RM & _). eapply gz_room_monoA; [| exact RM].
      assert (E61 : 2 ^ 61 = 2305843009213693952) by reflexivity. rewrite E61. lia. }
    assert (LOWO : forall g, r = Some g -> - POS_MAX < x_pos (g_x g)).
    { destruct ROOM as (_ & LW & _). intros g Hg. specialize (LW g Hg).
      assert (E61 : 2 ^ 61 = 2305843009213693952) by reflexivity. rewrite E61 in LW. lia. }
    assert (ABS : Z.abs off <= POS_MAX) by (unfold POS_MAX; lia).
    assert (BXc : cr_of FGzrewind + cr_potw crC crK crphi r + (crC + crK) * Z.max off 0 <= hpot r + cr_of FGzseek).
    { rewrite HPOT_POTW.
      assert (CKM : (crC + crK) * Z.max off 0 <= (crC + crK) * 256) by (apply Z.mul_le_mono_nonneg_l; lia).
      lia. }
    (* 1: the three shadow stores, to the copy's entry *)
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf)); [exact MST | exact (asta_pin RT Σ PMc _ cf HA) | |].
    { intros ms <-. eapply (c4_open lo sp1 usp f (wz file) w8 j0 j16 j1); eassumption. }
    intros c1 HA1.
    destruct (ASTA_unpack RT Σ _ _ c1 HA1) as (ms1 & (m1 & -> & MU1 & WM1 & MI1 & SHW1 & HF1) & HA1'). clear HA1.
    destruct (hw_cp4 (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp (b :: d') m1 ltac:(lia) HW
                MU1 WM1 MI1 SHW1) as (EN1 & AR1 & COK1 & GZF1 & TB & CSRC & CDST & DISJ).
    (* 2: the copy *)
    eapply (implMA_rt RT nstep Hnobs _ _ _ _ PMc (cfg_model cf) c1 HA1').
    2: { destruct (asta_unpin RT Σ PMc (cfg_model cf) _ c1 HA1') as [_ Ho]. exact Ho. }
    eapply cps_conseq; [| intros c0 E; exact E |].
    { eapply (MCP Σ (pin PMc (cfg_model cf))) with (d := f + 64) (s := WH_A) (bs := cells_bytes wh_cells) (lo := lo).
      all: change (Z.of_nat (length (cells_bytes wh_cells))) with 20.
      all: first [ exact (pin_fdfs_only PMc (cfg_model cf) FDO) | exact (pin_mat_stable PMc (cfg_model cf) MST)
                 | reflexivity | exact TB | exact CSRC | exact CDST | exact AR1 | exact MI1 | exact COK1
                 | (right; exact DISJ) | (unfold WH_A; lia) | lia ]. }
    intros c2 HA2. unfold icpt_post in HA2.
    eexists Σ, _. split; [exact HA2 |].
    (* 3: from the copy's return to gzseek's entry *)
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf) _
              (fun ms => exists (m2 : mem) (a3'' t0' t1' t2' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FF : bvmap 5 word),
                   rt_after RT Σ (bv_unsigned (wz (sp1 - 96))) lo m1 m2
                   /\ rt_pres_ex (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (wz (sp1 - 96))) (f + 64) 20 m1 m2
                   /\ bytes_at bsegs m2 (f + 64) (cells_bytes wh_cells)
                   /\ ms = entry_st (wz C4_RA) (wz (sp1 - 96)) gp tp t0' t1' t2' (wz usp) (wz sp1) (wz file) (wz off)
                            (wz wh) a3'' a4' a5' a6' a7' (wz (zlen rest)) (wz (f ≫ 3 + 2147450880)) (wz (Z.of_nat k))
                            (wz (zlen (b :: d'))) s6v (wz JT_P) (wz (dp + zlen pre)) (wz dp) s10v s11v t3' t4' t5' t6'
                            FF fc ZA_GZSEEK_P m2)); [exact MST | exact HA2 | |].
    { intros ms (m2 & RET & AFT & RP & BY).
      destruct RET as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FF & ->).
      rewrite RAEcp.
      pose proof AFT as AFT'. pose proof RP as RP'. rewrite EUS in AFT', RP'.
      destruct (hw_mid4 (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp (b :: d') m1 m2 ltac:(lia)
                  ZPOS HW MU1 WM1 MI1 SHW1 AFT' RP' BY)
        as (_ & _ & _ & _ & _ & (j0' & j16' & j1' & HF2) & WH2 & SHW2 & DATA2 & ACC2).
      pose proof AFT' as (_ & MI2 & _ & _).
      eapply evt_mono; [exact (WALK m2 j0' j16' j1' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FF HF2 WH2
                                 SHW2 MI2 DATA2 ACC2) |].
      intros ms' (a3'' & ->). exists m2, a3'', t0', t1', t2', a4', a5', a6', a7', t3', t4', t5', t6', FF.
      split; [exact AFT |]. split; [exact RP |]. split; [exact BY | reflexivity]. }
    intros c3 HA3.
    destruct (ASTA_unpack RT Σ _ _ c3 HA3) as (ms3 & (m2 & a3'' & t0' & t1' & t2' & a4' & a5' & a6' & a7' & t3' & t4'
                & t5' & t6' & FF & AFT & RP & BY & ->) & HA3'). clear HA3.
    rewrite EUS in AFT, RP.
    destruct (hw_mid4 (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp (b :: d') m1 m2 ltac:(lia)
                ZPOS HW MU1 WM1 MI1 SHW1 AFT RP BY)
      as (EN2 & AR2 & COK2 & GZF2 & ERR2 & _ & _ & SHW2 & _ & _).
    pose proof (GZS r file off wh ABS HWH ROOMO API LOWO SZ0) as CON.
    rewrite EPR in HW.
    (* 4: gzseek, at the memory after the copy *)
    eapply (implMA_callAr RT nstep Hnobs env frame addr cl_live cl_frames).
    { exact CON. }
    { exact EN2. }
    { split; [split; [exact GZF2 | reflexivity] |].
      split; [rewrite gzw_wz; reflexivity |]. split; [rewrite gzw_wz; reflexivity | exact ERR2]. }
    { cbv beta. constructor. }
    { exact SKB. }
    { exact S16. }
    { exact FRM. }
    { exact (pin_fdfs_only PMc (cfg_model cf) FDO). }
    { exact (pin_mat_stable PMc (cfg_model cf) MST). }
    { exact AR2. }
    { exact COK2. }
    { eapply hw_ceilA. exact HW. }
    { exact FKB. }
    { lia. }
    { exact LVB. }
    { rewrite PC4. exact HA3'. }
    intros x s' cf' POST.
    destruct POST as (Σ' & HA' & FRS' & CR' & SP0' & VS' & LV' & LK).
    cbv beta in CR'.
    destruct (ASTA_unpack RT Σ' _ _ cf' HA') as (ms' & (GP & RAF) & HA'').
    destruct GP as (t0'' & t1'' & t2'' & a0' & a1'' & a2'' & a3''' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6''
                    & F' & fc' & m' & -> & FRM' & EN' & FRAME' & KEEP' & RES').
    cbn [ms_mem] in RAF.
    destruct RES' as (RA' & ERR' & SK').
    destruct (res_api_afterA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m2 s' m' file r (Z.max off 0) x a0'
                GZF2 RA') as (GZF' & STEP & API').
    pose proof (mode_afterA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m2 s' m' file r (fst x)
                  (Z.max off 0) GZF2 GZF' STEP MOK) as MOK'.
    pose proof (hroom_afterA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m2 s' m' file r (fst x)
                  (Z.max off 0) k GZF2 GZF' STEP ltac:(lia) ROOM) as HR'.
    assert (RP' : hpot (fst x) <= cr_potw crC crK crphi (fst x)) by (rewrite HPOT_POTW; lia).
    pose proof (shW_after4 c s s' m2 m' (wz (sp1 - 96)) f FRAME' F1 SHW2) as SHW'.
    pose proof RAF as (_ & MI' & _).
    destruct RA' as ((A0E & _) & RNG & _).
    rewrite RAE in HA''.
    destruct x as [r' rr]. cbn [fst snd] in *. subst a0'.
    cbv beta iota. rewrite GRET.
    (* 5: gzseek's return: the three shadow bytes back, the exit or the join *)
    eapply (implMA_ret_evt RT AF nstep _ _ _ Σ' (fun _ => True) (cfg_model cf'));
      [exact mat_stable_true | exact (asta_pin RT Σ' _ _ cf' HA'') | |].
    { intros ms <-. rewrite gzw_wz. eapply (c4_ret lo sp1 usp f rr); eassumption. }
    intros c4 Hc4.
    destruct (ASTA_unpack RT Σ' _ _ c4 Hc4) as (ms4 & (m3 & EQ & MU3 & WM3 & MI3 & SH3) & Hc5). clear Hc4.
    pose proof (hw_after4 (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp pre rest m1 m2 s' m' Σ' r' m3
                  ltac:(lia) ZPR HW MU1 WM1 MI1 SHW1 AFT RP BY EN' FRAME' ERR' RAF FRS' ltac:(lia) SP0' VS' LV' GZF'
                  MOK' API' (SK' SZ0) MU3 WM3 MI3 SH3) as HW'.
    replace (S (1 - k)) with (2 - k)%nat in HW' by lia.
    pose proof (asta_true RT Σ' _ _ c4 Hc5) as Hc6. clear Hc5.
    revert EQ. destruct (rr <? 0); intros EQ; subst ms4.
    - eapply join_stopA; [exact HW' | exact FRM' | exact HR' | exact Hc6].
    - eapply join_afterA; [exact HW' | exact FRM' | exact HR' | exact Hc6]. }
  destruct d' as [|w d1].
  - (* no byte left: SEEK_CUR, offset 1 *)
    cbn [dec_op_body byte_or byte_map fst snd run_op_p run_op calls_of].
    replace (dp + zlen [b] - zlen (@nil Z)) with (dp + zlen [b]) by (change (zlen (@nil Z)) with 0; lia).
    apply (MAIN [b] [] 1 1); [reflexivity | lia | unfold in_int; lia |].
    intros m2 j0' j16' j1' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FF HF2 WH2 SHW2 MI2 DATA2 ACC2.
    eapply evt_mono;
      [exact (c4_walk_0 lo sp1 usp f dp (Z.of_nat k) b (wz file) _ j0' j16' j1' (wz C4_RA_CP) gp tp t0' t1' t2'
                (wz (f + 64)) a1' a2' a3' a4' a5' a6' a7' s6v s10v s11v t3' t4' t5' t6' FF fc m2 HF2 MI2 LOc LOSc SPHc) |].
    intros ms' <-. exists a3'. reflexivity.
  - pose proof (Forall_inv (Forall_inv_tail DRNG)) as WR. cbv beta in WR.
    destruct (Z_lt_le_dec (zlen d1) 8) as [D8 | D8].
    + (* fewer than 8 bytes after the whence byte: offset 1 *)
      cbn [dec_op_body byte_or byte_map fst snd run_op_p run_op calls_of].
      replace (8 <=? zlen d1) with false by (symmetry; apply Z.leb_gt; lia).
      replace (dp + zlen (b :: w :: d1) - zlen d1) with (dp + zlen [b; w]) by (unfold zlen; cbn [length]; lia).
      apply (MAIN [b; w] d1 1 (nth (Z.to_nat (w mod 5)) whences 0));
        [reflexivity | lia | apply c4_whence_int |].
      intros m2 j0' j16' j1' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FF HF2 WH2 SHW2 MI2 DATA2 ACC2.
      destruct (ACC2 1 ltac:(unfold zlen; cbn [length]; lia)) as (bsh & SHB0 & SHOK).
      pose proof (bytes_at_nth1 bsegs m2 dp (gz_bytes (b :: w :: d1)) 1 (Z_to_bv 8 w) DATA2 eq_refl) as BY1.
      change (Z.of_nat 1) with 1 in BY1.
      eapply evt_mono;
        [exact (c4_walk_w lo sp1 usp f dp (Z.of_nat k) b w d1 bsh (wz file) j0' j16' j1' (wz C4_RA_CP) gp tp t0' t1'
                  t2' (wz (f + 64)) a1' a2' a3' a4' a5' a6' a7' s6v s10v s11v t3' t4' t5' t6' FF fc m2 HF2 WH2 SHW2 MI2
                  LOc LOSc SPHc F1 F2 F47c WR DPOS DLO DLEN D8 BY1 SHB0 SHOK) |].
      intros ms' <-. exists (wz 2147450880). reflexivity.
    + (* 8 bytes or more after it: offset = the next byte + 1, not consumed *)
      destruct d1 as [|o d2]; [exfalso; change (zlen (@nil Z)) with 0 in D8; lia |].
      cbn [dec_op_body byte_or byte_map fst snd run_op_p run_op calls_of].
      replace (8 <=? zlen (o :: d2)) with true by (symmetry; apply Z.leb_le; lia).
      cbn [nth].
      replace (dp + zlen (b :: w :: o :: d2) - zlen (o :: d2)) with (dp + zlen [b; w])
        by (unfold zlen; cbn [length]; lia).
      pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail DRNG))) as OR. cbv beta in OR.
      assert (ZL : zlen (b :: w :: o :: d2) = zlen (o :: d2) + 2) by (unfold zlen; cbn [length]; lia).
      apply (MAIN [b; w] (o :: d2) (o + 1) (nth (Z.to_nat (w mod 5)) whences 0));
        [reflexivity | lia | apply c4_whence_int |].
      intros m2 j0' j16' j1' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FF HF2 WH2 SHW2 MI2 DATA2 ACC2.
      destruct (ACC2 1 ltac:(lia)) as (bsh & SHB0 & SHOK).
      destruct (ACC2 2 ltac:(lia)) as (bsh2 & SHB2 & SHOK2).
      destruct (ACC2 9 ltac:(lia)) as (bsh9 & SHB9 & SHOK9).
      pose proof (bytes_at_nth1 bsegs m2 dp (gz_bytes (b :: w :: o :: d2)) 1 (Z_to_bv 8 w) DATA2 eq_refl) as BY1.
      pose proof (bytes_at_nth1 bsegs m2 dp (gz_bytes (b :: w :: o :: d2)) 2 (Z_to_bv 8 o) DATA2 eq_refl) as BY2.
      change (Z.of_nat 1) with 1 in BY1. change (Z.of_nat 2) with 2 in BY2.
      exact (c4_walk_wo lo sp1 usp f dp (Z.of_nat k) b w o d2 bsh bsh2 bsh9 (wz file) j0' j16' j1' (wz C4_RA_CP) gp tp
               t0' t1' t2' (wz (f + 64)) a1' a2' a3' a4' a5' a6' a7' s6v s10v s11v t3' t4' t5' t6' FF fc m2 HF2 WH2 SHW2
               MI2 LOc LOSc SPHc F1 F2 F47c WR OR DPOS DLO DLEN D8 BY1 SHB0 SHOK BY2 SHB2 SHOK2 SHB9 SHOK9).
Qed.

End Case4.
