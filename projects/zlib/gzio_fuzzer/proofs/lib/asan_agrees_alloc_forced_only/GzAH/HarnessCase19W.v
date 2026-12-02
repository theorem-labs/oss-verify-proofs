(* SPDX-License-Identifier: MIT *)
(** * GzAH.HarnessCase19W — the machine stretches of the switch's case 19, gzfread(cell, sz, n, file), on gzio_fuzzer's
    PATCHED ASan harness

    Plain evt lemmas, no runtime state, from the case's target (0x86a18).  g14a keeps the handle in the frame's cell
    at sp1 + 80 (hframe's [j2]), since s10 then holds [sz]; the shadow base stays in s11 until the VLA's base takes
    it, and comes back from the frame's cell at sp1 + 72 after the unpoison.
    - [c19_spill]: s9 := 8, then `sd s10,80(s1)`: the handle into the frame's cell at sp1 + 80.
    - [c19_dec_0] / [c19_dec_1] / [c19_dec_2]: the two sizes, gzfread's [sz] (s10) and [n] (s9), each the input's
      next byte or 8 (`beqz s2` for the first; `bne s5,2` for the second), to 0x86e60.
    - [c19_size]: from 0x86e60: s8 := sp1 - 96, the cell's size [n * sz + 1] in a1, a0 := 32, to 0x86e70.
    - [c19_probe]: the probe loop (`sub sp,sp,4096; sd zero,0(sp); blt s11,sp`), one store per page from the
      harness's sp down to the VLA's base [V]: the stores are writes of the stack [lo, sp1 - 96).
    - [c19_vla]: the VLA from 0x86e70: its size on the stack ([vla_R]: rounded up to 32, two 32-byte redzones; the
      mask is 0x7fff0, [vla_sz19_eq]), the probe loop, sp := V, s5 := its data [V + 32], the call
      __asan_alloca_poison(V + 32, S).
    - [c19_store_call]: after the poison, `sd s11,128(s1)` (the frame's last-VLA cell := V), the handle back from
      sp1 + 80 into s10, gzfread(V + 32, sz, n, file).
    - [c19_ret_fread]: after gzfread (its result dropped), __asan_allocas_unpoison(V, sp1 - 96).
    - [c19_ret_unpoison]: after the unpoison, sp := sp1 - 96, s11 := the shadow base from the frame's cell at
      sp1 + 72, and the join. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_defs D_kit I_lift I_lkit Zh_kit ZA_kit
  R_cache_defs R_isPoisoned.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import I_alloca.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAH Require Import HarnessDefsP HarnessWalkS HarnessVlaK HarnessCase3W.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].

(** The return addresses of the case's three calls. *)
Definition C19_RA1 : Z := 0x86ec4.   (* after __asan_alloca_poison *)
Definition C19_RA2 : Z := 0x86ee0.   (* after gzfread *)
Definition C19_RA3 : Z := 0x86eec.   (* after __asan_allocas_unpoison *)
Definition HW_GZFREAD : Z := 0xa30d8.   (* gzfread *)

(** The case's target: s9 := 8, then `sd s10,80(s1)`: the handle into the frame's cell at sp1 + 80. *)
Lemma c19_spill : forall (sp1 usp f dp k b : Z) (d' : list Z) (hd : word) (j0 j1 j2 : list byte)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9v t3 t4 t5 t6 : word) F fc (m : mem),
  hframe m sp1 f j0 j1 j2 -> mem_inv asegs m -> 0 <= sp1 -> sp1 + 136 <= 2 ^ 47 ->
  evt asegs (fun ms => exists m0 : mem,
      ms = byte_case_st 0x86a20 sp1 usp f dp k b d' hd ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz 8) t3 t4 t5 t6 F fc
             m0
      /\ munch [(sp1 + 80, sp1 + 88)] m m0 /\ wmono asegs m m0 /\ mem_inv asegs m0 /\ hframe m0 sp1 f j0 j1 (le8 hd))
    (byte_case_st 0x86a18 sp1 usp f dp k b d' hd ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9v t3 t4 t5 t6 F fc m).
Proof.
  intros until m. intros HF MI S0 SPH.
  unfold hframe in HF. unfold byte_case_st, case_st.
  pose proof (munch_refl [(sp1 + 80, sp1 + 88)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  zstep. lstep.
  pose proof (hspill_frame _ sp1 f hd j0 j1 HF) as (HF0 & _).
  apply evt_done. eexists. split; [reflexivity |]. split; [exact MU |]. split; [exact WM |]. split; [exact MI | exact HF0].
Qed.

(** The state at 0x86e60, where the three size paths meet: s10 gzfread's [sz], s9 its [n], s2 the input left, s7 its
    address, s3 the frame's shadow; the handle [hd] is in the frame's cell at sp1 + 80. *)
Definition c19_mid_st (sp1 usp f k dp' rlen sz n : Z) (hd : word)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s8 t3 t4 t5 t6 : word) F fc (m : mem) : machine_state :=
  MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
          (wz rlen) (wz (f ≫ 3 + 2147450880)) (wz k) s5 (wz JT_P) (wz dp') s8 (wz n) (wz sz) (wz 2147450880)
          t3 t4 t5 t6) F (wz 0x86e60) fc None m (seg_rom asegs).

(** No byte left: both sizes 8. *)
Lemma c19_dec_0 : forall (sp1 usp f dp k b : Z) (hd ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    F fc (m : mem),
  evt asegs (eq (c19_mid_st sp1 usp f k (dp + 1) 0 8 8 hd ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz (zlen [b]))
                   (wz dp) t3 t4 t5 t6 F fc m))
    (byte_case_st 0x86a20 sp1 usp f dp k b [] hd ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz 8) t3 t4 t5 t6 F fc m).
Proof.
  intros until m. unfold byte_case_st, case_st, c19_mid_st.
  change (zlen (@nil Z)) with 0.
  zstep. if_true. zstep. zstep. apply evt_done. reflexivity.
Qed.

(** One byte [e] left: its inline shadow check (as case 3's), s10 := e; the input then holds two bytes, so n := 8. *)
Lemma c19_dec_1 : forall (lo usp sp1 f dp k b e : Z) (bsh : byte)
    (hd ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  0 <= e < 256 -> 0 < dp -> dp + zlen [b; e] <= lo -> 0x7fff7f800000 <= lo -> lo < 2 ^ 47 ->
  bytes_at asegs m (dp + 1) [Z_to_bv 8 e] -> bytes_at asegs m (shad (dp + 1)) [bsh] -> sh_ok bsh (dp + 1) ->
  evt asegs (fun ms => exists a0' : word,
      ms = c19_mid_st sp1 usp f k (dp + 2) 0 e 8 hd ra gp tp t0 t1 t2 a0' (wz 2) a2 a3 a4 a5 a6 a7 (wz (zlen [b; e]))
             (wz dp) t3 t4 t5 t6 F fc m)
    (byte_case_st 0x86a20 sp1 usp f dp k b [e] hd ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz 8) t3 t4 t5 t6 F fc m).
Proof.
  intros until m. intros RE DP DLO LOS LOH BY SHB0 SHOK.
  unfold byte_case_st, case_st, c19_mid_st.
  change (zlen [e]) with 1. change (zlen [b; e]) with 2 in *.
  assert (E3 : (dp + 1) ≫ 3 = (dp + 1) / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  unfold shad, SHB in SHB0.
  assert (SR : ro_cells asegs m ((dp + 1) / 8 + 2147450880) [C1 bsh])
    by (unfold ro_cells, cells_at; cbn [cells_wf cell_wf cells_bytes cbytes app]; split; [repeat split| exact SHB0]).
  assert (DR : ro_cells asegs m (dp + 1) [C1 (Z_to_bv 8 e)])
    by (unfold ro_cells, cells_at; cbn [cells_wf cell_wf cells_bytes cbytes app]; split; [repeat split| exact BY]).
  assert (EB : bv_unsigned (Z_to_bv 8 e) = e) by (apply Z_to_bv_small; unfold bv_modulus; cbn; lia).
  assert (BB : bv_unsigned bsh < 8) by (destruct SHOK as [H|H]; lia).
  assert (EL : Z.land (dp + 1) 7 = (dp + 1) mod 8)
    by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  pose proof (Z.mod_pos_bound (dp + 1) 8 ltac:(lia)) as RB8.
  zstep.
  let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
  zstep. rewrite E3. zstep. zstep. rewrite (sxb_small bsh) by lia. zstep.
  destruct SHOK as [H0 | (H1 & H2)];
    [rewrite H0; if_false | ifT; zstep; rewrite EL; zstep; ifF_s; zstep].
  all: zstep; zstep; zstep; rewrite ?EB; zstep.
  all: let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
  all: zstep; zstep.
  all: apply evt_done; eexists; reflexivity.
Qed.

(** Two bytes [e], [e2] or more left: s10 := e (as [c19_dec_1]), then the second byte's shadow check (the shadow base
    in s11), s9 := e2. *)
Lemma c19_dec_2 : forall (lo usp sp1 f dp k b e e2 : Z) (d3 : list Z) (bsh bsh2 : byte) (hd : word)
    (j0 j1 j2 : list byte) (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  hframe m sp1 f j0 j1 j2 -> 0 <= sp1 -> sp1 + 136 <= 2 ^ 47 ->
  0 <= e < 256 -> 0 <= e2 < 256 -> 0 < dp -> dp + zlen (b :: e :: e2 :: d3) <= lo -> 0x7fff7f800000 <= lo ->
  lo < 2 ^ 47 ->
  bytes_at asegs m (dp + 1) [Z_to_bv 8 e] -> bytes_at asegs m (shad (dp + 1)) [bsh] -> sh_ok bsh (dp + 1) ->
  bytes_at asegs m (dp + 2) [Z_to_bv 8 e2] -> bytes_at asegs m (shad (dp + 2)) [bsh2] -> sh_ok bsh2 (dp + 2) ->
  evt asegs (fun ms => exists a0' a1' a2' : word,
      ms = c19_mid_st sp1 usp f k (dp + 3) (zlen d3) e e2 hd ra gp tp t0 t1 t2 a0' a1' a2' a3 a4 a5 a6 a7
             (wz (zlen (b :: e :: e2 :: d3))) (wz dp) t3 t4 t5 t6 F fc m)
    (byte_case_st 0x86a20 sp1 usp f dp k b (e :: e2 :: d3) hd ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz 8) t3 t4
       t5 t6 F fc m).
Proof.
  intros until m. intros HF S0 SPH RE RE2 DP DLO LOS LOH BY SHB0 SHOK BY2 SHB2 SHOK2.
  unfold hframe in HF. unfold byte_case_st, case_st, c19_mid_st.
  assert (ZL : zlen (b :: e :: e2 :: d3) = zlen d3 + 3) by (unfold zlen; cbn [length]; lia).
  assert (ZL1 : zlen (e :: e2 :: d3) = zlen d3 + 2) by (unfold zlen; cbn [length]; lia).
  assert (ZL0 : 0 <= zlen d3) by (unfold zlen; lia).
  assert (E3 : (dp + 1) ≫ 3 = (dp + 1) / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (E3b : (dp + 2) ≫ 3 = (dp + 2) / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  unfold shad, SHB in SHB0, SHB2.
  assert (SR : ro_cells asegs m ((dp + 1) / 8 + 2147450880) [C1 bsh])
    by (unfold ro_cells, cells_at; cbn [cells_wf cell_wf cells_bytes cbytes app]; split; [repeat split| exact SHB0]).
  assert (DR : ro_cells asegs m (dp + 1) [C1 (Z_to_bv 8 e)])
    by (unfold ro_cells, cells_at; cbn [cells_wf cell_wf cells_bytes cbytes app]; split; [repeat split| exact BY]).
  assert (SR2 : ro_cells asegs m ((dp + 2) / 8 + 2147450880) [C1 bsh2])
    by (unfold ro_cells, cells_at; cbn [cells_wf cell_wf cells_bytes cbytes app]; split; [repeat split| exact SHB2]).
  assert (DR2 : ro_cells asegs m (dp + 2) [C1 (Z_to_bv 8 e2)])
    by (unfold ro_cells, cells_at; cbn [cells_wf cell_wf cells_bytes cbytes app]; split; [repeat split| exact BY2]).
  assert (EB : bv_unsigned (Z_to_bv 8 e) = e) by (apply Z_to_bv_small; unfold bv_modulus; cbn; lia).
  assert (EB2 : bv_unsigned (Z_to_bv 8 e2) = e2) by (apply Z_to_bv_small; unfold bv_modulus; cbn; lia).
  assert (BB : bv_unsigned bsh < 8) by (destruct SHOK as [H|H]; lia).
  assert (BB2 : bv_unsigned bsh2 < 8) by (destruct SHOK2 as [H|H]; lia).
  assert (EL : Z.land (dp + 1) 7 = (dp + 1) mod 8)
    by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  assert (EL2 : Z.land (dp + 2) 7 = (dp + 2) mod 8)
    by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  pose proof (Z.mod_pos_bound (dp + 1) 8 ltac:(lia)) as RB8.
  pose proof (Z.mod_pos_bound (dp + 2) 8 ltac:(lia)) as RB8b.
  rewrite ZL1, ZL.
  zstep.
  let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
  zstep. rewrite E3. zstep. zstep. rewrite (sxb_small bsh) by lia. zstep.
  destruct SHOK as [H0 | (H1 & H2)];
    [rewrite H0; if_false | ifT; zstep; rewrite EL; zstep; ifF_s; zstep].
  all: zstep; zstep; zstep; rewrite ?EB; zstep.
  all: let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [clear K | exfalso; lia].
  all: zstep; rewrite E3b; zstep; zstep; rewrite (sxb_small bsh2) by lia; zstep.
  all: destruct SHOK2 as [H0b | (H1b & H2b)];
    [rewrite H0b; if_false | ifT; zstep; rewrite EL2; zstep; ifF_s; zstep].
  all: zstep; zstep; zstep; rewrite ?EB2.
  all: replace (zlen d3 + 3 + -3) with (zlen d3) by lia.
  all: apply evt_done; do 3 eexists; reflexivity.
Qed.

(** The cell's size from 0x86e60: s8 := sp1 - 96, then [n * sz + 1] in a1 (`mul a1,s9,s10; li a0,32;
    add a1,a1,1`), to 0x86e70. *)
Lemma c19_size : forall (sp1 usp f k dp' rlen sz n : Z)
    (hd ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s8 t3 t4 t5 t6 : word) F fc (m : mem),
  0 <= sz < 256 -> 0 <= n < 256 ->
  evt asegs (eq (MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz 32) (wz (n * sz + 1)) a2 a3 a4 a5 a6
                       a7 (wz rlen) (wz (f ≫ 3 + 2147450880)) (wz k) s5 (wz JT_P) (wz dp') (wz (sp1 - 96)) (wz n)
                       (wz sz) (wz 2147450880) t3 t4 t5 t6) F (wz 0x86e70) fc None m (seg_rom asegs)))
    (c19_mid_st sp1 usp f k dp' rlen sz n hd ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s8 t3 t4 t5 t6 F fc m).
Proof.
  intros until m. intros HSZ HN. unfold c19_mid_st.
  assert (HM : 0 <= n * sz < 65536) by nia.
  zs1. zs1. zs1. zs1.
  rewrite ?(Z.mod_small (n * sz)) by lia.
  apply evt_done. reflexivity.
Qed.

(** The probe loop's states (0x86ea8, the loop's head; 0x86eb4, its exit): sp the page probed last ([cur]), a0 the
    page size, a2 the size mask, s11 the VLA's base [V], s8 the harness's sp. *)
Definition c19_loop_st (cur V sp1 usp f k dp' rlen sz n : Z)
    (hd ra gp tp t0 t1 t2 a1 a3 a4 a5 a6 a7 s5 t3 t4 t5 t6 : word) (pc : Z) F fc (m : mem) : machine_state :=
  MS (mkR ra (wz cur) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz 4096) a1 (wz 524272) a3 a4 a5 a6 a7
          (wz rlen) (wz (f ≫ 3 + 2147450880)) (wz k) s5 (wz JT_P) (wz dp') (wz (sp1 - 96)) (wz n) (wz sz) (wz V)
          t3 t4 t5 t6) F (wz pc) fc None m (seg_rom asegs).

(** The VLA's size and base from 0x86e70, for a cell of [S] bytes (1 to 65026): s11 := the base
    [sp1 - 160 - vla_R S] (32-aligned), to the probe loop's head. *)
Lemma c19_vla_head : forall (sp1 usp f k dp' rlen sz n S : Z)
    (hd ra gp tp t0 t1 t2 a2 a3 a4 a5 a6 a7 s5 t3 t4 t5 t6 : word) F fc (m : mem),
  1 <= S <= 65026 -> sp1 mod 32 = 0 -> 0x7fff7f800000 <= sp1 -> sp1 + 136 <= 2 ^ 47 ->
  evt asegs (eq (c19_loop_st (sp1 - 96) (sp1 - 160 - vla_R S) sp1 usp f k dp' rlen sz n hd ra gp tp t0 t1 t2 (wz S)
                   a3 a4 a5 a6 a7 s5 t3 t4 t5 t6 0x86ea8 F fc m))
    (MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz 32) (wz S) a2 a3 a4 a5 a6 a7
          (wz rlen) (wz (f ≫ 3 + 2147450880)) (wz k) s5 (wz JT_P) (wz dp') (wz (sp1 - 96)) (wz n) (wz sz)
          (wz 2147450880) t3 t4 t5 t6) F (wz 0x86e70) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HS S32 LO SPH. unfold c19_loop_st.
  pose proof (vla_R_facts S ltac:(lia)) as (RB1 & RB2).
  do 13 zs1.
  match goal with |- context [Z.land ?x 524272] => change (Z.land x 524272) with (vla_sz19_expr S) end.
  rewrite (vla_sz19_eq S) by lia.
  rewrite ?(land_m64 (sp1 - 96 + - (vla_R S + 64))). rewrite (Z.mod_small (sp1 - 96 + - (vla_R S + 64))) by lia.
  rewrite (land_m32 (sp1 - 96 + - (vla_R S + 64))) by lia.
  replace (32 * ((sp1 - 96 + - (vla_R S + 64)) / 32)) with (sp1 - 160 - vla_R S) by (Z.div_mod_to_equations; lia).
  zs1.
  apply evt_done. reflexivity.
Qed.

(** The probe loop from its head with the page [cur] probed last ([cur - V] at most [N] pages above the VLA's base):
    each round probes the page below (a store into the stack [lo, sp1 - 96)) until sp is at or below [V]. *)
Lemma c19_probe : forall (N : nat) (lo V cur sp1 usp f k dp' rlen sz n : Z)
    (hd ra gp tp t0 t1 t2 a1 a3 a4 a5 a6 a7 s5 t3 t4 t5 t6 : word) F fc (m0 m : mem),
  0 < cur - V <= 4096 * Z.of_nat N -> lo + 4096 <= V -> cur <= sp1 - 96 -> 0x7fff7f800000 <= lo ->
  sp1 + 136 <= 2 ^ 47 ->
  munch [(lo, sp1 - 96)] m0 m -> wmono asegs m0 m -> mem_inv asegs m -> stk asegs m lo (sp1 - 96) ->
  evt asegs (fun ms => exists (m' : mem) (P : Z),
      ms = c19_loop_st P V sp1 usp f k dp' rlen sz n hd ra gp tp t0 t1 t2 a1 a3 a4 a5 a6 a7 s5 t3 t4 t5 t6 0x86eb4 F fc
             m'
      /\ V - 4096 < P <= V /\ munch [(lo, sp1 - 96)] m0 m' /\ wmono asegs m0 m' /\ mem_inv asegs m'
      /\ stk asegs m' lo (sp1 - 96))
    (c19_loop_st cur V sp1 usp f k dp' rlen sz n hd ra gp tp t0 t1 t2 a1 a3 a4 a5 a6 a7 s5 t3 t4 t5 t6 0x86ea8 F fc m).
Proof.
  induction N as [|N IH]; intros until m; intros HN LV CU LOS SPH MU WM MI ST.
  - exfalso. lia.
  - unfold c19_loop_st at 2.
    destruct (stk_split asegs m lo cur (sp1 - 96) ST ltac:(lia)) as [STc _].
    carve_frame 4096%nat STc.
    apply (rw_cells_split_CB asegs _ _ [] 4096 _ [] [8; 4088]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
    zs1. lstep. zstep.
    assert (EV1 : bv_signed (wz V) = V) by (apply signed_lit64; clear - HN CU SPH LV LOS; lia).
    assert (EV2 : bv_signed (wz (cur + -4096)) = cur + -4096)
      by (apply signed_lit64; clear - HN CU SPH LV LOS; lia).
    let K := fresh "K" in if_cases K; zify_cond K; rewrite ?EV1, ?EV2 in K.
    + refine (IH lo V (cur + -4096) sp1 usp f k dp' rlen sz n hd ra gp tp t0 t1 t2 a1 a3 a4 a5 a6 a7 s5 t3 t4 t5 t6 F
                fc m0 m1 _ LV ltac:(clear - CU; lia) LOS SPH MU WM MI ST).
      clear - K HN. lia.
    + apply evt_done. exists m1, (cur + -4096). split; [reflexivity |].
      split; [clear - K HN; lia |]. split; [exact MU |]. split; [exact WM |]. split; [exact MI | exact ST].
Qed.

(** The VLA from 0x86e70, for a cell of [S] bytes (1 to 65026): its base [V = sp1 - 160 - vla_R S], the probe
    stores (at most 16 pages; each a write of the stack [lo, sp1 - 96)), then __asan_alloca_poison(V + 32, S) with
    sp at the base; s5 := V + 32, s8 = sp1 - 96. *)
Lemma c19_vla : forall (sp1 usp lo f k dp' rlen sz n S : Z)
    (hd ra gp tp t0 t1 t2 a2 a3 a4 a5 a6 a7 s5 t3 t4 t5 t6 : word) F fc (m : mem),
  sp1 mod 32 = 0 -> lo + 0x30000 <= sp1 -> 0x7fff7f800000 <= lo -> sp1 + 136 <= 2 ^ 47 -> 1 <= S <= 65026 ->
  stk asegs m lo (sp1 - 96) -> mem_inv asegs m ->
  evt asegs (fun ms => exists m' : mem,
      ms = entry_st (wz C19_RA1) (wz (sp1 - 160 - vla_R S)) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz (sp1 - 128 - vla_R S))
             (wz S) (wz 524272) a3 a4 a5 a6 a7 (wz rlen) (wz (f ≫ 3 + 2147450880)) (wz k)
             (wz (sp1 - 128 - vla_R S)) (wz JT_P) (wz dp') (wz (sp1 - 96)) (wz n) (wz sz) (wz (sp1 - 160 - vla_R S))
             t3 t4 t5 t6 F fc e_apoison m'
      /\ munch [(lo, sp1 - 96)] m m' /\ wmono asegs m m' /\ mem_inv asegs m' /\ stk asegs m' lo (sp1 - 96))
    (MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz 32) (wz S) a2 a3 a4 a5 a6 a7
          (wz rlen) (wz (f ≫ 3 + 2147450880)) (wz k) s5 (wz JT_P) (wz dp') (wz (sp1 - 96)) (wz n) (wz sz)
          (wz 2147450880) t3 t4 t5 t6) F (wz 0x86e70) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros S32 LOV LOS SPH HS ST MI.
  pose proof (vla_R_facts S ltac:(lia)) as (RB1 & RB2).
  eapply evt_cut; [exact (c19_vla_head sp1 usp f k dp' rlen sz n S hd ra gp tp t0 t1 t2 a2 a3 a4 a5 a6 a7 s5 t3
                            t4 t5 t6 F fc m HS S32 ltac:(lia) SPH) |].
  intros ms1 <-.
  eapply evt_cut; [exact (c19_probe 16 lo (sp1 - 160 - vla_R S) (sp1 - 96) sp1 usp f k dp' rlen sz n hd ra gp tp t0 t1
                            t2 (wz S) a3 a4 a5 a6 a7 s5 t3 t4 t5 t6 F fc m m ltac:(cbn [Z.of_nat Pos.of_succ_nat]; lia)
                            ltac:(lia) ltac:(lia) LOS SPH (munch_refl _ m) (wmono_refl asegs m) MI ST) |].
  intros ms2 (m' & P & -> & HP & MU & WM & MI' & ST').
  unfold c19_loop_st, entry_st, C19_RA1, e_apoison.
  zs1. zs1. zs1. zs1.
  replace (sp1 - 160 - vla_R S + 32) with (sp1 - 128 - vla_R S) by lia.
  apply evt_done. exists m'. split; [reflexivity |].
  split; [exact MU |]. split; [exact WM |]. split; [exact MI' | exact ST'].
Qed.

(** After __asan_alloca_poison: `sd s11,128(s1)` (the last-VLA cell := the base [V]), then gzfread(V + 32, sz, n, file)
    with the handle back from the frame's cell at sp1 + 80 (`ld s10,80(s1); mv a3,s10`). *)
Lemma c19_store_call : forall (sp1 usp f V A vb sz n : Z) (hd : word) (j0 j1 j2 : list byte)
    (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 t3 t4 t5 t6 : word) F fc (m : mem),
  hframe m sp1 f j0 j1 j2 -> rw_cells asegs m (sp1 + 80) [C8 hd] -> rw_cells asegs m (sp1 + 128) [C8 (wz vb)] ->
  mem_inv asegs m -> 0 <= V -> 0 <= sp1 -> sp1 + 136 <= 2 ^ 47 ->
  evt asegs (fun ms => exists m' : mem,
      ms = entry_st (wz C19_RA2) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz A) (wz sz) (wz n) hd a4 a5 a6 a7
             s2 s3 s4 (wz A) s6 s7 (wz (sp1 - 96)) (wz n) hd (wz V) t3 t4 t5 t6 F fc HW_GZFREAD m'
      /\ munch [(sp1 + 128, sp1 + 136)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ rw_cells asegs m' (sp1 + 128) [C8 (wz V)] /\ hframe m' sp1 f j0 j1 j2)
    (MS (mkR (wz C19_RA1) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz A) s6 s7
             (wz (sp1 - 96)) (wz n) (wz sz) (wz V) t3 t4 t5 t6) F (wz C19_RA1) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HF H80 HV MI V0 S0 SPH.
  unfold hframe in HF |- *. unfold entry_st, C19_RA1, C19_RA2, HW_GZFREAD.
  pose proof (munch_refl [(sp1 + 128, sp1 + 136)] m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  lstep. zstep. zstep. zstep. zstep. zstep. zstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact HV| exact HF].
Qed.

(** After gzfread: the base back from the cell at sp1 + 128 (gzfread's result dropped), then
    __asan_allocas_unpoison(V, sp1 - 96). *)
Lemma c19_ret_fread : forall (sp1 usp V : Z)
    (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  rw_cells asegs m (sp1 + 128) [C8 (wz V)] -> 0 <= sp1 -> sp1 + 136 <= 2 ^ 47 ->
  evt asegs (eq (entry_st (wz C19_RA3) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz V) (wz (sp1 - 96)) a2 a3 a4 a5 a6
                   a7 s2 s3 s4 s5 s6 s7 (wz (sp1 - 96)) s9 s10 s11 t3 t4 t5 t6 F fc e_aunpoison m))
    (MS (mkR (wz C19_RA2) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
             (wz (sp1 - 96)) s9 s10 s11 t3 t4 t5 t6) F (wz C19_RA2) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HV S0 SPH.
  unfold entry_st, C19_RA2, C19_RA3, e_aunpoison.
  zstep. zstep. zstep. apply evt_done. reflexivity.
Qed.

(** After the unpoison: sp := sp1 - 96 (from s8), s11 := the shadow base from the frame's cell at sp1 + 72, and the
    join (the handle stayed in s10; s2 kept). *)
Lemma c19_ret_unpoison : forall (sp1 usp f V : Z) (hd : word) (j0 j1 j2 : list byte)
    (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s9 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  hframe m sp1 f j0 j1 j2 -> 0 <= sp1 -> sp1 + 136 <= 2 ^ 47 ->
  evt asegs
    (eq (MS (mkR (wz C19_RA3) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
                 s6 s7 (wz (sp1 - 96)) s9 hd (wz 2147450880) t3 t4 t5 t6)
            F (wz loopP_join) fc None m (seg_rom asegs)))
    (MS (mkR (wz C19_RA3) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
             (wz (sp1 - 96)) s9 hd s11 t3 t4 t5 t6) F (wz C19_RA3) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HF S0 SPH.
  unfold hframe in HF. unfold C19_RA3, loopP_join.
  zstep. lstep. apply evt_done. reflexivity.
Qed.
