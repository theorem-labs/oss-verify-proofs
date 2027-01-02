(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.UB_rt_alloc — G-W units (both image): rt_zalloc at         (15 instructions), rt_zfree at         (2) and
      rt_xmalloc at         (12) (          ,           ).  The same code as the UBSan image's (UU_rt_alloc) at
      other addresses; no access here is instrumented.  malloc        , free        ; the NULL arm calls        ,
      then abort, then [unimp].  Segments cut at the call to malloc.
                        (the B foundation,           s3): at 1.4.  In the 1.4 combined image the three functions
      are the 1.3.1 code moved by +0x5c (rt_zalloc        , rt_zfree        , rt_xmalloc        ; malloc        ,
      free        , the NULL arm's        , abort        ).  RtImageB holds the entries; the two return sites
      below move by the same +0x5c.  The walks are unchanged. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.U_rt_zalloc.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation psegs := RtImageB.rtb_psegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Definition rtb_zalloc_ret1 : Z := 0x85474.
Definition rtb_xmalloc_ret1 : Z := 0x854ac.

Definition rtb_zalloc_s1_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 16 ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a1' a2' : word) (jk : list byte) (m' : mem),
                 ms' = MS (mkR (wz rtb_zalloc_ret1) (wz (bv_unsigned sp - 16)) gp tp t0 t1 t2 s0 s1
                               (wz (U_rt_zalloc.rt_zalloc_n a1 a2)) a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                               s11 t3 t4 t5 t6)
                          F (wz rtb_malloc) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (bv_unsigned sp - 16) [CB 8 jk; C8 ra]
                 /\ stk psegs m' lo (bv_unsigned sp - 16)
                 /\ munch [(bv_unsigned sp - 16, bv_unsigned sp)] m m' /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz rtb_zalloc_entry) fc None m (seg_rom psegs)).

Definition rtb_alloc_s2_stmt (ret1 : Z) : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 p a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (rax : word) (jk : list byte) (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp ->
    rw_cells psegs m (bv_unsigned sp) [CB 8 jk; C8 rax] ->
    bv_unsigned p <> 0 ->
    mem_inv psegs m ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR rax (wz (bv_unsigned sp + 16)) gp tp t0 t1 t2 s0 s1 p
                               a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (ret_pc rax) fc None m (seg_rom psegs)
                 /\ stk psegs m lo (bv_unsigned sp + 16))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 p a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz ret1) fc None m (seg_rom psegs)).

Definition rtb_zalloc_s2_stmt : Prop := rtb_alloc_s2_stmt rtb_zalloc_ret1.
Definition rtb_xmalloc_s2_stmt : Prop := rtb_alloc_s2_stmt rtb_xmalloc_ret1.

Definition rtb_zfree_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
    evt psegs (fun ms' =>
                 ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                               t3 t4 t5 t6)
                          F (wz rtb_free) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz rtb_zfree_entry) fc None m (seg_rom psegs)).

Definition rtb_xmalloc_s1_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 16 ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a1' : word) (jk : list byte) (m' : mem),
                 ms' = MS (mkR (wz rtb_xmalloc_ret1) (wz (bv_unsigned sp - 16)) gp tp t0 t1 t2 s0 s1
                               (wz (if bv_unsigned a0 =? 0 then 1 else bv_unsigned a0)) a1' a2 a3 a4 a5 a6 a7
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rtb_malloc) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (bv_unsigned sp - 16) [CB 8 jk; C8 ra]
                 /\ stk psegs m' lo (bv_unsigned sp - 16)
                 /\ munch [(bv_unsigned sp - 16, bv_unsigned sp)] m m' /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz rtb_xmalloc_entry) fc None m (seg_rom psegs)).

Theorem rtb_zalloc_s1_proof : rtb_zalloc_s1_stmt.
Proof.
  unfold rtb_zalloc_s1_stmt, rtb_zalloc_entry, rtb_zalloc_ret1, rtb_malloc. intros until lo.
  intros ST LO MI.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  carve_frame 16%nat ST.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  pose proof (bv_unsigned_in_range 64 a1) as R1. pose proof (bv_unsigned_in_range 64 a2) as R2.
  rewrite (U_rt_zalloc.zalloc_arith (bv_unsigned a1) (bv_unsigned a2)) by lia.
  apply evt_done. do 4 eexists. split; [reflexivity|].
  split; [exact FR|]. split; [exact ST|]. split; [exact MU|]. split; [exact WM|exact MI].
Qed.

Lemma rtb_alloc_s2_any : forall ret1, (ret1 = rtb_zalloc_ret1 \/ ret1 = rtb_xmalloc_ret1) -> rtb_alloc_s2_stmt ret1.
Proof.
  intros ret1 Hr. unfold rtb_alloc_s2_stmt. intros until lo.
  intros ST LO FR HP MI.
  destruct Hr as [-> | ->]; unfold rtb_zalloc_ret1, rtb_xmalloc_ret1.
  - zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
    zstep. zstep. zstep.
    release_frame FR ST (bv_unsigned sp + 16).
    apply evt_done. split; [reflexivity | exact ST].
  - zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
    zstep. zstep. zstep.
    release_frame FR ST (bv_unsigned sp + 16).
    apply evt_done. split; [reflexivity | exact ST].
Qed.

Theorem rtb_zalloc_s2_proof : rtb_zalloc_s2_stmt.
Proof. apply rtb_alloc_s2_any. left. reflexivity. Qed.

Theorem rtb_xmalloc_s2_proof : rtb_xmalloc_s2_stmt.
Proof. apply rtb_alloc_s2_any. right. reflexivity. Qed.

Theorem rtb_zfree_proof : rtb_zfree_stmt.
Proof.
  unfold rtb_zfree_stmt, rtb_zfree_entry, rtb_free. intros until m.
  zstep. zstep.
  apply evt_done. reflexivity.
Qed.

Theorem rtb_xmalloc_s1_proof : rtb_xmalloc_s1_stmt.
Proof.
  unfold rtb_xmalloc_s1_stmt, rtb_xmalloc_entry, rtb_xmalloc_ret1, rtb_malloc. intros until lo.
  intros ST LO MI.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  carve_frame 16%nat ST.
  zstep. zstep. zstep. zstep. zstep.
  assert (EN : bv_unsigned a0 + Z.b2z (bv_unsigned a0 <? 1) = if bv_unsigned a0 =? 0 then 1 else bv_unsigned a0).
  { pose proof (bv_unsigned_in_range 64 a0) as R0.
    destruct (Z.eqb_spec (bv_unsigned a0) 0) as [E|E].
    - rewrite E. reflexivity.
    - replace (bv_unsigned a0 <? 1) with false by (symmetry; apply Z.ltb_ge; lia). cbn [Z.b2z]. lia. }
  rewrite EN.
  apply evt_done. do 3 eexists. split; [reflexivity|].
  split; [exact FR|]. split; [exact ST|]. split; [exact MU|]. split; [exact WM|exact MI].
Qed.
