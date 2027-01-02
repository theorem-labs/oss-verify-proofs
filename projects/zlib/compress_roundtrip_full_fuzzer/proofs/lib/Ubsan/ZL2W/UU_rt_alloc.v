(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.UU_rt_alloc — G-W units (UBSan 1.3.1 image): rt_zalloc at         (14 instructions), rt_zfree at
(* reloc_lits: moved to the unpatched link (v14-ubsan-dry) *)
              (2) and rt_xmalloc at         (11) (          ,           ).  The same code as the plain image's
      (U_rt_zalloc / U_rt_zfree) at other addresses, plus rt_xmalloc, which the plain image inlines; each NULL arm is
      [jal abort; unimp].  Segments cut at the call to malloc, as in U_rt_zalloc. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImageU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.U_rt_zalloc.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation psegs := RtImageU.rtu_psegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Definition rtu_zalloc_ret1 : Z := (symaddr (Symbols.Ubsan.s_rt_zalloc + 0x20)%Z).
Definition rtu_xmalloc_ret1 : Z := (symaddr (Symbols.Ubsan.s_rt_xmalloc + 0x14)%Z).

(** rt_zalloc, segment 1: entry to malloc's entry, a0 = the size (U_rt_zalloc.rt_zalloc_n). *)
Definition rtu_zalloc_s1_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 16 ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a1' a2' : word) (jk : list byte) (m' : mem),
                 ms' = MS (mkR (wz rtu_zalloc_ret1) (wz (bv_unsigned sp - 16)) gp tp t0 t1 t2 s0 s1
                               (wz (U_rt_zalloc.rt_zalloc_n a1 a2)) a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                               s11 t3 t4 t5 t6)
                          F (wz rtu_malloc) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (bv_unsigned sp - 16) [CB 8 jk; C8 ra]
                 /\ stk psegs m' lo (bv_unsigned sp - 16)
                 /\ munch [(bv_unsigned sp - 16, bv_unsigned sp)] m m' /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz rtu_zalloc_entry) fc None m (seg_rom psegs)).

(** rt_zalloc / rt_xmalloc, segment 2 (one statement each): malloc returned [p], not NULL; return [p]. *)
Definition rtu_alloc_s2_stmt (ret1 : Z) : Prop :=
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

Definition rtu_zalloc_s2_stmt : Prop := rtu_alloc_s2_stmt rtu_zalloc_ret1.
Definition rtu_xmalloc_s2_stmt : Prop := rtu_alloc_s2_stmt rtu_xmalloc_ret1.

(** rt_zfree: a tail call free(address). *)
Definition rtu_zfree_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
    evt psegs (fun ms' =>
                 ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                               t3 t4 t5 t6)
                          F (wz rtu_free) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz rtu_zfree_entry) fc None m (seg_rom psegs)).

(** rt_xmalloc, segment 1: entry to malloc's entry with a0 = n ? n : 1. *)
Definition rtu_xmalloc_s1_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 16 ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a1' : word) (jk : list byte) (m' : mem),
                 ms' = MS (mkR (wz rtu_xmalloc_ret1) (wz (bv_unsigned sp - 16)) gp tp t0 t1 t2 s0 s1
                               (wz (if bv_unsigned a0 =? 0 then 1 else bv_unsigned a0)) a1' a2 a3 a4 a5 a6 a7
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz rtu_malloc) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (bv_unsigned sp - 16) [CB 8 jk; C8 ra]
                 /\ stk psegs m' lo (bv_unsigned sp - 16)
                 /\ munch [(bv_unsigned sp - 16, bv_unsigned sp)] m m' /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz rtu_xmalloc_entry) fc None m (seg_rom psegs)).

Theorem rtu_zalloc_s1_proof : rtu_zalloc_s1_stmt.
Proof.
  unfold rtu_zalloc_s1_stmt, rtu_zalloc_entry, rtu_zalloc_ret1, rtu_malloc. intros until lo.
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

Lemma rtu_alloc_s2_any : forall ret1, (ret1 = rtu_zalloc_ret1 \/ ret1 = rtu_xmalloc_ret1) -> rtu_alloc_s2_stmt ret1.
Proof.
  intros ret1 Hr. unfold rtu_alloc_s2_stmt. intros until lo.
  intros ST LO FR HP MI.
  destruct Hr as [-> | ->]; unfold rtu_zalloc_ret1, rtu_xmalloc_ret1.
  - zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
    zstep. zstep. zstep.
    release_frame FR ST (bv_unsigned sp + 16).
    apply evt_done. split; [reflexivity | exact ST].
  - zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
    zstep. zstep. zstep.
    release_frame FR ST (bv_unsigned sp + 16).
    apply evt_done. split; [reflexivity | exact ST].
Qed.

Theorem rtu_zalloc_s2_proof : rtu_zalloc_s2_stmt.
Proof. apply rtu_alloc_s2_any. left. reflexivity. Qed.

Theorem rtu_xmalloc_s2_proof : rtu_xmalloc_s2_stmt.
Proof. apply rtu_alloc_s2_any. right. reflexivity. Qed.

Theorem rtu_zfree_proof : rtu_zfree_stmt.
Proof.
  unfold rtu_zfree_stmt, rtu_zfree_entry, rtu_free. intros until m.
  zstep. zstep.
  apply evt_done. reflexivity.
Qed.

Theorem rtu_xmalloc_s1_proof : rtu_xmalloc_s1_stmt.
Proof.
  unfold rtu_xmalloc_s1_stmt, rtu_xmalloc_entry, rtu_xmalloc_ret1, rtu_malloc. intros until lo.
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
