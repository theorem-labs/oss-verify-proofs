(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Image Ceiling SysStep Nodes ITree Exec Decode Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.U Require Import Layout.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require Import GzCall GzLibP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUInst Require Import UMuslStr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt GzGhost.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUInst Require Import UEnv UBrLib.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require Import UImage GzPcU UGzLibP.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section WithCeiling.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable cstk : gz_callee -> Z.

Lemma br_strlen : strlen_cspec cstk gaddr genv gframe.
Proof.
  intros O P bs ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc m c s lo Henv (CS & _ & (slack & SL & PAD) & Ha0) Hlo Hsp Hfc. subst a0.
  destruct (genv_parts c s m O sp tp lo Henv) as (MI & LOSP & ST & errv & ERR).
  destruct CS as [BS NN]. rewrite gz_bytes_nul in BS.
  pose proof (bytes_at_bound _ _ _ _ BS) as BB. rewrite length_app in BB. cbn [length] in BB.
  assert (LEN : length (bytes_of bs) = length bs) by (unfold bytes_of; apply length_map).
  assert (STR : bytes_at usegs m (bv_unsigned (wz P)) (bytes_of bs ++ Z_to_bv 8 0 :: slack)).
  { rewrite unsigned_lit by lia.
    replace (bytes_of bs ++ Z_to_bv 8 0 :: slack) with ((bytes_of bs ++ [Z_to_bv 8 0]) ++ slack)
      by (rewrite <- app_assoc; reflexivity).
    apply (proj2 (bytes_at_app _ _ _ _ _)). split; [exact BS|].
    rewrite length_app, LEN. cbn [length]. unfold zlen in SL.
    replace (P + Z.of_nat (length bs + 1)) with (P + Z.of_nat (length bs) + 1) by lia. exact SL. }
  assert (PAD' : (- (bv_unsigned (wz P) + Z.of_nat (length (bytes_of bs)) + 1)) mod 8 <= Z.of_nat (length slack)).
  { rewrite unsigned_lit by lia. rewrite LEN. unfold zlen in PAD. exact PAD. }
  change (gzio_callee_pc_u CStrlen) with 0x2f6b8.
  apply implM_ret.
  eapply evt_mono; [exact (strlen_spec ra sp gp tp t0 t1 t2 s0 s1 (wz P) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                             s10 s11 t3 t4 t5 t6 F fc m (bytes_of bs) slack STR (no_nul_bytes bs NN) PAD' MI)|].
  intros ms1 POST.
  destruct POST as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & -> & MU & WM & MI' & _).
  assert (MU2 : munch [(bv_unsigned sp - 0, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)] m m')
    by (intros x _; apply MU; exact I).
  destruct (genv_sys c s s m m' O sp tp lo 0 Henv ltac:(lia) ltac:(lia) MU2 WM MI'
              (stk_wmono_g m m' lo (bv_unsigned sp) ST WM)
              ltac:(exists errv; exact (rw_cells_agree_munch m m' _ _ [] ERR MU WM ltac:(intros; exact I)))
              eq_refl (ghost_keep_refl s)) as [Henv' Hfr].
  do 18 eexists. split; [reflexivity|]. split; [exact Hfc|]. split; [exact Henv'|]. split; [exact Hfr|].
  split.
  - intros x _. split; [apply MU; exact I| apply WM].
  - rewrite LEN. reflexivity.
Qed.

End WithCeiling.
