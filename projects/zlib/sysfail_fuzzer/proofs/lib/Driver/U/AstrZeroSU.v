(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Bool Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import DrvAgree Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg F_syscalls StdioFiles Startup.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks MallocTree MallocHINV Malloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RMallocRep RMallocTree RMalloc_iface RDriver_iface RDriver_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require AstrOk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section CANSEC1. Context {rc : runConstT} {rl : runLaunchT}.

   
  Definition ASTRZ (mm : mem) : Prop := rw_cells psegsUS mm AddrUS.d_sc_astr [CB 40001 (repeat (Z_to_bv 8 0) 40001)].

  Definition astrz_addr (a : Z) : Prop := AddrUS.d_sc_astr <= a < AddrUS.d_sc_astr + 40001.

  Lemma ASTRZ_agree : forall (P : Z -> Prop) m m', magree psegsUS P m m' -> (forall a, astrz_addr a -> P a) -> ASTRZ m -> ASTRZ m'.
  Proof.
    intros P m m' AG HP H. unfold ASTRZ in *. eapply rw_cells_magree; [exact AG| exact H|].
    assert (CS : Z.of_nat (cells_size [CB 40001 (repeat (Z_to_bv 8 0) 40001)]) = 40001) by (vm_compute; reflexivity).
    intros a Ha. rewrite CS in Ha. apply HP. unfold astrz_addr. lia.
  Qed.

  Lemma ASTRZ_heap_pres : forall LB SP m m', rheap_pres LB SP m m' -> ASTRZ m -> ASTRZ m'.
  Proof.
    intros LB SP m m' HP. apply (ASTRZ_agree _ _ _ HP). intros a Ha. right; left.
    unfold astrz_addr, ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP in *. lia.
  Qed.

  Lemma ASTRZ_munch : forall W m m', munch W m m' -> wmono psegsUS m m' -> (forall a, astrz_addr a -> outside W a) -> ASTRZ m -> ASTRZ m'.
  Proof.
    intros W m m' MU WM HW. apply (ASTRZ_agree _ _ _ (magree_of_munch _ _ _ _ MU WM)). intros a Ha. cbn. apply HW. exact Ha.
  Qed.

   
  Lemma astr_scan : zscanN Ubsan_seg_bytes_003 64 (Z.to_N (AddrUS.d_sc_astr - AddrUS.seg3_lo)) 40001 = true.
  Proof. vm_cast_no_check (@eq_refl bool true). Qed.

   
  Lemma ASTRZ_init : forall m : mem,
    (forall a : word, (AddrUS.seg2_lo <= bv_unsigned a < AddrUS.img_hi)%Z -> outside (pcrt_written) (bv_unsigned a) -> m a = None) ->
    ASTRZ m.
  Proof.
    intros m NONE. unfold ASTRZ.
    assert (EF : Z.of_nat 40001 = 40001) by (vm_compute; reflexivity).
    apply (zero_rw_cells_r m AddrUS.d_sc_astr 40001%N 40001 AddrUS.d_sc_astr (zero_hex_range_scan _ _ astr_scan));
      rewrite ?EF; try lia.
    intros a Ha. apply NONE; [lia| unfold pcrt_written; cbn; lia].
  Qed.

   
  Lemma astrz_ok : forall m, ASTRZ m ->
    exists sa, rw_cells psegsUS m AddrUS.d_sc_astr [CB 40001 sa] /\ AstrOk.astr_ok sa.
  Proof.
    intros m H. exists (repeat (Z_to_bv 8 0) 40001). split; [exact H|].
    split; [rewrite repeat_length; reflexivity|].
    left. exists (Z_to_bv 8 0), (repeat (Z_to_bv 8 0) 40000). split; [reflexivity|].
    unfold AstrOk.ASTR_FILL. vm_compute. discriminate.
  Qed.
End CANSEC1.
