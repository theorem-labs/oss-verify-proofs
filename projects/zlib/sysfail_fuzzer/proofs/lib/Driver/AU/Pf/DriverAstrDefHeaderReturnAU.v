(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU DefHeaderStateA InflateNewExitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require KeepDefsSAU SAU_fr_RK.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Local Open Scope Z_scope.

Lemma restore {rc:runConstT} F FB R (d:DS) s m c i hn sp z
    (before:KeepDefsSAU.astr_okSAU m) HA ds' mx :
  DefHeaderStateA.returned (arm_ctxA F FB) R d s m mx c HA i hn sp z ds' ->
  DefHeaderStateA.statics_kept m mx ->
  let final:=sd_h d (set_nthN i (d_h d) {|h_kind:=DslZlib.K_DEF; h_p:=Some (ZO_def z ds'); h_n:=hn|}) in
  MemInvAc DriverAstrRepAU.rep HP AI (arm_ctxA F FB) R final s mx c /\
  dinv final /\ presFA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) m mx /\
  (forall a,sp<=a<2^47 -> mx (Mem.wa a)=m (Mem.wa a) /\
    (wview psegsAUS m (Mem.wa a)<>None -> wview psegsAUS mx (Mem.wa a)<>None)).
Proof.
  intros [fixed remaining] kept final. split;[|exact remaining].
  apply DriverAstrRepAU.cells. split.
  - exact (InflateNewExitA.fixed_closed F FB HA R final s mx c fixed).
  - apply (SAU_fr_RK.astr_ok_keepSAU m mx);[|exact before].
    intros a inside. apply kept.
    assert (A_DSLC_LO<=AddrAUS.d_sc_astr) by (apply Z.leb_le;reflexivity).
    assert (AddrAUS.d_sc_astr+40001<=A_DSLC_HI) by (apply Z.leb_le;reflexivity).
    lia.
Qed.
