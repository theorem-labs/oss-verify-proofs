(*         (C2, deflateInit2_ at zlib's own hooks;          ): DINIT_ZC CLOSED. ZdInit2ZcU.init2_zc_ok over CkLibDU's
   checks and ZcHookU's three hook steps (from malloc's / free's specs, as ZdLibDU binds ZdInit2U.init2_ok at the fa
   hooks). Wiring only; ZC_U's record takes it as its DINIT. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RF_malloc_spec RF_free_spec.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Ck Require CkLibDU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zc Require ZcHookU ZcHkStmtU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdInit2ZcU.

Theorem init2_zc_closed : forall rc : runConstT, @ZcHkStmtU.deflateInit2_zcU rc.
Proof.
  intros rc. eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdInit2ZcU.init2_zc_ok.
  - intros F fc. exact (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Ck.CkLibDU.ck_libDU_all _).
  - exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zc.ZcHookU.zc_zalloc_denied_ok.
  - apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zc.ZcHookU.zc_zalloc_granted_ok.
    exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.RF_malloc_spec.rmalloc_spec.
  - apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zc.ZcHookU.zc_zfree_raw_ok.
    exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.RF_free_spec.rfree_spec_proof.
Qed.
