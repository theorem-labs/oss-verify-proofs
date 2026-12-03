(* mmap-port (C2p,            mapped one to one from        's generic C2 files): the P twin of        's
   DU/Zd/ZdInitZcClosedU: DINIT_ZC on P CLOSED. ZdInit2ZcP.init2_zc_ok over CkLibP's checks and zlib's three hook steps on
   P (zcalloc's two forms, DP/Zc/ZcHookZaP; zcfree, DP/Zc/ZcHookP), from P's malloc / free specs. Wiring only; ZC_P's
   record takes it as its DINIT. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RF_malloc_spec RF_free_spec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Ck Require CkLibP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zc Require ZcHookP ZcHookZaP ZcHkStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdInit2ZcP.

Theorem init2_zc_closed : forall rc : runConstT, @ZcHkStmtP.deflateInit2_zcP rc.
Proof.
  intros rc. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdInit2ZcP.init2_zc_ok.
  - intros F fc. exact (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Ck.CkLibP.ck_libP _).
  - exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zc.ZcHookZaP.zc_zalloc_denied_ok.
  - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zc.ZcHookZaP.zc_zalloc_granted_ok.
    exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RF_malloc_spec.rmalloc_spec.
  - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zc.ZcHookP.zc_zfree_raw_ok.
    exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RF_free_spec.rfree_spec_proof.
Qed.
