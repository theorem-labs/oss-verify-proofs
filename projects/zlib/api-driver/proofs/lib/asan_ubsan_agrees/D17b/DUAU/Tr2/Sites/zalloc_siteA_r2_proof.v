(*                         PROOF of the AU site zalloc_siteA_r2 (sites/au/zalloc_siteA_r2.v,            ,         ; module
   D17b.DUAU.Tr2.Sites.zalloc_siteA_r2), on            's word         It is the 11-15 lemma A_sitesAW.v l.102-120
   (zalloc_siteA), carried to r2 in the AU kit D17b/DUAU/Tr2/Sp/A_sitesAW (           ,                        ) over
   Sp/A_zallocAW (dsl_zalloc's contract,                         ) and Sp/A_sitesA (published         ): the statement's
   premises are that Section's hypotheses in the same order, and its post (zsite_commonA, zallocA_siteA_post) is
   A_sitesA.v's with zgrowA_c written out, so the two posts are equal by unfolding. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_sitesA A_sitesAW.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require Import zalloc_siteA_r2.   (* LAST *)
Open Scope Z_scope.

Section ZallocSiteAProof.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable librep : (word -> option byte) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate
                      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt
                      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj
                    -> list Z -> list (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr * Z * Z)
                    -> list (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr * Z * Z) -> Prop.
  Variable hp : option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : (word -> option byte) -> Prop.

  Lemma zalloc_siteA_r2_proof : zalloc_siteA_r2_stmt RESV librep hp AI glob_shzA.
  Proof.
    unfold zalloc_siteA_r2_stmt.
    intros MSETF LR_FRAMEc LR_ARENA GS_ACI ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF.
    intros until x31. intros AOK FP MI0 RSV ST LOZ SPS SP16 SZS NR.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesAW.zalloc_siteA RESV librep hp AI glob_shzA);
        eassumption. }
    cbv beta. intros r s' RNG' ms' [FPLE PO]. split; [exact FPLE|].
    unfold zallocA_siteA_post, zsite_commonA.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.zallocA_siteA_post,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.zsite_commonA,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.zgrowA_c in PO.
    exact PO.
  Qed.
End ZallocSiteAProof.
