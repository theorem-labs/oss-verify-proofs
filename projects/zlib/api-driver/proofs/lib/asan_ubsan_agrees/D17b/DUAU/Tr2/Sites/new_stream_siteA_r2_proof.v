(*                           (                       , for                   ): THE PROOF of the AU site
                                          (        ,          , approved by                   ; module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.new_stream_siteA_r2): theorem new_stream_siteA_r2_proof {rc} RESV
   librep hp AI glob_shzA : new_stream_siteA_r2_stmt RESV librep hp AI glob_shzA. r2 ASan+UBSan pin 82286177, lps          
   ROUTE: the AU port of the 11-15 kit Both/DUA/Sp/A_newstreamSA (Lemma new_stream_siteA, l.133), D17b/DUAU/Tr2/Sp/A_newstreamSA,
   whose Section hypotheses are the site's premises in the same order (zalloc_siteA's eleven, then LR_FAR) and whose post IS
   the site's newstreamA_siteA_post (     the kit names it from the site). Its walk is the AU port of A_newstreamFW
   (new_stream_specA), its contract the AU port of A_newstreamF. BYTECMP: asan-ubsan new_stream@dsl.c equal to the 11-15
   build (50/50 instructions). The site's written-out stack size (16 + A_zallocA.ZALLOC_STACK_A) and entry (AddrAU.f_new_stream)
   are the kit's A_newstreamF.NEW_STREAM_STACK_A and A_NEW_STREAMF by unfolding. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require Import new_stream_siteA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_newstreamF A_newstreamSA.

Theorem new_stream_siteA_r2_proof {rc : runConstT} RESV librep hp AI glob_shzA :
  new_stream_siteA_r2_stmt RESV librep hp AI glob_shzA.
Proof.
  unfold new_stream_siteA_r2_stmt.
  intros MSETF LR_FRAMEc LR_ARENA GS_ACI ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF LR_FAR.
  intros F RNG d s m c LA LBL errv sp FR fc x1 x3 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
    x25 x26 x27 x28 x29 x30 x31.
  intros AOK FP MI0 RSV ST LOZ SPS SP16 SZS.
  eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_newstreamSA.new_stream_siteA; eassumption.
Qed.
