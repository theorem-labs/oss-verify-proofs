(*                         (               ;            's           /       , Section approved       ): the proof of the
   FIXED statement                    (AU_S01_T_stmt = ASpFrags.frag_T_stmtA; AU vocabulary in      ), published at
   D17b/DUAU/Tr2/Seg/AU_S01_T_proof.v, in the pattern of            's AU_S02_R_proof. The frame proof is
   D17b/DUAU/Tr2/Sp/A_fr_T (frag_T_proofA: target_run's prologue to the repeat head, over my walks D17b/DUAU/Tr2/Sp/A_tr_T0 ..
   A_tr_T4), a port of the 11-15 ASan+UBSan proof D17b/Both/DUA/Sp/A_fr_T.v (           , replay 0) to the AU image.
   Section hypotheses, as             ruled for frag T (      ):
   SMALLOC (__asan_stack_malloc_5, D6A/FrameOccA.stack_malloc_occ6a, word for word; no bridge);
   TRAMPN / TRAMPX (the AU sites                                    /                     ,     );
   LAWS (Sites/AsanLawsA_r2: glob_shzA's laws and the allocator's client image ranges), whose GS_FRAME and ACI_DSLC fields
   are the frame proof's two hypotheses of those names.
   The frame proof's SETSHF8 / SETSH00 are discharged by            's placed proofs (                           ed.2),
   not hypotheses. *)
From Stdlib Require Import ZArith NArith List.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require setshA_spec_r2_proof A_allocinj_extend_null_spec_r2 A_allocinj_extend_spec_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require AsanLawsA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_fr_T.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_SegBase AU_S01_T.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.

Section SegT.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj Z.
  Variable zkill_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zkill_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zser_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> list Z.
  Variable zser_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> list Z.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem -> Prop.
  Hypothesis SMALLOC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.stack_malloc_occ6a
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI) 5.
  Hypothesis TRAMPN : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.A_allocinj_extend_null_spec_r2.A_aef_extend_null_spec_r2_stmt.
  Hypothesis TRAMPX : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.A_allocinj_extend_spec_r2.A_aef_extend_spec_r2_stmt.
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.

  Theorem AU_S01_T_proof :
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_S01_T.AU_S01_T_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA.
  Proof.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_S01_T.AU_S01_T_stmt.
    destruct LAWS as [L_SF L_FF GS_FRAME ACI_FILE ACI_BUF ACI_RSEG ACI_BUFH ACI_DSLC ACI_ERRNO L_RTS GS_SPINE ACI_AUXV ACI_SSP].
    exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_fr_T.frag_T_proofA RESV zstepD zkill_def zkill_inf zser_def zser_inf AI
             glob_shzA SMALLOC OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.setshA_spec_r2_proof.setshA_spec_r2_proof
             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.setshA_spec_r2_proof.setshA_00_r2_proof TRAMPN TRAMPX GS_FRAME ACI_DSLC).
  Qed.
End SegT.
