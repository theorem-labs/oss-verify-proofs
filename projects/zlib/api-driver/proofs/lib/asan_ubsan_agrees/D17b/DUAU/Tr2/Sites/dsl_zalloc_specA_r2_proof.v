(*                         PROOF of the AU site dsl_zalloc_specA_r2 (sites/au/dsl_zalloc_specA_r2.v,            ; module
   D17b.DUAU.Tr2.Sites.dsl_zalloc_specA_r2), within                          (           's word       ). It is the 11-15
   lemma A_zallocAW.v l.92-113 (dsl_zalloc_specA), carried to r2 in the AU kit D17b/DUAU/Tr2/Sp/A_zallocAW (           ):
   the statement is that lemma with its Section hypothesis MSETF as the first premise, the same premises in the same
   order and the same post (A_zallocA.dsl_zalloc_postA). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocAW.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require Import dsl_zalloc_specA_r2.   (* LAST *)
Open Scope Z_scope.

Section DslZallocSpecAProof.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable RESV : list (Z * Z).

  Theorem dsl_zalloc_specA_r2_proof : dsl_zalloc_specA_r2_stmt AI RESV.
  Proof.
    unfold dsl_zalloc_specA_r2_stmt. intros MSETF.
    exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocAW.dsl_zalloc_specA AI MSETF RESV).
  Qed.
End DslZallocSpecAProof.
