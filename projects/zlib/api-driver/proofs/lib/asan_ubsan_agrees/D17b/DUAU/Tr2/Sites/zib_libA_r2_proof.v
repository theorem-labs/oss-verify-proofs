(*                      (claim                         ;                    /        /        (c) /          ; the     's
          route for zib_backA): the proof of the AU site record                                    AI RESV (placed;          's
   statement), the ASan+UBSan twin of                                      (           b: the zlib inflateBack contract stays a
   premise). Two of the record's three fields are PROVED here from my AU Zi ports (Both route, published       ):
     zib_initA : Zi/A_ibiwA.inflateBackInit_A_ok (its three walks: Zi/A_ibiF)
     zib_endA  : Zi/A_ibewA.inflateBackEnd_A     (its walks: Zi/A_ibeF)
   The third, zib_backA = Zi/ZiBackStmtA.inflateBack_stmtA AI, is the ONE Section hypothesis ZIB_BACK. The AU instance supplies
   it from the AU inf_back chain (the Both ZIBA / J6BA port,           P1 +           P2), as zib_libA_r2_of states.
   zib_libA_r2_proof (the Section form, the plain twin's convention) and zib_libA_r2_of (           's        name) are the
   SAME statement: forall {rc} AI RESV, ZiBackStmtA.inflateBack_stmtA AI -> zib_libA_r2.zib_libA_r2_stmt AI RESV
   (                         ). *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiBackStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_ibiwA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_ibewA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require zib_libA_r2.
Open Scope Z_scope.

Section ZibProofA.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable RESV : list (Z * Z).
  (** the zlib inflateBack contract (           b; the     's        route): the record's field zib_backA *)
  Hypothesis ZIB_BACK : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.inflateBack_stmtA AI.

  Theorem zib_libA_r2_proof : zib_libA_r2.zib_libA_r2_stmt AI RESV.
  Proof.
    unfold zib_libA_r2.zib_libA_r2_stmt.
    constructor; [exact (A_ibiwA.inflateBackInit_A_ok AI RESV)| exact ZIB_BACK| exact (A_ibewA.inflateBackEnd_A AI RESV)].
  Qed.
End ZibProofA.

(** the reduction of the record to its one open contract (                   (c)) *)
Theorem zib_libA_r2_of {rc : runConstT}
    (AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface) (RESV : list (Z * Z)) :
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.inflateBack_stmtA AI -> zib_libA_r2.zib_libA_r2_stmt AI RESV.
Proof. intros ZB. exact (zib_libA_r2_proof AI RESV ZB). Qed.
