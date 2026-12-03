(*                      (                         ;         R3,    ,     ,    ; the     's        word and            's       
   answer: ONE site): AU SITE zib_libA_r2, module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.zib_libA_r2, the
   ASan+UBSan twin of                               (        ): the statements of infback.c's three entry points that AU arm
   24 (OP_INF_BACK) calls, inflateBackInit_, inflateBack and inflateBackEnd, on the r2 ASan+UBSan pin 82286177.
   It states NOTHING itself: it names the ONE AU copy of the three contract statements (             ,          's ports of
   the 11-15 Both texts by the shared                        , reviewed by            ):
     D17b/DUAU/Tr2/Zi/A_ibiwStmt.inflateBackInit_stmtA AI RESV   (11-15 Both/DUA/Sp/A24A.v l.336, IBIW)
     D17b/DUAU/Tr2/Zi/ZiBackStmtA.inflateBack_stmtA AI           (l.337, ZIB)
     D17b/DUAU/Tr2/Zi/A_ibewStmt.inflateBackEnd_stmtA AI RESV    (l.338, IBEW)
   The 11-15 arm took them as three Section hypotheses; the record below bundles exactly those three, nothing stronger. AI and
   RESV are the arm statement's own variables (                  arm_stmtAxB RESV .. AI ..).
   USE: [Hypothesis zib_libA_r2 : zib_libA_r2_stmt AI RESV.] in a Section with Context {rc : runConstT}; its fields
   zib_initA / zib_backA / zib_endA are the 11-15 IBIW / ZIB / IBEW. The proof comes later from the AU zlib port group. *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_ibiwStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiBackStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_ibewStmt.
Open Scope Z_scope.

(** the record AU arm 24 takes as ONE hypothesis *)
Record zib_libA {rc : runConstT} (AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface)
    (RESV : list (Z * Z)) : Prop := mkZibLibA {
  zib_initA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_ibiwStmt.inflateBackInit_stmtA AI RESV;
  zib_backA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.inflateBack_stmtA AI;
  zib_endA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_ibewStmt.inflateBackEnd_stmtA AI RESV
}.

(** THE SITE STATEMENT: the 11-15 ASan+UBSan arm's IBIW / ZIB / IBEW, carried to r2 *)
Definition zib_libA_r2_stmt {rc : runConstT}
    (AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface) (RESV : list (Z * Z)) : Prop :=
  zib_libA AI RESV.
