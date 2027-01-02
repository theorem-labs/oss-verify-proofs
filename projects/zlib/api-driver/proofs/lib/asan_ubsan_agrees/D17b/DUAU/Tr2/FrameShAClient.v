(*                      (                        , owner; the     's option (C)          ,                   ,            row
   FrameShAClient; api r2         , ASan+UBSan pin 82286177, lps         ): D17b/DUAU/Tr2/FrameShAClient.v = a NEW ADDITIVE AU text
   (no REPLACE of FrameShA): the lemma aclient_range_shadow of the placed DUA r2 text                         (md5
                                   , l.112-123, 0 replay lines), from my               r14 (                         , TOOLS         )
   of it (                      , the same relabel as the placed AU FrameShA ed.2         ): module paths D17b.DUA -> D17b.DUAU,
   AddrA -> AddrAU, DAImg -> DAUImg; REVIEW lines 0 (the text names no program address). The user is          's AU
                 ; the placed AU FrameShA ed.2 dropped this lemma, and this text adds it on a new path instead of a FrameShA edition.
   STATEMENT byte for byte from the relabel, in the same Section F with Context {rc : runConstT}. PROOF, two changes: (1) the DUA
   proof's `rewrite shad_div` used DUA FrameShA's own shad_div, which AU keeps in AsanW/ARepFrame only (                  ) and does
   not export here: its 2-line proof (DUA FrameShA l.59-60) is inlined as a local assert, so no ARepFrame import and no second
   exported shad_div; (2) a `Proof using.` pin (the     's        rule). Closed type compared with DUA FrameShA.aclient_range_shadow
   under Set Printing All (printing fallback; no Module alias). The proofs are kernel-checked against the AU image (the cold build).
   The ASan header of the source follows. *)
(*                        (DUA FrameShA,               ): "[aclient_range_shadow]: the shadow of a stack range above ATOP is already a
   client range (aclient_range's third disjunct), so the callees' stack shadow needs no new law." *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AImg AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require FrameShA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section F. Context {rc : runConstT}.
  (** the shadow of a stack range above ATOP is a client range already *)
  Lemma aclient_range_shadow : forall (CI : list (Z * Z)) LB lo k,
      ATOP <= lo -> 0 <= k -> lo + 8 * k <= 2^47 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_range CI LB (ATOP + 4096) (shad lo) k.
  Proof using.
    intros CI LB lo k H1 H2 H3.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_range,
           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_app_range.
    right. right. left.
    (*            the DUA `rewrite shad_div` (DUA FrameShA's own lemma, l.59-60) with its 2-line proof inlined *)
    assert (SD : forall a, shad a = a / 8 + ASHOFF) by (intros a; unfold shad; rewrite Z.shiftr_div_pow2 by lia; change (2^3) with 8; lia).
    rewrite SD.
    pose proof ATOP_al16 as A16. clear -H1 H2 H3 A16. change (2^47) with 140737488355328 in *.
    Z.div_mod_to_equations. lia.
  Qed.
End F.
