(*                      (                      , row 07;                      ;                        its ASpMachI4a stub
   PS_lr_ser_nowin13_A (ed.1 name PS_srep_defA_p13), not held by it): AU D17b/DUAU/Tr2/LibRepANoWin13 =               r14
   (                         ,                   ) of the placed DUA r2                               (    , md5                                 ;
   five-pattern guard   ), image-free; ATopKitA (no AU twin) dropped and its one used lemma srep_defA_rdiA restated LOCALLY
   (   , marked below);                        Lemma lr_ser_nowin13_A at the AU LibRepFullA.librepFullA; tune/chk/stub_nowin13.v
   applies it at the stub's exact type. *)
(*                      (                    ;                     ,                  ): D17b/DUA/Tr2/LibRepANoWin13.v = the r2
   ASan edition of                                       (replay-free by grep -c): NW: lr_ser_nowin13_A, the content of ASpMach.lr_ser_nowin13A at the concrete library LibRepFullA.librepFullA. Made by           's              
   (0 rows: image-free) +              (repath_a1: 3 From modules + 3 qualified names (D17b.DUA.LibRepFullA -> D17b.DUA.Tr2.LibRepFullA; D17b.DUA.Sp.{LibRepA, ATopKitA} -> D17b.DUA.Tr2.Sp.<same>));                 none. No statement or proof line changed.
   The AU twins are            's (              ). The 11-15 header follows. *)
(* seat P (           ; subagent of           , on loan to             )           , on             's word of this
   day (BOARD-p            "seat P makes the ASpMachOf group .. and the ONE NEW ASan lemma for lr_ser_nowin13A"): THE
   ASan TWIN OF                              's lr_ser_nowin13_P (          's,         ), stated at the concrete ASan
   library representation LibRepFullA.librepFullA: at every represented deflate stream the model's window test of
   patch 13 is false. It is the content of the last field of round o14's ASpMach record (ASpMach.lr_ser_nowin13A,
   04cab13c l.213-215) at the instance ASpMachI2 builds. The proof is the plain one's: the slot's srep_defA (the
   slot clause of LibRepA.librepAx), its read-window fact by ATopKitA.srep_defA_rdiA, then the image-free law
   ZdNoGuardU.rdi_win13_false. A NEW text; no existing text is touched. No open proof and no assumed statement. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiDefU ZdNoGuardU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require LibRepFullA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.   (* srep_defA_rdiA_L's statement (    below) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD.   (* LAST *)
Open Scope Z_scope.

Section NoWin13A.
  Context {rc : runConstT}.

  (*     LOCAL RESTATE (         ;                      ): the AU ATopKitA is missing; DUA D17b/DUA/Tr2/Sp/ATopKitA.v
     (md5                                 ) l.266-269 srep_defA_rdiA, at the AU ZdRepA.srep_defA *)
    Lemma srep_defA_rdiA_L : forall (m : word -> option byte) L HA pv z ds,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA m L HA pv z ds ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdRdiDefU.dsk_rdi ds z.
  Proof. intros m L HA pv z ds (ds' & _ & _ & _ & _ & _ & RDI). exact RDI. Qed.

  Lemma lr_ser_nowin13_A : forall m d ps LA LBL i z ds,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LibRepFullA.librepFullA m d ps LA LBL ->
    h_p (DslBytes.nthN i (d_h d) h_empty) = Some (ZO_def z ds) -> dslp_win13 ds = false.
  Proof.
    intros m d ps LA LBL i z ds (HA & (_ & (_ & SR) & _ & _ & _ & _ & LH & _)) E.
    rewrite nthN_nth in E.
    destruct (Nat.lt_ge_cases (N.to_nat i) 16) as [Hi|Hi].
    - specialize (SR (N.to_nat i) Hi).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.slot_repA in SR. destruct SR as (_ & _ & SR).
      rewrite E in SR. destruct SR as (_ & SD).
      exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdNoGuardU.rdi_win13_false ds z
               (srep_defA_rdiA_L _ _ _ _ _ _ SD)).
    - rewrite nth_overflow in E by lia. discriminate E.
  Qed.
End NoWin13A.
