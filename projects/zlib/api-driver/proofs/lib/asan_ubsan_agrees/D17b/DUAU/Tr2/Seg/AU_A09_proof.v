(* EDITION 2 (                    ,                     ;                       /       ; SUPERSEDES                                 ):
   over Seg/AU_A09_core ed.2 and the site Sites/deflatePending_siteO_r2 ED.3 (         ,         ; ed.1 was unprovable). ONE more
   Section hypothesis, FKSHW (         's Sp/A1_callA text word for word, as         's Sp/A_fkbandA), passed to the core
   (`exact FKSHW` in the core's premise list); closed at the AU top by Sp/A_fkshwI.fkshw_I (        ). Two Require lines
   (AsanEmbed; AsanW AImg ABase AFake_iface). Everything else byte-identical to ed.1. *)
(*                      (     row AU_A09,              ;                      directs; api r2         , ASAN+UBSAN pin
               82286177, lps         ): THE ROW'S THEOREM. Tree path D17b/DUAU/Tr2/Seg/AU_A09_proof.v.
                    (            , RA-1 edition 2) AU_A09_stmt = ArmStmtA.arm_stmtAxB .. 9 at the AU instance (librep :=
   LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA, hp := LibRepA.hpA), by ArmBudA.arm_stmtAxB_of0
   (   ) over Seg/AU_A09_core.def_prime_A_r2_core (arm_stmtA 9 at the free librep / hp: my UBSan U_A09's route in the AU
   vocabulary; walk Seg/AU_A09_walk ed.2, frame steps Seg/AU_A09_lib, model steps Seg/AU_A09_model).
   Discharged here at the instance (no hypothesis): the representations' laws (LibRepFullA.rep_lawsA_full,          ) and from
   them LR_FRAME / LR_VM (LibRepAP.LIB_LAWS_A_ok); the dsl_hset bridge after a Z_OK reset (Sp/LibRepDefA.minvc_hn_clearA); FIRST
   for a K_DEF slot (first_def9 below, as AU_A13_proof.first_defA); hp of a payload (LibRepA.hpA's definition); the no-reset
   status (AU_A09_model.lr_def_unusedA).
   Section hypotheses (each a closed statement the composition or another row discharges):
   - LAWS : Sites/AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA (its gs_frame and aci fields are the core's GS_FRAME and ACI facts);
   - ACI_GOTSTD / ACI_STDC : Sp/RelroLawsA.got_std_lawA / stdc_lawA (A1_fkwA.minvo_bandA's, as AU_A02's row);
   - Z9 : zstepD 9 = ZArmsGen.op_def_prime (   );
   - the call sites (R3 /     ): want_def_siteA_r2 (ED.3), deflatePending_siteO_r2, deflateReset_siteO_r2, deflatePrime_siteO_r2,
     hset_siteA_r2, note_siteA_r2, and the accounting tail's acct_post_clamp_r2A (Sites/acct_post_r2);
   - BK9 / BKK9 : ArmBudA.bud_keepA / blk_keepA at 9 (   ).
   The dsl_u8 calls run on the PROVED Sites/dsl_u8_specA_r2_proof (through A8_axA.ax8A_u8c and AU_A02_proof.ax8A_u8M). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA LibRepAP LibRepDefA RelroLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA ArmBudA LibRepFullA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require AsanLawsA_r2 want_def_siteA_r2 deflatePending_siteO_r2
  deflateReset_siteO_r2 deflatePrime_siteO_r2 hset_siteA_r2 note_siteA_r2 acct_post_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require DslMonad ZArmsGen DState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_A09 AU_A09_model AU_A09_core.
(* ed.2: FKSHW's vocabulary *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AImg ABase AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Module AC := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A09_core.
Module ST := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A09.
Module M9 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A09_model.
Module LRA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.
Module LRD := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepDefA.
Module LAW := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.
Module ACP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.
Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA zt zobj).

#[local] Abbreviation LIBA := (LRA.librepA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA).
#[local] Abbreviation HPA := LRA.hpA.

(** FIRST for a K_DEF slot (hset_siteA_r2): an earlier K_DEF slot holds a payload, so another word (librepAx's
    slot_words_apartA and slot_repA's kind; AU_A13_proof.first_defA at the instance,    ) *)
Lemma first_def9 : forall {rc : runConstT} (m : mem) (d : DS) ps LA LBL (slot : N),
  LIBA m d ps LA LBL -> (slot < 16)%N -> h_p (nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) h_empty) <> None ->
  forall j, (j < slot)%N -> h_kind (nthN j (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) h_empty) = K_DEF ->
  nthN j ps 0 <> nthN slot ps 0.
Proof.
  intros rc m d ps LA LBL slot [HA LX] SLT HPS j Hj Kj.
  pose proof LX as (_ & (_ & SLR) & _ & _ & _ & _ & _ & _ & SWA & _ & _).
  rewrite !nthN_nth in *.
  apply (SWA (N.to_nat j) (N.to_nat slot)); [lia| lia| lia| | exact HPS].
  pose proof (SLR (N.to_nat j) ltac:(lia)) as (KJ & _).
  intros E. rewrite E in KJ. cbn in KJ. rewrite Kj in KJ. unfold K_DEF in KJ. discriminate KJ.
Qed.

Section AU_A09_top.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA
                           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj Z.
  Variable zkill_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zkill_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zser_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> list Z.
  Variable zser_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> list Z.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable exit_kitA : mem -> Prop.

  Hypothesis LAWS : LAW.asan_lawsA_r2 AI glob_shzA.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis Z9 : zstepD 9%N = @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.op_def_prime OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA
                                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.afreeD
                                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.set_so_psa.
  Hypothesis want_def_siteA_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_def_siteA_r2.want_def_siteA_r2_stmt3 RESV LIBA HPA AI glob_shzA.
  Hypothesis deflatePending_siteO_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflatePending_siteO_r2.deflatePending_siteO_r2_stmt LIBA HPA AI glob_shzA.
  (** ed.2:          's FKSHW, word for word (Sp/A1_callA; as Sp/A_fkbandA's); closed at the AU top by Sp/A_fkshwI.fkshw_I *)
  Hypothesis FKSHW : forall L RNG st LB m,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs m
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L))
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ).
  Hypothesis deflateReset_siteO_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflateReset_siteO_r2.deflateReset_siteO_r2_stmt LIBA HPA AI glob_shzA.
  Hypothesis deflatePrime_siteO_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflatePrime_siteO_r2.deflatePrime_siteO_r2_stmt LIBA HPA AI glob_shzA.
  Hypothesis hset_siteA_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.hset_siteA_r2.hset_siteA_r2_stmt LIBA HPA AI glob_shzA.
  Hypothesis note_siteA_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.note_siteA_r2_stmt LIBA HPA AI glob_shzA.
  Hypothesis acct_post_clamp_r2A : ACP.acct_post_clamp_r2A_stmt LIBA HPA AI glob_shzA.
  Hypothesis BK9 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.bud_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 9%N.
  Hypothesis BKK9 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.blk_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 9%N.

  (** THE ROW'S THEOREM: the fixed statement Tr2/Seg/AU_A09.AU_A09_stmt at the Section Variables *)
  Theorem AU_A09_proof : ST.AU_A09_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA.
  Proof.
    unfold ST.AU_A09_stmt.
    pose proof OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LibRepFullA.rep_lawsA_full as REP.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.LIB_LAWS_A_ok _ _ _ _ REP)
      as [LF _ LV _ _ _ _ _ _ _ _ _ _ _ _].
    destruct LAWS as [_ _ GSF ACIF ACIB RSEG BUFH DSLC ERRNO _ _ AUXV SSP].
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.arm_stmtAxB_of0; [exact BK9| exact BKK9|].
    eapply AC.def_prime_A_r2_core;
      first [ exact LF | exact LV | exact GSF | exact ACIF | exact ACIB | exact RSEG | exact BUFH | exact DSLC | exact ERRNO
            | exact AUXV | exact SSP | exact ACI_GOTSTD | exact ACI_STDC | exact Z9
            | exact want_def_siteA_r2 | exact deflatePending_siteO_r2 | exact deflateReset_siteO_r2 | exact deflatePrime_siteO_r2
            | exact hset_siteA_r2 | exact note_siteA_r2 | exact acct_post_clamp_r2A | exact FKSHW
            | exact (LRD.minvc_hn_clearA _ _ _ _ REP HPA AI glob_shzA)
            | exact first_def9
            | (intros o pv H; exact H)
            | exact (M9.lr_def_unusedA _ _ _ _) ].
  Qed.
End AU_A09_top.
