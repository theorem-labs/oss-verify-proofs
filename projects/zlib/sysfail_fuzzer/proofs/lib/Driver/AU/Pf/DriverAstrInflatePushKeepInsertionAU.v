(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflatePushKeepSupportAU DriverAstrInflatePushKeepTrackedKillAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRetainedPendingAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr Frame RunConst Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_zfmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA SAUSpFrame StdioFilesA StackA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA LibRepAP RuntimeInsertionProofA DriverDispatchA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require RuntimeInsertionA DriverCloseDepthA DriverCloseSiteA DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require kill_stmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require RuntimeHandleA BufferPendingAU BufferEvictionAU InflatePushKeepTrackerA InflatePushKeepTrackedKillA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
#[local] Abbreviation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
Module Track := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushKeepTrackerA.
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrStreamLawsAU.fixed.
Section Insert.
 Context {rc:runConstT}. Variable resv:list (Z*Z). Variable depth:Z.
 Local Notation site := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.RuntimeInsertionA.kill_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit (ZArmsModelSA.ZKDA resv) (ZArmsModelSA.ZKIA resv) (ZArmsModelSA.ZKGA resv) hp AI depth resv).
 Lemma laws old bs pv kind o : pv<>old -> 0<pv<2^64 -> (kind=K_RAW /\ o=ZO_raw bs) \/ (kind=K_ZBUF /\ o=ZO_zbuf bs) ->
  (forall F d i victim,site (DriverAstrInflatePushKeepSupportAU.pending old bs pv) victim F i d) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.RuntimeInsertionA.pend_lawsA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit (ZArmsModelSA.ZKDA resv) (ZArmsModelSA.ZKIA resv) (ZArmsModelSA.ZKGA resv)
      (DriverAstrInflatePushKeepSupportAU.filed old) hp AI depth resv (DriverAstrInflatePushKeepSupportAU.pending old bs pv) kind o pv (zlength bs).
 Proof.
  intros different range kind_ok kill. constructor.
  - exact range.
  - intros m mx d ps LA LBL (tab & rep & inside & data & apart & words & stream) keep arena.
    exists tab. split;[eapply (DriverAstrStreamLawsAU.fixed_frame tab);eassumption|].
    split;[exact inside|]. split;[eapply DriverAstrRetainedPendingAU.bytes_keep;[exact inside|exact data|intros x X B _;exact (proj1 (keep x X (or_intror (or_introl B)) ))]|tauto].
  - intros m d dx ps LA LBL (tab & rep & inside & data & apart & words & stream) dh dt db da.
    exists tab. split;[eapply (DriverAstrStreamLawsAU.fixed_vm tab);eassumption|].
    split;[exact inside|]. split;[exact data|]. split;[now rewrite dt|]. split;[unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferPendingAU.distinct in *;now rewrite dh|now apply (Track.vm _ d)].
  - intros m d ps LA LBL e (tab & rep & _) member.
    exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.ll_kindsA _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.lib_lawsAH_full tab) m d ps LA LBL e (proj1 rep) member).
  - intros m d ps LA LBL i obj (tab & rep & _) idx get kind'.
    exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.ll_zstrmA _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.lib_lawsAH_full tab) m d ps LA LBL i obj (proj1 rep) idx get kind').
  - intros m d ps LA LBL i (tab & rep & inside & data & apart & words & stream) clear.
    exists tab. split;[split;[|exact (proj2 rep)];eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.ll_clearA _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.lib_lawsAH_full tab));first [exact (proj1 rep)|eassumption]|].
    split;[exact inside|]. split;[exact data|]. split;[exact apart|]. split;[now apply DriverAstrRetainedPendingAU.clear_words|now apply Track.clear].
  - exact kill.
  - intros m d ps LA LBL i (tab & rep & inside & data & apart & words & stream) idx empty. destruct rep as [rep valid]. exists tab.
    split.
    + split;[|exact valid]. rewrite !set_nthN_set_nth. rewrite nthN_nth in empty.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.lu_file_bytesA;first [exact rep|exact empty|exact kind_ok|exact range|exact data|exact inside|exact apart
       |solve [intros;apply words;assumption]|reflexivity|lia].
    + eapply Track.insert;[exact stream|exact different|]. destruct rep as (_ & _ & _ & _ & _ & _ & _ & plen & _). rewrite plen;lia.
 Qed.
End Insert.
Theorem handle {rc:runConstT} old (resv:list (Z*Z)) (depth:Z) :
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.RuntimeInsertionA.hins_siteA_stmt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit (ZArmsModelSA.ZKDA resv) (ZArmsModelSA.ZKIA resv) (ZArmsModelSA.ZKGA resv)
    (DriverAstrInflatePushKeepSupportAU.filed old) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA AI depth resv.
Proof.
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.RuntimeInsertionProofA.hins_siteA_gen.
  all: first [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.ll_hp_noneA _ _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.lib_lawsA_full)
             |exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.ll_hp_someA _ _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.lib_lawsA_full)
             |exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverDispatchA.exit_kit_keep
             |OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame |OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.operation_cell].
Qed.

Section File.
Context {rc:runConstT}.
Variable old:Z.
Variables (resv:list (Z*Z)) (F:actxA) (FB:Z) (R:ExecF.footprint) (s:PStateA) (d:DS) (m:mem) (c:vmc).
Variables (LA LBL:list (AsanCtrl.aptr*Z*Z)) (er:word) (frame:list cell).
Variables (kind q:Z) (bs:list Z) (o:zobj).
Variables (ra t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) (FR:bvmap 5 word) (fc:bv 32).
#[local] Abbreviation G := (arm_ctxA F FB).
#[local] Abbreviation sp := (ac_s1 F).
#[local] Abbreviation n := (zlength bs).
#[local] Abbreviation rep := (DriverAstrInflatePushKeepSupportAU.pending old bs q).
#[local] Abbreviation LR := (DriverAstrInflatePushKeepSupportAU.filed old).
#[local] Abbreviation killD := (@DslZlibDS.z_killS PStateA AsanCtrl.aptr (ZArmsModelSA.ZKDA resv) (ZArmsModelSA.ZKIA resv) (ZArmsModelSA.ZKGA resv)).
Definition entry := MS (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0 s1 (wz (V_A F)) (wz kind) (wz q) (wz n)
  a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_dsl_hput) fc None m (seg_rom psegsAUS).
Definition post r s' R' ms' := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R R' /\
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.RuntimeInsertionA.hinsA_postA LR hp AI G d m LA sp frame kind o q n ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r s' R' ms'.
Theorem call (native:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv) : q<>old -> actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
 fpA F R -> MemInvAo rep hp AI G R d s m c LA LBL er -> ArmSpecSA.dinv d -> 0<zlength (d_prog d) ->
 rw_cells psegsAUS m sp frame -> sp+Z.of_nat (cells_size frame)=ac_sp F -> 0<q<2^64 -> 0<=n<2^64 ->
 ((kind=DslZlib.K_RAW /\ o=ZO_raw bs) \/ (kind=DslZlib.K_ZBUF /\ o=ZO_zbuf bs)) -> Forall (fun b=>0<=b<256) bs ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.kill_stmtSAU.LOCALE_OK_SAU m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv ->
 d_alloc_n d+GzCloseM.GZCLOSE_TICKS_S<2^31 -> bv_unsigned ra mod 2=0 -> frm0 fc ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (DslPrimD.dsl_hput DslZlib.Lz killD kind (Some o) n d) s post entry.
Proof.
 intros different ctx top fake fp inv di prog cells size ptr range kinds byte loc kit reserved ticks even f0.
 pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ctx fake)) as site. pose proof ctx as (align & _).
 unfold entry,post. unfold SAU_DS_FRAME in top.
 eapply (handle old resv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseDepthA.depth rep G R d s m c LA LBL er kind o q n sp frame);
   first [exact site|exact fp|exact inv|exact di|exact prog|exact cells|exact size|exact ptr|exact range|exact loc|exact kit|exact reserved|exact ticks|exact even|exact f0|idtac].
 - apply (laws resv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseDepthA.depth old);[exact different|exact ptr|exact kinds|apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInflatePushKeepTrackedKillAU.run resv native)].
 - change (sp<=ac_sp F-32);lia.
 - Z.div_mod_to_equations;lia.
 - change (ac_sp F-131072+49152+64<=sp);lia.
 - destruct kinds as [(-> & ->)|(-> & ->)];reflexivity.
 - destruct kinds as [(_ & ->)|(_ & ->)];discriminate.
 - destruct kinds as [(_ & ->)|(_ & ->)];intros bs' [E|E];inversion E;subst bs';exact byte.
Qed.
End File.
