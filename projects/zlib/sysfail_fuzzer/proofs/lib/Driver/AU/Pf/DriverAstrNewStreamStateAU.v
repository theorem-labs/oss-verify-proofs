(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr Frame RunConst Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA VmCells DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslBytes.
Import -(notations) DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA SAUSpFrame StdioFilesA StackA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AFpZone AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_sitesA A_zallocA A_zsiteSAU NewGlobalKeepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA ArmFrameKitSA LocalCursorA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require hgetN_siteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
#[local] Abbreviation LR := DriverAstrRepAU.rep.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation AI := AInstanceFSAU.AI_SA.
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Section State.
Context {rc : runConstT}.
Variables (F : actxA) (d : DS) (s s' : PStateA) (R R' : ExecF.footprint) (m m' : mem) (c : vmc).
Variables (LA LBL : list (AsanCtrl.aptr*Z*Z)) (er : word) (sp : Z).
Hypotheses (site : actx_siteA F) (inv : MemInvAo LR HP AI F R d s m c LA LBL er)
  (grown : ITreeAU2.fp_le R R') (hull : vhull_okA R' m' (V_A F))
  (common : A_sitesA.zsite_commonA AI F s s' d LA LBL sp m m' er).
Lemma close (rep : mem -> DS -> list Z -> list (AsanCtrl.aptr*Z*Z) -> list (AsanCtrl.aptr*Z*Z) -> Prop) (d' : DS) c' LA' :
  VAT psegsAUS m' (V_A F) c' -> vm_rel HP (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' ->
  arena_chain psegsAUS m' (mv_arena c') (d_arena d') LA' -> scratch_okA m' d' LA' ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI (ac_L F) R' (psa_m s') (LBa F LA' LBL) m' -> rep m' d' (pws c') LA' LBL ->
  (aef_cells psegsAUS PAEF_BLOCK PAEF_EXT m' d -> aef_cells psegsAUS PAEF_BLOCK PAEF_EXT m' d') ->
  d_t d'=d_t d -> d_h d'=d_h d -> d_steps d'=d_steps d -> d_prog d'=d_prog d -> d_cfg d'=d_cfg d ->
  MemInvAo rep HP AI F R' d' s' m' c' LA' LBL er.
Proof.
  intros vat rel wf arena scratch heap lib effect tab handles steps prog cfg.
  pose proof inv as (_ & _ & _ & _ & _ & oldheap & _ & _ & _ & _ & _ & cap1 & cap2 & cap3 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & penv & errno & sys & buf & gz).
  destruct common as (mi & stk0 & err & aux & stdout & ef & so & pay & config & ptr & rt & sh & shw & vsh & global & frames & pres & kept).
  pose proof (NewGlobalKeepA.process F R s LA LBL sp m m' site kept R' (ac_L F) (psa_m s') (LBa F LA' LBL) oldheap heap grown penv) as penv'.
  destruct (NewGlobalKeepA.driver F LA LBL sp m m' site kept _ sys buf) as (sys' & buf').
  unfold MemInvAo. rewrite prog,cfg,tab,handles,steps. repeat first [assumption|exact (effect ef)|split;[assumption|]|split;[exact (effect ef)|]].
Qed.
Lemma refused : VAT psegsAUS m' (V_A F) c -> arena_chain psegsAUS m' (mv_arena c) (d_arena d) LA ->
  scratch_okA m' d LA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI (ac_L F) R' (psa_m s') (LBa F LA LBL) m' -> LR m' d (pws c) LA LBL ->
  MemInvAo LR HP AI F R' d s' m' c LA LBL er.
Proof.
  intros. pose proof inv as (_ & rel & wf & _). eapply close;first [assumption|reflexivity|tauto].
Qed.
Lemma granted p A : let d' := A_zsiteSAU.zgrantA d p 128 in let c' := VmCells.set_arena c A (mv_live c+128) in
  VAT psegsAUS m' (V_A F) c' -> vm_rel HP (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' ->
  arena_chain psegsAUS m' A (d_arena d') ((p,A,128)::LA) -> scratch_okA m' d' ((p,A,128)::LA) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI (ac_L F) R' (psa_m s') (LBa F ((p,A,128)::LA) LBL) m' -> LR m' d (pws c) LA LBL ->
  exists HA, DriverAstrStreamLawsAU.fixed HA m' d (pws c) LA LBL /\
    MemInvAo (DriverAstrStreamLawsAU.fixed HA) HP AI F R' d' s' m' c' ((p,A,128)::LA) LBL er.
Proof.
  cbv zeta. intros vat rel wf arena scratch heap [(HA & lib) buffer]. exists HA. split;[exact (conj lib buffer)|]. apply close; first [assumption|reflexivity|solve [intro H;exact H]|idtac].
  eapply (DriverAstrStreamLawsAU.fixed_arena HA);[reflexivity|reflexivity|reflexivity|reflexivity|exact (conj lib buffer)].
Qed.
End State.
