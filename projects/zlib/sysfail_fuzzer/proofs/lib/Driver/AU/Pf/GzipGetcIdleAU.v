(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ShadowGzipHandle.
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA SAUSpFrame ArmStmtSAU RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzWriteSAU LibRepFullA GzRepsCAU ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameOccA RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA ArmFrameEntSA LibRepA DriverRuntimeKitA GzRhinvCAU LibLawsStateA LibRepAP LblNoDupA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLocaleAU GzArmCallSAU GzipRestoreAU.

Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module B := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module M := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module Kit := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.
Module O := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.
Module Rt := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.
Module Law := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibLawsStateA.
Module Lib := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.
Module Id := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LblNoDupA.
Module Zd := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.
Module Zi := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.
Module Zt := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.
Module AF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameEntSA.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation rh := GzRhinvCAU.gz_rhinvCA.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells Mem Frame Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA LibBlkMapA GzBoundS GzBoundS_proof GzRdOpsM GzRdOpsMF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzSlotUpdatesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzHeapWriteAU GzipGetcCallerAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSRefileA.
Local Open Scope Z_scope.
Local Notation handle := (GzWriteSAU.gz_ahandleAU gd gi rh).
Local Notation filed := ShadowGzipHandle.store.
Lemma bounded s g : gz_ranges g -> 0<gz_have g -> GzBoundS.gz_runU s g -> GzBoundS.gz_runU s (GzRdOpsM.gz_take1 g).
Proof.
  intros ranges have initial. pose proof (GzRdOpsMF.take1_pos g ranges have) as pos.
  unfold GzBoundS.gz_runU,GzBoundS.gz_lowU,GzBoundS.gz_sum in *. rewrite pos.
  change (gz_skip (GzRdOpsM.gz_take1 g)) with (gz_skip g). change (gz_have (GzRdOpsM.gz_take1 g)) with (gz_have g-1). lia.
Qed.
Section File.
Context {rc:runConstT}.
Definition native_post := @GzCallAU.gz_call_postA rc image (H.AHEAP AI) (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
  C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA.
Lemma basic_post D sp tp L R lb lib fk X lo m s d mm lib' fc bound R' :
  native_post D sp tp L R lb lib fk X lo m s d mm lib' fc bound R' ->
  GzHeapWriteAU.call_post D sp tp L R lb lib fk X lo m s d mm lib' fc bound R'.
Proof.
  intros [(h0 & h1 & h2 & h3 & h4 & h5 & h6 & h7 & h8 & h9 & h10 & runtime & rest) ext].
  split;[|exact ext]. do 11 (split;[assumption|]). split;[exact runtime|exact rest].
Qed.
Lemma restore F FB R d s m mm c la lib sv idx e p g g' D fc :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> B.ablk FB (FB+1024) -> length sv=13%nat ->
  fpA F R -> M.MemInvAo lr hp AI (arm_ctxA F FB) R d s m c la lib (wz (zt_errno (d_t d))) ->
  (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m -> dinv d -> d_pc d<=d_fe d -> d_alloc_n d+ARM_TICKS_MAX<2^31 ->
  ShadowGzipHandle.source d c idx e g p -> handle m d lib p g -> handle mm d lib p g' -> gz_mode g'=gz_mode g -> gz_blks g'=gz_blks g ->
  GzBoundS.gz_runU (d_steps d) g' -> 0<D<=ARM_STACK_A-SAU_DS_FRAME ->
  GzHeapWriteAU.call_post D (wz (ac_s1 F)) (wz RATP_A) (ac_L F) R (ac_lb F++la) lib (ac_fk (arm_ctxA F FB))
    (fun a=>p<=a<p+24) (ac_lo F) m s d mm lib fc (ac_ab F) R ->
  let filed':=filed idx (DslState.h_n e) g' d in
  fpA F R /\ MemInvAc lr hp AI (arm_ctxA F FB) R filed' s mm c /\ (exists lo mid,dframeA F FB lo mid sv mm) /\ dfkA FB mm /\
  presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mm /\ ArmKitPA.mfSA 0 d filed' /\ dinv filed' /\
  DslState.h_p (DslBytes.nthN idx (d_h filed') DslState.h_empty)=Some (ZO_gz g').
Proof.
  intros ok stack block len fp mem frame fake inv cursor room (pv & slot & n & kind & src & selected & ptr)
    (hand & members) (updated & members') mode ids bound fits post filed'.
  pose proof hand as ((pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & z1 & z2 & z3 & z4 & self & _) & _).
  rewrite <-selected in kind,src. pose proof mem as (_ & _ & wf & _ & _ & _ & library & _).
  pose proof (Law.LR_BLKS_lawA_ok Zd.srep_defA Zi.srep_infA Zt.trepA Zt.tfpA gd gi rh _ _ _ _ _ library) as [blocks _].
  pose proof (Law.LR_ZTINV_lawA_ok Zd.srep_defA Zi.srep_infA Zt.trepA Zt.tfpA gd gi rh _ _ _ _ _ library) as target.
  assert (errno:ZtInvU.ZT_ERRNO_RANGE d) by (unfold ZtInvU.ztinv in target;tauto).
  assert (exit:GzArmCallSAU.zlift_exitA d d) by (destruct d;unfold GzArmCallSAU.zlift_exitA;cbn;match goal with z:zt |- _=>destruct z;reflexivity end).
  assert (kept:GzCallAU.gz_lkeepA d d lib lib) by (intros x a k _ _ h;eapply LibBlkMapA.bmapA_In;exact h).
  assert (scratch:exists b,rw_cells image mm AddrAUS.d_sc_io [CB 0 b]).
  { exists []. split;[split;[cbn;tauto|apply bytes_at_nil;lia]|]. unfold wr_at;split;[lia|]. split;[cbn;lia|intros j hj;cbn in hj;lia]. }
  pose proof (vw_alloc_n _ wf) as alloc.
  pose proof (GzipRestoreAU.restore F FB R R d d s s m mm c la lib lib idx g g' p D fc (fun a=>p<=a<p+24) 0 0 sv
    ok stack block fp len frame fake mem inv slot kind src ptr self members
    (GzSlotUpdatesA.refile_facts d idx g g' inv slot src ids blocks) exit ltac:(unfold ARM_TICKS_MAX in room;lia) eq_refl errno mode bound updated kept
    ltac:(intros a inside;change (p<=a<p+24) in inside;left;left;change (p<=a<p+248);lia) ltac:(lia) scratch ltac:(lia) ltac:(lia) post) as (fp' & memory & frame' & fake' & changes & valid & valid0).
  assert (same:filed'=GzSlotUpdatesA.store d idx g') by (unfold filed',filed,GzSlotUpdatesA.store,ZliftSRefileA.gz_refile_h;rewrite selected;reflexivity).
  rewrite same. split;[exact fp'|]. split;[exact memory|]. split;[exact frame'|]. split;[exact fake'|]. split;[exact changes|].
  split;[eapply GzipRestoreAU.model_frame;[exact exit|lia|exact cursor|lia]|]. split;[exact valid|].
  now rewrite (GzSlotUpdatesA.get_stored d idx g' inv slot).
Qed.
End File.
