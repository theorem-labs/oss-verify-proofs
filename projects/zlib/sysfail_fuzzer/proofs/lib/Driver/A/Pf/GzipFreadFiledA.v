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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA SASpFrame ArmStmtSA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzCallInstSA GzWriteSA LibRepFullA GzRepsCA ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AInstanceFSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require FrameOccA RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA ArmFrameEntSA LibRepA DriverRuntimeKitA GzRhinvCA LibLawsStateA LibRepAP LblNoDupA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipLocaleA GzArmCallSA GzipRestoreA.

Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.
Module B := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.
Module M := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.
Module Kit := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.DriverRuntimeKitA.
Module O := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameOccA.
Module Rt := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.
Module Law := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibLawsStateA.
Module Lib := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepAP.
Module Id := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LblNoDupA.
Module Zd := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdRepA.
Module Zi := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.ZiRepA.
Module Zt := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.
Module AF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmFrameEntSA.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
Local Notation gd := GzRepsCA.gz_defrepCA.
Local Notation gi := GzRepsCA.gz_infrepCA.
Local Notation rh := GzRhinvCA.gz_rhinvCA.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells Mem Frame Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA LibBlkMapA GzBoundS GzBoundS_proof GzRdOpsM GzRdOpsMF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzSlotUpdatesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzHeapWriteA GzipGetcCallerA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSRefileA.
Local Open Scope Z_scope.
Local Notation handle := (GzWriteSA.gz_ahandleA gd gi rh).
Local Notation filed := ShadowGzipHandle.store.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipBufferedRead GzCompRunCPf SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
Local Notation X d lib p g width := (fun a=>GzStateBlkA.gzfpA (LibBlkMapA.bmapA (d_blocks d) lib) p g a \/ GzReadP.in_buf AddrAS.d_sc_io width a).
Lemma byte_range g n : gz_ranges g -> Forall (fun a=>0<=a<256) (GzipBufferedRead.bytes g n).
Proof.
  intros ranges. assert (octets:gz_bytes_ok g) by (unfold gz_ranges in ranges;tauto).
  unfold gz_bytes_ok in octets. destruct octets as (_ & _ & _ & out).
  unfold GzipBufferedRead.bytes. destruct (gz_out g) as [[id data]|];[|constructor].
  apply GzCompRunCPf.Forall_firstn_c,GzCompRunCPf.Forall_skipn_c;exact out.
Qed.
Lemma bounded s g n : gz_ranges g -> 0<=n<=gz_have g -> GzBoundS.gz_runU s g ->
  GzBoundS.gz_runU s (GzipBufferedRead.consumed g n).
Proof.
  intros ranges available run. pose proof (proj1 (proj2 ranges)) as pos.
  assert (room:gz_posbound g) by (unfold gz_ranges in ranges;tauto). unfold gz_posbound,GZ_OFF_MAX in room.
  assert (offset:SysState.s64 (gz_pos g+n)=gz_pos g+n) by (apply GzRdOpsMF.s64_id;unfold gz_s64 in pos;lia).
  unfold GzBoundS.gz_runU,GzBoundS.gz_lowU,GzBoundS.gz_sum in *.
  change ((0<=gz_skip g /\ 0<=SysState.s64 (gz_pos g+n)+(gz_have g-n)) /\
    SysState.s64 (gz_pos g+n)+gz_skip g+(gz_have g-n)<=GzBoundS.GZ_STEP*(s+1)).
  rewrite offset;lia.
Qed.
Section File.
Context {rc:runConstT}.
Lemma restore F FB R d s m mm c la lib sv idx e p g g' D fc width :
  actx_okA F -> ac_sp F=ac_s1 F+SA_DS_FRAME -> B.ablk FB (FB+1024) -> length sv=13%nat ->
  fpA F R -> M.MemInvAo lr hp AI (arm_ctxA F FB) R d s m c la lib (wz (zt_errno (d_t d))) ->
  (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m -> dinv d -> d_pc d<=d_fe d -> d_alloc_n d+ARM_TICKS_MAX<2^31 ->
  ShadowGzipHandle.source d c idx e g p -> handle m d lib p g -> handle mm d lib p g' -> gz_mode g'=gz_mode g -> gz_blks g'=gz_blks g ->
  GzBoundS.gz_runU (d_steps d) g' -> 0<D<=ARM_STACK_A-SA_DS_FRAME ->
  0<=width<=32769 -> (exists b,rw_cells image mm AddrAS.d_sc_io [CB (Z.to_nat width) b]) ->
  GzHeapWriteA.call_post D (wz (ac_s1 F)) (wz RATP_A) (ac_L F) R (ac_lb F++la) lib (ac_fk (arm_ctxA F FB))
    (X d lib p g width) (ac_lo F) m s d mm lib fc (ac_ab F) R ->
  let filed':=filed idx (DslState.h_n e) g' d in
  fpA F R /\ MemInvAc lr hp AI (arm_ctxA F FB) R filed' s mm c /\ (exists lo mid,dframeA F FB lo mid sv mm) /\ dfkA FB mm /\
  presFA AI (arm_ctxA F FB) (winArmSA F FB) m mm /\ ArmKitPA.mfSA 0 d filed' /\ dinv filed' /\
  DslState.h_p (DslBytes.nthN idx (d_h filed') DslState.h_empty)=Some (ZO_gz g').
Proof.
  intros ok stack block len fp mem frame fake inv cursor room (pv & slot & n & kind & src & selected & ptr)
    (hand & members) (updated & members') mode ids bound fits range scratch post filed'.
  pose proof hand as ((pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & z1 & z2 & z3 & z4 & self & _) & _).
  rewrite <-selected in kind,src. pose proof mem as (_ & _ & wf & _ & _ & _ & library & _).
  pose proof (Law.LR_BLKS_lawA_ok Zd.srep_defA Zi.srep_infA Zt.trepA Zt.tfpA gd gi rh _ _ _ _ _ library) as [blocks _].
  pose proof (Law.LR_ZTINV_lawA_ok Zd.srep_defA Zi.srep_infA Zt.trepA Zt.tfpA gd gi rh _ _ _ _ _ library) as target.
  assert (errno:ZtInvU.ZT_ERRNO_RANGE d) by (unfold ZtInvU.ztinv in target;tauto).
  assert (exit:GzArmCallSA.zlift_exitA d d) by (destruct d;unfold GzArmCallSA.zlift_exitA;cbn;match goal with z:zt |- _=>destruct z;reflexivity end).
  assert (kept:GzCallA.gz_lkeepA d d lib lib) by (intros x a k _ _ h;eapply LibBlkMapA.bmapA_In;exact h).
  pose proof (vw_alloc_n _ wf) as alloc.
  pose proof (GzipRestoreA.restore F FB R R d d s s m mm c la lib lib idx g g' p D fc (X d lib p g width) 0 width sv
    ok stack block fp len frame fake mem inv slot kind src ptr self members
    (GzSlotUpdatesA.refile_facts d idx g g' inv slot src ids blocks) exit ltac:(unfold ARM_TICKS_MAX in room;lia) eq_refl errno mode bound updated kept
    (fun a inside=>inside) range scratch ltac:(lia) ltac:(lia) post) as (fp' & memory & frame' & fake' & changes & valid & valid0).
  assert (same:filed'=GzSlotUpdatesA.store d idx g') by (unfold filed',filed,GzSlotUpdatesA.store,ZliftSRefileA.gz_refile_h;rewrite selected;reflexivity).
  rewrite same. split;[exact fp'|]. split;[exact memory|]. split;[exact frame'|]. split;[exact fake'|]. split;[exact changes|].
  split;[eapply GzipRestoreA.model_frame;[exact exit|lia|exact cursor|lia]|]. split;[exact valid|].
  now rewrite (GzSlotUpdatesA.get_stored d idx g' inv slot).
Qed.
End File.
