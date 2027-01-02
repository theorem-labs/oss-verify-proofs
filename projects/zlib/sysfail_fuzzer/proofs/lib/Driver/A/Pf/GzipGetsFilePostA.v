(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Cells Walk Frame FP SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS
  GzipReadSmallCopyModel GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA DinvKeepDA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ArmStmtSA SASpFrame RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzWriteSA GzRepsCA LibRepFullA
  GzCallA GzCallInstSA GzDpostSeqA GzDpostMonoA ZliftSRefileA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA LibRepA DriverDispatchA DriverRuntimeKitA GzRhinvCA LibLawsStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A43_proof GzipGetcIdleA GzipReadBufferPostA GzipReadFileFrameA
  GzipReadFileStartFrameA GzHeapWriteA GzipRestoreA GzSlotUpdatesA
  GzArmCallSA.
Import ListNotations.
Local Open Scope Z_scope.
Module Op := SA_A43_proof.
Module C := GzCallInstSA.
Module Kit := DriverRuntimeKitA.
Module Opened := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.
Module Target := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.
Module Inflater := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.ZiRepA.
Module Deflater := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdRepA.
Local Notation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AInstanceFSA.AI_SA.
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Local Notation thread := (wz RATP_A).
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation count bs := (Z.of_nat (length bs)).
Local Notation state := GzipReadFileFrameA.state.
Local Notation fetched := GzipReadSmallCopyModel.fetched.
Local Notation pre := GzipReadFileStartFrameA.pre.
Local Notation post := GzipGetcIdleA.native_post.
Local Notation X d lib p g n := (fun a=>GzStateBlkA.gzfpA (LibBlkMapA.bmapA (d_blocks d) lib) p g a \/ GzReadP.in_buf io n a).

Lemma fetch_fields g bo oo r bytes :
  let h:=fetched g bo oo r bytes in gz_out g=Some (bo,oo) ->
  gz_self h=gz_self g /\ gz_blks h=gz_blks g /\ gz_mode h=gz_mode g /\
  gz_pos h=gz_pos g /\ gz_skip h=gz_skip g /\ gz_have h=count bytes.
Proof.
  intros h out. unfold h,fetched,GzipReadSmallCopyModel.stored.
  destruct (r<?0),(r=?0);repeat split;try reflexivity;
  unfold gz_blks;cbn;now rewrite out.
Qed.

Lemma entry_bound d0 d i g :
  Op.room43 d0 0 d -> (i<16)%N -> h_p (nthN i (d_h d0) h_empty)=Some (ZO_gz g) ->
  1<=d_steps d /\ GzBoundS.gz_runU (d_steps d-1) g.
Proof.
  intros (_ & [positive bounded] & effect & _) index selected.
  rewrite (ArmKitPA.mf_stepsA _ _ _ effect). exact (conj positive (bounded i g index selected)).
Qed.

Section Filing.
Context {rc:runConstT}.
Lemma join_at D L R lb lib fk sp tp X lo fc B m0 m1 m2 s d1 d2 :
  post D sp tp L R lb lib fk X lo m0 s d1 m1 lib fc B R ->
  post D sp tp L R lb lib fk X lo m1 s d2 m2 lib fc B R ->
  post D sp tp L R lb lib fk X lo m0 s d2 m2 lib fc B R.
Proof.
  intros first second. eapply GzDpostMonoA.gz_call_post_monoA;[apply C.gzc_apres_monoA| |].
  - eapply GzDpostSeqA.gz_call_post_transA;[apply C.gzc_apres_transA|apply C.gzc_apres_monoA|apply C.gzc_apres_listA|exact first|exact second].
  - intros a [hit|hit];exact hit.
Qed.

 
Lemma file_frame_errno resv D T F FB R d0 d s m m1 final c la lib er sv i e g p n fc
    ra next errno gx :
  let top:=ac_s1 F in let sp:=wz top in let lo:=ac_lo F in let lb:=ac_lb F++la in let fk:=ac_fk (arm_ctxA F FB) in
  let dx:=state d next errno in let dy:=Op.hs43 dx i gx (h_n e) in
  4528<=D<=ARM_STACK_A-SA_DS_FRAME -> Op.ctx43 resv F FB sv -> Op.st43c lr hp AI F FB R d s m c sv ->
  Op.room43 d0 0 d -> Op.hslot43 d c i e p -> h_kind e=K_GZ -> h_p e=Some (ZO_gz g) -> 0<=n<=32768 ->
  -2^31<=errno<2^31 ->
  (exists m0,Kit.kit m0 /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 m) -> frm0 fc ->
  Opened.MemInvAo lr hp AI (arm_ctxA F FB) R d s m c la lib er -> handle m d lib p g ->
  pre resv D T (ac_L F) R m1 s d lb lib fk ra sp thread fc lo (ac_ab F) ->
  munch [(top-176,top)] m m1 -> wmono psegsAS m m1 ->
  post D sp thread (ac_L F) R lb lib fk (X d lib p g n) lo m1 s dx final lib fc (ac_ab F) R ->
  gz_blks gx=gz_blks g -> gz_mode gx=gz_mode g -> GzBoundS.gz_runU (d_steps dx) gx -> handle final dx lib p gx ->
  (exists b,rw_cells psegsAS final io [CB 32769 b]) ->
  Op.st43c lr hp AI F FB R dy s final c sv /\ Op.room43 d0 0 dy /\ Op.gzslot43 dy c i gx p /\
  presFA AI (arm_ctxA F FB) (winArmSA F FB) m final.
Proof.
  intros top sp lo lb fk dx dy depth (ok & align & block & length_sv & _) (fp & _ & frame & fake)
    (room & prior & effect & inv) (positive & idx & selected & _ & ptr) kind payload size final_errno
    (m0 & runtime & previous) frm opened hand entry saved wm1 last ids mode bound updated entire.
  pose proof ok as (_ & floor & roomstack & loB & B47 & _).
  assert (lit:bv_unsigned sp=top).
  { unfold sp,top. apply wa_unsigned. pose proof (@ATOP_lo rc). unfold ATOP_MIN,ARM_STACK_A,SA_DS_FRAME in *;lia. }
  assert (rt:Kit.kit m).
  { eapply (DriverDispatchA.exit_kit_keep _ _ m0 m runtime previous).
    unfold Opened.MemInvAo in opened;tauto. }
  assert (old_errno:er=wz (zt_errno (d_t d))) by (unfold Opened.MemInvAo in opened;tauto).
  subst er.
  pose proof (GzHeapWriteA.make_pre F FB R d s m c la lib _ top D ok align fp opened inv ltac:(lia)
    ltac:(unfold top;lia) (Z.le_refl top)) as weak0.
  destruct entry as [(heap1 & _ & _ & _ & _ & sys1 & _ & _ & _ & valid1 & _) extra1].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys1) as (_ & stack1 & _).
  assert (writes1:munch [(io,io+n);(bv_unsigned sp-176,bv_unsigned sp);(p,p+4);(p+8,p+24)] m m1).
  { rewrite lit. eapply munch_weaken;[|exact saved]. intros a away;cbn [outside] in *;tauto. }
  pose proof (GzipReadBufferPostA.for_call D (ac_L F) R m m1 s d lb lib fk sp fc lo (ac_ab F) p g n 176
    ltac:(lia) ltac:(lia) B47 weak0 (proj2 rt) frm (di_ids _ inv) hand writes1 wm1 valid1 stack1) as first.
  pose proof (join_at D (ac_L F) R lb lib fk sp thread (X d lib p g n) lo fc (ac_ab F) m m1 final s d dx first last) as both.
  pose proof (GzipGetcIdleA.basic_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ both) as post0.
  destruct hand as [hand members]. pose proof hand as ((? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & own & _) & _).
  pose proof opened as (_ & _ & wf & _ & _ & _ & library & _).
  pose proof (LibLawsStateA.LR_BLKS_lawA_ok Deflater.srep_defA Inflater.srep_infA Target.trepA Target.tfpA
    GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA _ _ _ _ _ library) as [blocks _].
  assert (ze:GzArmCallSA.zlift_exitA d dx) by (destruct d;reflexivity).
  assert (erange:ZtInvU.ZT_ERRNO_RANGE dx).
  { exact final_errno. }
  assert (alloc:0<=d_alloc_n dx<2^31).
  { change (0<=d_alloc_n d<2^31). pose proof (vw_alloc_n _ wf). pose proof (ArmKitPA.mf_alloc_nA _ _ _ effect).
    destruct room as ((_ & limit & _) & _);unfold ARM_TICKS_MAX in limit;lia. }
  assert (kept:GzCallA.gz_lkeepA d dx lib lib) by (intros label pair member _ _ addr;eapply LibBlkMapA.bmapA_In;exact addr).
  rewrite <-selected in payload,kind.
  pose proof (GzipRestoreA.restore F FB R R d dx s s m final c la lib lib i g gx p D fc
    (X d lib p g n) 0 32769 sv ok align block fp length_sv frame fake opened inv idx kind payload ptr own members
    (GzSlotUpdatesA.refile_facts d i g gx inv idx payload ids blocks) ze alloc eq_refl erange mode
    bound (proj1 updated) kept ltac:(intros a [addr|hit];[now left|right;unfold GzReadP.in_buf in hit;lia])
    ltac:(lia) entire ltac:(lia) ltac:(lia) post0) as (fp' & memory & frame' & fake' & preserved & filed_inv & state_inv).
  assert (same:Op.hs43 dx i gx (h_n e)=GzSlotUpdatesA.store dx i gx).
  { unfold Op.hs43,GzSlotUpdatesA.store,ZliftSRefileA.gz_refile_h. change (d_h dx) with (d_h d);now rewrite selected. }
  unfold dy;rewrite same. split;[exact (conj fp' (conj memory (conj frame' fake')))|].
  split.
  - assert (next_frame:ArmKitPA.mfSA 0 d (GzSlotUpdatesA.store dx i gx)).
    { eapply GzipRestoreA.model_frame;[exact ze|change (d_alloc_n d<=d_alloc_n d<=d_alloc_n d+0);lia|exact (DinvKeepDA.dinv_pcA _ inv)|lia]. }
    exact (conj room (conj prior (conj (ArmKitPA.mf_transA 0 0 _ _ _ effect next_frame ltac:(lia) ltac:(lia)) filed_inv))).
  - split;[|exact preserved]. split;[exact positive|]. split;[exact idx|]. split;[|exact ptr].
    rewrite GzSlotUpdatesA.get_stored by assumption;reflexivity.
Qed.
End Filing.
