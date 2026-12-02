(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec Frame MState Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzRdSFuel GzUngetcRunS GzipUngetcLookStatus ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA RTlsA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU ZliftSKitA AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipUngetcLookReturnAU GzipUngetcNativeFiledAU GzipUngetcLookActionAU
  DriverAstrUngetcServiceSiteAU GzipUngetcLookCallAU GzRdOpsNrLeafPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipBufferedUngetc GzipUngetcLookPush GzRdWBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRdOpsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipUngetcLookBufferedAU GzipUngetcLookPreparedAU GzipUngetcStoreAU GzipUngetcBufferedFiledAU GzipGetcInvokeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipUngetcLookRoom.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcInvokeAU.
Import ListNotations. Local Open Scope Z_scope.
Module Look := GzipUngetcLookActionAU.
Module File := GzipUngetcNativeFiledAU.
Module Service := DriverAstrUngetcServiceSiteAU.
Module Zone := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAUS.
Local Notation go := (Service.link Service.Look).
Local Notation ret := (wz SAU_A42_walk.SA42_RET_UNG).
Local Notation ticks := GzRdOpsP.GZUNGETC_TICKS_W.
Local Notation thread := (wz RATP_A).
Local Notation win F FB := (ac_fk (arm_ctxA F FB)).
Section Driver.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation raw := (fun F FB R d s m c (_:list word) (_:N) (_:DslState.handle zobj) g p ch s9 s10 =>
  File.returned F FB R d s m c p g ch s9 s10).
Definition remaining := Look.resumed_from resv
  (fun F FB R d s m c p g ch low s8 s9 s10 fc value sx Rx last=>
     Look.returned resv F FB R d s m c p g ch low s8 s9 s10 fc value sx Rx last /\ ~GzipUngetcLookStatus.stopped ch (snd (fst value)) /\ (gz_again (snd (fst value))<>0 \/ gz_skip (snd (fst value))<>0)) raw.

Lemma reaches : remaining -> Look.resumed_to resv raw.
Proof.
  intros rest F FB R d s m c sv idx e g p ch low s8 s9 s10 fc
    ok top block len fp memory frame fake inv cursor budget frm range src steps bounds absent file reserved kit
    active limit geo foot [v h] dx sx Rx last state observed.
  assert (cases:(GzipUngetcLookStatus.stopped ch h \/ GzipUngetcLookPush.ordinary ch h) \/
      (~GzipUngetcLookStatus.stopped ch h /\ ~GzipUngetcLookPush.ordinary ch h)).
  { destruct (GzipUngetcLookStatus.decide_stopped ch h),(GzipUngetcLookPush.decide ch h);tauto. }
  destruct cases as [cases|other].
  2: {
    eapply (rest F FB R d s m c sv idx e g p ch low s8 s9 s10 fc);try assumption;split;[exact state|].
    split;[exact (proj1 other)|]. cbn [fst snd]. destruct (Z.eq_dec (gz_again h) 0) as [clear|retry];[|now left].
    destruct (Z.eq_dec (gz_skip h) 0) as [zero|seek];[|now right]. exfalso.
    destruct state as (la & lib & libx & fcx & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 &
      fr & mm & physical & opened & parent & pin & hand & _).
    destruct observed as (gh & es & model & events & relation & _).
    pose proof (proj1 active) as mode. pose proof (proj1 (proj2 (proj1 hand)) mode) as (read & _).
    pose proof (GzipGetcInvokeAU.msgok m d lib p g hand) as msg.
    assert (system:GzCallInstSAU.gzc_sys_cellsA m (zt_sys (d_t d))) by (unfold File.M.MemInvAo in opened;tauto).
    pose proof (GzipUngetcLookRoom.quiet ch g (ZHooksS.gs0 d) v h gh (conj read msg) (proj2 (proj1 (proj2 active)))
      (SysCellsP.sys_cells_wf _ _ _ _ system) (proj2 (proj2 (proj2 active))) model (proj1 (proj1 (proj1 relation))) clear zero).
    tauto.
  }
  destruct state as (la & lib & libx & fcx & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 &
    fr & mm & -> & opened & parent & pin & hand & slots & outer & listed & maps & files & new).
  pose proof observed as (gh & es & model & events & relation & _).
  assert (mode:gz_mode h=GZ_READ) by exact (proj1 (proj1 (proj1 (proj1 relation)))).
  pose proof (proj1 outer) as (growth & checked & whole & _).
  assert (spword:bv_unsigned (wz(ac_s1 F))=ac_s1 F) by (apply unsigned_lit;lia).
  rewrite spword in whole.
  assert (below:stk image mm (ac_lo F) (ac_s1 F + -64)) by
    (apply (proj1 (stk_split image mm _ (ac_s1 F + -64) _ whole ltac:(pose proof (proj1 geo);lia)))).
  assert (foot1:GzRdOpsNrLeafPfAU.nrl_fpA Rx 64 (ac_s1 F)).
  { split;[eapply Zone.rng_fpk;[exact growth|exact (proj1 foot)|apply Zone.zapart_img;vm_compute;discriminate]
    |eapply Zone.rng_fpk;[exact growth|exact (proj2 foot)|apply Zone.zapart_atop;pose proof (proj1 geo);
      destruct (proj1 parent) as (_ & _ & _ & _ & _ & _ & _ & _ & floor & _);change (ATOP+4096<=ac_lo F) in floor;lia]]. }
  destruct (File.access _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p h (proj1 (proj1 src)) outer new) as (hblock & hfp & skip).
  destruct (File.status_fields mm dx libx p h mode new) as (err & again & size & er & ar & sz).
  replace (ret_pc go) with go by (apply bv_eq;vm_compute;reflexivity).
  destruct cases as [stop|ordinary].
  2: {
    pose proof ordinary as (nonnegative & clear & zero & space).
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD
      Rx _ ZHooksD.G0 (GzUngetcRunS.ug_rest (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL ch h) (GzipBufferedUngetc.result ch h) dx sx _ _).
    { intros;apply GzipUngetcLookPush.outcome;exact ordinary. }
    unfold GzipBufferedUngetc.result;rewrite (proj2 (Z.ltb_ge ch 0) nonnegative).
  eapply GzipUngetcLookBufferedAU.buffered;[lia|exact clear|exact zero|exact (proj1 (proj2 space))|exact (proj1 (proj1 src))|exact limit|exact checked|exact below|
    exact geo|exact foot1|exact hblock|exact hfp|exact skip|exact err|exact again|exact size|exact er|exact ar|exact sz|exact slots|].
    intros y1 y2 y3.
    pose proof outer as restored;pose proof new as live.
    pose proof (di_wf _ inv) as vm.
    assert (count0:0<=d_alloc_n d) by (pose proof (vw_alloc_n _ vm);lia).
    assert (steps_max:d_steps d<=65536) by (pose proof (vw_steps _ vm);pose proof (vw_budget _ vm);pose proof (vw_step_max _ vm);lia).
    destruct (GzipUngetcLookPreparedAU.restore resv Look.depth ticks ticks (ac_L F) R Rx m mm s sx d dx (ac_lb F++la) lib libx
      (win F FB) ret (wz(ac_s1 F)) fc fcx (ac_lo F) (ac_ab F) p g v h eq_refl
      ltac:(unfold Look.depth,ARM_STACK_A,SAU_DS_FRAME;lia) count0 ltac:(unfold ARM_TICKS_MAX in *;lia)
      ltac:(unfold ARM_TICKS_MAX,GzRdOpsP.GZUNGETC_TICKS_W in *;lia) steps_max bounds (proj2 (proj2 (proj2 active))) (proj1 active)
      space observed parent pin hand restored live) as (before & bounded & ownership & self & members & counter).
    assert (conditions:GzipGetcInvokeAU.conditions h).
    { apply GzipGetcInvokeAU.no_retry;[exact clear|pose proof (proj1 (proj2 space));lia]. }
    destruct (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) memory) as [plain _].
    destruct (GzipFreadInertAU.native_frame F FB R d s m c idx e g p ok top block fp plain inv src) as (_ & _ & _ & _ & _ & _ & apart & _).
    assert (heap_stack:ATOP<=ac_s1 F-64) by (pose proof ok as (_ & floor & deep & _ & _ & _ & _ & atop & _);unfold ARM_STACK_A,SAU_DS_FRAME in *;lia).
    eapply (GzipUngetcStoreAU.push resv Look.depth F FB Rx dx sx mm la libx h p ch low);
      try solve [eassumption|exact (proj1 src)|lia|pose proof ok as (_ & _ & _ & _ & _ & _ & _ & floor & _);pose proof (proj1 geo);lia].
    intros final i0 i1 i2 b1 b2 b3 b4 b5 b6 b7 i3 i4 i5 i6 now put.
    eapply (GzipUngetcBufferedFiledAU.returned resv Look.depth ticks ticks F FB R Rx m mm final s sx d dx c la lib libx fc fcx p g h ch);
      try eassumption;try exact (proj1 active);unfold Look.depth,ARM_STACK_A,SAU_DS_FRAME;lia.
  }
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD
    Rx _ ZHooksD.G0 (GzUngetcRunS.ug_rest (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL ch h) (-1,h) dx sx _ _).
  { intros;apply GzipUngetcLookStatus.stopped_return;exact stop. }
  eapply GzipUngetcLookReturnAU.reject;[exact range|exact stop|exact (proj1 (proj1 src))|exact limit|exact checked|exact below|
    exact geo|exact foot1|exact hblock|exact hfp|exact skip|exact err|exact again|exact size|exact er|exact ar|exact sz|exact slots|].
  intros b1 b2 b3;apply ExecF.evtF_done.
  exists la,lib,libx,mm,fcx,fr,ret,t0,t1,t2,b1,b2,b3,a4,a5,a6,a7,s8,t3,t4,t5,t6.
  split;[replace (ret_pc ret) with ret by (apply bv_eq;vm_compute;reflexivity);reflexivity|].
  split;[exact opened|]. split;[exact hand|]. split;[lia|]. split;[now rewrite mode,(proj1 active)|].
  exact (conj new (conj listed outer)).
Qed.

Theorem call : remaining -> Service.entry resv Service.Look.
Proof.
  intros rest F FB R d s m c sv idx e g p ch low t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 t3 t4 t5 t6 fr fc
    ok top block len fp memory frame fake inv cursor budget frm range src steps bounds file reserved kit absent active limit valid lower geo foot saved.
  eapply (File.run resv F FB R d s m c sv idx e g p ch s9 s10);try solve [eassumption|exact (proj1 active)].
  eapply (Look.call_to resv raw (reaches rest) F FB R d s m c sv idx e g p ch low
    t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 t3 t4 t5 t6 fr fc);eassumption.
Qed.
End Driver.
