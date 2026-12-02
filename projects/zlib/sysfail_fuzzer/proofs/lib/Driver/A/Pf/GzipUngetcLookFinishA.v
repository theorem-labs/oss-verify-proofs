(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec Frame MState Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRdOpsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipUngetcLookRoom GzRunFacts GzReadM GzRdSFuel GzUngetcRunS GzipUngetcLookStatus ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA ShadowA RTlsA SASpFrame ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA ZliftSKitA AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipUngetcLookReturnA GzipUngetcNativeFiledA GzipUngetcLookActionA
  GzipUngetcServiceSiteA GzipUngetcLookCallA GzRdOpsNrLeafPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzErrorCallA GzipUngetcLookStackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipBufferedUngetc GzipUngetcLookPush GzRdWBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRdOpsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipUngetcLookBufferedA GzipUngetcLookPreparedA GzipUngetcStoreA GzipUngetcBufferedFiledA GzipGetcInvokeA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetcInvokeA.
Import ListNotations. Local Open Scope Z_scope.
Module Look := GzipUngetcLookActionA.
Module File := GzipUngetcNativeFiledA.
Module Service := GzipUngetcServiceSiteA.
Module Zone := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAS.
Local Notation go := (Service.link Service.Look).
Local Notation ret := (wz SA_A42_walk.SA42_RET_UNG).
Local Notation ticks := GzRdOpsP.GZUNGETC_TICKS_W.
Local Notation thread := (wz RATP_A).
Local Notation win F FB := (ac_fk (arm_ctxA F FB)).
Section Driver.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation raw := (fun F FB R d s m c (_:list word) (_:N) (_:DslState.handle zobj) g p ch s9 s10 s11 =>
  File.returned F FB R d s m c p g ch s9 s10 s11).
Definition remaining := Look.resumed_from resv
  (fun F FB R d s m c p g ch low s8 s9 s10 s11 fc value sx Rx last=>
     Look.returned resv F FB R d s m c p g ch low s8 s9 s10 s11 fc value sx Rx last /\ ~GzipUngetcLookStatus.stopped ch (snd (fst value)) /\ (gz_again (snd (fst value))<>0 \/ gz_skip (snd (fst value))<>0)) raw.

Lemma reaches : remaining -> Look.resumed_to resv raw.
Proof.
  intros rest F FB R d s m c sv idx e g p ch low s8 s9 s10 s11 fc
    ok top block len fp memory frame fake inv cursor budget frm range src steps bounds absent file reserved kit
    active limit geo foot [v h] dx sx Rx last state observed.
  assert (cases:(GzipUngetcLookStatus.stopped ch h \/ GzipUngetcLookPush.ordinary ch h) \/
      (~GzipUngetcLookStatus.stopped ch h /\ ~GzipUngetcLookPush.ordinary ch h)).
  { destruct (GzipUngetcLookStatus.decide_stopped ch h),(GzipUngetcLookPush.decide ch h);tauto. }
  destruct cases as [cases|other].
  2: {
    eapply (rest F FB R d s m c sv idx e g p ch low s8 s9 s10 s11 fc);try assumption;split;[exact state|].
    split;[exact (proj1 other)|]. cbn [fst snd]. destruct (Z.eq_dec (gz_again h) 0) as [clear|retry];[|now left].
    destruct (Z.eq_dec (gz_skip h) 0) as [zero|seek];[|now right]. exfalso.
    destruct state as (la & lib & libx & fcx & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 &
      fr & mm & physical & opened & parent & pin & hand & _).
    destruct observed as (gh & es & model & events & relation & _).
    pose proof (proj1 active) as mode. pose proof (proj1 (proj2 (proj1 hand)) mode) as (read & _).
    pose proof (GzipGetcInvokeA.msgok m d lib p g hand) as msg.
    assert (system:GzCallInstSA.gzc_sys_cellsA m (zt_sys (d_t d))) by (unfold File.M.MemInvAo in opened;tauto).
    pose proof (GzipUngetcLookRoom.quiet ch g (ZHooksS.gs0 d) v h gh (conj read msg) (proj2 (proj1 (proj2 active)))
      (SysCellsP.sys_cells_wf _ _ _ _ system) (proj2 (proj2 (proj2 active))) model (proj1 (proj1 (proj1 relation))) clear zero).
    tauto.
  }
  destruct state as (la & lib & libx & fcx & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 &
    fr & mm & -> & opened & parent & pin & hand & slots & outer & listed & maps & files & new).
  pose proof observed as (gh & es & model & events & relation & _ & tick & fuel & schedule & config & count & fresh & survivors).
  assert (tick_range:d_alloc_n d<=d_alloc_n dx<=d_alloc_n d+4).
  { rewrite count,tick;unfold GzRunFacts.gz_tick_end. pose proof (vw_alloc_n _ (di_wf _ inv)) as initial.
    rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq;unfold ARM_TICKS_MAX in *;lia. }
  assert (mode:gz_mode h=GZ_READ) by exact (proj1 (proj1 (proj1 (proj1 relation)))).
  pose proof (proj1 outer) as (growth & checked & whole & _).
  assert (spword:bv_unsigned (wz(ac_s1 F))=ac_s1 F) by (apply unsigned_lit;lia).
  rewrite spword in whole.
  assert (below:stk image mm (ac_lo F) (ac_s1 F + -192)) by
    (apply (proj1 (stk_split image mm _ (ac_s1 F + -192) _ whole ltac:(pose proof (proj1 geo);lia)))).
  assert (foot1:GzRdOpsNrLeafPfA.nrl_fpA Rx 192 (ac_s1 F)).
  { split;[eapply Zone.rng_fpk;[exact growth|exact (proj1 foot)|apply Zone.zapart_img;vm_compute;discriminate]
    |eapply Zone.rng_fpk;[exact growth|exact (proj2 foot)|apply Zone.zapart_atop;pose proof (proj1 geo);
      destruct (proj1 parent) as (_ & _ & _ & _ & _ & _ & _ & _ & floor & _);change (ATOP+4096<=ac_lo F) in floor;lia]]. }
  destruct (File.access _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p h (proj1 (proj1 src)) outer new) as (hblock & hfp & skip).
  destruct (File.status_fields mm dx libx p h mode new) as (err & again & size & er & ar & sz).
  pose proof src as (pos & slot & number & kind & payload & selected & pointer).
  assert (point:DslState.h_p (DslBytes.nthN idx (d_h d) DslState.h_empty)=Some (ZO_gz g)) by (rewrite selected;exact payload).
  destruct (GzErrorCallA.handle_cells F FB R d s m c idx g p block memory inv (proj1 pos) slot point pointer) as (_ & _ & _ & _ & handle_floor & _).
  pose proof (proj1 parent) as (_ & _ & _ & _ & _ & _ & _ & _ & floor & _);change (ATOP+4096<=ac_lo F) in floor.
  assert (apart:p+248<=ac_s1 F-192) by (pose proof (proj1 geo);lia).
  assert (shadow:shbase_ok image mm) by (destruct (proj1 outer) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & runtime & _);exact (proj1 (proj1 runtime))).
  replace (ret_pc go) with go by (apply bv_eq;vm_compute;reflexivity).
  destruct cases as [stop|ordinary].
  2: {
    pose proof ordinary as (nonnegative & clear & zero & space).
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD
      Rx _ ZHooksD.G0 (GzUngetcRunS.ug_rest (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL ch h) (GzipBufferedUngetc.result ch h) dx sx _ _).
    { intros;apply GzipUngetcLookPush.outcome;exact ordinary. }
    unfold GzipBufferedUngetc.result;rewrite (proj2 (Z.ltb_ge ch 0) nonnegative).
  eapply GzipUngetcLookBufferedA.buffered;[lia|exact clear|exact zero|exact (proj1 (proj2 space))|exact (proj1 (proj1 src))|exact limit|exact apart|exact checked|exact below|
    exact geo|exact foot1|exact shadow|exact hblock|exact hfp|exact skip|exact err|exact again|exact size|exact er|exact ar|exact sz|exact slots|].
    intros here lower0 z2 edits writes mi stack cells2 spill2.
  pose proof (GzipUngetcLookStackA.restore resv Look.depth GzRdOpsP.GZUNGETC_TICKS_W (ac_L F) R Rx m mm here s sx d dx (ac_lb F++la) lib libx
    (ac_fk(arm_ctxA F FB)) ret (wz(ac_s1 F)) fc fcx (ac_lo F) (ac_ab F) p g h) as restore.
  rewrite spword in restore.
  destruct (restore ltac:(unfold Look.depth,ARM_STACK_A,SA_DS_FRAME;lia) ltac:(pose proof geo as (_ & _ & bound & _);lia)
    ltac:(pose proof (proj1 geo);lia) ltac:(pose proof (proj1 geo);lia) eq_refl parent pin hand outer new schedule config
    (proj1 tick_range) ltac:(unfold ARM_TICKS_MAX in budget;lia) edits writes mi stack) as [restored live].

    pose proof (di_wf _ inv) as vm.
    assert (count0:0<=d_alloc_n d) by (pose proof (vw_alloc_n _ vm);lia).
    assert (steps_max:d_steps d<=65536) by (pose proof (vw_steps _ vm);pose proof (vw_budget _ vm);pose proof (vw_step_max _ vm);lia).
    destruct (GzipUngetcLookPreparedA.restore resv Look.depth ticks ticks (ac_L F) R Rx m here s sx d dx (ac_lb F++la) lib libx
      (win F FB) ret (wz(ac_s1 F)) fc fcx (ac_lo F) (ac_ab F) p g v h eq_refl
      ltac:(unfold Look.depth,ARM_STACK_A,SA_DS_FRAME;lia) count0 ltac:(unfold ARM_TICKS_MAX in *;lia)
      ltac:(unfold ARM_TICKS_MAX,GzRdOpsP.GZUNGETC_TICKS_W in *;lia) steps_max bounds (proj2 (proj2 (proj2 active))) (proj1 active)
      space observed parent pin hand restored live) as (before & bounded & ownership & self & members & counter).
    assert (conditions:GzipGetcInvokeA.conditions h).
    { apply GzipGetcInvokeA.no_retry;[exact clear|pose proof (proj1 (proj2 space));lia]. }
    pose proof (proj1 (proj2 (proj1 live)) (proj1 space)) as (rh & wide_read & ui & wb & copy).
    assert (hinv:GzRdOpsKSA.rdo_hpreKA h).
    { split;[exact rh|]. split;[exact (GzRdWBridge.gz_rdW_of_oi h wide_read ui wb)|].
      split;[exact (GzipGetcInvokeA.msgok here dx libx p h live)|]. exact (conj copy (conj (proj1 conditions) (conj (proj2 conditions) bounded))). }
    assert (all_heap:GzStateBlkA.gz_in_heapA (LibBlkMapA.bmapA (d_blocks dx) libx) h ((ac_lb F++la)++libx)).
    { destruct (proj2 live) as (ids & all & separate);split;[exact ids|];split;[|exact separate].
      intros b member;destruct (all b member) as (k & at_k & in_lib);exists k;split;[exact at_k|apply in_or_app;now right]. }
    pose proof (GzipUngetcStoreA.push resv Look.depth (ac_L F) Rx here sx dx (ac_lb F++la) libx
      (win F FB) (ac_lo F) (ac_ab F) h ch p lower0 ret (wz(ac_s1 F)) (wz(ac_gp F)) thread (wz(ac_sp F)) (wz(ac_s1 F))
      (wz FB) (wz(shadow_of FB)) (wz(V_A F)) (wz(FB+224)) (wz p) (wz ch) s8 s9 s10 s11 go t0 t1 t2 (wz ch) (wz 0) (wz 0) z2 a3 (wz(p+120)) a5 a6 a7
      (wz(p+112)) (wz(p+72)) (wz(Z.shiftr p 3+SHB+9)) (wz ch) s8 (wz(Z.shiftr p 3+SHB+14)) s10 s11 t3 t4 t5 fr fcx
      ltac:(unfold Look.depth,ARM_STACK_A,SA_DS_FRAME;lia) (proj1 (proj1 src)) ltac:(lia) before (proj1 (proj1 live)) all_heap hinv space
      ltac:(rewrite spword;exact cells2) ltac:(rewrite spword;exact spill2)) as run.
    rewrite spword in run;unfold GzipBufferedUngetc.result in run;rewrite (proj2 (Z.ltb_ge ch 0) nonnegative) in run.
    eapply ExecF.evtF_mono;[exact run|].
    intros result (i0 & i1 & i2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & i3 & i4 & i5 & i6 & final & -> & put & _ & now & _).
    eapply (GzipUngetcBufferedFiledA.returned resv Look.depth ticks ticks F FB R Rx m here final s sx d dx c la lib libx fc fcx p g h ch);
      try eassumption;try exact (proj1 active);unfold Look.depth,ARM_STACK_A,SA_DS_FRAME;lia.
  }
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD
    Rx _ ZHooksD.G0 (GzUngetcRunS.ug_rest (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL ch h) (-1,h) dx sx _ _).
  { intros;apply GzipUngetcLookStatus.stopped_return;exact stop. }
  eapply GzipUngetcLookReturnA.reject;[exact range|exact stop|exact (proj1 (proj1 src))|exact limit|exact apart|exact checked|exact below|
    exact geo|exact foot1|exact shadow|exact hblock|exact hfp|exact skip|exact err|exact again|exact size|exact er|exact ar|exact sz|exact slots|].
  intros final b1 b2 b4 u6 edits writes mi stack. apply ExecF.evtF_done.
  pose proof (GzipUngetcLookStackA.restore resv Look.depth GzRdOpsP.GZUNGETC_TICKS_W (ac_L F) R Rx m mm final s sx d dx (ac_lb F++la) lib libx
    (ac_fk(arm_ctxA F FB)) ret (wz(ac_s1 F)) fc fcx (ac_lo F) (ac_ab F) p g h) as restore.
  rewrite spword in restore.
  destruct (restore ltac:(unfold Look.depth,ARM_STACK_A,SA_DS_FRAME;lia) ltac:(pose proof geo as (_ & _ & bound & _);lia)
    ltac:(pose proof (proj1 geo);lia) ltac:(pose proof (proj1 geo);lia) eq_refl parent pin hand outer new schedule config
    (proj1 tick_range) ltac:(unfold ARM_TICKS_MAX in budget;lia) edits writes mi stack) as [restored live].
  exists la,lib,libx,final,fcx,fr,ret,t0,t1,t2,b1,b2,a3,b4,a5,a6,a7,s8,t3,t4,t5,u6.
  split;[replace (ret_pc ret) with ret by (apply bv_eq;vm_compute;reflexivity);reflexivity|].
  split;[exact opened|]. split;[exact hand|]. split;[lia|]. split;[now rewrite mode,(proj1 active)|].
  exact (conj live (conj listed restored)).
Qed.

Theorem call : remaining -> Service.entry resv Service.Look.
Proof.
  intros rest F FB R d s m c sv idx e g p ch low t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc
    ok top block len fp memory frame fake inv cursor budget frm range src steps bounds file absent reserved kit active limit valid lower geo foot saved spill.
  eapply (File.run resv F FB R d s m c sv idx e g p ch s9 s10 s11);try solve [eassumption|exact (proj1 active)].
  eapply (Look.call_to resv raw (reaches rest) F FB R d s m c sv idx e g p ch low
    t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc);eassumption.
Qed.
End Driver.
