(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFetchLayoutA GzipFetchIndexedA GzipUngetcLayoutInvokeA.
 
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipUngetcLookFinishA GzipUngetcNestedSkipA GzipUngetcNestedFrameA GzipUngetcLookBranchA GzipGetsNativeFetchA GzipUngetcSeekActionA SA_A37_proof GzipGetcCallerA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftTblA GzCallInstSA.
Module Nested := GzipUngetcNestedSkipA.
Module Seek := GzipUngetcSeekActionA.
Local Opaque GzReadM.GZ_RD_FUEL GzRdSFuel.GZ_RD_SFUEL.
Section Driver.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation raw := (fun F FB R d s m c (_:list word) (_:N) (_:DslState.handle zobj) g p ch s9 s10 s11 =>
  File.returned F FB R d s m c p g ch s9 s10 s11).
Definition remaining := Look.resumed_from resv
  (fun F FB R d s m c p g ch low s8 s9 s10 s11 fc value sx Rx last=>
     Look.returned resv F FB R d s m c p g ch low s8 s9 s10 s11 fc value sx Rx last /\ ~GzipUngetcLookStatus.stopped ch (snd (fst value)) /\ gz_again (snd (fst value))<>0) raw.

Lemma reaches : GzipFetchIndexedA.specification resv Seek.child -> remaining -> GzipUngetcLookFinishA.remaining resv.
Proof.
  intros native retry F FB R d s m c sv idx e g p ch low s8 s9 s10 s11 fc
    ok top block len fp memory frame fake inv cursor budget frm range src steps bounds absent file reserved kit
    active limit geo foot [v h] dx sx Rx last (state & running & pending) observed.
  cbn [fst snd] in running,pending. destruct (Z.eq_dec (gz_again h) 0) as [clear|diagnostic].
  2:{ eapply (retry F FB R d s m c sv idx e g p ch low s8 s9 s10 s11 fc);try eassumption;exact (conj state (conj running diagnostic)). }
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
  pose proof (proj1 (proj2 (proj1 hand)) (proj1 active)) as (read & _).
  assert (system:GzCallInstSA.gzc_sys_cellsA m (zt_sys (d_t d))) by (unfold File.M.MemInvAo in opened;tauto).
  pose proof (di_wf _ inv) as vm. pose proof (vw_alloc_n _ vm) as count0. pose proof (vw_steps _ vm);pose proof (vw_budget _ vm);pose proof (vw_step_max _ vm).
  destruct (GzipUngetcLookPreparedA.active resv Look.depth ticks 0 (ac_L F) R Rx m mm s sx d dx (ac_lb F++la) lib libx
    (win F FB) ret (wz(ac_s1 F)) fc fcx (ac_lo F) (ac_ab F) p g v h ch eq_refl ltac:(unfold Look.depth,ARM_STACK_A,SA_DS_FRAME;lia)
    ltac:(lia) ltac:(unfold ARM_TICKS_MAX in *;lia) ltac:(unfold ARM_TICKS_MAX,GzRdOpsP.GZUNGETC_TICKS_W in *;lia) ltac:(lia) bounds
    (proj2 (proj2 (proj2 active))) (proj1 (proj2 (proj2 active))) (proj1 active) (proj1 (proj2 active)) (SysCellsP.sys_cells_wf _ _ _ _ system)
    running observed parent pin hand outer new listed) as (history & before & pinned & bounded & space & conditions & position & kept_skip & samefuel & spent).
  destruct (Service.read_fields F FB R d s m c idx e g p memory inv src (proj1 active))
    as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & amount).
  assert (positive:0<gz_skip h<2^63) by (rewrite <-kept_skip in amount;destruct pending;lia).
  destruct (GzipGetcCallerA.ready resv F FB R d s m c la lib ret fc Seek.depth 0 ok top fp opened inv
    ltac:(unfold Seek.depth,ARM_STACK_A,SA_DS_FRAME;lia) ltac:(unfold ARM_TICKS_MAX in *;lia) frm eq_refl reserved kit) as [initial _].
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZliftTblA.zliftS_eqrunA with (m1:=GzUngetcRunS.ug_after_ac (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL ch h).
  { symmetry;apply GzipUngetcLookRoom.seek_rest;[exact (proj1 (proj2 space))|exact clear]. }
  rewrite <-samefuel. apply SA_A37_proof.implMDA_prefix37.
  eapply GzipUngetcLookBranchA.child with (h:=h);try solve [eassumption|exact (proj1 (proj2 space))|exact (proj1 (proj1 src))|lia].
  - intros _ amount0 here low1 b2 edits writes mi short cells2 error sh.
    lazymatch type of cells2 with Step.rw_cells _ _ _ ?words =>
      pose proof (GzipUngetcNestedFrameA.header resv Look.depth ticks 0 R m s d (ac_lb F++la) lib (win F FB) (ac_L F) ret (wz(ac_s1 F)) thread fc (ac_lo F) (ac_ab F) p g Rx mm sx dx libx h fcx here words) as restore end.
    cbv zeta in restore;rewrite spword in restore.
    destruct (restore ltac:(unfold Look.depth,ARM_STACK_A,SA_DS_FRAME;lia) parent history before pinned new hblock hfp eq_refl edits writes
      (conj cells2 (conj short (conj mi (conj geo foot1))))) as (joined & current & pin_here & live & block_here & _).
    apply ExecF.evtF_done. eapply (Nested.enter resv F FB la R s m d c lib g fc p ch low1 s8 s9 s10 s11 Rx here sx dx libx h fcx go);
      try solve [eassumption|exact (GzipFetchIndexedA.driver F FB ok block)|exact eq_refl|exact (proj1 active)|exact (proj1 (proj2 space))|exact (proj1 src)|lia].
    unfold ARM_TICKS_MAX,GzRdOpsP.GZUNGETC_TICKS_W in *;lia.
Qed.
End Driver.
