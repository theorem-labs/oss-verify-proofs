(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFetchLayoutAU GzipFetchIndexedAU GzipSkipLayoutEntryAU.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipUngetcLookFinishAU GzipUngetcNestedSkipAU GzipUngetcLookBranchAU GzipGetsNativeSkipAU GzipUngetcSeekActionAU GzipUngetcSeekRestAU BufferContractAU DriverAstrUngetcRoomSiteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZliftTblA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadSkipW.
Module Nested := GzipUngetcNestedSkipAU.
Module Seek := GzipUngetcSeekActionAU.
Local Opaque GzReadM.GZ_RD_FUEL GzRdSFuel.GZ_RD_SFUEL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Step Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzErrorS GzErrorRun GzReadSzPf GzBoundS GzipUngetcTail.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS GzReadSkipW GzReadReadW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzLiftSeqA GzCallInstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipUngetcLookSeekAU GzipUngetcClearCallAU GzipUngetcClearTailAU GzipUngetcRetrySeekAU.
From Stdlib Require Import Permutation.
Local Notation retry := (Service.link Service.Retry).
Local Notation lift resv := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Open Scope Z_scope.
Section Driver.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation raw := (fun F FB R d s m c (_:list word) (_:N) (_:DslState.handle zobj) g p ch s9 s10 =>
  File.returned F FB R d s m c p g ch s9 s10).
Lemma reaches : GzipSkipLayoutEntryAU.indexed resv Seek.child -> GzipUngetcLookSeekAU.remaining resv.
Proof.
  intros native F FB R d s m c sv idx e g p ch low s8 s9 s10 fc
    ok top block len fp memory frame fake inv cursor budget frm range src steps bounds absent file reserved kit
    active limit geo foot [v h] dx sx Rx last (state & running & pending) observed.
  cbn [fst snd] in running,pending.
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
  pose proof (proj1 (proj2 (proj1 hand)) (proj1 active)) as (read & _).
  assert (system:GzCallInstSAU.gzc_sys_cellsA m (zt_sys (d_t d))) by (unfold File.M.MemInvAo in opened;tauto).
  pose proof (di_wf _ inv) as vm. pose proof (vw_alloc_n _ vm) as count0. pose proof (vw_steps _ vm);pose proof (vw_budget _ vm);pose proof (vw_step_max _ vm).
  destruct (GzipUngetcLookPreparedAU.active resv Look.depth ticks ticks (ac_L F) R Rx m mm s sx d dx (ac_lb F++la) lib libx
    (win F FB) ret (wz(ac_s1 F)) fc fcx (ac_lo F) (ac_ab F) p g v h ch eq_refl ltac:(unfold Look.depth,ARM_STACK_A,SAU_DS_FRAME;lia)
    ltac:(lia) ltac:(unfold ARM_TICKS_MAX in *;lia) ltac:(unfold ARM_TICKS_MAX,GzRdOpsP.GZUNGETC_TICKS_W in *;lia) ltac:(lia) bounds
    (proj2 (proj2 (proj2 active))) (proj1 (proj2 (proj2 active))) (proj1 active) (proj1 (proj2 active)) (SysCellsP.sys_cells_wf _ _ _ _ system)
    running observed parent pin hand outer new listed) as (history & before & pinned & bounded & space & conditions & pos & kept_skip & samefuel & spent).
  destruct (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) memory) as [plain _].
  destruct (GzipFreadInertAU.native_frame F FB R d s m c idx e g p ok top block fp plain inv src) as (_ & _ & _ & _ & _ & _ & apart & _).
  destruct (DriverAstrUngetcRoomSiteAU.read_fields F FB R d s m c idx e g p plain inv src (proj1 active))
    as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & amount).
  assert (skipped:0<=gz_skip h<2^63) by (rewrite kept_skip;exact amount).
  assert (past:gz_pos h+gz_skip h<=gz_pos g+gz_skip g) by now rewrite pos,kept_skip.
  assert (heap_top:ATOP<=ac_s1 F-64) by (pose proof (proj1 geo);destruct (proj1 parent) as (_ & _ & _ & _ & _ & _ & _ & _ & floor & _);change (ATOP+4096<=ac_lo F) in floor;lia).
  pose proof (proj1 (proj2 files)) as wf.
  pose proof (proj1 (proj2 (proj1 new)) mode) as (rh_h & wq_h & ui_h & wb_h & _).
  pose proof (GzipGetcInvokeAU.msgok mm dx libx p h new) as message.
  assert (input:GzReadSkipW.INVW h) by exact (conj (conj rh_h message) (conj wb_h (conj wq_h ui_h))).
  assert (cold:GzReadSzPf.SZ0 h) by exact (proj2 conditions).
  assert (live_budget:0<=d_alloc_n dx<2^31) by (destruct (proj2 before) as (_ & _ & _ & _ & _ & _ & _ & nonnegative & limit0 & _);unfold ticks,GzRdOpsP.GZUNGETC_TICKS_W in *;lia).
  assert (future:d_alloc_n dx+ticks+7<2^31) by (unfold ticks,ARM_TICKS_MAX,GzRdOpsP.GZUNGETC_TICKS_W in *;lia).
  set (after:=fun '(y,dy) sy Ry last=>impl Ry (lift resv (GzUngetcRunS.ug_after_ac (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL ch y) dy) sy
    (File.returned F FB R d s m c p g ch s9 s10 ) last).
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftTblA.zliftS_eqrunA with (m1:=fun hk=>ZIface.sbind (GzErrorS.gz_error_h hk h 0 None)
    (fun y=>GzUngetcRunS.ug_after_ac (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL ch y hk)).
  { symmetry;apply GzipUngetcLookRoom.retry_rest;exact pending. }
  eapply (GzLiftSeqA.gzl_seqA (ModelA.amallocD resv) ModelA.afreeD Rx _ _ ZHooksD.G0 (fun hk=>GzErrorS.gz_error_h hk h 0 None)
    (GzUngetcRunS.ug_after_ac (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL ch) dx 0 0 7 7 (gz_blks h) _ gz_blks (fun _ _ _=>True) sx after _ _).
  - exact wf.
  - exact (GzErrorRun.gz_error_none_runL ZHooksD.G0 h 0 (gz_blks h) message (Permutation_refl _)).
  - intros y owned [_ ->]. apply GzUngetcRunS.ug_after_ac_runL;apply GzReadReadW.rdl_INVW_error;[exact input|now left].
  - apply GzUngetcRunS.ug_after_ac_lfr.
  - apply BufferContractAU.implMDA_prefix37. eapply GzipUngetcLookBranchAU.child with (h:=h);
      try solve [eassumption|exact (proj1 (proj2 space))|exact (proj1 foot1)|exact (proj1 (proj1 src))|exact (conj (proj1 (proj2 space)) (proj2 sz))|now left|lia].
    intros _ z3.
    apply ExecF.evtF_done.
    lazymatch type of slots with rw_cells _ _ _ ?words =>
      pose proof (GzipUngetcClearCallAU.run resv 64 Look.depth ticks ticks ticks (ac_L F) R m s d (ac_lb F++la) lib (win F FB) ret (wz(ac_s1 F)) fc (ac_lo F) (ac_ab F) p g
        Rx mm sx dx libx h fcx words retry (wz(ac_gp F)) t0 t1 t2 (wz p) (wz(p+120)) z3 a4 a5 a6 a7 (wz SHB) (wz 0) (wz(shadow_of p+15)) (wz ch) (wz p) (wz ch) s8 s9 s10 (wz(V_A F)) t3 t4 t5 t6 fr after) as clear_call end.
    cbv zeta in clear_call;rewrite spword in clear_call.
    eapply clear_call;try solve [eassumption|exact eq_refl|exact (proj1 src)|exact (proj1 bounded)|lia|unfold GzOpenS.GZERROR_TICKS,ticks,GzRdOpsP.GZUNGETC_TICKS_W;lia|unfold Look.depth,ARM_STACK_A,SAU_DS_FRAME,GzStackDepthsSA.GZERROR_STACK_SA;lia].
    intros dy sy Ry fry fcy u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 my liby child saved_y history_y entry_y pin_y hand_y files_y count_y.
    unfold after;cbn iota. replace (ret_pc retry) with retry by (apply bv_eq;vm_compute;reflexivity).
    rewrite <-samefuel,<- (GzipUngetcRetrySeekAU.clear_fuel h).
    eapply (GzipUngetcClearTailAU.finish resv F FB R d s m c la lib fc p g ch low s8 s9 s10  Ry my dy sy liby (gz_error_m h 0 None None) fcy);
      try solve [eassumption|exact (GzipFetchIndexedAU.driver F FB ok block)|exact (proj1 active)|exact (proj1 src)|lia].
  - intros y dy sy Ry last ready;exact ready.
Qed.
End Driver.
