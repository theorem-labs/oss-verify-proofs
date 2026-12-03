(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Mem Cells Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS DslZlibS GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzRdSFuel GzReadFuel GzErrorS StrError ZHooksS
  GzBoundS GzBoundS_proof GzipReadAtSkipBufferModel GzipGetsSkipBufferModel GzipGetsFileLoop.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require gzgets_siteP_runW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ArmStmtSA SASpFrame ShadowA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzReadSA GzRepsCA stage_siteSA_io_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A43_walk GzipGetsSkipBufferEntryA GzipGetsSkipBufferA
  GzipGetsFileFrameA GzipGetsFileIterationA GzipGetsFileLoopOperationA GzipGetsFileValueA GzipReadCallFrameA
  GzipGetsBufferedModelA GzipGetsFetchedLineA GzipGetsFetchedScanA GzipGetsFilePostA GzipReadFileFrameA
  GzipFreadFiledA GzipReadBufferLoopFrameA.
Import ListNotations. Local Open Scope Z_scope.
Local Notation count xs := (Z.of_nat (length xs)).
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Local Notation ra := (wz SA_A43_walk.SA43_RET_GETS).
Local Notation thread := (wz RATP_A).

Definition buffered n g (d:dstate AsanCtrl.aptr zt zobj) line final next errno :=
  let h:=GzipReadAtSkipBufferModel.skipped g in
  gz_again g=0 /\ 0<gz_skip g<gz_have g /\ (n-1<=gz_have h \/ In 10 (GzipBufferedGets.chunk h (n-1))) /\
  line=GzipGetsBufferedModelA.contents n h /\ final=GzipGetsBufferedModelA.after n h /\ next=zt_sys (d_t d) /\ errno=zt_errno (d_t d).

Definition selected := GzipGetsFileLoopOperationA.selected_for buffered.

Theorem callee {rc:runConstT} resv : GzipGetsFileLoopOperationA.callee_for resv buffered.
Proof.
  intros F FB R d0 d s m c sv i e g p n fc ms line final next errno ctx state room slot kind payload read width budget
    (again & strict & stop & -> & -> & -> & ->) form runtime site.
  set (h:=GzipReadAtSkipBufferModel.skipped g) in *. set (line:=GzipGetsBufferedModelA.contents n h) in *. set (final:=GzipGetsBufferedModelA.after n h) in *.
  set (top:=ac_s1 F) in *. set (sp:=wz top) in *. set (lo:=ac_lo F) in *. set (fk:=ac_fk (arm_ctxA F FB)) in *.
  assert (depth:4528<=4528<=ARM_STACK_A-SA_DS_FRAME) by (unfold ARM_STACK_A,SA_DS_FRAME;lia).
  assert (mode:gz_mode h=GZ_READ) by exact read.
  assert (have:0<gz_have h) by (change (0<gz_have g-gz_skip g);lia).
  eapply evtF_cut;[exact (GzipGetsSkipBufferEntryA.run resv 4528 F FB R d0 d s m c sv i e g p n fc ms
    depth ctx state room slot payload read again ltac:(lia) width form runtime site)|].
  intros cut (la & lib & er & junk & s9 & s10 & old & cursor & mx & t0 & t1 & t2 & a3 & a5 & a6 & a7 &
    r7 & r8 & t3 & t4 & t5 & t6 & fr & -> & opened & original & entry & array0 & array1 & sp_value & represented &
    pointer & saved & pre & pinned & first).
  set (lb:=ac_lb F++la) in *. fold top sp lo fk h in entry,sp_value,represented,saved,pre,first |- *. unfold GzipGetsSkipBufferA.selected.
  rewrite (proj2 (Z.eqb_neq (gz_have h) 0) ltac:(lia)).
  pose proof (proj1 ((proj1 (proj2 (proj1 represented))) mode)) as rh.
  pose proof (proj1 (GzipReadCallFrameA.status_fields _ _ _ _ (proj1 (proj1 represented)))) as ranges.
  pose proof (proj1 (GzipReadCallFrameA.status_fields _ _ _ _ (proj1 (proj1 original)))) as original_ranges.
  pose proof (GzipBufferedGets.copy_window h (n-1) rh have ltac:(lia)) as (take & actual & _).
  change (0<count line<=Z.min (gz_have h) (n-1)) in take.
  change (GzipBufferedRead.bytes h (count line)=line) in actual. assert (some:line<>[]) by (intro none;rewrite none in take;cbn in take;lia).
  pose proof saved as (_ & (slots & _) & _).
  assert (empty:GzReadSA.buf_bytesA io [] mx) by exact (stage_siteSA_io_proof.rw_cells_CB_prefixA mx io 0 32769 old array1).
  pose proof (GzipGetsFetchedLineA.run_from (Some cursor) resv 4528 0 (ac_L F) R mx s d lb lib fk p h n [] lo (ac_ab F)
    ra sp (wz (ac_gp F)) thread (wz (ac_sp F)) sp (wz FB) (wz (shadow_of FB)) (wz (V_A F)) (wz 2) (wz p)
    (wz (FB+208)) (wz n) s9 s10 (wz SHB) junk old (wz (p+112)) r7 r8 (wz 0) t0 t1 t2
    (wz SHB) (wz io) a3 (wz (-5)) a5 a6 a7 t3 t4 t5 t6 fr fc pointer ltac:(lia) pre represented mode eq_refl
    have width ltac:(change (count (@nil Z)) with 0;rewrite Z.sub_0_r;exact stop) empty array1 ltac:(rewrite sp_value;exact slots)) as run.
  cbv zeta in run;change (count (@nil Z)) with 0 in run;rewrite Z.sub_0_r,Z.add_0_r,sp_value in run.
  eapply evtF_mono;[exact run|]. intros last (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 &
    endmem & reached & updated & bytes & array & edits & wm & good & stack).
  cbn [app length Z.of_nat] in bytes,array,edits. rewrite ?Z.sub_0_r,?Z.add_0_r in updated,bytes,array,edits.
  fold line final in updated,bytes,array,edits. fold sp in reached,edits,stack. rewrite sp_value in edits,stack.
  change (munch [(io,io+count line+1);(top-4272,top-176);(p,p+4);(p+8,p+24)] mx endmem) in edits.
  assert (terminated:GzipGetsFileLoop.terminated_line line=Some (line++[0])) by (destruct line;[contradiction|reflexivity]).
  assert (physical:GzipGetsFileFrameA.raw true line=line++[0]) by (destruct line;[contradiction|reflexivity]).
  assert (same:GzipReadFileFrameA.state d (zt_sys (d_t d)) (zt_errno (d_t d))=d).
  { destruct d;cbn;match goal with z:zt |- _=>destruct z;reflexivity end. }
  assert (self:gz_self h=gz_self g) by reflexivity.
  assert (ids:gz_blks h=gz_blks g) by (unfold h,GzipReadAtSkipBufferModel.skipped;destruct g;reflexivity).
  split.
  - intro sy;apply GzipGetsFileValueA.unlogged. rewrite terminated.
    rewrite (GzipGetsSkipBufferModel.public StrError.strerror_m (@GzErrorS.gz_error_h)
      (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL)
      (ZHooksS.hooksS ZHooksD.G0) GzReadM.GZ_RD_FUEL n g read again ltac:(lia) ltac:(lia) (or_introl (proj2 strict))).
    eapply GzipBufferedGets.buffered;first [eassumption|reflexivity|lia].
  - pose proof opened as (_ & _ & _ & _ & _ & _ & library & _).
    pose proof (GzipFreadFiledA.Law.LR_ZTINV_lawA_ok GzipFreadFiledA.Zd.srep_defA GzipFreadFiledA.Zi.srep_infA GzipFreadFiledA.Zt.trepA GzipFreadFiledA.Zt.tfpA
      GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA _ _ _ _ _ library) as target.
    assert (signed:ZtInvU.ZT_ERRNO_RANGE d).
    { destruct target as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & signed);exact signed. }
    assert (framed:GzipGetsFileFrameA.frame 4528 (ac_L F) R mx s d d lb lib fk lo (ac_ab F) p h n old sp thread fc true line final endmem).
    { unfold GzipGetsFileFrameA.frame;rewrite physical. split.
      - eapply GzipReadBufferLoopFrameA.caller;[lia|lia|exact pre|exact represented| |exact wm|exact good|now rewrite sp_value].
        rewrite sp_value. eapply munch_weaken;[|exact edits]. intros a away;cbn [outside] in *;intuition lia.
      - split;[exact updated|]. split.
        + change (GzipGetsFileFrameA.progress h (GzGetsM.gz_x_consume (count line) h) ([]++line)).
          apply GzipGetsFileFrameA.advance;[apply GzipGetsFileFrameA.initial|reflexivity|exact ranges|lia].
        + split.
          * unfold final,GzipGetsBufferedModelA.after;fold line. rewrite gzgets_siteP_runW.gzs43_consume_xfer.
            eapply GzipFreadFiledA.bounded;[exact ranges|lia|]. eapply GzBoundS_proof.gz_runU_mono;[|apply (GzipGetsSkipBufferModel.skipped_budget (d_steps d-1) g original_ranges ltac:(lia) budget)];lia.
          * split;[rewrite <-actual;apply GzipFreadFiledA.byte_range;exact ranges|]. split;[lia|]. split;[exact bytes|].
            replace (length (line++[0])) with (S (length line)) by (rewrite length_app;cbn;lia);exact array. }
    assert (whole:GzipGetsFileFrameA.frame 4528 (ac_L F) R m s d d lb lib fk lo (ac_ab F) p h n old sp thread fc true line final (ms_mem last)).
    { rewrite reached;cbn [ms_mem MS]. eapply GzipGetsFileFrameA.prepend;[reflexivity| |exact framed].
      unfold gzfpA;rewrite ids,self;exact first. }
    assert (ret:GzipGetsFileIterationA.returned_line ra sp (wz (ac_gp F)) thread (wz (ac_sp F)) sp (wz FB) (wz (shadow_of FB))
      (wz (V_A F)) (wz 2) (wz p) (wz (FB+208)) (wz n) s9 s10 (wz SHB) fr fc line last).
    { unfold GzipGetsFileIterationA.returned_line. destruct line;[contradiction|].
      exists u0,u1,u2,b1,b2,b3,b4,b5,b6,b7,u3,u4,u5,u6;rewrite reached;reflexivity. }
    exact (GzipGetsFileLoopOperationA.finish_from resv 4528 F FB R d0 d s m m c la lib er sv i e g h p n fc line final (zt_sys (d_t d))
      (zt_errno (d_t d)) old s9 s10 fr last depth ctx state room slot kind payload read ltac:(lia) signed runtime form
      opened original entry (munch_refl _ _) (wmono_refl _ _) ltac:(rewrite same;exact whole) ret self ids eq_refl).
Qed.

Definition operation {rc:runConstT} resv := GzipGetsFileLoopOperationA.operation_for resv buffered (callee resv).
Definition dispatch {rc:runConstT} resv := GzipGetsFileLoopOperationA.dispatch_for resv buffered (callee resv).
