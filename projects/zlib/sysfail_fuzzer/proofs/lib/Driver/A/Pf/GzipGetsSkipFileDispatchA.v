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
  GzBytesS GzipBufferedGets GzGetsM GzipReadAtSkipBufferModel GzipGetsSkipBufferModel GzipGetsFileLoop.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzGetsOut43.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ArmStmtSA SASpFrame ShadowA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallInstSA GzReadSA stage_siteSA_io_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A43_walk GzipGetsSkipBufferEntryA GzipGetsSkipBufferA
  GzipGetsFileFrameA GzipGetsFileLoopOperationA GzipGetsFilePostA GzipGetsRefillEntryA GzipGetsContinueA
  GzipGetsBufferedFileDispatchA GzipGetsFileValueA GzipReadCallFrameA.
Import ListNotations. Local Open Scope Z_scope.
Local Notation count bs := (Z.of_nat (length bs)).
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Local Notation ra := (wz SA_A43_walk.SA43_RET_GETS).
Local Notation thread := (wz RATP_A).

Definition refills n g (d:dstate AsanCtrl.aptr zt zobj) line final next errno :=
  let h:=GzipReadAtSkipBufferModel.skipped g in
  0<gz_skip g<=gz_have g /\ gz_again g=0 /\
  if gz_have h=?0 then GzipGetsFileLoop.ready h /\
    GzipGetsFileLoop.collect (Z.to_nat (n-1)) (n-1) [] h (zt_sys (d_t d))=GzipGetsFileLoop.Done line final next errno
  else GzipGetsBufferedFileDispatchA.refills n h d line final next errno.

Definition selected := GzipGetsFileLoopOperationA.selected_for refills.

Theorem callee {rc:runConstT} resv : GzipGetsFileLoopOperationA.callee_for resv refills.
Proof.
  intros F FB R d0 d s m c sv i e g p n fc ms line final next errno ctx state room slot kind payload read width budget
    (covered & again & supply) form runtime site.
  set (h:=GzipReadAtSkipBufferModel.skipped g) in *.
  assert (allowed:gz_skip g<gz_have g \/ gz_err g=0 \/ gz_err g= -5).
  { destruct (Z.eqb_spec (gz_have h) 0) as [empty|some].
    - destruct supply as [(_ & _ & _ & _ & normal) _];right;exact normal.
    - left;change (gz_have g-gz_skip g<>0) in some;lia. }
  assert (depth:4528<=4528<=ARM_STACK_A-SA_DS_FRAME) by (unfold ARM_STACK_A,SA_DS_FRAME;lia).
  eapply evtF_cut;[exact (GzipGetsSkipBufferEntryA.run resv 4528 F FB R d0 d s m c sv i e g p n fc ms
    depth ctx state room slot payload read again ltac:(lia) width form runtime site)|].
  intros cut (la & lib & er & junk & s9 & s10 & old & cursor & mx & t0 & t1 & t2 & a3 & a5 & a6 & a7 &
    r7 & r8 & t3 & t4 & t5 & t6 & fr & -> & opened & original & entry & array0 & array1 & sp_value & represented &
    pointer & saved & pre & pinned & first).
  fold h in represented |- *.
  set (sp:=wz (ac_s1 F)) in *. set (lo:=ac_lo F) in *. set (lb:=ac_lb F++la) in *. set (fk:=ac_fk (arm_ctxA F FB)) in *.
  assert (mode:gz_mode h=GZ_READ) by exact read.
  pose proof (proj1 ((proj1 (proj2 (proj1 represented))) mode)) as rh.
  pose proof entry as [(_ & _ & _ & _ & _ & sys & _) _].
  destruct (GzCallInstSA.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (system & _).
  pose proof (SysCellsP.sys_cells_wf _ _ _ _ system) as wf.
  pose proof (proj1 (GzipReadCallFrameA.status_fields _ _ _ _ (proj1 (proj1 original)))) as ranges.
  pose proof (GzipGetsSkipBufferModel.skipped_budget (d_steps d-1) g ranges ltac:(lia) budget) as bound. fold h in bound.
  assert (blank:GzReadSA.buf_bytesA io [] mx) by exact (stage_siteSA_io_proof.rw_cells_CB_prefixA mx io 0 32769 old array1).
  assert (self:gz_self h=gz_self g) by reflexivity.
  assert (ids:gz_blks h=gz_blks g) by (unfold h,GzipReadAtSkipBufferModel.skipped;destruct g;reflexivity).
  unfold gzfpA in first;rewrite <-ids,<-self in first.
  eapply evtF_mono with (P:=GzipGetsBufferedFileDispatchA.completed F FB R s m d la lib p h n old fc s9 s10 fr line final next errno).
  2:{ intros last (result & signed & registers). split.
    - intro sy;apply GzipGetsFileValueA.unlogged.
      rewrite (GzipGetsSkipBufferModel.public StrError.strerror_m (@GzErrorS.gz_error_h)
        (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL)
        (ZHooksS.hooksS ZHooksD.G0) GzReadM.GZ_RD_FUEL n g read again ltac:(lia) covered allowed).
      destruct (Z.eqb_spec (gz_have h) 0).
      + destruct supply as [ready done].
        exact (GzipGetsFileLoop.public (Nat.pred GzReadM.GZ_RD_FUEL) (GzRdSFuel.GZ_RD_SFUEL h) n h _ line final next errno
          (d_alloc_n d) (d_sched32 d) (d_cfg d) (zt_errno (d_t d)) [] (proj1 width) ready rh wf done).
      + destruct supply as (_ & short & miss & ready & done).
        exact (GzipGetsFileLoop.after_buffer (Nat.pred GzReadM.GZ_RD_FUEL) (GzRdSFuel.GZ_RD_SFUEL h) n h _ line final next errno
          (d_alloc_n d) (d_sched32 d) (d_cfg d) (zt_errno (d_t d)) [] short miss rh ready wf done).
    - exact (GzipGetsFileLoopOperationA.finish_from resv 4528 F FB R d0 d s m m c la lib er sv i e g h p n fc line final next errno old s9 s10 fr last
        depth ctx state room slot kind payload read ltac:(lia) signed runtime form opened original entry (munch_refl _ _)
        (wmono_refl _ _) result registers self ids eq_refl). }
  unfold GzipGetsSkipBufferA.selected. destruct (Z.eqb_spec (gz_have h) 0) as [empty|some].
  - destruct supply as [ready done].
    pose proof (GzipGetsBufferedFileDispatchA.after_prefix resv F FB R d0 d s m mx la lib p h h n old [] old junk fc s9 s10 fr
      (Z.to_nat (n-1)) (wz (p+112)) r7 r8 t0 t1 t2 (wz SHB) (wz io) a3 (wz (-5)) a5 a6 a7 t3 t4 t5 t6
      line final next errno room mode ltac:(lia) width bound (GzipGetsFileFrameA.initial h) ready (Forall_nil _) eq_refl
      sp_value pre pinned represented saved blank array1 first ltac:(rewrite Z.sub_0_r;exact done)) as run.
    cbn [length Z.of_nat] in run;rewrite Z.sub_0_r in run;exact run.
  - destruct supply as (_ & short & miss & ready & done).
    set (chunk:=GzipBufferedGets.chunk h (n-1)) in *. set (drained:=GzGetsM.gz_x_consume (gz_have h) h) in *.
    assert (used:count chunk=gz_have h) by (unfold chunk;rewrite GzipBufferedGets.chunk_length,Z.min_l by (first [exact rh|lia]);reflexivity).
    pose proof (proj1 (GzipReadCallFrameA.status_fields _ _ _ _ (proj1 (proj1 represented)))) as hranges.
    assert (octets:Forall (fun x=>0<=x<256) chunk) by (apply GzGetsOut43.Forall_firstn43,GzGetsOut43.ub_avail43,GzBytesS.gz_ranges_bytes;exact hranges).
    pose proof (GzipGetsFileFrameA.advance h h [] chunk (gz_have h) (GzipGetsFileFrameA.initial h) (eq_sym used) hranges ltac:(lia)) as progress.
    pose proof (GzipGetsContinueA.after_scan (Some cursor) resv 4528 0 (ac_L F) R mx s d lb lib fk lo (ac_ab F)
      p h n [] old (GzipGetsRefillEntryA.outer F FB p n junk s9 s10) ra sp (wz (ac_gp F)) thread (wz (p+112)) r7 r8 (wz 0)
      t0 t1 t2 (wz SHB) (wz io) a3 (wz (-5)) a5 a6 a7 t3 t4 t5 t6 fr fc pointer ltac:(lia) (proj2 width)
      ltac:(rewrite Z.sub_0_r;exact short) ltac:(rewrite Z.sub_0_r;exact miss) mode eq_refl pre pinned represented
      ltac:(rewrite sp_value;exact saved) eq_refl blank array1) as scan.
    cbn [length Z.of_nat] in scan;rewrite sp_value,Z.sub_0_r,Z.add_0_r in scan.
    eapply evtF_cut;[exact scan|].
    intros cut (actual & v0 & v1 & v2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & v3 & v4 & v5 & v6 & mf &
      reached & active & _ & text & whole & held & parent & pin & post & _).
    cbn [length Z.of_nat app] in reached,text,whole. rewrite Z.sub_0_r in text,whole.
    rewrite reached,sp_value,Z.add_0_r,Z.sub_0_r. fold chunk in text,whole. fold drained in active.
    set (current:=GzStateP.zbytes chunk++skipn (length chunk) old) in *.
    pose proof (GzipGetsFilePostA.join_at 4528 (ac_L F) R lb lib fk sp thread _ lo fc (ac_ab F) m mx mf s d d first post) as both.
    pose proof (GzipGetsBufferedFileDispatchA.after_prefix resv F FB R d0 d s m mf la lib p h drained n old chunk current junk fc s9 s10 fr
      (Nat.pred (Z.to_nat (n-1))) (wz 0) (wz (gz_have h)) (wz actual) v0 v1 v2 b1 b2 b3 b4 b5 b6 b7 v3 v4 v5 v6
      line final next errno room mode ltac:(lia) ltac:(lia) bound progress ready octets (GzipGetsFileFrameA.written_suffix chunk old)
      sp_value parent pin active ltac:(rewrite <-sp_value;exact held) text whole both
      ltac:(rewrite used;replace (n-gz_have h-1) with (n-1-gz_have h) by ring;exact done)) as run.
    rewrite used in run. replace (n-1-gz_have h) with (n-gz_have h-1) by ring. exact run.
Qed.

Definition operation {rc:runConstT} resv := GzipGetsFileLoopOperationA.operation_for resv refills (callee resv).
Definition dispatch {rc:runConstT} resv := GzipGetsFileLoopOperationA.dispatch_for resv refills (callee resv).
