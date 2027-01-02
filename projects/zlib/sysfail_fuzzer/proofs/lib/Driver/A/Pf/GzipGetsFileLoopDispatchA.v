(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk ZBridge Mem Cells Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipBufferedGets GzBoundS GzBoundS_proof GzipGetsFileLoop GzipGetsRegularFile.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ArmStmtSA SASpFrame ShadowA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallInstSA GzReadSA stage_siteSA_io_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A43_proof SA_A43_walk GzipGetsFileLoopOperationA GzipReadOperationA
  GzipGetsFileIterationA GzipGetsFileFrameA GzipGetsRefillEntryA GzipGetsFilePostA GzipReadFileFrameA.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Local Notation ra := (wz SA_A43_walk.SA43_RET_GETS).
Local Notation thread := (wz RATP_A).

Theorem callee {rc:runConstT} resv : GzipGetsFileLoopOperationA.callee resv.
Proof.
  intros F FB R d0 d s m c sv i e g p n fc ms line final next errno ctx state room slot kind payload
    read ready width budget complete form runtime site.
  pose proof ready as (empty & copy & again & skip & normal).
  assert (allowed:GzipBufferedGets.accepted g) by (unfold GzipBufferedGets.accepted;tauto).
  assert (depth:4528<=4528<=ARM_STACK_A-SA_DS_FRAME) by (unfold ARM_STACK_A,SA_DS_FRAME;lia).
  eapply evtF_cut;[exact (GzipGetsRefillEntryA.run resv 4528 F FB R d0 d s m c sv i e g p n fc ms
    depth ctx state room slot payload allowed empty width form runtime site)|].
  intros cut (la & lib & er & junk & s9 & s10 & m1 & t0 & t1 & t2 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr &
    -> & opened & original & pre & pinned & represented & saved & size & sp_value & writes & monotone & old & buffer0 & buffer1).
  set (top:=ac_s1 F) in *. set (sp:=wz top) in *. set (lo:=ac_lo F) in *.
  pose proof (proj1 ((proj1 (proj2 (proj1 represented))) read)) as rh.
  pose proof pre as [(_ & _ & _ & _ & _ & sys & _) _].
  destruct (GzCallInstSA.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (system & _).
  pose proof (SysCellsP.sys_cells_wf _ _ _ _ system) as wf.
  assert (bnd:GzBoundS.gz_bndU g).
  { apply (GzBoundS_proof.gz_runU_bnd (d_steps d-1));[|exact budget].
    destruct room as (_ & (positive & _) & effect & inv). pose proof (ArmKitPA.mf_stepsA _ _ _ effect) as steps.
    pose proof (di_wf _ inv) as vm. pose proof (vw_steps _ vm). pose proof (vw_budget _ vm).
    pose proof (vw_step_max _ vm). unfold GzBoundS.GZ_STEPS_MAX;lia. }
  assert (prefix:GzReadSA.buf_bytesA io [] m1) by (exact (stage_siteSA_io_proof.rw_cells_CB_prefixA m1 io 0 32769 old buffer1)).
  pose proof (GzipGetsFileIterationA.run resv 4528 0 (ac_L F) R s (ac_lb F++la) lib (ac_fk (arm_ctxA F FB)) lo (ac_ab F) p g n old junk
    ra sp (wz (ac_gp F)) thread (wz (ac_sp F)) sp (wz FB) (wz (shadow_of FB)) (wz (V_A F)) (wz 2) (wz p)
    (wz (FB+208)) (wz n) s9 s10 (wz SHB) fr fc (Z.to_nat (n-1)) m1 d g [] old (wz (p+112))
    (wz (FB+208)) (wz n) t0 t1 t2 (wz SHB) (wz io) (wz io) (wz (-5)) a5 a6 a7 t3 t4 t5 t6 line final next errno
    ltac:(lia) width read ltac:(lia) bnd budget (GzipGetsFileFrameA.initial g) (GzipGetsFileLoop.ready_for_refill g ready) (Forall_nil _) eq_refl pre pinned represented
    ltac:(rewrite sp_value;exact saved) prefix buffer1 ltac:(rewrite Z.sub_0_r;exact complete)) as run.
  cbn [length Z.of_nat] in run. rewrite Z.sub_0_r,sp_value in run.
  eapply evtF_mono;[exact run|]. intros last (result & signed & registers).
  split;[exact rh|]. split;[exact wf|].
  exact (GzipGetsFileLoopOperationA.finish_from resv 4528 F FB R d0 d s m m1 c la lib er sv i e g g p n fc line final next errno
    old s9 s10 fr last depth ctx state room slot kind payload read ltac:(lia) signed runtime form opened original
    pre writes monotone result registers eq_refl eq_refl eq_refl).
Qed.

Definition operation {rc:runConstT} resv := GzipGetsFileLoopOperationA.operation resv (callee resv).
Definition dispatch {rc:runConstT} resv := GzipGetsFileLoopOperationA.dispatch resv (callee resv).

Definition regular (d:dstate AsanCtrl.aptr zt zobj) :=
  let '(b,dx):=GzipGetsFileLoopOperationA.Model.Input.length_arg d in
  exists i e g, fst (GzipGetsFileLoopOperationA.Model.Calc.hgetDA K_GZ d)=Some (i,e) /\ h_p e=Some (ZO_gz g) /\
    1<Z.of_N b /\ GzipGetsFileLoop.ready g /\ 0<gz_size g /\ gz_out g<>None /\
    GzipGetsRegularFile.reader (gz_fd g) (2*gz_size g) (zt_sys (d_t dx)).

Lemma regular_selected d : regular d -> GzipGetsFileLoopOperationA.selected d.
Proof.
  unfold regular,GzipGetsFileLoopOperationA.selected. destruct (GzipGetsFileLoopOperationA.Model.Input.length_arg d) as [b dx].
  intros (i & e & g & chosen & payload & width & ready & size & allocated & file).
  exists i,e,g. split;[exact chosen|]. split;[exact payload|]. split;[exact width|]. split;[exact ready|].
  destruct (GzipGetsRegularFile.collect_done (Z.to_nat (Z.of_N b-1)) (Z.of_N b-1) [] g (zt_sys (d_t dx))
    ltac:(lia) size allocated file) as (line & final & next & done & _). now exists line,final,next,0.
Qed.

Corollary regular_operation {rc:runConstT} resv d :
  regular d -> GzipReadOperationA.at_input resv 43%N d.
Proof. intro fields;apply operation,regular_selected,fields. Qed.
