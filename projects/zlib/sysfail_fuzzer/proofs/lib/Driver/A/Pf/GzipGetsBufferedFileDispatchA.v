(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Mem Cells Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS DslZlibS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzGetsM GzReadM GzRdSFuel GzipBufferedGets GzBoundS GzBoundS_proof GzipGetsFileLoop.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP SysCellsP GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ArmStmtSA SASpFrame ShadowA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallInstSA GzReadSA GzWriteSA GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A43_proof SA_A43_walk GzipGetsRefillEntryA GzipGetsRefillWalkA GzipGetsBufferedRefillEntryA GzipGetsFileFrameA
  GzipGetsFileIterationA GzipGetsFileLoopOperationA GzipGetsFileValueA GzipReadCallFrameA GzipReadFileStartFrameA GzipReadFileFrameA GzipGetcIdleA GzipRuntimePinA GzipFetchCallerFrameA.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation ra := (wz SA_A43_walk.SA43_RET_GETS).
Local Notation thread := (wz RATP_A).
Local Notation count bs := (Z.of_nat (length bs)).

Definition refills n g (d:dstate AsanCtrl.aptr zt zobj) line final next errno :=
  let left:=n-1 in let prefix:=GzipBufferedGets.chunk g left in let drained:=GzGetsM.gz_x_consume (gz_have g) g in
  GzipBufferedGets.accepted g /\ 0<gz_have g<left /\ GzGetsM.eol_index prefix 0=None /\ GzipGetsFileLoop.ready drained /\
  GzipGetsFileLoop.collect (Nat.pred (Z.to_nat left)) (left-gz_have g) prefix drained (zt_sys (d_t d))=GzipGetsFileLoop.Done line final next errno.

Definition selected := GzipGetsFileLoopOperationA.selected_for refills.

Local Notation io := AddrAS.d_sc_io.
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation window d lib p g n := (fun a=>gzfpA (bmapA (d_blocks d) lib) p g a \/ GzReadP.in_buf io n a).

Definition completed {rc:runConstT} F FB R s m d la lib p base n old fc s9 s10 fr line final next errno last :=
  let sp:=wz (ac_s1 F) in let lb:=ac_lb F++la in let fk:=ac_fk (arm_ctxA F FB) in
  GzipGetsFileFrameA.frame 4528 (ac_L F) R m s d (GzipReadFileFrameA.state d next errno) lb lib fk (ac_lo F) (ac_ab F)
    p base n old sp thread fc true line final (ms_mem last) /\ -2^31<=errno<2^31 /\
  GzipGetsFileIterationA.returned_line ra sp (wz (ac_gp F)) thread (wz (ac_sp F)) sp (wz FB) (wz (shadow_of FB)) (wz (V_A F))
    (wz 2) (wz p) (wz (FB+208)) (wz n) s9 s10 (wz SHB) fr fc line last.

 
Lemma after_prefix {rc:runConstT} resv F FB R d0 d s m mx la lib p base h n old prior current junk fc s9 s10 fr fuel
    r6 r7 r8 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 line final next errno :
  let top:=ac_s1 F in let sp:=wz top in let lb:=ac_lb F++la in let fk:=ac_fk (arm_ctxA F FB) in let lo:=ac_lo F in
  let left:=n-count prior-1 in
  SA_A43_proof.room43 d0 0 d -> gz_mode base=GZ_READ -> 0<=gz_have base -> count prior+1<n<=32768 ->
  GzBoundS.gz_runU (d_steps d-1) base -> GzipGetsFileFrameA.progress base h prior -> GzipGetsFileLoop.ready h ->
  Forall (fun x=>0<=x<256) prior -> skipn (length prior) current=skipn (length prior) old -> bv_unsigned sp=top ->
  GzipReadFileStartFrameA.pre resv 4528 0 (ac_L F) R mx s d lb lib fk ra sp thread fc lo (ac_ab F) ->
  GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA mx thread -> handle mx d lib p h ->
  GzipFetchCallerFrameA.saved GzipFetchCallerFrameA.gzgets p mx R top lo (GzipGetsRefillEntryA.outer F FB p n junk s9 s10) ->
  GzReadSA.buf_bytesA io prior mx -> rw_cells psegsAS mx io [CB 32769 current] ->
  GzipGetcIdleA.native_post 4528 sp thread (ac_L F) R lb lib fk (window d lib p base n) lo m s d mx lib fc (ac_ab F) R ->
  GzipGetsFileLoop.collect fuel left prior h (zt_sys (d_t d))=GzipGetsFileLoop.Done line final next errno ->
  evtF psegsAS R (completed F FB R s m d la lib p base n old fc s9 s10 fr line final next errno)
    (MS (GzipGetsRefillWalkA.loop_regs p top (wz (AddrAS.f_gzgets+884)) (wz (ac_gp F)) thread t0 t1 t2 (wz p)
      a1 a2 a3 a4 a5 a6 a7 (wz (io+count prior)) r6 r7 r8 (wz 0) left t3 t4 t5 t6)
      fr (wz AddrAS.f_gz_fetch) fc None mx (seg_rom psegsAS)).
Proof.
  intros top sp lb fk lo left room read have width bound progress ready octets suffix sp_value pre pinned hand
    saved text whole first trace.
  assert (bnd:GzBoundS.gz_bndU base).
  { apply (GzBoundS_proof.gz_runU_bnd (d_steps d-1));[|exact bound].
    destruct room as (_ & (positive & _) & effect & inv). pose proof (ArmKitPA.mf_stepsA _ _ _ effect).
    pose proof (di_wf _ inv) as vm. pose proof (vw_steps _ vm). pose proof (vw_budget _ vm).
    pose proof (vw_step_max _ vm). unfold GzBoundS.GZ_STEPS_MAX;lia. }
  pose proof (GzipGetsFileIterationA.run resv 4528 0 (ac_L F) R s lb lib fk lo (ac_ab F) p base n old junk
    ra sp (wz (ac_gp F)) thread (wz (ac_sp F)) sp (wz FB) (wz (shadow_of FB)) (wz (V_A F)) (wz 2) (wz p)
    (wz (FB+208)) (wz n) s9 s10 (wz SHB) fr fc fuel mx d h prior current r6 r7 r8
    t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 line final next errno
    ltac:(lia) width read have bnd bound progress (GzipGetsFileLoop.ready_for_refill h ready) octets suffix pre pinned hand
    ltac:(rewrite sp_value;exact saved) text whole trace) as run.
  rewrite sp_value in run. eapply evtF_mono;[exact run|]. intros last (result & signed & registers).
  split;[|exact (conj signed registers)]. eapply GzipGetsFileFrameA.prepend;[reflexivity|exact first|exact result].
Qed.

Theorem callee {rc:runConstT} resv : GzipGetsFileLoopOperationA.callee_for resv refills.
Proof.
  intros F FB R d0 d s m c sv i e g p n fc ms line final next errno ctx state room slot kind payload read width budget
    (allowed & short & miss & ready & complete) form runtime site.
  set (prefix:=GzipBufferedGets.chunk g (n-1)) in *. set (drained:=GzGetsM.gz_x_consume (gz_have g) g) in *.
  assert (depth:4528<=4528<=ARM_STACK_A-SA_DS_FRAME) by (unfold ARM_STACK_A,SA_DS_FRAME;lia).
  eapply evtF_cut;[exact (GzipGetsBufferedRefillEntryA.run resv 4528 F FB R d0 d s m c sv i e g p n fc ms
    depth ctx state room slot payload allowed short (proj2 width) miss form runtime site)|].
  intros cut (la & lib & er & junk & s9 & s10 & old & cursor & mx & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 &
    t3 & t4 & t5 & t6 & fr & -> & opened & hand & entry & array0 & sp_value & consumed & empty & used & octets & pos &
    text & whole & saved & pre & pinned & first).
  fold prefix drained in consumed,empty,used,octets,pos,text,whole.
  set (sp:=wz (ac_s1 F)) in *. set (lo:=ac_lo F) in *. set (lb:=ac_lb F++la) in *. set (fk:=ac_fk (arm_ctxA F FB)) in *.
  pose proof (proj1 ((proj1 (proj2 (proj1 hand))) read)) as rh.
  pose proof entry as [(_ & _ & _ & _ & _ & sys & _) _].
  destruct (GzCallInstSA.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (system & _).
  pose proof (SysCellsP.sys_cells_wf _ _ _ _ system) as wf.
  pose proof (proj1 (GzipReadCallFrameA.status_fields _ _ _ _ (proj1 (proj1 hand)))) as ranges.
  pose proof (GzipGetsFileFrameA.advance g g [] prefix (gz_have g) (GzipGetsFileFrameA.initial g) (eq_sym used) ranges ltac:(lia)) as progress.
  set (old1:=GzStateP.zbytes prefix++skipn (length prefix) old) in *.
  pose proof (after_prefix resv F FB R d0 d s m mx la lib p g drained n old prefix old1 junk fc s9 s10 fr
    (Nat.pred (Z.to_nat (n-1))) (wz 0) (wz (gz_have g)) (wz cursor) t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
    line final next errno room read ltac:(lia) ltac:(lia) budget progress ready octets (GzipGetsFileFrameA.written_suffix prefix old)
    sp_value pre pinned consumed saved text whole first
    ltac:(rewrite used;replace (n-gz_have g-1) with (n-1-gz_have g) by ring;exact complete)) as run.
  rewrite used in run. eapply evtF_mono;[exact run|].
  intros last (result & signed & registers). split.
  - intro sy;apply GzipGetsFileValueA.unlogged.
    exact (GzipGetsFileLoop.after_buffer (Nat.pred GzReadM.GZ_RD_FUEL) (GzRdSFuel.GZ_RD_SFUEL g) n g _ line final next errno
      (d_alloc_n d) (d_sched32 d) (d_cfg d) (zt_errno (d_t d)) [] short miss rh ready wf complete).
  - exact (GzipGetsFileLoopOperationA.finish_from resv 4528 F FB R d0 d s m m c la lib er sv i e g g p n fc line final next errno old s9 s10 fr last
      depth ctx state room slot kind payload read ltac:(lia) signed runtime form opened hand entry (munch_refl _ _)
      (wmono_refl _ _) result registers eq_refl eq_refl eq_refl).
Qed.

Definition operation {rc:runConstT} resv := GzipGetsFileLoopOperationA.operation_for resv refills (callee resv).
Definition dispatch {rc:runConstT} resv := GzipGetsFileLoopOperationA.dispatch_for resv refills (callee resv).
