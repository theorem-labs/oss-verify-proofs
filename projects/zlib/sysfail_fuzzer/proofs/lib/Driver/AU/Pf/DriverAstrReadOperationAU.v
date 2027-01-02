(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ShadowGzipHandle.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrOperationsAU DriverAstrReadCallAU DriverAstrReadOutputAU DriverAstrReadSelectAU DriverAstrRepAU GzipReadCallAU GzipReadOperationAU.
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2 ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA VmCells DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState SysAbsentOk GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require GzipModel FrameAlignment.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A39_row SA_A39_model SA_A39_steps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import D_DISPATCH_proofSAU DAUSImg ArmStmtSAU SAUSpFrame RTlsA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AFpZone ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA DriverOperationsA DriverDispatchA DriverRuntimeKitA A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrReadSelectAU DriverAstrReadOutputAU DriverAstrReadCallAU BufferContractAU.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation pc off := (wz (AddrAUS.f_dsl_step+off)).
Local Notation image := psegsAUS.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation lr := DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Section Read.
Context {rc:runConstT} (resv:list (Z*Z)).
Definition requests (d:DS) (request:Z) := forall idx e g, SA_A39_model.rd39_w d=Some (idx,e) ->
  DslState.h_p e=Some (ZO_gz g) -> Z.of_N (SA_A39_model.rd39_b d)=request.
Definition zero_requests (d:DS) := requests d 0.
Definition site_for (request:Z) (domain:SysState.sysS->gzst->Prop)
  (result:actxA -> Z -> ExecF.footprint -> DS -> (word->option byte) -> list word ->
    ExecF.footprint -> DS -> PStateA -> (word->option byte) -> N -> DslState.handle zobj -> gzst -> Z -> bool -> machine_state -> Prop) := forall F FB R0 (d0:DS) m0 sv R d s m c idx e g p keep
    (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word) fr fc,
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> FB mod 64=0 -> length sv=13%nat ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R -> fpA F R -> MemInvAc lr hp AI (arm_ctxA F FB) R d s m c ->
  (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m -> dinv d -> frm0 fc ->
  presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 m -> ArmKitPA.mfSA 0 d0 d -> d_pc d<=d_fe d ->
  d_out_bytes d0+239*64<2^63 -> d_alloc_n d+ARM_TICKS_MAX<2^31 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m -> 1<=d_steps d -> GzBoundS.gz_runU (d_steps d-1) g ->
  0<zlength (d_prog d) -> ShadowGzipHandle.source d c idx e g p -> domain (zt_sys (d_t d)) g ->
  result F FB R0 d0 m0 sv R d s m idx e g p keep
    (MS (arm_regsSAU F FB (wz 2) (pc 9952) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2
     (wz p) (wz AddrAUS.d_sc_io) (wz request) a3 a4 a5 a6 a7 (wz (Z.b2z keep)) (wz request)
     (wz p) (wz (FB+272)) (wz SHB) (wz (V_A F)) t3 t4 t5 t6) fr (wz AddrAUS.f_gzread) fc None m (seg_rom image)).
Definition site request (cases:gzst->Prop) := site_for request (fun _ g=>cases g).
Definition call_for request domain := site_for request domain (fun F FB R0 d0 m0 sv R d s _ idx e _ _ keep =>
  impl R (SA_A39_row.rd39_tail resv (Some (idx,e)) (Z.to_N request) keep d) s (DriverAstrReadOutputAU.post F FB R0 d0 m0 sv)).

Definition call_at request (cases:gzst->Prop) := call_for request (fun _ g=>cases g).
Definition call := call_at 0.

Theorem file_at request (range:0<=request<=32768) cases : GzipReadOperationAU.read_at resv request cases -> call_at request cases.
Proof.
  intros read F FB R0 d0 m0 sv R d s m c idx e g p keep t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc
    ok sp block aligned len pk fp mem frame fake inv frm kept effect cursor room ticks reserved kit steps run program src guard.
  pose proof src as (pos & slot & number & kind & payload & entry & ptr).
  destruct (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) mem) as [ordinary buffer].
  eapply (DriverAstrReadCallAU.join_at F FB sv idx (DslState.h_n e) p keep request range resv R0 d0 m0 R d s m _ e g);
    try solve [eassumption|reflexivity|lia]. eapply read; eassumption.
Qed.

Definition file_zero := file_at 0 ltac:(lia).

Definition read_data_for request domain := site_for request domain (fun F FB _ _ _ sv R d s m idx e g p keep =>
  impl R (SA_A39_steps.rd39_mRD resv request g d) s
    (GzipReadCallAU.returned_for F FB sv idx (DslState.h_n e) p keep (GzipReadCallAU.data_at request) request R d m)).

Definition read_with_data request (cases:gzst->Prop) := read_data_for request (fun _ g=>cases g).
Definition file_facts sy := SysState.sysm_file_size sy<=SysState.FILE_MAX /\ SysAbsentOk.sys_absent_ok sy.
Definition read_with_file_data request (cases:gzst->Prop) := read_data_for request (fun sy g=>file_facts sy /\ cases g).

Definition positive_output request cases := site request cases (fun F FB R0 d0 m0 sv R d _ m idx e g p keep _ =>
  forall result bytes g' dx sx Rx mx,0<result ->
    GzipReadCallAU.returned_for F FB sv idx (DslState.h_n e) p keep (GzipReadCallAU.data_at request)
      request R d m ((result,bytes,g'),dx) sx Rx mx ->
    impl Rx (DriverAstrReadCallAU.after idx keep resv request e g (result,bytes,g') dx) sx (DriverAstrReadOutputAU.post F FB R0 d0 m0 sv) mx).

Theorem file_with_data_for request (range:0<=request<=32768) (domain:SysState.sysS->gzst->Prop) (cases:gzst->Prop)
    (covered:forall sy g,domain sy g -> cases g) :
  read_data_for request domain -> positive_output request cases -> call_for request domain.
Proof.
  intros read output F FB R0 d0 m0 sv R d s m c idx e g p keep t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc
    ok sp block aligned len pk fp mem frame fake inv frm kept effect cursor room ticks reserved kit steps run program src guard.
  pose proof src as (pos & slot & number & kind & payload & entry & ptr).
  pose proof (proj2 (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) mem)) as buffer.
  eapply (DriverAstrReadCallAU.join_with F FB sv idx (DslState.h_n e) p keep (GzipReadCallAU.data_at request)
    ltac:(intros val bytes mm ((lo & hi) & _);exact lo) request range resv R0 d0 m0 R d s m _ e g);
    try solve [eassumption|reflexivity|lia].
  - intros result bytes g' dx sx Rx mx positive _ facts.
    exact (output F FB R0 d0 m0 sv R d s m c idx e g p keep t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc
      ok sp block aligned len pk fp mem frame fake inv frm kept effect cursor room ticks reserved kit steps run program src (covered _ _ guard)
      result bytes g' dx sx Rx mx positive facts).
  - eapply read;eassumption.
Qed.

Definition file_with_data request range (cases:gzst->Prop) :=
  file_with_data_for request range (fun _ g=>cases g) cases (fun _ _ proof=>proof).

Definition on_input (d:DS) : Prop.
Proof.
  let s:=eval hnf in (DriverAstrOperationsAU.operation resv 39%N) in
  lazymatch s with | forall F FB R dx, @?rest F FB R dx => exact (forall F FB R, rest F FB R d) end.
Defined.
Definition selected (d:DS) (cases:gzst->Prop) := forall idx e g, SA_A39_model.rd39_w d=Some (idx,e) ->
  DslState.h_p e=Some (ZO_gz g) -> cases g.
Lemma row : ZArmsModelSA.ZSTEPSA resv AddrAUS.d_sc_io 39%N = SA_A39_row.rd39_rowA resv.
Proof. cbv beta iota zeta delta [ZArmsModelSA.ZSTEPSA ZArmsModelSA.z_stepSA_all N.leb N.compare Pos.compare Pos.compare_cont SA_A39_row.rd39_rowA]. reflexivity. Qed.
Theorem operation_for request domain (native:0<=request<=32768 -> call_for request domain) d :
  requests d request -> (forall idx e g, SA_A39_model.rd39_w d=Some (idx,e) ->
    DslState.h_p e=Some (ZO_gz g) -> DslBytes.nthN idx (d_h d) DslState.h_empty=e ->
    domain (zt_sys (d_t d)) g) -> on_input d.
Proof.
  intros size covered F FB R s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 t3 t4 t5 t6 fr fc m
    ok sp block fp (c & mem) len frame fake inv ((cursor & alloc & out) & live) bits reserved -> -> frm cap gzip kit.
  eapply (BufferContractAU.implMDA_ext37 R _ (ZArmsModelSA.ZSTEPSA resv AddrAUS.d_sc_io 39%N d));
    [intros;apply GzipModel.capped_step;[lia|apply cap;lia]|].
  rewrite row,SA_A39_row.rd39_row.
  refine (DriverAstrReadSelectAU.select F FB R d s m c sv (SA_A39_row.rd39_tail resv) (DriverAstrReadOutputAU.post F FB R d m sv) ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
    s6 s7 s8 s9 (wz SHB) t3 t4 t5 t6 fr fc ok sp block len fp mem (ex_intro _ lo (ex_intro _ mid frame)) fake inv cursor live frm _).
  intros w n keep p dx cx Rx mx fy frx ry u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6
    drawn width len_range addr pk fp' mem' frame' fake' kept effect valid form handles target source.
  destruct w as [[idx e]|].
  - destruct source as (g & src). pose proof src as (pos & slot & ne & kind & payload & entry & pointed).
    assert (chosen:n=request) by (rewrite width;apply (size idx e g);[symmetry;exact drawn|exact payload]). rewrite chosen in len_range |- *.
    rewrite (proj2 (Z.eqb_neq p 0) ltac:(lia)). apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix. unfold arm_regsSAU. do 7 zstep. apply ExecF.evtF_done.
    eapply (native len_range F FB R d m sv Rx dx s mx cx idx e g p keep);try eassumption.
    + eapply FrameAlignment.AU.arm_frame_aligned;exact mem.
    + rewrite (ArmKitPA.mf_feA _ _ _ effect);exact (proj2 (ArmKitPA.mf_pcA _ _ _ effect)).
    + unfold ARM_OUT_MAX,ARM_NOTES_MAX in out;lia.
    + pose proof (ArmKitPA.mf_alloc_nA _ _ _ effect);lia.
    + exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverDispatchA.exit_kit_keep _ _ _ _ kit kept (minv_glob_shzSAU lr hp AI _ _ _ _ _ (ex_intro _ _ mem'))).
    + rewrite (ArmKitPA.mf_stepsA _ _ _ effect);exact (proj1 gzip).
    + rewrite (ArmKitPA.mf_stepsA _ _ _ effect). apply (proj2 gzip idx g slot);rewrite <-handles,entry;exact payload.
    + rewrite (ArmKitPA.mf_progA _ _ _ effect);exact live.
    + rewrite target. eapply covered;[symmetry;exact drawn|exact payload|now rewrite <-handles].
  - subst p. cbn [Z.eqb]. unfold SA_A39_row.rd39_tail. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_ret,ExecF.evtF_done.
    eapply DriverAstrReadOutputAU.exit_at with (k:=0);try eassumption;unfold DslState.DSL_SKIP;lia.
Qed.
Theorem operation_at request cases (native:0<=request<=32768 -> call_at request cases) d :
  requests d request -> selected d cases -> on_input d.
Proof.
  intros size covered. apply (operation_for request (fun _ g=>cases g) native d size).
  intros i e g draw payload _. exact (covered i e g draw payload).
Qed.
Theorem operation cases (native:call cases) d : zero_requests d -> selected d cases -> on_input d.
Proof. exact (operation_at 0 cases (fun _=>native) d). Qed.
Theorem missing d : selected d (fun _=>False) -> on_input d.
Proof.
  intros none. eapply operation with (cases:=fun _=>False);[unfold call,call_at,call_for,site_for;intros;contradiction| |exact none].
  intros idx e g drawn found;exfalso;exact (none idx e g drawn found).
Qed.
End Read.
