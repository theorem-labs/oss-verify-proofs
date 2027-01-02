(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSA GzCallInstSA GzRepsCA GzCallA GzStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ImplA RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf Binders Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Preserve Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipReport Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require GzipShadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipVacate Require Site.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Ports Factor Resource Handle.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipState Require Fields.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzOpenSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
Import Site.ShadowSite.
Local Open Scope Z_scope.

Module C := GzCallInstSA.
Section Adapter.
Context {rc : runConstT}.
Variable resv : list (Z * Z).
Variable accept : GzStateS.gzst -> Z -> option (list Z) ->
  DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj -> Prop.
#[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).
Definition entrypoint :=
  @GzOpenSA.gz_error_spec_sA_stmtD rc (C.gzc_AHEAPA AI) (C.gzc_apresA AI)
    C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_preA
    C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA
    C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSA.atraces_okA
    (fun L => AMalloc_iface.aresv_ok L resv) (C.gzc_aclientA AI) resv (fun _ _ => True)
    GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzStackDepthsSA.GZERROR_STACK_SA AciLocaleSA.LOCP_SA.

Definition native : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (L : ABase.alayout) (RNG : footprint) (m : heap) (st : PStateA)
    (d : DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj)
    (LB LBL : list (AsanCtrl.aptr * Z * Z)) (FK : list ABase.ablock)
    (p : Z) (g : GzStateS.gzst) (err : Z) (msg : option (list Z)) (lo B : Z),
    accept g err msg d ->
    ltac:(let ty := at_arguments entrypoint (ra,sp,gp,tp,t0,t1,t2,s0,s1,a0,a1,a2,a3,a4,a5,a6,a7,
      s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,t3,t4,t5,t6,F,fc,L,RNG,m,st,d,LB,LBL,FK,p,g,err,msg,lo,B) in exact ty).

#[local] Abbreviation caller := (@entry ABase.alayout ABase.ablock).

Section Arguments.
Variable code : Z.
Variable message : option (list Z).
Ltac statement_at t :=
  let rs := constr:(r t) in
  at_arguments native (rs,arena t,range t,mem rs,process t,world t,blocks t,owned t,frames t,
    ptr t,stream t,code,message,low t,budget t).

Definition pre (t : caller) : Prop.
Proof. let ty := statement_at t in read_pre ty. Defined.
Definition post (t : caller) (out : @response result) : Prop.
Proof. let ty := statement_at t in GzipShadow.read_post ty out. Defined.
Definition initial (t : caller) : machine_state.
Proof. let ty := statement_at t in GzipShadow.read_start ty. Defined.
Definition state_bytes (t : caller) :=
  C.gzc_aclientA AI (GzCallA.gz_blocksA (blocks t) (owned t) (frames t)) (bv_unsigned (x2 (r t))).
Definition changes (t : caller) a :=
  GzOpenSA.gz_error_xA (LibBlkMapA.bmapA (DState.d_blocks (world t)) (owned t)) (ptr t) (stream t) a \/
  GzCallA.gz_xsysA C.gzc_sched_fpA C.gzc_errno_addrA C.gzc_sys_fpA (x4 (r t)) a.

Definition machine : Hooked.layout request program.
Proof.
  refine (GzipShadow.image DASImg.psegsAS AProto.fstepS
    resv world range process initial (fun t => mem (r t))
    (fun t (p : program) => p) stream
    state_bytes changes pre post _).
  intros t [[[[g d] st] rng] ms] H.
  hnf in H; cbn [fst snd] in H.
  unfold GzOpenSA.gz_error_postCA in H; cbn [fst snd] in H;
  Operation.expose_memory H ms; apply Preserve.preserve; intros a Range Client Outside;
  match goal with K : context [GzOpenSA.cpostA] |- _ =>
    destruct (proj1 K) as (_ & _ & _ & _ & _ & _ & Keep & _);
    exact (proj1 (Keep a Range Client Outside)) end.
Defined.

Definition image : layout.
Proof.
  refine (GzipState.Spec.bind (fun g : request => g) machine psegsAS
    (fun t : caller => ptr t) (fun t : caller => Handle.checked psegsAS (ptr t) 248)
    (fun r : @response result => fst (fst (fst (fst r)))) _ _).
  - intro t. change (Factor.factor (pre t) (holds (Resource.footprint
      (Resource.Build_resource (GzipState.Spec.fields psegsAS (ptr t) (stream t)) (Handle.checked psegsAS (ptr t) 248))) (mem (r t)))).
    unfold pre, GzOpenSA.repA. Fields.extract GzStateA.gzrepA.
  - intros t [[[[g d] st] rng] ms] H. hnf in H. cbn [fst snd] in H.
    unfold GzOpenSA.gz_error_postCA, GzOpenSA.repA in H.
    cbn [fst snd] in H. Operation.expose_memory H ms. Fields.recover GzStateA.gzrepA.
Defined.
End Arguments.

Definition reports := forall code msg, contract code msg (image code msg).
Theorem lift : native -> reports.
Proof.
  intros Run code msg. apply Ports.lift. intros t Valid. hnf in Run. apply_premises Run Valid.
Qed.

Theorem lower : reports -> native.
Proof.
  intro H. intros until B.
  pack_premises ltac:(fun facts =>
    Leaf.with_registers ltac:(fun rs tag k =>
      exact (Ports.lower _ _ (H err msg) (@here ABase.alayout ABase.ablock L RNG rs st d LB LBL FK p g lo B) facts))).
Qed.
End Adapter.
