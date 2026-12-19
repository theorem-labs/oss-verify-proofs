(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU GzCallInstSAU GzRepsCAU GzCallAU GzStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf Binders Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Preserve Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipReport Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require GzipShadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipVacate Require Site.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Ports Factor Resource Handle.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipState Require Fields.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzOpenSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Spec Require ReportCasesAU.
Import Site.ShadowSite.
Local Open Scope Z_scope.

Module C := GzCallInstSAU.
Section Adapter.
Context {rc : runConstT}.
Variable resv : list (Z * Z).
Variable accept : GzStateS.gzst -> Z -> option (list Z) ->
  DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj -> Prop.
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
Definition native : Prop :=
  @ReportCasesAU.gzerr_case_stmtA rc (C.gzc_AHEAPA AI) (C.gzc_apresA AI)
    C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_preA
    C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA
    C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA
    (fun L => AMalloc_iface.aresv_ok L resv) (C.gzc_aclientA AI) resv (fun _ _ => True)
    GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzStackDepthsSA.GZERROR_STACK_SA AciLocaleSAU.LOCP_SAU accept.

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
  C.gzc_aclientA AI (GzCallAU.gz_blocksA (blocks t) (owned t) (frames t)) (bv_unsigned (x2 (r t))).
Definition changes (t : caller) a :=
  GzOpenSAU.gz_error_xA (LibBlkMapA.bmapA (DState.d_blocks (world t)) (owned t)) (ptr t) (stream t) a \/
  GzCallAU.gz_xsysA C.gzc_sched_fpA C.gzc_errno_addrA C.gzc_sys_fpA (x4 (r t)) a.

Definition machine : Hooked.layout request program.
Proof.
  refine (GzipShadow.image DAUSImg.psegsAUS AProto.fstepS
    resv world range process initial (fun t => mem (r t))
    (fun t (p : program) => p) stream
    state_bytes changes pre post _).
  intros t [[[[g d] st] rng] ms] H.
  hnf in H; cbn [fst snd] in H.
  unfold GzOpenSAU.gz_error_postCA in H; cbn [fst snd] in H;
  Operation.expose_memory H ms; apply Preserve.preserve; intros a Range Client Outside;
  match goal with K : context [GzOpenSAU.cpostA] |- _ =>
    destruct (proj1 K) as (_ & _ & _ & _ & _ & _ & Keep & _);
    exact (proj1 (Keep a Range Client Outside)) end.
Defined.

Definition image : layout.
Proof.
  refine (GzipState.Spec.bind (fun g : request => g) machine psegsAUS
    (fun t : caller => ptr t) (fun t : caller => Handle.checked psegsAUS (ptr t) 248)
    (fun r : @response result => fst (fst (fst (fst r)))) _ _).
  - intro t. change (Factor.factor (pre t) (holds (Resource.footprint
      (Resource.Build_resource (GzipState.Spec.fields psegsAUS (ptr t) (stream t)) (Handle.checked psegsAUS (ptr t) 248))) (mem (r t)))).
    unfold pre, GzOpenSAU.repA. Fields.extract GzStateAU.gzrepA.
  - intros t [[[[g d] st] rng] ms] H. hnf in H. cbn [fst snd] in H.
    unfold GzOpenSAU.gz_error_postCA, GzOpenSAU.repA in H.
    cbn [fst snd] in H. Operation.expose_memory H ms. Fields.recover GzStateAU.gzrepA.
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
