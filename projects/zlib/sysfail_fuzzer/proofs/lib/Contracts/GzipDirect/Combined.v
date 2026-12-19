(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Ports.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipState Require Fields.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzStateAU.
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU GzCallInstSAU GzRepsCAU GzDirectSAUK.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf Binders Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Preserve Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipDirect Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Shadow.
Local Open Scope Z_scope.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Guard.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require GzipShadow.
Module C := GzCallInstSAU.
Section Adapter.
Context {rc : runConstT}.
Variable resv : list (Z * Z).
Variable depth : Z.
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
Definition native : Prop :=
  @GzDirectSAUK.gzdirect_stmtSAUK rc (C.gzc_AHEAPA AI) (C.gzc_apresA AI)
    C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA
    C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA
    ArmStmtSAU.atraces_okA (fun L => AMalloc_iface.aresv_ok L resv) AciLocaleSAU.LOCP_SAU resv
    GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA depth.

Record entry := here {
  arena : ABase.alayout; range : footprint;
  r : registers;
  process : PStateA;
  world : DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj;
  blocks : list (AsanCtrl.aptr * Z * Z); owned : list (AsanCtrl.aptr * Z * Z);
  frames : list ABase.ablock;
  ptr : Z; stream : request; low : Z; budget : Z
}.

Ltac statement_at t :=
  let s := constr:(r t) in
  let args := constr:((
    arena t, range t,
    s,mem s,process t,world t,blocks t,owned t,
    frames t,
    ptr t,stream t,low t,budget t)) in
  at_arguments native args.

Definition pre (t : entry) : Prop.
Proof. let ty := statement_at t in read_pre ty. Defined.

Definition post (t : entry) (out : @response result) : Prop.
Proof. let ty := statement_at t in GzipShadow.read_post ty out. Defined.

Definition initial (t : entry) : machine_state.
Proof. let ty := statement_at t in GzipShadow.read_start ty. Defined.

Definition state_bytes t a := ptr t <= a < ptr t + 248.
Definition changes t (_ : Z) := GzqS.gzdirect_looks (stream t) = true.

Definition machine : Hooked.layout request program.
Proof.
  refine (GzipShadow.image DAUSImg.psegsAUS AProto.fstepS
    resv world range process initial (fun t => mem (r t))
    (fun _ (p : program) => p) stream state_bytes changes pre post _).
  intros t [[[[[value g] d] st] rng] ms] H.
  unfold post, GzDirectSAUK.gzdirect_postSAUK in H.
  cbn [fst snd] in H.
  Operation.expose_memory H ms. apply Preserve.preserve. intros a _ A B.
  unfold changes in B.
  assert (No : GzqS.gzdirect_looks (stream t) = false) by
    (destruct (GzqS.gzdirect_looks (stream t)); [contradiction|reflexivity]).
  match goal with Keep : GzqS.gzdirect_looks _ = false -> _ |- _ => exact (proj1 (Keep No) a A) end.
Defined.

Definition image : layout.
Proof.
  Fields.checked (fun g : request => g) machine psegsAUS ptr stream r pre (fun v : result => snd v).
  - unfold pre; Fields.extract GzStateAU.gzrepA.
  - Fields.recover GzStateAU.gzrepA.
Defined.

Variable runtime : (word -> option byte) -> word -> Prop.
Variable p : Z.
Variable g : request.
Variable d : DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj.
Variable st : PStateA.

Definition native_at : Prop.
Proof.
  let ty := eval hnf in native in
  lazymatch ty with
  | forall L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
      sx dx LB LBL FK px gx,
      @?rest L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
        sx dx LB LBL FK px gx =>
    exact (forall L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
      LB LBL FK, runtime m tp ->
      rest L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
        st d LB LBL FK p g)
  end.
Defined.

Definition selected :=
  GzipState.Spec.restrict (fun g => g) image (fun t => ptr t = p /\ stream t = g /\ world t = d /\ process t = st /\
    runtime (mem (r t)) (x4 (r t))).

Theorem verify : native_at -> contract selected.
Proof.
  intro Native. apply Ports.lift. intros t [(P & G & D & S & Pin) Valid].
  change (Hooked.run machine t (model (stream t)) (post t)).
  unfold native_at in Native. rewrite <- P, <- G, <- D, <- S in Native.
  let regs := constr:(r t) in
  pose proof (Native (arena t) (range t)
    (x1 regs) (x2 regs) (x3 regs) (x4 regs) (x5 regs) (x6 regs) (x7 regs) (x8 regs) (x9 regs) (x10 regs) (x11 regs)
    (x12 regs) (x13 regs) (x14 regs) (x15 regs) (x16 regs) (x17 regs) (x18 regs) (x19 regs) (x20 regs) (x21 regs)
    (x22 regs) (x23 regs) (x24 regs) (x25 regs) (x26 regs) (x27 regs) (x28 regs) (x29 regs) (x30 regs) (x31 regs)
    (fr regs) (fc regs) (mem regs) (blocks t) (owned t) (frames t) Pin (low t) (budget t)) as Call.
  apply_premises Call Valid.
Qed.

Theorem lower : contract selected -> native_at.
Proof.
  intro H. intros L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    LB LBL FK Pin lo B.
  pack_premises ltac:(fun facts =>
    Leaf.with_registers ltac:(fun rs tag k =>
      exact (Ports.lower _ _ H (here L RNG rs st d LB LBL FK p g lo B)
        (conj (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl Pin)))) facts)))).
Qed.
End Adapter.
