(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Ports.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipState Require Fields.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzStateAU.
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU GzCallInstSAU GzRepsCAU GzClearerrSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf Binders Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Preserve Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipClear Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipClear Require Footprint.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Shadow.
Open Scope Z_scope.

Module C := GzCallInstSAU.
Section Adapter.
Context {rc : runConstT}.
Variable resv : list (Z * Z).
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
Definition native : Prop :=
  @GzClearerrSAU.gzclearerr_stmtSAU rc (C.gzc_AHEAPA AI) (C.gzc_apresA AI)
    C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA
    C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_RATPA RtCellsA.rt_cellsA C.gzc_glob_shzA
    ArmStmtSAU.atraces_okA (fun L => AMalloc_iface.aresv_ok L resv) resv
    GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA.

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

Definition post (t : entry) (out : @response request) : Prop.
Proof.
  let ty := statement_at t in
  split_statement ty ltac:(fun _ last =>
    lazymatch last with
    | ?impl ?k ?ms =>
        exact (k (fst (fst (fst out))) (snd (fst (fst out))) (snd (fst out)) (snd out))
    end).
Defined.

Definition run (t : entry) (p : program) (Q : @response request -> Prop) :=
  implMDA (range t) (ZHooksS.zliftS (amallocD resv) afreeD ZHooksD.G0 p (world t)) (process t)
    (fun v st rng ms => Q (v, st, rng, ms))
    (at_pc (seg_rom psegsAUS) (r t) (Z_to_bv 64 AddrAUS.f_gzclearerr) (x10 (r t))).

Definition machine : Hooked.layout request program.
Proof.
  refine {| Hooked.context := entry; Hooked.response := @response request; Hooked.argument := stream;
    Hooked.memory := fun t => mem (r t); Hooked.scratch := fun t => Footprint.scratch (ptr t);
    Hooked.valid := pre; Hooked.run := run; Hooked.returns := post; Hooked.after := fun out => ms_mem (snd out) |}.
  - intros t p Q Q' Run K.
    unfold run, implMDA in *. eapply implF_epost_mono; [exact Run|].
    intros [v st] rng ms. exact (K (v,st,rng,ms)).
  - intros t [[[[g d] st] rng] ms] H.
    unfold post, GzClearerrSAU.gzclearerr_postSAU in H.
    cbn [fst snd] in H.
    Operation.expose_memory H ms. apply Preserve.preserve. intros a _ A B. eauto.
Defined.

Definition image : layout.
Proof.
  Fields.checked (fun g : request => g) machine psegsAUS ptr stream r pre (fun g : request => g).
  - unfold pre; Fields.extract GzStateAU.gzrepA.
  - Fields.recover GzStateAU.gzrepA.
Defined.

Theorem lift : native -> contract image.
Proof.
  intro Run. apply Ports.lift. intros t Valid.
  change (run t (model (stream t)) (post t)).
  unfold native, GzClearerrSAU.gzclearerr_stmtSAU in Run.
  apply_premises Run Valid.
Qed.

Theorem lower : contract image -> native.
Proof.
  intro H. intros until B.
  pack_premises ltac:(fun facts =>
    Leaf.with_registers ltac:(fun rs tag k =>
      exact (Ports.lower _ _ H (here L RNG rs st d LB LBL FK p g lo B) facts))).
Qed.
End Adapter.
