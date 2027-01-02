(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Ports.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipState Require Fields.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require RewindSpecA GzStateA.
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSA GzCallInstSA GzRepsCA RewindSpecA GzCallA.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipRewind Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Shadow.
Open Scope Z_scope.

Module C := GzCallInstSA.
Section Adapter.
Context {rc : runConstT}.
Variable resv : list (Z * Z).
Variable depth : Z.
#[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).
Definition native : Prop :=
  @RewindSpecA.gzrewind_spec_sA_stmt rc (C.gzc_AHEAPA AI) (C.gzc_apresA AI)
    C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA
    C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_RATPA AciLocaleSA.LOCP_SA RtCellsA.rt_cellsA C.gzc_glob_shzA
    ArmStmtSA.atraces_okA (fun L => AMalloc_iface.aresv_ok L resv) resv
    GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA depth.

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
Proof.
  let ty := statement_at t in
  split_statement ty ltac:(fun _ last =>
    lazymatch last with
    | ?impl ?k ?ms =>
        exact (k (fst (fst (fst out))) (snd (fst (fst out))) (snd (fst out)) (snd out))
    end).
Defined.

Definition run (t : entry) (p : program) (Q : @response result -> Prop) :=
  implMDA (range t) (ZHooksS.zliftS (amallocD resv) afreeD ZHooksD.G0 p (world t)) (process t)
    (fun v st rng ms => Q (v, st, rng, ms))
    (at_pc (seg_rom psegsAS) (r t) (Z_to_bv 64 AddrAS.f_gzrewind) (x10 (r t))).

Definition state_bytes t :=
  C.gzc_aclientA AI (GzCallA.gz_blocksA (blocks t) (owned t) (frames t)) (bv_unsigned (x2 (r t))).
Definition changes t a :=
  GzStateBlkA.gzfpA (LibBlkMapA.bmapA (DState.d_blocks (world t)) (owned t)) (ptr t) (stream t) a \/
  GzCallA.gz_xsysA C.gzc_sched_fpA C.gzc_errno_addrA C.gzc_sys_fpA (x4 (r t)) a.

Definition machine : Hooked.layout request program.
Proof.
  refine {| Hooked.context := entry; Hooked.response := @response result; Hooked.argument := stream;
    Hooked.memory := fun t => mem (r t); Hooked.scratch := fun t => Preserve.footprint (state_bytes t) (changes t);
    Hooked.valid := pre; Hooked.run := run; Hooked.returns := post; Hooked.after := fun out => ms_mem (snd out) |}.
  - intros t p Q Q' Run K.
    unfold run, implMDA in *. eapply implF_epost_mono; [exact Run|].
    intros [v st] rng ms. exact (K (v,st,rng,ms)).
  - intros t [[[[[value g] d] st] rng] ms] H.
    unfold post, RewindSpecA.gz_seek_postA in H.
    cbn [fst snd] in H.
    Operation.expose_memory H ms. apply Preserve.preserve. intros a Range Client Outside.
    match goal with K : context [GzCallA.gz_call_postA] |- _ =>
      destruct (proj1 K) as (_ & _ & _ & _ & _ & _ & Keep & _);
      exact (proj1 (Keep a Range Client Outside)) end.
Defined.

Definition image : layout.
Proof.
  Fields.checked (fun g : request => g) machine psegsAS ptr stream r pre (fun v : result => snd v).
  - unfold pre, RewindSpecA.gz_seek_preA, RewindSpecA.seek_repA; Fields.extract GzStateA.gzrepA.
  - unfold RewindSpecA.seek_repA in *. Fields.recover GzStateA.gzrepA.
Defined.

Theorem lift : native -> contract image.
Proof.
  intro Run. apply Ports.lift. intros t Valid.
  change (run t (model (stream t)) (post t)).
  unfold native, RewindSpecA.gzrewind_spec_sA_stmt in Run.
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
