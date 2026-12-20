(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzReadSAU LayoutA.
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU GzCallInstSAU GzRepsCAU GzCallAU GzReadSAUW2.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked Resource Ports Sink Granular.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Preserve Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipRead Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Shadow.
Open Scope Z_scope.

Module C := GzCallInstSAU.
Section Adapter.
Context {rc : runConstT}.
Variable resv : list (Z * Z).
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
Variable depth : Z.
Definition native : Prop :=
  @GzReadSAUW2.gz_read_stmtSAUW2K rc (C.gzc_AHEAPA AI) (C.gzc_apresA AI)
    C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA
    C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA
    ArmStmtSAU.atraces_okA (fun L => AMalloc_iface.aresv_ok L resv) (C.gzc_aclientA AI)
    AciLocaleSAU.LOCP_SAU resv GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA depth.

Record entry := here {
  arena : ABase.alayout; range : footprint;
  r : registers;
  process : PStateA;
  world : DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj;
  blocks : list (AsanCtrl.aptr * Z * Z); owned : list (AsanCtrl.aptr * Z * Z);
  frames : list ABase.ablock;
  ptr : Z; stream : GzStateS.gzst; destination : word; length_word : word; buffer : Z; count : Z; fuel : nat; skip : nat; low : Z; budget : Z
}.

Ltac statement_at t :=
  let s := constr:(r t) in
  let args := constr:((
    arena t,range t,world t,process t,blocks t,owned t,frames t,mem s,
    s,low t,budget t)) in
  let outer := at_arguments native (ptr t,stream t,destination t,length_word t,buffer t,count t) in
  let bind tail := let inner := at_arguments tail (fuel t,skip t) in
    lazymatch inner with ?F -> ?S -> ?body =>
      let ty := at_arguments body args in constr:(F -> S -> ty) end in
  lazymatch outer with
  | ?A -> ?B -> ?C -> ?tail => let ty := bind tail in constr:(A -> B -> C -> ty)
  end.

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
  implMDA (range t) (ZHooksS.zliftS (amallocD resv) afreeD ZHooksD.G0 (p (fuel t) (skip t)) (world t)) (process t)
    (fun v st rng ms => Q (v, st, rng, ms))
    (at_pc (seg_rom psegsAUS) (r t) (Z_to_bv 64 AddrAUS.f_gz_read) (x10 (r t))).

Definition state_bytes t :=
  C.gzc_aclientA AI (GzCallAU.gz_blocksA (blocks t) (owned t) (frames t)) (bv_unsigned (x2 (r t))).
Definition changes t a :=
  (GzStateBlkA.gzfpA (LibBlkMapA.bmapA (DState.d_blocks (world t)) (owned t)) (ptr t) (stream t) a \/
    GzReadP.in_buf (buffer t) (count t) a) \/
  GzCallAU.gz_xsysA C.gzc_sched_fpA C.gzc_errno_addrA C.gzc_sys_fpA (x4 (r t)) a.

Definition abi : Hooked.layout request program.
Proof.
  refine {| Hooked.context := entry; Hooked.response := @response result; Hooked.argument := fun t => read (stream t) (count t);
    Hooked.memory := fun t => mem (r t); Hooked.scratch := fun t => Preserve.footprint (state_bytes t) (changes t);
    Hooked.valid := pre; Hooked.run := run; Hooked.returns := post; Hooked.after := fun out => ms_mem (snd out) |}.
  - intros t p Q Q' Run K.
    unfold run, implMDA in *. eapply implF_epost_mono; [exact Run|].
    intros [v st] rng ms. exact (K (v,st,rng,ms)).
  - intros t [[[[[value g] d] st] rng] ms] H.
    hnf in H.
    cbn [fst snd] in H.
    Operation.expose_memory H ms. apply Preserve.preserve. intros a Range Client Outside.
    match goal with K : context [GzCallAU.gz_call_postA] |- _ =>
      destruct (proj1 K) as (_ & _ & _ & _ & _ & _ & Keep & _);
      exact (proj1 (Keep a Range Client Outside)) end.
Defined.

Definition image : layout.
Proof.
  refine (Sink.bind observe abi psegsAUS buffer count
    (fun t => Resource.Build_resource (Sink.room psegsAUS (buffer t) (count t))
      (Granular.block psegsAUS (LayoutA.amem_rng (buffer t) (count t)) (buffer t) (count t)))
    (fun out => fst (fst (fst (fst out)))) _ (fun _ _ h => h) _).
  - intro t. change (Hooked.valid abi t) with (pre t).
    cbv beta iota zeta delta [pre GzReadSAU.buf_preA].
    Sink.resources psegsAUS (mem (r t)) (buffer t) (count t)
      (holds (Granular.block psegsAUS (LayoutA.amem_rng (buffer t) (count t)) (buffer t) (count t)) (mem (r t))).
  - intros t [[[[[value g] d] st] rng] ms] H.
    hnf in H. cbn [fst snd] in H.
    Operation.expose_memory H ms. apply Sink.clip. apply Sink.unpack. match goal with W : GzReadSAU.buf_bytesA _ value _ |- _ => exact W end.
Defined.

Theorem lift : native -> contract image.
Proof.
  intro Run. apply Ports.lift. intros t Valid.
  change (run t (model (read (stream t) (count t))) (post t)).
  hnf in Run.
  specialize (Run (ptr t) (stream t) (destination t) (length_word t) (buffer t) (count t)).
  destruct Valid as (A & B & C0 & F0 & S0 & Valid). specialize (Run A B C0 (fuel t) (skip t) F0 S0).
  hnf in Run.
  apply_premises Run Valid.
Qed.

Theorem lower : contract image -> native.
Proof.
  intros H p g dst n b len A0 B0 C0 f sf F0 S0. intros until B.
  pack_premises ltac:(fun facts =>
    Leaf.with_registers ltac:(fun rs tag k =>
      exact (Ports.lower _ _ H (here L RNG rs st d LB LBL FK p g dst n b len f sf lo B)
        (conj A0 (conj B0 (conj C0 (conj F0 (conj S0 facts)))))))).
Qed.
End Adapter.
