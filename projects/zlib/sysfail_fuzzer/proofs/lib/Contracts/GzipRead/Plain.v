(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRocDS GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallConcP GzRepsC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf Binders Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked Resource Ports Sink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Preserve Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipRead Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Direct.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require GzipDirect.
Open Scope Z_scope.

Module C := GzCallConcP.
Section Adapter.
Context {rc : runConstT}.
Definition native : Prop :=
  @GzReadPW2.gz_read_stmtPW2 rc psegsS AddrPS.d_fabsent
    C.gzc_RHEAP C.gzc_rpres C.gzc_lbl_rel C.gzc_sched_rep C.gzc_sched_fp
    C.gzc_rauxv_ok C.gzc_RATP C.gzc_prelro0 C.gzc_rclient C.gzc_bmap
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_infrepC
    AddrPS.f_gz_read GzRocDS.GZREAD_DEPTH_P.

Record entry := here {
  r : registers;
  process : PState;
  world : DState.dstate bptr DslZlibS.zt DslZlibS.zobj; blocks : list block; owned : list block;
  ptr : Z; stream : GzStateS.gzst; destination : word; length_word : word; buffer : Z; count : Z; fuel : nat; skip : nat; low : Z; budget : Z
}.

Ltac statement_at t :=
  let s := constr:(r t) in
  let args := constr:((
    world t,process t,blocks t,owned t,mem s,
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
Proof. let ty := statement_at t in GzipDirect.read_post ty out. Defined.

Definition state_bytes t :=
  C.gzc_rclient (blocks t ++ owned t) (bv_unsigned (x2 (r t))).
Definition changes t a :=
  (GzStateP.gzfp (C.gzc_bmap (DState.d_blocks (world t)) (owned t)) (ptr t) (stream t) a \/
    GzReadP.in_buf (buffer t) (count t) a) \/
  GzCallP.gz_xsys AddrPS.d_fabsent C.gzc_sched_fp (x4 (r t)) a.

Definition abi : Hooked.layout request program.
Proof.
  refine (GzipDirect.image psegsS AddrPS.f_gz_read r world process
    (fun t (p : program) => (p (fuel t) (skip t))) (fun t => read (stream t) (count t)) state_bytes changes pre post _).
  intros t [[[[value g] d] st] ms] H.
  hnf in H.
  cbn [fst snd] in H.
  Operation.expose_memory H ms. apply Preserve.preserve. intros a Range Client Outside.
  match goal with K : context [GzCallP.gz_call_post] |- _ =>
    destruct (proj1 K) as (_ & _ & _ & _ & _ & Keep & _);
    exact (proj1 (C.gzc_rpres_client _ _ _ _ _ a Keep Range Client Outside)) end.
Defined.

Definition image : layout.
Proof.
  refine (Sink.bind observe abi psegsS buffer count
    (fun t => Resource.Build_resource (Sink.room psegsS (buffer t) (count t))
      emp)
    (fun out => fst (fst (fst out))) _ (fun _ _ h => h) _).
  - intro t. change (Hooked.valid abi t) with (pre t).
    cbv beta iota zeta delta [pre GzReadP.buf_pre].
    Sink.resources psegsS (mem (r t)) (buffer t) (count t)
      True.
  - intros t [[[[value g] d] st] ms] H.
    hnf in H. cbn [fst snd] in H.
    Operation.expose_memory H ms. apply Sink.clip. apply Sink.unpack. match goal with W : GzReadP.buf_bytes _ _ value _ |- _ => exact W end.
Defined.

Theorem lift : native -> contract image.
Proof.
  intro Run. apply Ports.lift. intros t Valid.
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
      exact (Ports.lower _ _ H (here rs st d LB LBL p g dst n b len f sf lo B)
        (conj A0 (conj B0 (conj C0 (conj F0 (conj S0 facts)))))))).
Qed.
End Adapter.
