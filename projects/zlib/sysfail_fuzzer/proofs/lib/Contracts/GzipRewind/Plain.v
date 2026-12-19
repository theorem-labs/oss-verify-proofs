(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Ports.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipState Require Fields.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzSeekPS.
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzSeekPSK.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallConcP GzRepsC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf Binders Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Preserve Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipRewind Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Direct.
Open Scope Z_scope.

Module C := GzCallConcP.
Section Adapter.
Context {rc : runConstT}.
Definition native : Prop :=
  @GzSeekPSK.gzrewind_spec_sK_stmt rc
    psegsS AddrPS.d_fabsent AddrPS.f_gzrewind
    C.gzc_RHEAP C.gzc_rpres C.gzc_lbl_rel C.gzc_bmap C.gzc_sched_rep C.gzc_sched_fp
    C.gzc_rauxv_ok C.gzc_RATP C.gzc_prelro0
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_infrepC
    8208.

Record entry := here {
  r : registers;
  process : PState;
  world : DState.dstate bptr DslZlibS.zt DslZlibS.zobj; blocks : list block; owned : list block;
  ptr : Z; stream : request; low : Z; budget : Z
}.

Ltac statement_at t :=
  let s := constr:(r t) in
  let args := constr:((
    s,mem s,process t,world t,blocks t,owned t,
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
        exact (k (fst (fst out)) (snd (fst out)) (snd out))
    end).
Defined.

Definition run (t : entry) (p : program) (Q : @response result -> Prop) :=
  implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 p (world t)) (process t)
    (fun v st ms => Q (v, st, ms))
    (at_pc (seg_rom psegsS) (r t) (Z_to_bv 64 AddrPS.f_gzrewind) (x10 (r t))).

Definition state_bytes t :=
  C.gzc_rclient (blocks t ++ owned t) (bv_unsigned (x2 (r t))).
Definition changes t a :=
  GzStateP.gzfp (C.gzc_bmap (DState.d_blocks (world t)) (owned t)) (ptr t) (stream t) a \/
  GzCallP.gz_xsys AddrPS.d_fabsent C.gzc_sched_fp (x4 (r t)) a.

Definition machine : Hooked.layout request program.
Proof.
  refine {| Hooked.context := entry; Hooked.response := @response result; Hooked.argument := stream;
    Hooked.memory := fun t => mem (r t); Hooked.scratch := fun t => Preserve.footprint (state_bytes t) (changes t);
    Hooked.valid := pre; Hooked.run := run; Hooked.returns := post; Hooked.after := fun out => ms_mem (snd out) |}.
  - intros t p Q Q' Run K.
    eapply implM_mono; [exact Run|]. intros v st ms. exact (K (v,st,ms)).
  - intros t [[[[value g] d] st] ms] H.
    unfold post, GzSeekPSK.gz_seek_postK in H.
    cbn [fst snd] in H.
    Operation.expose_memory H ms. apply Preserve.preserve. intros a Range Client Outside.
    match goal with K : context [GzCallP.gz_call_post] |- _ =>
      destruct (proj1 K) as (_ & _ & _ & _ & _ & Keep & _);
      exact (proj1 (C.gzc_rpres_client _ _ _ _ _ a Keep Range Client Outside)) end.
Defined.

Definition image : layout.
Proof.
  Fields.direct (fun g : request => g) machine psegsS ptr stream r pre (fun v : result => snd v).
  - unfold pre, GzSeekPS.gz_seek_pre; Fields.extract GzStateP.gzrep.
  - Fields.recover GzStateP.gzrep.
Defined.

Theorem lift : native -> contract image.
Proof.
  intro Run. apply Ports.lift. intros t Valid.
  change (run t (model (stream t)) (post t)).
  unfold native, GzSeekPSK.gzrewind_spec_sK_stmt in Run.
  apply_premises Run Valid.
Qed.

Theorem lower : contract image -> native.
Proof.
  intro H. intros until B.
  pack_premises ltac:(fun facts =>
    Leaf.with_registers ltac:(fun rs tag k =>
      exact (Ports.lower _ _ H (here rs st d LB LBL p g lo B) facts))).
Qed.
End Adapter.
