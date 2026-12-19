(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Ports.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipState Require Fields.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU GzRepsC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzClearerrSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf Binders Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Preserve Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipClear Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipClear Require Footprint.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Direct.
Open Scope Z_scope.

Module C := GzCallConcU.
Section Adapter.
Context {rc : runConstT}.
Definition native : Prop :=
  @GzClearerrSU.gzclearerr_stmtSU rc
    C.gzc_RHEAPU C.gzc_rpresU C.gzc_lbl_relU C.gzc_sched_repU C.gzc_sched_fpU
    C.gzc_rauxv_okU C.gzc_RATPU C.gzc_prelro0U C.gzc_bmapU GzRepsC.gz_defrepC GzRepsC.gz_infrepC.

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

Definition post (t : entry) (out : @response request) : Prop.
Proof.
  let ty := statement_at t in
  split_statement ty ltac:(fun _ last =>
    lazymatch last with
    | ?impl ?k ?ms =>
        exact (k (fst (fst out)) (snd (fst out)) (snd out))
    end).
Defined.

Definition run (t : entry) (p : program) (Q : @response request -> Prop) :=
  implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 p (world t)) (process t)
    (fun v st ms => Q (v, st, ms))
    (at_pc (seg_rom psegsUS) (r t) (Z_to_bv 64 AddrUS.f_gzclearerr) (x10 (r t))).

Definition machine : Hooked.layout request program.
Proof.
  refine {| Hooked.context := entry; Hooked.response := @response request; Hooked.argument := stream;
    Hooked.memory := fun t => mem (r t); Hooked.scratch := fun t => Footprint.scratch (ptr t);
    Hooked.valid := pre; Hooked.run := run; Hooked.returns := post; Hooked.after := fun out => ms_mem (snd out) |}.
  - intros t p Q Q' Run K.
    eapply implM_mono; [exact Run|]. intros v st ms. exact (K (v,st,ms)).
  - intros t [[[g d] st] ms] H.
    unfold post, GzClearerrSU.gzclearerr_postSU in H.
    cbn [fst snd] in H.
    Operation.expose_memory H ms. apply Preserve.preserve. intros a _ A B. eauto.
Defined.

Definition image : layout.
Proof.
  Fields.direct (fun g : request => g) machine psegsUS ptr stream r pre (fun g : request => g).
  - unfold pre; Fields.extract GzStateP.gzrep.
  - Fields.recover GzStateP.gzrep.
Defined.

Theorem lift : native -> contract image.
Proof.
  intro Run. apply Ports.lift. intros t Valid.
  change (run t (model (stream t)) (post t)).
  unfold native, GzClearerrSU.gzclearerr_stmtSU in Run.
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
