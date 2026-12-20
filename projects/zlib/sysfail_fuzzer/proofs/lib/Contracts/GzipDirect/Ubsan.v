(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Ports.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipState Require Fields.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRocDSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU GzRepsC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzDirectKeepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf Binders Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Preserve Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipDirect Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Direct.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require GzipDirect.
Local Open Scope Z_scope.

Module C := GzCallConcU.
Section Adapter.
Context {rc : runConstT}.
Definition native : Prop :=
  @GzDirectKeepU.gzdirect_stmtSUK rc
    C.gzc_RHEAPU C.gzc_rpresU C.gzc_lbl_relU C.gzc_sched_repU C.gzc_sched_fpU
    C.gzc_rauxv_okU C.gzc_RATPU C.gzc_prelro0U C.gzc_bmapU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC GzRocDSU.GZLOOK_DEPTH_U.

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
Proof. let ty := statement_at t in Hook.GzipDirect.read_post ty out. Defined.

Definition state_bytes t a := ptr t <= a < ptr t + 248.
Definition changes t (_ : Z) := GzqS.gzdirect_looks (stream t) = true.

Definition machine : Hooked.layout request program.
Proof.
  refine (Hook.GzipDirect.image psegsUS AddrUS.f_gzdirect r world process
    (fun t (p : program) => p) (fun t => stream t) state_bytes changes pre post _).
  intros t [[[[value g] d] st] ms] H.
  unfold post, GzDirectKeepU.gzdirect_postSUK in H.
  cbn [fst snd] in H.
  Operation.expose_memory H ms. apply Preserve.preserve. intros a _ A B.
  unfold changes in B.
  assert (No : GzqS.gzdirect_looks (stream t) = false) by
    (destruct (GzqS.gzdirect_looks (stream t)); [contradiction|reflexivity]).
  match goal with Keep : GzqS.gzdirect_looks _ = false -> _ |- _ => exact (proj1 (Keep No) a A) end.
Defined.

Definition image : layout.
Proof.
  Fields.direct (fun g : request => g) machine psegsUS ptr stream r pre (fun v : result => snd v).
  - unfold pre; Fields.extract GzStateP.gzrep.
  - Fields.recover GzStateP.gzrep.
Defined.

Theorem lift : native -> contract image.
Proof.
  intro Run. apply Ports.lift. intros t Valid.
  unfold native, GzDirectKeepU.gzdirect_stmtSUK in Run.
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
