(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU GzRepsC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf Binders Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Preserve Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipStage Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Direct.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require GzipDirect.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipVacate Require Site.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Ports Factor Resource Handle.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipState Require Fields.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzReadSUW GzRocDSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipStage Require Skip Ubsan.
Import Site.DirectSite.
Local Open Scope Z_scope.

Module C := GzCallConcU.
Section Adapter.
Context {rc : runConstT}.
#[local] Abbreviation reader f := (f C.gzc_RHEAPU C.gzc_rpresU C.gzc_lbl_relU C.gzc_sched_repU C.gzc_sched_fpU
    C.gzc_rauxv_okU C.gzc_RATPU C.gzc_prelro0U C.gzc_rclientU C.gzc_bmapU
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC).
Definition native : Prop := reader (@GzReadSUW.gz_skip_stmtSUW2 rc) GzRocDSU.GZSKIP_DEPTH_U.

Section Registers.
Variables arg1 arg2 : word.
Variables f turns : nat.
Ltac statement_at t :=
  let rs := constr:(r t) in
  let body := at_arguments native (ptr t,stream t,arg1,arg2,f,turns) in
  lazymatch body with
  | ?F -> ?S -> ?call =>
    let ty := at_arguments call (world t,process t,blocks t,owned t,mem rs,rs,low t,budget t) in
    constr:(F -> S -> ty)
  end.

Definition pre (t : entry) : Prop.
Proof. let ty := statement_at t in read_pre ty. Defined.

Definition post (t : entry) (out : @response result) : Prop.
Proof. let ty := statement_at t in GzipDirect.read_post ty out. Defined.

Definition machine : Hooked.layout request program.
Proof.
  refine (GzipDirect.image psegsUS AddrUS.f_gz_skip r world process
    (fun t (p : program) => p) stream Ubsan.state_bytes Ubsan.changes pre post _).
  intros t [[[[value g] d] st] ms] H.
  hnf in H; cbn [fst snd] in H.
  all: Operation.expose_memory H ms; apply Preserve.preserve; intros a Range Client Outside;
  match goal with K : context [GzCallP.gz_call_post] |- _ =>
    destruct (proj1 K) as (_ & _ & _ & _ & _ & Keep & _);
    exact (proj1 (C.gzc_rpres_clientU _ _ _ _ _ a Keep Range Client Outside)) end.
Defined.

Definition image : layout.
Proof.
  Fields.direct (fun g : request => g) machine psegsUS
    (fun t : entry => ptr t) (fun t : entry => stream t) (fun t : entry => r t)
    pre (fun v : result => snd v).
  - unfold pre, GzReadP.rep; Fields.extract GzStateP.gzrep.
  - unfold GzReadPW2.rd_hpostW2, GzReadP.rd_hpost, GzReadP.rep in *;
      Fields.recover GzStateP.gzrep.
Defined.

End Registers.

Definition calls := forall a1 a2 f turns, Skip.contract f turns (image a1 a2 f turns).
Theorem lift : native -> calls.
Proof.
  intros Run a1 a2 f turns. apply Ports.lift. intros t [F [S Valid]].
  specialize (Run (ptr t) (stream t) a1 a2 f turns F S).
  hnf in Run. apply_premises Run Valid.
Qed.

Theorem lower : calls -> native.
Proof.
  intros H p g a1 a2 f turns F0 S0. intros until B.
  pack_premises ltac:(fun facts =>
    Leaf.with_registers ltac:(fun rs tag k =>
      exact (Ports.lower _ _ (H a1 a2 f turns) (here rs st d LB LBL p g lo B)
        (conj F0 (conj S0 facts))))).
Qed.
End Adapter.
