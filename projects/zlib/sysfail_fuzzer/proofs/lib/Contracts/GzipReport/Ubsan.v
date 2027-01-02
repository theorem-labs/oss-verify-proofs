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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipReport Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Direct.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require GzipDirect.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipVacate Require Site.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Ports Factor Resource Handle.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipState Require Fields.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzOpenSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS.
Import Site.DirectSite.
Local Open Scope Z_scope.

Module C := GzCallConcU.
Section Adapter.
Context {rc : runConstT}.
Variable str_out : Z -> Z -> Prop.
Variable depth : Z.
Definition native :=
  @GzOpenSU.gz_error_spec_sU_stmtD rc psegsUS AddrUS.d_fabsent C.gzc_RHEAPU
    C.gzc_rpresU C.gzc_lbl_relU C.gzc_sched_repU C.gzc_sched_fpU
    C.gzc_rauxv_okU str_out C.gzc_RATPU C.gzc_prelro0U C.gzc_rclientU AddrUS.f_gz_error
    C.gzc_bmapU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC depth.

Section Arguments.
Variable code : Z.
Variable message : option (list Z).
Ltac statement_at t :=
  let rs := constr:(r t) in
  at_arguments native (rs,mem rs,process t,world t,blocks t,owned t,
    ptr t,stream t,code,message,low t,budget t).

Definition pre (t : entry) : Prop.
Proof. let ty := statement_at t in read_pre ty. Defined.
Definition post (t : entry) (out : @response result) : Prop.
Proof. let ty := statement_at t in GzipDirect.read_post ty out. Defined.
Definition state_bytes t :=
  C.gzc_rclientU (blocks t ++ owned t) (bv_unsigned (x2 (r t))).
Definition changes t a :=
  GzOpenS.gz_error_x (C.gzc_bmapU (DState.d_blocks (world t)) (owned t)) (ptr t) (stream t) a \/
  GzCallP.gz_xsys AddrUS.d_fabsent C.gzc_sched_fpU (x4 (r t)) a.

Definition machine : Hooked.layout request program.
Proof.
  refine (GzipDirect.image psegsUS AddrUS.f_gz_error r world process
    (fun t (p : program) => p) stream state_bytes changes pre post _).
  intros t [[[g d] st] ms] H.
  hnf in H; cbn [fst snd] in H.
  destruct H as [? [? [_ [H _]]]]; unfold GzOpenS.gz_error_post in H; cbn [fst snd] in H;
  Operation.expose_memory H ms; apply Preserve.preserve; intros a Range Client Outside;
  match goal with K : context [GzOpenS.cpost] |- _ =>
    destruct (proj1 K) as (_ & _ & _ & _ & _ & Keep & _);
    exact (proj1 (C.gzc_rpres_clientU _ _ _ _ _ a Keep Range Client Outside)) end.
Defined.

Definition image : layout.
Proof.
  refine (GzipState.Spec.bind (fun g : request => g) machine psegsUS
    (fun t : entry => ptr t) (fun _ => emp)
    (fun r : @response result => fst (fst (fst r))) _ _).
  - intro t. change (Factor.factor (pre t) (holds (Resource.footprint
      (Resource.Build_resource (GzipState.Spec.fields psegsUS (ptr t) (stream t)) emp)) (mem (r t)))).
    unfold pre. Fields.extract GzStateP.gzrep.
  - intros t [[[g d] st] ms] H. hnf in H. cbn [fst snd] in H.
    destruct H as [? [? [_ [H _]]]]. unfold GzOpenS.gz_error_post in H.
    cbn [fst snd] in H. Operation.expose_memory H ms. Fields.recover GzStateP.gzrep.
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
      exact (Ports.lower _ _ (H err msg) (here rs st d LB LBL p g lo B) facts))).
Qed.
End Adapter.
