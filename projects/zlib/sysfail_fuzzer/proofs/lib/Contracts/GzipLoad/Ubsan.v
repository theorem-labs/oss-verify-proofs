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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipLoad Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipStage Require Ubsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Direct.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require GzipDirect.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipVacate Require Site.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Ports Factor Resource Handle.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipState Require Fields.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzReadSUW GzLoadXhaveSUW GzRocDSU.
Import Site.DirectSite.
Local Open Scope Z_scope.

Module C := GzCallConcU.
Section Adapter.
Context {rc : runConstT}.
#[local] Abbreviation reader f := (f C.gzc_RHEAPU C.gzc_rpresU C.gzc_lbl_relU C.gzc_sched_repU C.gzc_sched_fpU
    C.gzc_rauxv_okU C.gzc_RATPU C.gzc_prelro0U C.gzc_rclientU C.gzc_bmapU
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC).
Definition input := reader (@GzReadSUW.gz_load_in_B2K_stmtSU rc) GzRocDSU.GZLOAD_DEPTH_U.
Definition output := reader (@GzLoadXhaveSUW.gz_load_xhave_KH_stmtSU rc) GzRocDSU.GZLOAD_DEPTH_U.
Definition direct := reader (@GzReadSUW.gz_load_B2K_stmtSU rc) GzRocDSU.GZLOAD_DEPTH_U.

Section Registers.
Variables arg1 arg2 arg3 : word.
Variable block_id : N.
Variable bytes : list Z.
Variable count_at dest : Z.

Ltac signature mode t :=
  let rs := constr:(r t) in
  let args := constr:((world t,process t,blocks t,owned t,mem rs,rs,low t,budget t)) in
  let rec expand body :=
    lazymatch body with
    | ?H -> ?K => let ty := expand K in constr:(H -> ty)
    | _ => at_arguments body args
    end in
  let stmt :=
    lazymatch mode with
    | Input => at_arguments input (ptr t,stream t,arg1,arg2,arg3,block_id,bytes,count_at)
    | Output => at_arguments output (ptr t,stream t,arg1,arg2,arg3,block_id,bytes)
    | Direct ?cap => at_arguments direct (ptr t,stream t,arg1,arg2,arg3,dest,cap,count_at)
    end in expand stmt.

Definition pre (mode : target) (t : entry) : Prop.
Proof.
  destruct mode as [| |cap].
  - let ty := signature Input t in read_pre ty.
  - let ty := signature Output t in read_pre ty.
  - let ty := signature (Direct cap) t in read_pre ty.
Defined.

Definition post (mode : target) (t : entry) (out : @response result) : Prop.
Proof.
  destruct mode as [| |cap].
  - let ty := signature Input t in GzipDirect.read_post ty out.
  - let ty := signature Output t in GzipDirect.read_post ty out.
  - let ty := signature (Direct cap) t in GzipDirect.read_post ty out.
Defined.

Definition changes mode t a :=
  (GzStateP.gzfp (C.gzc_bmapU (DState.d_blocks (world t)) (owned t)) (ptr t) (stream t) a \/
   match mode with
   | Input => count_at <= a < count_at + 4
   | Output => GzReadP.no_buf a
   | Direct cap => GzReadP.in_buf dest cap a \/ count_at <= a < count_at + 4
   end) \/
  GzCallP.gz_xsys AddrUS.d_fabsent C.gzc_sched_fpU (x4 (r t)) a.

Definition machine (k : target) : Hooked.layout gzst program.
Proof.
  refine (GzipDirect.image psegsUS AddrUS.f_gz_load r world process
    (fun t (p : program) => p) stream Ubsan.state_bytes (changes k) (pre k) (post k) _).
  intros t [[[[[value payload] g] d] st] ms] H.
  destruct k; hnf in H; cbn [fst snd] in H.
  all: Operation.expose_memory H ms; apply Preserve.preserve; intros a Range Client Outside;
  match goal with K : context [GzCallP.gz_call_post] |- _ =>
    destruct (proj1 K) as (_ & _ & _ & _ & _ & Keep & _);
    exact (proj1 (C.gzc_rpres_clientU _ _ _ _ _ a Keep Range Client Outside)) end.
Defined.

Definition image (k : target) : layout.
Proof.
  let build k := Fields.direct (fun g : gzst => g) (machine k) psegsUS
    (fun t : entry => ptr t) (fun t : entry => stream t) (fun t : entry => r t)
    (pre k) (fun v : result => snd v) in
    destruct k as [| |cap]; [build Input | build Output | build (Direct cap)].
  1,3,5: unfold pre, GzReadP.rep; Fields.extract GzStateP.gzrep.
  all: cbn beta iota zeta in *; unfold GzReadP.rep in *.
  all: match goal with H : context [GzStateP.gzrep _ _ _ ?m _ ?p ?g] |- _ =>
    change (holds (GzipState.Spec.fields psegsUS p g) m); Fields.recover GzStateP.gzrep end.
Defined.
End Registers.

Definition read_input := forall a1 a2 a3 bi ii hv, contract Input (image a1 a2 a3 bi ii hv 0 Input).
Definition read_output := forall a1 a2 a3 bo oo, contract Output (image a1 a2 a3 bo oo 0 0 Output).
Definition read_direct := forall a1 a2 a3 b n hv, contract (Direct n) (image a1 a2 a3 0%N nil hv b (Direct n)).

Theorem lift_input : input -> read_input.
Proof.
  intros Run a1 a2 a3 bi ii hv. apply Ports.lift. intros t [G [E [L [A [V Valid]]]]].
  specialize (Run (ptr t) (stream t) a1 a2 a3 bi ii hv G E L A V). hnf in Run. apply_premises Run Valid.
Qed.

Theorem lift_output : output -> read_output.
Proof.
  intros Run a1 a2 a3 bo oo. apply Ports.lift. intros t [G [L [A Valid]]].
  specialize (Run (ptr t) (stream t) a1 a2 a3 bo oo G L A). hnf in Run. apply_premises Run Valid.
Qed.

Theorem lift_direct : direct -> read_direct.
Proof.
  intros Run a1 a2 a3 b n hv. apply Ports.lift. intros t [G [E [L [A [V Valid]]]]].
  specialize (Run (ptr t) (stream t) a1 a2 a3 b n hv G E L A V). hnf in Run. apply_premises Run Valid.
Qed.

Ltac invoke H extra st d LB LBL p g lo B :=
  pack_premises ltac:(fun facts =>
    Leaf.with_registers ltac:(fun rs tag k =>
      let valid := extra facts in
      exact (Ports.lower _ _ H (here rs st d LB LBL p g lo B) valid))).

Theorem lower_input : read_input -> input.
Proof.
  intros H p g a1 a2 a3 bi ii hv G E L A V. intros until B.
  invoke (H a1 a2 a3 bi ii hv) ltac:(fun f => uconstr:(conj G (conj E (conj L (conj A (conj V f)))))) st d LB LBL p g lo B.
Qed.
Theorem lower_output : read_output -> output.
Proof.
  intros H p g a1 a2 a3 bo oo G L A. intros until B.
  invoke (H a1 a2 a3 bo oo) ltac:(fun f => uconstr:(conj G (conj L (conj A f)))) st d LB LBL p g lo B.
Qed.
Theorem lower_direct : read_direct -> direct.
Proof.
  intros H p g a1 a2 a3 b n hv G E L A V. intros until B.
  invoke (H a1 a2 a3 b n hv) ltac:(fun f => uconstr:(conj G (conj E (conj L (conj A (conj V f)))))) st d LB LBL p g lo B.
Qed.
End Adapter.
