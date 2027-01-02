(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzCallP.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipDecompress Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipDecompress Require Cursor.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipStage Require Plain.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Direct.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require GzipDirect.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipVacate Require Site.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Ports Factor Resource Handle.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipState Require Fields.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2C GzRocDS.
Import Site.DirectSite.
Local Open Scope Z_scope.

Module C := GzCallConcP.
Section Adapter.
Context {rc : runConstT}.
#[local] Abbreviation reader f := (f C.gzc_psegs C.gzc_SYS_B
    C.gzc_RHEAP C.gzc_rpres C.gzc_lbl_rel C.gzc_sched_rep C.gzc_sched_fp
    C.gzc_rauxv_ok C.gzc_RATP C.gzc_prelro0 C.gzc_rclient C.gzc_bmap
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_defrepC
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_infrepC).
Definition buffered : Prop :=
  reader (@GzReadPW2C.gz_decomp_out_stmtPW2 rc)
    AddrPS.f_gz_decomp GzRocDS.GZDECOMP_DEPTH_P.
Definition direct : Prop :=
  reader (@GzReadPW2.gz_decomp_user_stmtPW2 rc)
    AddrPS.f_gz_decomp GzRocDS.GZDECOMP_DEPTH_P.

Section Registers.
Variables arg1 arg2 : word.
Variable dest : Z.
Variable fuel : nat.

Ltac signature mode t :=
  let rs := constr:(r t) in
  let args := constr:((world t,process t,blocks t,owned t,mem rs,rs,low t,budget t)) in
  let remaining body :=
    lazymatch body with
    | ?F -> ?call => let ty := at_arguments call args in constr:(F -> ty)
    end in
  lazymatch mode with
  | Buffered =>
    let ty := at_arguments buffered (ptr t,stream t,arg1,arg2,fuel) in remaining ty
  | Caller ?cap =>
    let ty := at_arguments direct (ptr t,stream t,arg1,arg2,dest,cap) in
    lazymatch ty with
    | ?H -> ?J -> ?K -> ?body =>
      let after := at_arguments body fuel in
      let call := remaining after in constr:(H -> J -> K -> call)
    end
  end.

Definition pre (mode : output) (t : entry) : Prop.
Proof.
  destruct mode as [|cap].
  - let ty := signature Buffered t in read_pre ty.
  - let ty := signature (Caller cap) t in read_pre ty.
Defined.

Definition post (mode : output) (t : entry) (out : @response result) : Prop.
Proof.
  destruct mode as [|cap].
  - let ty := signature Buffered t in GzipDirect.read_post ty out.
  - let ty := signature (Caller cap) t in GzipDirect.read_post ty out.
Defined.
Definition changes mode t a :=
  (GzStateP.gzfp (C.gzc_bmap (DState.d_blocks (world t)) (owned t)) (ptr t) (stream t) a \/
   match mode with Buffered => GzReadP.no_buf a | Caller cap => GzReadP.in_buf dest cap a end) \/
  GzCallP.gz_xsys AddrPS.d_fabsent C.gzc_sched_fp (x4 (r t)) a.

Definition machine (k : output) : Hooked.layout gzst program.
Proof.
  refine (GzipDirect.image psegsS AddrPS.f_gz_decomp r world process
    (fun t (p : program) => p) stream Plain.state_bytes (changes k) (pre k) (post k) _).
  intros t [[[[[value bytes] g] d] st] ms] H.
  destruct k; hnf in H; cbn [fst snd] in H.
  all: Operation.expose_memory H ms; apply Preserve.preserve; intros a Range Client Outside;
  match goal with K : context [GzCallP.gz_call_post] |- _ =>
    destruct (proj1 K) as (_ & _ & _ & _ & _ & Keep & _);
    exact (proj1 (C.gzc_rpres_client _ _ _ _ _ a Keep Range Client Outside)) end.
Defined.

Definition image (k : output) : layout.
Proof.
  let build k := Fields.direct (fun g : gzst => g) (machine k) psegsS
    (fun t : entry => ptr t) (fun t : entry => stream t) (fun t : entry => r t)
    (pre k) (fun v : result => snd v) in
    destruct k as [|cap]; [build Buffered | build (Caller cap)].
  - unfold pre, GzReadP.rep. Fields.extract GzStateP.gzrep.
  - unfold GzReadPW2.rd_hpostW2, GzReadP.rd_hpost, GzReadP.rep in *.
    Fields.recover GzStateP.gzrep.
  - unfold pre, GzReadP.rep. Fields.extract GzStateP.gzrep.
  - cbn beta iota zeta in *. Cursor.recover GzReadPW2.rep_hnW GzReadP.rep GzStateP.gzrep.
Defined.

End Registers.

Definition into_buffer := forall a1 a2 f, contract Buffered f (image a1 a2 0 f Buffered).
Definition into_caller := forall a1 a2 b n f, contract (Caller n) f (image a1 a2 b f (Caller n)).

Theorem lift_buffer : buffered -> into_buffer.
Proof.
  intros Run a1 a2 f. apply Ports.lift. intros t [F Valid].
  specialize (Run (ptr t) (stream t) a1 a2 f F). hnf in Run. apply_premises Run Valid.
Qed.

Theorem lift_caller : direct -> into_caller.
Proof.
  intros Run a1 a2 b n f. apply Ports.lift. intros t [H [J [K [F Valid]]]].
  specialize (Run (ptr t) (stream t) a1 a2 b n H J K f F). hnf in Run. apply_premises Run Valid.
Qed.

Theorem lower_buffer : into_buffer -> buffered.
Proof.
  intros H p g a1 a2 f F0. intros until B.
  pack_premises ltac:(fun facts =>
    Leaf.with_registers ltac:(fun rs tag k =>
      exact (Ports.lower _ _ (H a1 a2 f) (here rs st d LB LBL p g lo B) (conj F0 facts)))).
Qed.

Theorem lower_caller : into_caller -> direct.
Proof.
  intros Run p g a1 a2 b n H J K f F0. intros until B.
  pack_premises ltac:(fun facts =>
    Leaf.with_registers ltac:(fun rs tag k =>
      exact (Ports.lower _ _ (Run a1 a2 b n f) (here rs st d LB LBL p g lo B)
        (conj H (conj J (conj K (conj F0 facts))))))).
Qed.
End Adapter.
