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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipStage Require Import Spec.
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
Definition machine_fetch : Prop :=
  reader (@GzReadPW2C.gz_fetch_stmtPW2 rc) AddrPS.f_gz_fetch GzRocDS.GZFETCH_DEPTH_P.
Definition native k : Prop :=
  match k with
  | Refill => reader (@GzReadPW2C.gz_avail_stmtPW2 rc)
      AddrPS.f_gz_avail GzRocDS.GZAVAIL_DEPTH_P
  | Inspect => reader (@GzReadPW2C.gz_look_stmtPW2 rc)
      AddrPS.f_gz_look GzRocDS.GZLOOK_DEPTH_P
  | Fetch f => ltac:(at_fuel machine_fetch f)
  end.

Section Registers.
Variable arg1 arg2 : word.
Ltac statement_at k t :=
  let rs := constr:(r t) in
  let body := at_arguments (native k) (ptr t,stream t,arg1,arg2) in
  at_arguments body (world t,process t,blocks t,owned t,mem rs,rs,low t,budget t).

Definition pre (k : task) (t : entry) : Prop.
Proof.
  destruct k as [| |f].
  - let ty := statement_at Refill t in read_pre ty.
  - let ty := statement_at Inspect t in read_pre ty.
  - let ty := statement_at (Fetch f) t in read_pre ty.
Defined.

Definition post (k : task) (t : entry) (out : @response result) : Prop.
Proof.
  destruct k as [| |f].
  - let ty := statement_at Refill t in GzipDirect.read_post ty out.
  - let ty := statement_at Inspect t in GzipDirect.read_post ty out.
  - let ty := statement_at (Fetch f) t in GzipDirect.read_post ty out.
Defined.

Definition state_bytes t :=
  C.gzc_rclient (blocks t ++ owned t) (bv_unsigned (x2 (r t))).
Definition changes t a :=
  (GzStateP.gzfp (C.gzc_bmap (DState.d_blocks (world t)) (owned t)) (ptr t) (stream t) a \/ GzReadP.no_buf a) \/
  GzCallP.gz_xsys AddrPS.d_fabsent C.gzc_sched_fp (x4 (r t)) a.

Definition machine (k : task) : Hooked.layout request program.
Proof.
  refine (GzipDirect.image psegsS (match k with Refill => AddrPS.f_gz_avail | Inspect => AddrPS.f_gz_look
      | Fetch _ => AddrPS.f_gz_fetch end) r world process
    (fun t (p : program) => p) stream state_bytes changes (pre k) (post k) _).
  intros t [[[[value g] d] st] ms] H.
  destruct k; hnf in H; cbn [fst snd] in H.
  all: Operation.expose_memory H ms; apply Preserve.preserve; intros a Range Client Outside;
  match goal with K : context [GzCallP.gz_call_post] |- _ =>
    destruct (proj1 K) as (_ & _ & _ & _ & _ & Keep & _);
    exact (proj1 (C.gzc_rpres_client _ _ _ _ _ a Keep Range Client Outside)) end.
Defined.

Definition image (k : task) : layout.
Proof.
  let build k := Fields.direct (fun g : request => g) (machine k) psegsS
    (fun t : entry => ptr t) (fun t : entry => stream t) (fun t : entry => r t)
    (pre k) (fun v : result => snd v) in
    destruct k as [| |f]; [build Refill | build Inspect | build (Fetch f)].
  all: first
    [ unfold pre, GzReadP.rep; Fields.extract GzStateP.gzrep
    | unfold GzReadPW2.rd_hpostW2, GzReadP.rd_hpost, GzReadP.rep in *;
      Fields.recover GzStateP.gzrep ].
Defined.

End Registers.

Definition stages k := forall a1 a2, contract k (image a1 a2 k).

Theorem lift k : native k -> stages k.
Proof.
  intros Run arg1 arg2. apply Ports.lift. intros t Valid.
  destruct k; hnf in Run; specialize (Run (ptr t) (stream t) arg1 arg2);
    hnf in Run; apply_premises Run Valid.
Qed.

Theorem lower k : stages k -> native k.
Proof.
  intro H. destruct k; intros p g arg1 arg2; intros until B;
  pack_premises ltac:(fun facts =>
    Leaf.with_registers ltac:(fun rs tag k =>
      exact (Ports.lower _ _ (H arg1 arg2) (here rs st d LB LBL p g lo B) facts))).
Qed.

Definition fetch := forall f, enough f -> stages (Fetch f).
Theorem lift_fetch : machine_fetch -> fetch.
Proof.
  intros Run f F. apply lift. intros p g a1 a2. exact (Run p g a1 a2 f F).
Qed.

Theorem lower_fetch : fetch -> machine_fetch.
Proof.
  intros H p g a1 a2 f F. exact (lower (Fetch f) (H f F) p g a1 a2).
Qed.
End Adapter.
