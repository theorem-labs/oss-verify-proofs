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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipPrepare Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Direct.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require GzipDirect.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipVacate Require Site.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Ports Factor Resource Handle.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipState Require Fields.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzWriteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzWriteAtSU GzWriteSUc.
Import Site.DirectSite.
Local Open Scope Z_scope.

Module C := GzCallConcU.
Section Adapter.
Context {rc : runConstT}.
Variable depth ticks : Z.
#[local] Abbreviation writer f := (f C.gzc_RHEAPU C.gzc_rpresU C.gzc_lbl_relU C.gzc_bmapU
    C.gzc_sched_repU C.gzc_sched_fpU C.gzc_rauxv_okU C.gzc_RATPU
    C.gzc_prelro0U OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC).
Definition native k : Prop :=
  match k with
  | Initialize => writer (@GzWriteSUc.gz_init_stmtU rc)
  | Fill => writer (@GzWriteAtSU.zzero_at5U rc)
      depth ticks
  end.

Ltac statement_at k t := signature_at (native k) t.

Definition pre (k : task) (t : entry) : Prop.
Proof.
  destruct k.
  - let ty := statement_at Initialize t in read_pre ty.
  - let ty := statement_at Fill t in read_pre ty.
Defined.

Definition post (k : task) (t : entry) (out : @response result) : Prop.
Proof.
  destruct k.
  - let ty := statement_at Initialize t in GzipDirect.read_post ty out.
  - let ty := statement_at Fill t in GzipDirect.read_post ty out.
Defined.

Definition state_bytes t :=
  C.gzc_rclientU (blocks t ++ owned t) (bv_unsigned (x2 (r t))).
Definition changes t a :=
  GzStateP.gzfp (C.gzc_bmapU (DState.d_blocks (world t)) (owned t)) (ptr t) (stream t) a \/
  GzCallP.gz_xsys AddrUS.d_fabsent C.gzc_sched_fpU (x4 (r t)) a.

Definition machine (k : task) : Hooked.layout request program.
Proof.
  refine (GzipDirect.image psegsUS (match k with Initialize => AddrUS.f_gz_init | Fill => AddrUS.f_gz_zero end) r world process
    (fun t (p : program) => p) stream state_bytes changes (pre k) (post k) _).
  intros t [[[[value g] d] st] ms] H.
  destruct k; hnf in H; cbn [fst snd] in H.
  all: Operation.expose_memory H ms; apply Preserve.preserve; intros a Range Client Outside;
  match goal with K : context [GzCallP.gz_call_post] |- _ =>
    destruct (proj1 K) as (_ & _ & _ & _ & _ & Keep & _);
    exact (proj1 (C.gzc_rpres_clientU _ _ _ _ _ a Keep Range Client Outside)) end.
Defined.

Definition image (k : task) : layout.
Proof.
  let build k := Fields.direct (fun g : request => g) (machine k) psegsUS
    (fun t : entry => ptr t) (fun t : entry => stream t) (fun t : entry => r t)
    (pre k) (fun v : result => snd v) in
    destruct k; [build Initialize | build Fill].
  - unfold pre, GzWriteS.gz_whandle. Fields.extract GzStateP.gzrep.
  - unfold GzWriteS.gz_whandle in *. Fields.recover GzStateP.gzrep.
  - unfold pre, GzWriteS.gz_whandle. Fields.extract GzStateP.gzrep.
  - unfold GzWriteS.gz_whandle in *. Fields.recover GzStateP.gzrep.
Defined.

Theorem lift k : native k -> contract k (image k).
Proof.
  intro Run. apply Ports.lift. intros t Valid.
  destruct k; hnf in Run; apply_premises Run Valid.
Qed.

Theorem lower k : contract k (image k) -> native k.
Proof.
  intro H. destruct k; intros until B;
  pack_premises ltac:(fun facts =>
    Leaf.with_registers ltac:(fun rs tag k =>
      exact (Ports.lower _ _ H (here rs st d LB LBL p g lo B) facts))).
Qed.
End Adapter.
