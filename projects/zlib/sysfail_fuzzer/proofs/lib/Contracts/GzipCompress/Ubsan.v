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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipCompress Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Direct.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require GzipDirect.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipCompress Require Site.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Ports Factor Resource Handle.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipState Require Fields.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzWriteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzWriteAtSUc.
Import Site.DirectSite.
Local Open Scope Z_scope.

Module C := GzCallConcU.
Section Adapter.
Context {rc : runConstT}.
Variable depth ticks : Z.
#[local] Abbreviation writer f := (f C.gzc_RHEAPU C.gzc_rpresU C.gzc_lbl_relU C.gzc_bmapU
    C.gzc_sched_repU C.gzc_sched_fpU C.gzc_rauxv_okU C.gzc_RATPU
    C.gzc_prelro0U C.gzc_rclientU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC).
Definition native := writer (@GzWriteAtSUc.zcomp_at5U_c rc) depth ticks.

Ltac statement_at t := signature_at native t.
Definition pre (t : entry) : Prop.
Proof. let ty := statement_at t in read_pre ty. Defined.

Definition post (t : entry) (out : @response result) : Prop.
Proof. let ty := statement_at t in GzipDirect.read_post ty out. Defined.

Definition state_bytes t :=
  C.gzc_rclientU (blocks t ++ owned t) (bv_unsigned (x2 (r t))).
Definition changes t a :=
  GzStateP.gzfp (C.gzc_bmapU (DState.d_blocks (world t)) (owned t)) (ptr t) (stream t) a \/
  GzCallP.gz_xsys AddrUS.d_fabsent C.gzc_sched_fpU (x4 (r t)) a.

Definition abi : Hooked.layout request program.
Proof.
  refine (GzipDirect.image psegsUS AddrUS.f_gz_comp r world process
    (fun t (p : program) => p) (fun t => compress (stream t) (flag t) (bytes t)) state_bytes changes pre post _).
  intros t [[[[[value g] tail] d] st] ms] H.
  hnf in H. cbn [fst snd] in H.
  Operation.expose_memory H ms; apply Preserve.preserve; intros a Range Client Outside;
  match goal with K : context [GzCallP.gz_call_post] |- _ =>
    destruct (proj1 K) as (_ & _ & _ & _ & _ & Keep & _);
    exact (proj1 (C.gzc_rpres_clientU _ _ _ _ _ a Keep Range Client Outside)) end.
Defined.

Definition handle_image : base.
Proof.
  Fields.direct handle abi psegsUS
    (fun t : entry => ptr t) (fun t : entry => stream t) (fun t : entry => r t)
    pre (fun v : result => snd (fst v)).
  - unfold pre, GzWriteS.gz_whandle_c. Fields.extract GzStateP.gzrep.
  - unfold GzWriteS.gz_whandle_c in *. Fields.recover GzStateP.gzrep.
Defined.

Definition check (t : entry) (addr count : Z) := emp.
Definition image : layout.
Proof.
  refine (Spec.bind handle_image check _).
  intros t Valid. destruct Valid as (_ & _ & _ & _ & Read & _).
  apply (supplied psegsUS (mem (r t)) (ptr t)
    (compress (stream t) (flag t) (bytes t)) (check t)).
  intros a At Positive. specialize (Read a At Positive).
  destruct Read as (_ & _ & _ & Live & Bytes & _ & _ & Outside).
  exact (conj Live (conj Bytes (conj I (fun x R H => Outside x R (or_introl H))))).
Defined.

Theorem lift : native -> contract image.
Proof.
  intro Run. apply Ports.lift. intros t Valid. hnf in Run. apply_premises Run Valid.
Qed.

Theorem lower : contract image -> native.
Proof.
  intro H. intros until B.
  pack_premises ltac:(fun facts =>
    Leaf.with_registers ltac:(fun rs tag k =>
      exact (Ports.lower _ _ H (here rs st d LB LBL p g flush ext lo B) facts))).
Qed.
End Adapter.
