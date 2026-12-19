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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipVacate Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Direct.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require GzipDirect.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipVacate Require Site.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Ports Factor Resource Handle.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipState Require Fields.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzWriteS GzVacateS.
Import Site.DirectSite.
Local Open Scope Z_scope.

Module C := GzCallConcP.
Section Adapter.
Context {rc : runConstT}.
Definition native : Prop :=
  @GzVacateS.gz_vacate_stmtP rc C.gzc_psegs C.gzc_SYS_B
    C.gzc_RHEAP C.gzc_rpres C.gzc_lbl_rel C.gzc_bmap C.gzc_sched_rep C.gzc_sched_fp
    C.gzc_rauxv_ok C.gzc_RATP C.gzc_prelro0 GzRepsC.gz_defrepC GzRepsC.gz_infrepC.

Ltac statement_at t := signature_at native t.

Definition pre (t : entry) : Prop.
Proof. let ty := statement_at t in read_pre ty. Defined.

Definition post (t : entry) (out : @response result) : Prop.
Proof. let ty := statement_at t in GzipDirect.read_post ty out. Defined.

Definition state_bytes t :=
  C.gzc_rclient (blocks t ++ owned t) (bv_unsigned (x2 (r t))).
Definition changes t a :=
  GzStateP.gzfp (C.gzc_bmap (DState.d_blocks (world t)) (owned t)) (ptr t) (stream t) a \/
  GzCallP.gz_xsys AddrPS.d_fabsent C.gzc_sched_fp (x4 (r t)) a.

Definition machine : Hooked.layout request program.
Proof.
  refine (GzipDirect.image psegsS AddrPS.f_gz_vacate r world process
    (fun t (p : program) => p) stream state_bytes changes pre post _).
  intros t [[[[value g] d] st] ms] H.
  unfold post, GzVacateS.gz_vacate_post, GzWriteS.gz_w_post in H.
  cbn [fst snd] in H.
  Operation.expose_memory H ms. apply Preserve.preserve. intros a Range Client Outside.
  match goal with K : context [GzCallP.gz_call_post] |- _ =>
    destruct (proj1 K) as (_ & _ & _ & _ & _ & Keep & _);
    exact (proj1 (C.gzc_rpres_client _ _ _ _ _ a Keep Range Client Outside)) end.
Defined.

Definition image : layout.
Proof.
  refine (GzipState.Spec.bind (fun g => g) machine psegsS ptr (fun t => emp)
    (fun out => snd (fst (fst (fst out)))) _ _).
  - intro t.
    change (Factor.factor (pre t) (holds (Resource.footprint
      (Resource.Build_resource (GzipState.Spec.fields psegsS (ptr t) (stream t))
        (emp))) (mem (r t)))).
    unfold pre. do 1 apply Factor.earlier.
    Fields.writer GzWriteS.gz_whandle_c GzStateP.gzrep.
  - intros t [[[[value g] d] st] ms] H.
    cbn [machine GzipDirect.image Hooked.returns] in H.
    unfold post, GzVacateS.gz_vacate_post, GzWriteS.gz_w_post in H.
    cbn [fst snd] in H. Operation.expose_memory H ms.
    Fields.after_write GzWriteS.gz_whandle_c GzStateP.gzrep.
Defined.

Theorem lift : native -> contract image.
Proof.
  intro Run. apply Ports.lift. intros t Valid.
  unfold native, GzVacateS.gz_vacate_stmtP in Run.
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
