(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCloseSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU GzRepsC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf Binders Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked Ports Factor Resource Handle.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCloseS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipState Require Fields.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Preserve Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipClose Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Direct.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require GzipDirect.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipClose Require Site.
Import Site.DirectSite.
Local Open Scope Z_scope.

Module C := GzCallConcU.
Section Adapter.
Context {rc : runConstT}.
#[local] Abbreviation instantiate f pc :=
  (f C.gzc_psegsU C.gzc_SYS_BU pc C.gzc_RHEAPU C.gzc_rpresU C.gzc_lbl_relU
    C.gzc_sched_repU C.gzc_sched_fpU C.gzc_rauxv_okU C.gzc_RATPU C.gzc_prelro0U C.gzc_bmapU
    GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC).
Definition address k := match k with
  | Dispatch => AddrUS.f_gzclose
  | Read => AddrUS.f_gzclose_r
  | Write => AddrUS.f_gzclose_w
  end.
Definition native k : Prop := match k with
  | Dispatch => instantiate (@GzCloseSU.gzclose_spec_sU_stmt rc) (address Dispatch)
  | Read => instantiate (@GzCloseSU.gzclose_r_spec_sU_stmt rc) (address Read)
  | Write => instantiate (@GzCloseSU.gzclose_w_spec_sU_stmt rc) (address Write)
  end.

Ltac statement_at k t := signature_at (native k) t.

Definition pre (k : path) (t : entry) : Prop.
Proof.
  destruct k.
  - let ty := statement_at Dispatch t in read_pre ty.
  - let ty := statement_at Read t in read_pre ty.
  - let ty := statement_at Write t in read_pre ty.
Defined.

Definition post (t : entry) (out : @response Z) : Prop.
Proof. let ty := statement_at Dispatch t in GzipDirect.read_post ty out. Defined.

Definition state_bytes t :=
  C.gzc_rclientU (blocks t ++ owned t) (bv_unsigned (x2 (r t))).
Definition changes t a :=
  let L := C.gzc_bmapU (DState.d_blocks (world t)) (owned t) in
  (GzStateP.gzfp L (ptr t) (stream t) a \/
   GzStateP.gz_blks_fp L (GzStateS.gz_self (stream t) :: nil) a) \/
  GzCallP.gz_xsys AddrUS.d_fabsent C.gzc_sched_fpU (x4 (r t)) a.

Definition machine (k : path) : Hooked.layout GzStateS.gzst program.
Proof.
  refine (GzipDirect.image psegsUS (address k) r world process
    (fun _ (p : program) => p) stream state_bytes changes (pre k) post _).
  intros t [[[value d] st] ms] H.
  hnf in H.
  cbn [fst snd] in H.
  Operation.expose_memory H ms. apply Preserve.preserve. intros a Range Client Outside.
  match goal with K : context [GzCallP.gz_call_post] |- _ =>
    destruct (proj1 K) as (_ & _ & _ & _ & _ & Keep & _);
    exact (proj1 (C.gzc_rpres_clientU _ _ _ _ _ a Keep Range Client Outside)) end.
Defined.

Definition image (k : path) : layout.
Proof.
  refine (bind (machine k) psegsUS ptr (fun t => emp) _).
  intro t. change (Factor.factor (pre k t)
    (holds (Resource.footprint (Resource.Build_resource
      (GzipState.Spec.fields psegsUS (ptr t) (stream t)) (emp))) (mem (r t)))).
  destruct k; unfold pre, GzCloseS.gzclose_pre, GzStateP.gz_handle_inv;
    Fields.extract GzStateP.gzrep.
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
