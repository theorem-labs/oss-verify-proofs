(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmStmtS GzPutStmtPS GzWriteDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallConcP GzRepsC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf Binders Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked Resource Source Ports.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Preserve Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipFwrite Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Direct.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require GzipDirect.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipFwrite Require Site.
Import Site.DirectSite.
Local Open Scope Z_scope.

Module C := GzCallConcP.
Section Adapter.
Context {rc : runConstT}.
Variable caller : ArmStmtS.actxS.
Variable live : list block.
Definition native : Prop :=
  @GzPutStmtPS.gzfwrite_stmtPS rc
    C.gzc_RHEAP C.gzc_rpres C.gzc_lbl_rel C.gzc_sched_rep C.gzc_sched_fp
    C.gzc_rauxv_ok (C.gzc_str_out caller live) C.gzc_RATP C.gzc_prelro0 C.gzc_rclient C.gzc_bmap
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_defrepC
    GzRepsC.gz_infrepC GzWriteDS.GZERROR_DEPTH_P.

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

Definition abi : Hooked.layout request program.
Proof.
  refine (GzipDirect.image psegsS AddrPS.f_gzfwrite r world process
    (fun t (p : program) => (p (buffer t))) (fun t => fwrite (stream t) (width t) (number t) (bytes t)) state_bytes changes pre post _).
  intros t [[[[value g] d] st] ms] H.
  hnf in H.
  cbn [fst snd] in H.
  Operation.expose_memory H ms. apply Preserve.preserve. intros a Range Client Outside.
  match goal with K : context [GzCallP.gz_call_post] |- _ =>
    destruct (proj1 K) as (_ & _ & _ & _ & _ & Keep & _);
    exact (proj1 (C.gzc_rpres_client _ _ _ _ _ a Keep Range Client Outside)) end.
Defined.

Definition image : layout.
Proof.
  refine (Source.bind data needed abi (fun q => 0 < item_size q * items q < 2 ^ 31) (fun _ h => proj2 h)
    nil buffer (fun _ => Resource.direct (seg_rom psegsS)) _).
  intro t. Source.expose pre t.
  Source.extract (0 < width t * number t < 2 ^ 31) psegsS (mem (r t)) (buffer t) (bytes t)
    True.
Defined.

Theorem lift : native -> contract image.
Proof.
  intro Run. apply Ports.lift. intros t Valid.
  hnf in Run.
  apply_premises Run Valid.
Qed.

Theorem lower : contract image -> native.
Proof.
  intro H. intros until B.
  pack_premises ltac:(fun facts =>
    Leaf.with_registers ltac:(fun rs tag k =>
      exact (Ports.lower _ _ H (here rs st d LB LBL p g buf size nitems src lo B) facts))).
Qed.
End Adapter.
