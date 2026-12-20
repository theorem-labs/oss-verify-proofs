(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzPrintfSw GzVprintfS ArmStmtS GzRocDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallConcP GzRepsC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf Binders Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked Resource Source Ports Factor.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Preserve Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipPrint Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Direct.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require GzipDirect.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipPrint Require Site.
Import Site.DirectSite.
Local Open Scope Z_scope.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzWriteS.
Module C := GzCallConcP.
Section Adapter.
Context {rc : runConstT}.
Variables (ctx : ArmStmtS.actxS) (live : list block).
Definition native (convention : Site.convention) : Prop :=
  match convention with
  | Site.packed => @GzVprintfS.gzvprintf_stmtP rc C.gzc_psegs C.gzc_SYS_B
    C.gzc_RHEAP C.gzc_rpres C.gzc_lbl_rel C.gzc_bmap C.gzc_sched_rep C.gzc_sched_fp
    C.gzc_rauxv_ok (C.gzc_str_out ctx live) C.gzc_RATP C.gzc_prelro0 C.gzc_rclient
    GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRocDS.GZERROR_STACK_INST_P
  | Site.variadic => @GzPrintfSw.gzprintf_stmtS rc C.gzc_psegs C.gzc_SYS_B
    C.gzc_RHEAP C.gzc_rpres C.gzc_lbl_rel C.gzc_bmap C.gzc_sched_rep C.gzc_sched_fp
    C.gzc_rauxv_ok (C.gzc_str_out ctx live) C.gzc_RATP C.gzc_prelro0 C.gzc_rclient
    GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRocDS.GZERROR_STACK_INST_P
  end.

Definition pre (convention : Site.convention) (t : entry) : Prop.
Proof.
  destruct convention.
  - let ty := packed_at (native Site.packed) t in read_pre ty.
  - let ty := signature_at (native Site.variadic) t in read_pre ty.
Defined.

Definition post (convention : Site.convention) (t : entry) (out : @response result) : Prop.
Proof.
  destruct convention.
  - let ty := packed_at (native Site.packed) t in GzipDirect.read_post ty out.
  - let ty := signature_at (native Site.variadic) t in GzipDirect.read_post ty out.
Defined.

Definition state_bytes t :=
  C.gzc_rclient (blocks t ++ owned t) (bv_unsigned (x2 (r t))).
(* Formatting may allocate a buffer. The returned stream owns its new
   blocks in a heap that still contains the caller's blocks. *)
Definition returned (t : entry) a :=
  exists st m labels L g,
    C.gzc_RHEAP st (blocks t ++ labels) m /\
    GzStateP.gz_in_heap L g labels /\ GzStateP.gzfp L (ptr t) g a.

Definition changes t a :=
  (GzStateP.gzfp (C.gzc_bmap (DState.d_blocks (world t)) (owned t)) (ptr t) (stream t) a \/ returned t a) \/
  GzCallP.gz_xsys AddrPS.d_fabsent C.gzc_sched_fp (x4 (r t)) a.

Definition pc (convention : Site.convention) :=
  match convention with
  | Site.packed => AddrPS.f_gzvprintf
  | Site.variadic => AddrPS.f_gzprintf
  end.

Definition abi (convention : Site.convention) : Hooked.layout request program.
Proof.
  refine (GzipDirect.image psegsS (pc convention) r world process
    (fun _ (p : program) => p) (fun t => render (stream t) (text t) (parts t) (size t)) state_bytes changes (pre convention) (post convention) _).
  intros t [[[[value g] d] st] ms] H.
  destruct convention; hnf in H;
  cbn [fst snd] in H.
  all: Operation.expose_memory H ms; apply Preserve.preserve; intros a Range Client Outside.
  all: match goal with Own : context [GzWriteS.gz_ahandle], K : context [GzCallP.gz_call_post] |- _ =>
    destruct (proj1 K) as (_ & _ & _ & Heap & _ & Keep & _);
    refine (proj1 (C.gzc_rpres_client _ _ _ _ _ a Keep Range Client _));
    intros [[Old | New] | Sys]; apply Outside;
    [left; left; exact Old|left; right; do 5 eexists; exact (conj Heap (conj (proj2 Own) New))|right; exact Sys]
  end.
Defined.

Definition image (convention : Site.convention) : layout.
Proof.
  refine (Source.bind format_text needed (abi convention) needed (fun _ h => h)
    nil address (fun _ => Resource.direct (seg_rom psegsS)) _).
  intro t. cbv zeta. lazymatch goal with |- Factor.factor _ ?Y => change (Factor.factor (pre convention t) Y) end.
  destruct convention; cbv beta iota zeta delta [pre];
  Source.extract True psegsS (mem (r t)) (address t) (text t)
    True.
Defined.

Theorem lift convention : native convention -> contract (image convention).
Proof.
  intro Run. apply Ports.lift. intros t Valid.
  destruct convention; hnf in Run;
  apply_premises Run Valid.
Qed.

Theorem lower convention : contract (image convention) -> native convention.
Proof.
  intro H. destruct convention.
  - intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
    m st d LB LBL p g lo B A VA fmt slots args ps len canary.
    pack_premises ltac:(fun facts =>
      Leaf.with_registers ltac:(fun rs tag k =>
        exact (Ports.lower _ _ H (here rs st d LB LBL p g lo B A VA fmt slots args ps len canary) facts))).
  - intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
    m st d LB LBL p g lo B A fmt args ps len canary.
    pack_premises ltac:(fun facts =>
      Leaf.with_registers ltac:(fun rs tag k =>
        exact (Ports.lower _ _ H (here rs st d LB LBL p g lo B A 0 fmt nil args ps len canary) facts))).
Qed.
End Adapter.
