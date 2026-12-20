(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateCarReq.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA A_irStmtS A_ir2StmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_irwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Preserve Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Agreement.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.InflateReset Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Shadow.
Import ListNotations.
Open Scope Z_scope.

Section Shadow.
Context {rc : runConstT}.
Variable AI : AMalloc_iface.AMallocIface.
Variable RESV : list (Z * Z).

Definition owners (s : @site input ABase.alayout ABase.ablock) :=
  LibRepA.bmapA (d_blocks (initial_world s)) (owned s).

Definition pre (s : @site input ABase.alayout ABase.ablock) :=
  let r := regs s in let i := argument s in let cmd := operation i in
  zi_hook_preA AI RESV (arena s) (range s) (initial_world s) (process s) (blocks s) (owned s)
    (frames s) (mem r) (x1 r) (x2 r) (x4 r) (fc r) (low s)
    (match cmd with Reset => IR_STACK_A | Reset2 _ => IR2W_STACK_A end) /\
  In [ABase.AFREE_PC; match cmd with Reset => A_irStmtS.A_IR_RA_ZF | Reset2 _ => A_ir2StmtS.A_IR2_RA_ZF end]
     (ABase.al_U (arena s)) /\
  ZiRepA.srep_infA (mem r) (owners s) (handles s) (ptr s) (stream i) (initial i) /\
  (exists b, In b (blocks s) /\ ab3_addr b <= ptr s /\ ptr s + 112 <= ab3_addr b + ab3_size b) /\
  zi_apartA (owners s) (ptr s) (initial i) (low s) (x2 r) /\
  zi_strm_fpA (range s) (mem r) (owners s) (ptr s) (initial i) /\
  match cmd with
  | Reset => InflateCarReq.CARq (initial i) /\ InflateCarReq.CARw (initial i)
  | Reset2 w => -2^31 <= w < 2^31
  end.

Definition clients (s : @site input ABase.alayout ABase.ablock) a :=
  forall kept, AMalloc_iface.aclient_addr (AMalloc_iface.aci AI)
    (map to_ablock (blocks s ++ kept) ++ frames s) (bv_unsigned (x2 (regs s))) a.
Definition writes (s : @site input ABase.alayout ABase.ablock) a :=
  LibRepA.fp_strmA (ptr s) a \/ LibRepA.fp_blksA (owners s) (LibRepA.inf_blksA (initial (argument s))) a.

Definition post (s : @site input ABase.alayout ABase.ablock) (out : @response result) :=
  let '(payload, st, rng, ms) := out in
  let i := argument s in let r := regs s in
  match operation i with
  | Reset => irw_postA AI
      (x1 r) (x2 r) (x3 r) (x4 r) (x8 r) (x9 r) (x18 r) (x19 r) (x20 r) (x21 r)
      (x22 r) (x23 r) (x24 r) (x25 r) (x26 r) (x27 r) (arena s) (range s) (initial_world s)
      (process s) (blocks s) (owned s) (frames s) (handles s) (low s) (ptr s) (initial i) (stream i)
      (mem r) payload st rng ms
  | Reset2 _ => ir2w_postA AI
      (x1 r) (x2 r) (x3 r) (x4 r) (x8 r) (x9 r) (x18 r) (x19 r) (x20 r) (x21 r)
      (x22 r) (x23 r) (x24 r) (x25 r) (x26 r) (x27 r) (arena s) (range s) (initial_world s)
      (process s) (blocks s) (owned s) (frames s) (handles s) (low s) (ptr s) (initial i)
      (mem r) payload st rng ms
  end.

Definition start (s : @site input ABase.alayout ABase.ablock) :=
  let r := regs s in let cmd := operation (argument s) in
  at_args (seg_rom psegsAUS) r
    (Z_to_bv 64 (match cmd with Reset => A_irStmtS.A_IR | Reset2 _ => A_ir2StmtS.A_IR2 end))
    (Z_to_bv 64 (ptr s)) (match cmd with Reset => x11 r | Reset2 w => Z_to_bv 64 w end) (x12 r) (x13 r).

Definition scratch (s : @site input ABase.alayout ABase.ablock) := Preserve.footprint (clients s) (writes s).

Lemma preserve : forall s r, post s r -> modifies (scratch s) (mem (regs s)) (ms_mem (snd r)).
Proof.
  intros s [[[[[[next z] v] d] st] rng] ms] Post. unfold post in Post.
  cbn beta iota zeta in Post. destruct (operation (argument s)); unfold irw_postA, ir2w_postA in Post.
  all: cbn beta iota zeta in Post.
  all: Operation.expose_memory Post ms; apply Preserve.preserve; intros a B C W.
  all: match goal with H : forall a, _ -> AMalloc_iface.aclient_addr _ _ _ a -> _ |- _ =>
    exact (proj1 (H a B (C _) W)) end.
Qed.

Definition image : layout :=
  Shadow.image psegsAUS AProto.fstepS RESV start scratch pre post preserve.
Definition semantics : Agreement.interpreter image :=
  Shadow.semantics psegsAUS AProto.fstepS RESV start scratch pre post preserve.

Theorem lift : inflateReset_stmtA AI RESV -> inflateReset2_stmtA AI RESV -> contract image.
Proof.
  intros R R2. apply Hooked.lift.
  intros [L RNG d st LB LBL FK HA r lo pv [ist z [|wb]]] (Pre & Trace & Rep & Live & Apart & Fp & Valid).
  - destruct Valid as [Q W]. eapply R;
      [exact Pre|exact Trace|exact Rep|exact Q|exact W|exact Live|exact Apart|exact Fp].
  - eapply R2; [exact Pre|exact Trace|exact Rep|exact Live|exact Apart|exact Fp|exact Valid].
Qed.

Theorem reset : contract image -> inflateReset_stmtA AI RESV.
Proof.
  intro H. intros until ist. intros Pre Trace Rep Q W Live Apart Fp.
  Leaf.with_registers ltac:(fun rs tag k =>
    exact (Hooked.lower _ _ H
      (pack L RNG d s LB LBL FK HA rs lo pv (args ist z Reset))
      (conj Pre (conj Trace (conj Rep (conj Live (conj Apart (conj Fp (conj Q W))))))))).
Qed.

Theorem reset2 : contract image -> inflateReset2_stmtA AI RESV.
Proof.
  intro H. intros until ist. intros Pre Trace Rep Live Apart Fp Valid.
  Leaf.with_registers ltac:(fun rs tag k =>
    exact (Hooked.lower _ _ H
      (pack L RNG d s LB LBL FK HA rs lo pv (args ist z (Reset2 wb)))
      (conj Pre (conj Trace (conj Rep (conj Live (conj Apart (conj Fp Valid)))))))).
Qed.
End Shadow.
