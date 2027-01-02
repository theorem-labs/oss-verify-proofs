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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Agreement Project Total.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.InflateReset Require Import Spec Cursor.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require ZiSeqR.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZRepA.
Import ListNotations.
Open Scope Z_scope.

Section Shadow.
Context {rc : runConstT}.
Variable AI : AMalloc_iface.AMallocIface.
Variable RESV : list (Z * Z).

Definition owners (s : @site cursor ABase.alayout ABase.ablock) :=
  LibRepA.bmapA (d_blocks (initial_world s)) (owned s).

Definition pre (s : @site cursor ABase.alayout ABase.ablock) :=
  let r := regs s in let i := argument s in
  zi_hook_preA AI RESV (arena s) (range s) (initial_world s) (process s) (blocks s) (owned s)
    (frames s) (mem r) (x1 r) (x2 r) (x4 r) (fc r) (low s)
    IR_STACK_A /\
  In [ABase.AFREE_PC; A_irStmtS.A_IR_RA_ZF]
     (ABase.al_U (arena s)) /\
  ZiSeqR.SEQr (before i) (resident i) /\
  ZiRepA.srep_infA_at_hz (ZRepA.hka_za ZRepA.HKA_FA) (ZRepA.hka_zf ZRepA.HKA_FA)
    (ZRepA.hka_hdr ZRepA.HKA_FA) (mem r) (owners s) (handles s) (ptr s) (strm i)
    (resident i) (state_ptr i) (window_ptr i) (head_ptr i) /\
  InflateCarReq.CARq (before i) /\ InflateCarReq.CARw (before i) /\
  (exists b, In b (blocks s) /\ ab3_addr b <= ptr s /\ ptr s + 112 <= ab3_addr b + ab3_size b) /\
  zi_apartA (owners s) (ptr s) (before i) (low s) (x2 r) /\
  zi_strm_fpA (range s) (mem r) (owners s) (ptr s) (before i).

Definition clients (s : @site cursor ABase.alayout ABase.ablock) a :=
  forall kept, AMalloc_iface.aclient_addr (AMalloc_iface.aci AI)
    (map to_ablock (blocks s ++ kept) ++ frames s) (bv_unsigned (x2 (regs s))) a.
Definition writes (s : @site cursor ABase.alayout ABase.ablock) a :=
  LibRepA.fp_strmA (ptr s) a \/ LibRepA.fp_blksA (owners s) (LibRepA.inf_blksA (before (argument s))) a.

Definition post (s : @site cursor ABase.alayout ABase.ablock) (out : @response result) :=
  let '(payload, st, rng, ms) := out in
  let i := argument s in let r := regs s in
  irw_post_curA AI
      (x1 r) (x2 r) (x3 r) (x4 r) (x8 r) (x9 r) (x18 r) (x19 r) (x20 r) (x21 r)
      (x22 r) (x23 r) (x24 r) (x25 r) (x26 r) (x27 r) (arena s) (range s) (initial_world s)
      (process s) (blocks s) (owned s) (frames s) (handles s) (low s) (ptr s) (before i) (strm i)
      (mem r) (resident i) (state_ptr i) payload st rng ms.

Definition start (s : @site cursor ABase.alayout ABase.ablock) :=
  at_pc (seg_rom psegsAUS) (regs s) (Z_to_bv 64 A_irStmtS.A_IR) (Z_to_bv 64 (ptr s)).

Definition scratch (s : @site cursor ABase.alayout ABase.ablock) := Preserve.footprint (clients s) (writes s).

Lemma preserve : forall s r, post s r -> modifies (scratch s) (mem (regs s)) (ms_mem (snd r)).
Proof.
  intros s [[[[[[next z] v] d] st] rng] ms] Post. unfold post in Post.
  cbn beta iota zeta in Post. unfold irw_post_curA in Post.
  cbn beta iota zeta in Post.
  Operation.expose_memory Post ms; apply Preserve.preserve; intros a B C W.
  match goal with H : forall a, _ -> AMalloc_iface.aclient_addr _ _ _ a -> _ |- _ =>
    exact (proj1 (H a B (C _) W)) end.
Qed.

Definition concrete :=
  Shadow.image psegsAUS AProto.fstepS RESV start scratch pre post preserve.
Definition image : layout := Project.image logical concrete.
Definition semantics : Agreement.interpreter image :=
  Project.semantics logical concrete (
    Shadow.semantics psegsAUS AProto.fstepS RESV start scratch pre post preserve).

Theorem lift : (inflateReset_stmtA_cur AI RESV) -> contract image.
Proof.
  intro H. apply Hooked.lift. intros s (Pre & Trace & Seq & Rep & Q & W & Live & Apart & Fp).
  eapply H; [exact Pre|exact Trace|exact Seq|exact Rep|exact Q|exact W|exact Live|exact Apart|exact Fp].
Qed.

Definition provider (H : (inflateReset_stmtA_cur AI RESV)) : Total.implementation Spec.model :=
  Total.link Spec.model image (lift H) semantics.

Theorem lower : contract image -> (inflateReset_stmtA_cur AI RESV).
Proof.
  intro H. intros until h. intros Pre Trace Seq Rep Q Window Live Apart Fp.
  Leaf.with_registers ltac:(fun rs tag k =>
    exact (Hooked.lower _ _ H
      (pack L RNG d s LB LBL FK HA rs lo pv (locate ist z s' S W h))
      (conj Pre (conj Trace (conj Seq (conj Rep (conj Q (conj Window (conj Live (conj Apart Fp)))))))))).
Qed.

Definition reset (H : (inflateReset_stmtA_cur AI RESV)) := lower (Total.verified (provider H)).
End Shadow.
