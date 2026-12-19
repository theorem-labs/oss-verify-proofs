(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateCarReq.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import ZiStmtDP ZiStmt2DP ZiStmt2DPE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Preserve Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Agreement.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.InflateReset Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Direct.
Import ListNotations.
Open Scope Z_scope.

Section Direct.
Context {rc : runConstT}.
Variable rep : heap -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.

Definition pre (s : @site input) :=
  let r := regs s in let i := argument s in let st := process s in
  zi_hook_pre (initial_world s) st (blocks s) (owned s) (mem r) (err s) (x1 r) (x2 r) (x4 r) (fc r) (low s) (aux s) /\
  Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried /\
  rep (mem r) (owners s) (handles s) (ptr s) (stream i) (initial i) /\
  ptr s + ZSTRM_SIZE' <= aux s /\
  (exists b, In b (blocks s) /\ blk_addr b <= ptr s /\ ptr s + ZSTRM_SIZE' <= blk_addr b + blk_size b) /\
  match operation i with
  | Reset => InflateCarReq.CARq (initial i) /\ InflateCarReq.CARw (initial i)
  | Reset2 w => -2^31 <= w < 2^31
  end.

Definition clients (s : @site input) a :=
  forall kept, rclient_addr (blocks s ++ kept) (bv_unsigned (x2 (regs s))) a.
Definition writes (s : @site input) a :=
  fp_strm (ptr s) a \/ fp_blks (owners s) (LibInvD.inf_blks (initial (argument s))) a.

Definition post (s : @site input) (out : @response result) :=
  let '((((next, z), v), d'), st', ms) := out in
  let i := argument s in let r := regs s in
  zi_hook_post_e (writes s) (initial_world s) (process s) (blocks s) (owned s) (mem r) (err s)
    (x1 r) (x2 r) (x3 r) (x4 r) (x8 r) (x9 r) (x18 r) (x19 r) (x20 r) (x21 r)
    (x22 r) (x23 r) (x24 r) (x25 r) (x26 r) (x27 r) (low s) (aux s) v d' st'
    (fun m L nb freed => nb = [] /\
      freed = match is_window_blk (initial i), is_window_blk next with Some bw, None => [bw] | _, _ => [] end /\
      Permutation (LibInvD.inf_blks (initial i)) (freed ++ LibInvD.inf_blks next) /\
      let represented := rep m L (handles s) (ptr s) z next in
      match operation i with
      | Reset => represented /\ InflateCarReq.CARq next
      | Reset2 _ => represented
      end) ms.

Definition start (s : @site input) :=
  let r := regs s in let cmd := operation (argument s) in
  at_args (seg_rom psegsS) r
    (Z_to_bv 64 (match cmd with Reset => P_INFLATERESET | Reset2 _ => P_INFLATERESET2 end))
    (Z_to_bv 64 (ptr s)) (match cmd with Reset => x11 r | Reset2 w => Z_to_bv 64 w end) (x12 r) (x13 r).

Definition scratch (s : @site input) := Preserve.footprint (clients s) (writes s).

Lemma preserve : forall s r, post s r -> modifies (scratch s) (mem (regs s)) (ms_mem (snd r)).
Proof.
  intros s [[[[[next z] v] d] st] ms] Post. unfold post, zi_hook_post_e in Post.
  cbn beta iota zeta in Post.
  Operation.expose_memory Post ms. apply Preserve.preserve. intros a B C W.
  match goal with H : PSpPres.rpres _ _ _ _ _ |- _ => exact (proj1 (H a B (C _) W)) end.
Qed.

Definition image : layout :=
  Direct.image psegsS start scratch pre post preserve.
Definition semantics : Agreement.interpreter image :=
  Direct.semantics psegsS start scratch pre post preserve.

Theorem lift : inflateReset_stmtP_e rep -> inflateReset2_stmtP_e rep -> contract image.
Proof.
  intros R R2. apply Hooked.lift.
  intros [d st LB LBL HA r lo ab pv errv [ist z [|wb]]] (Pre & Brk & Rep & Bound & Live & Valid).
  - destruct Valid as [Q W]. eapply R; [exact Pre|exact Brk|exact Rep|exact Q|exact W|exact Bound|exact Live].
  - eapply R2; [exact Pre|exact Brk|exact Rep|exact Bound|exact Live|exact Valid].
Qed.

Theorem reset : contract image -> inflateReset_stmtP_e rep.
Proof.
  intro H. intros until ist. intros Pre Brk Rep Q W Bound Live.
  Leaf.with_registers ltac:(fun rs tag k =>
    exact (Hooked.lower _ _ H
      (pack d st LB LBL HA rs lo ab pv errv (args ist z Reset))
      (conj Pre (conj Brk (conj Rep (conj Bound (conj Live (conj Q W)))))))).
Qed.

Theorem reset2 : contract image -> inflateReset2_stmtP_e rep.
Proof.
  intro H. intros until ist. intros Pre Brk Rep Bound Live Valid.
  Leaf.with_registers ltac:(fun rs tag k =>
    exact (Hooked.lower _ _ H
      (pack d st LB LBL HA rs lo ab pv errv (args ist z (Reset2 wb)))
      (conj Pre (conj Brk (conj Rep (conj Bound (conj Live Valid))))))).
Qed.
End Direct.
