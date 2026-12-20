(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Ports Borrow Resource Channel.
From Stdlib Require Import ZArith List Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZdStmtDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Inflate.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Agreement Project.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.InflateSetDictionary Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Direct.
Import ListNotations.
Open Scope Z_scope.

Section Direct.
Context {rc : runConstT}.
Variable rep : heap -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.

#[local] Abbreviation entry := (@site (input * Z)).
Definition logical (s : entry) := fst (argument s).
Definition address (s : entry) := snd (argument s).
Definition pre (s : entry) :=
  let r := regs s in let i := logical s in let st := process s in
  let dp := address s in let dc := dictionary i in let all := blocks s ++ owned s in
  zi_hook_pre (initial_world s) st (blocks s) (owned s) (mem r) (err s) (x1 r) (x2 r) (x4 r) (fc r) (low s) (aux s) /\
  Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried /\
  rep (mem r) (owners s) (handles s) (ptr s) (stream i) (initial i) /\
  bytes_at psegsS (mem r) dp (to_bytes dc) /\ Forall (fun b => 0 <= b < 256) dc /\ zlength dc < 2^31 /\
  (exists b, In b all /\ blk_addr b <= ptr s /\ ptr s + ZSTRM_SIZE' <= blk_addr b + blk_size b) /\
  (exists b, In b all /\ blk_addr b <= dp /\ dp + zlength dc <= blk_addr b + blk_size b) /\
  (forall a, dp <= a < dp + zlength dc ->
    ~ fp_strm (ptr s) a /\ ~ fp_blks (owners s) (LibInvD.inf_blks (initial i)) a).

Definition clients (s : entry) a :=
  forall kept, rclient_addr (blocks s ++ kept) (bv_unsigned (x2 (regs s))) a.
Definition writes (s : entry) a :=
  fp_strm (ptr s) a \/ fp_blks (owners s) (LibInvD.inf_blks (initial (logical s))) a \/ ZdStmtDP.hook_XP a.

Definition post (s : entry) (out : @response result) :=
  let '(((next, zr), d'), st', ms) := out in
  let i := logical s in let r := regs s in
  zi_hook_post_e (writes s) (initial_world s) (process s) (blocks s) (owned s) (mem r) (err s)
    (x1 r) (x2 r) (x3 r) (x4 r) (x8 r) (x9 r) (x18 r) (x19 r) (x20 r) (x21 r)
    (x22 r) (x23 r) (x24 r) (x25 r) (x26 r) (x27 r) (low s) (aux s) (zr_rc zr) d' st'
    (fun m L nb freed => freed = [] /\
      Permutation (map fst nb ++ LibInvD.inf_blks (initial i)) (LibInvD.inf_blks next) /\
      rep m L (handles s) (ptr s) (zr_strm zr) next) ms.

Definition start (s : entry) :=
  let r := regs s in
  at_args (seg_rom psegsS) r (Z_to_bv 64 P_INFLATESETDICTIONARY)
    (Z_to_bv 64 (ptr s)) (Z_to_bv 64 (address s))
    (Z_to_bv 64 (zlength (dictionary (logical s)))) (x13 r).

Definition scratch (s : entry) := Preserve.footprint (clients s) (writes s).

Lemma preserve : forall s r, post s r -> modifies (scratch s) (mem (regs s)) (ms_mem (snd r)).
Proof.
  intros s [[[[next zr] d] st] ms] Post. unfold post, zi_hook_post_e in Post.
  cbn beta iota zeta in Post.
  Operation.expose_memory Post ms. apply Preserve.preserve. intros a B C W.
  match goal with H : PSpPres.rpres _ _ _ _ _ |- _ => exact (proj1 (H a B (C _) W)) end.
Qed.

Definition concrete := Direct.image psegsS start scratch pre post preserve.
Definition abi := Project.image fst concrete.
Definition semantics : Agreement.interpreter abi :=
  Project.semantics fst concrete (Direct.semantics psegsS start scratch pre post preserve).

Definition image : layout.
Proof.
  refine (Borrow.Build_layout dictionary (abi) (address)
    (fun s => Resource.direct (seg_rom psegsS)) _).
  intro s. Channel.resources pre s.
  Borrow.extract psegsS (mem (regs s)) (address s) (dictionary (logical s))
    True.
Defined.

Theorem lift : inflateSetDictionary_stmtP_e rep -> contract image.
Proof.
  intro H. apply Ports.lift. intros s (Pre & Brk & Rep & Bytes & Values & Len & Live & Range & Apart).
  eapply H; [exact Pre|exact Brk|exact Rep|exact Bytes|exact Values|exact Len|exact Live|exact Range|exact Apart].
Qed.

Theorem lower : contract image -> inflateSetDictionary_stmtP_e rep.
Proof.
  intro H. intros until ist. intros Pre Brk Rep Bytes Values Len Live Range Apart.
  Leaf.with_registers ltac:(fun rs tag k =>
    exact (Ports.lower (ports image) model H
      (pack d st LB LBL HA rs lo ab pv errv (args ist z dc, dp))
      (conj Pre (conj Brk (conj Rep (conj Bytes (conj Values (conj Len (conj Live (conj Range Apart)))))))))).
Qed.
End Direct.
