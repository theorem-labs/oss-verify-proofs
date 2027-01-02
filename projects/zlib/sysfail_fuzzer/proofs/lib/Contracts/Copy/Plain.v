(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZdStmtDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateCarReq.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import AddrPS DPSImg RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import ZiStmtDP ZiStmt2DP ZiStmt2DPE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Preserve Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Agreement Project.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Copy Require Import Spec Destination.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Direct.
Import ListNotations.
Open Scope Z_scope.

Section Direct.
Context {rc : runConstT}.
Variable rep : heap -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.

#[local] Abbreviation entry := (@site (request inflate_state)).
Definition pre (s : entry) :=
  let r := regs s in let c := argument s in let i := logical c in let st := process s in
  let pd := destination c in let all := blocks s ++ owned s in
  zi_hook_pre (initial_world s) st (blocks s) (owned s) (mem r) (err s) (x1 r) (x2 r) (x4 r) (fc r) (low s) (aux s) /\
  Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried /\
  rep (mem r) (owners s) (handles s) (ptr s) (stream i) (initial i) /\ InflateCarReq.CARw (initial i) /\
  rw_cells psegsS (mem r) pd [CB (Z.to_nat ZSTRM_SIZE') (storage c)] /\ pd mod 8 = 0 /\ 0 < pd /\
  rclient_range all (bv_unsigned (x2 r)) pd ZSTRM_SIZE' /\
  (pd + ZSTRM_SIZE' <= AddrPS.img_lo \/ AddrPS.img_hi <= pd) /\ pd + ZSTRM_SIZE' <= aux s /\
  (exists b, In b all /\ blk_addr b <= ptr s /\ ptr s + ZSTRM_SIZE' <= blk_addr b + blk_size b) /\
  (forall a, pd <= a < pd + ZSTRM_SIZE' ->
    ~ fp_strm (ptr s) a /\ ~ fp_blks (owners s) (LibInvD.inf_blks (initial i)) a).

Definition clients (s : entry) a :=
  forall kept, rclient_addr (blocks s ++ kept) (bv_unsigned (x2 (regs s))) a.
Definition writes (s : entry) a :=
  let pd := destination (argument s) in pd <= a < pd + ZSTRM_SIZE' \/ ZdStmtDP.hook_XP a.

Definition post (s : entry) (out : @response (result inflate_state)) :=
  let '(((next, code), d'), st', ms) := out in
  let c := argument s in let i := logical c in let r := regs s in let pd := destination c in
  zi_hook_post_e (writes s) (initial_world s) (process s) (blocks s) (owned s) (mem r) (err s)
    (x1 r) (x2 r) (x3 r) (x4 r) (x8 r) (x9 r) (x18 r) (x19 r) (x20 r) (x21 r)
    (x22 r) (x23 r) (x24 r) (x25 r) (x26 r) (x27 r) (low s) (aux s) code d' st'
    (fun m L nb freed => freed = [] /\ rep m L (handles s) (ptr s) (stream i) (initial i) /\
      match next with
      | Some dd => code = Z_OK /\ Permutation (map fst nb) (LibInvD.inf_blks dd) /\
          rep m L (handles s) pd (stream i) dd /\ is_head dd = is_head (initial i)
      | None => code <> Z_OK /\ nb = [] /\ exists junk, rw_cells psegsS m pd [CB (Z.to_nat ZSTRM_SIZE') junk]
      end) ms.

Definition start (s : entry) :=
  let r := regs s in
  at_args (seg_rom psegsS) r (Z_to_bv 64 P_INFLATECOPY)
    (Z_to_bv 64 (destination (argument s))) (Z_to_bv 64 (ptr s)) (x12 r) (x13 r).

Definition scratch (s : entry) := Preserve.footprint (clients s) (writes s).

Lemma preserve : forall s r, post s r -> modifies (scratch s) (mem (regs s)) (ms_mem (snd r)).
Proof.
  intros s [[[[next zr] d] st] ms] Post. unfold post, zi_hook_post_e in Post.
  cbn beta iota zeta in Post.
  Operation.expose_memory Post ms. apply Preserve.preserve. intros a B C W.
  match goal with H : PSpPres.rpres _ _ _ _ _ |- _ => exact (proj1 (H a B (C _) W)) end.
Qed.

Definition concrete := Direct.image psegsS start scratch pre post preserve.
Definition image : layout inflate_state := Project.image logical concrete.
Definition semantics : Agreement.interpreter image :=
  Project.semantics logical concrete (Direct.semantics psegsS start scratch pre post preserve).

Theorem lift : inflateCopy_stmtP_e rep -> contract image.
Proof.
  intro H. apply Hooked.lift. intros s (Pre & Brk & Rep & Car & Dst & Align & Pos & Client & Outside & Bound & Live & Apart).
  eapply H; [exact Pre|exact Brk|exact Rep|exact Car|exact Dst|exact Align|exact Pos|exact Client|
             exact Outside|exact Bound|exact Live|exact Apart].
Qed.

#[local] Infix "&&&:" := conj (at level 80, right associativity).
Theorem lower : contract image -> inflateCopy_stmtP_e rep.
Proof.
  intro H. intros until pdj. intros Pre Brk Rep Car Dst Align Pos Client Outside Bound Live Apart.
  Leaf.with_registers ltac:(fun rs tag k =>
    exact (Hooked.lower _ _ H
      (pack d st LB LBL HA rs lo ab pv errv (locate (args ist z) pd pdj))
    (Pre &&&: Brk &&&: Rep &&&: Car &&&: Dst &&&: Align &&&: Pos &&&: Client &&&: Outside &&&:
     Bound &&&: Live &&&: Apart))).
Qed.
End Direct.
