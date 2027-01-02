(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate ZiResetCurWU to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/AsanW/AInstanceM.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
(* Modified by Theorem Labs, 2026-12: factor the ZiResetCurWU cursor interface through the reset contract. *)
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZiStmtDU ZiStmt2DU ZiStmt2DUE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Preserve Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Agreement Project Total.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.InflateReset Require Import Spec Cursor.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require ZiSeqR.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Direct.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiRepU ZiResetCurWU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateIeq.
Import ListNotations.
Open Scope Z_scope.

Section Direct.
Context {rc : runConstT}.

Definition pre (s : @site cursor) :=
  let r := regs s in let i := argument s in let st := process s in
  ZiResetCurWU.zi_hook_pre_cW (initial_world s) st (blocks s) (owned s) (mem r) (err s) (x1 r) (x2 r) (x4 r) (fc r) (low s) (aux s) /\
  Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried /\
  InflateIeq.SEQ (before i) (resident i) /\ ZiSeqR.rqp (resident i) = ZiSeqR.rqp (before i) /\
  ZiRepU.srep_inf_at_h ZRepU.HK_FA (mem r) (owners s) (handles s) (ptr s)
    (strm i) (resident i) (state_ptr i) (window_ptr i) (head_ptr i) /\
  InflateCarReq.CARq (before i) /\ InflateCarReq.CARw (before i) /\
  ptr s + ZSTRM_SIZE' <= aux s /\
  (exists b, (In b (blocks s) \/
     (In b (owned s) /\ forall j, In j (LibInvD.inf_blks (before i)) -> owners s j <> Some b)) /\
     blk_addr b <= ptr s /\ ptr s + ZSTRM_SIZE' <= blk_addr b + blk_size b).

Definition clients (s : @site cursor) a :=
  forall kept, rclient_addr (blocks s ++ kept) (bv_unsigned (x2 (regs s))) a.
Definition writes (s : @site cursor) a :=
  fp_strm (ptr s) a \/ fp_blks (owners s) (LibInvD.inf_blks (before (argument s))) a.

Definition post (s : @site cursor) (out : @response result) :=
  let '((((next, z), v), d'), st', ms) := out in
  let i := argument s in let r := regs s in
  zi_hook_post_e (writes s) (initial_world s) (process s) (blocks s) (owned s) (mem r) (err s)
    (x1 r) (x2 r) (x3 r) (x4 r) (x8 r) (x9 r) (x18 r) (x19 r) (x20 r) (x21 r)
    (x22 r) (x23 r) (x24 r) (x25 r) (x26 r) (x27 r) (low s) (aux s) v d' st'
    (fun m L nb freed => nb = [] /\
      freed = match is_window_blk (before i), is_window_blk next with Some bw, None => [bw] | _, _ => [] end /\
      Permutation (LibInvD.inf_blks (before i)) (freed ++ LibInvD.inf_blks next) /\
      (exists st3 w h, ZiSeqR.SEQr next st3 /\
         ZiRepU.srep_inf_at_h ZRepU.HK_FA m L (handles s) (ptr s) z st3 (state_ptr i) w h /\
         is_check st3 = is_check (resident i)) /\
      InflateCarReq.CARq next /\ ZiResetCurWU.cur_keep (mem r) (ptr s) m) ms.

Definition start (s : @site cursor) :=
  at_pc (seg_rom psegsUS) (regs s) (Z_to_bv 64 U_INFLATERESET) (Z_to_bv 64 (ptr s)).

Definition scratch (s : @site cursor) := Preserve.footprint (clients s) (writes s).

Lemma preserve : forall s r, post s r -> modifies (scratch s) (mem (regs s)) (ms_mem (snd r)).
Proof.
  intros s [[[[[next z] v] d] st] ms] Post. unfold post, zi_hook_post_e in Post.
  cbn beta iota zeta in Post.
  Operation.expose_memory Post ms. apply Preserve.preserve. intros a B C W.
  match goal with H : USpPres.rpres _ _ _ _ _ |- _ => exact (proj1 (H a B (C _) W)) end.
Qed.

Definition concrete :=
  Direct.image psegsUS start scratch pre post preserve.
Definition image : layout := Project.image logical concrete.
Definition semantics : Agreement.interpreter image :=
  Project.semantics logical concrete (
    Direct.semantics psegsUS start scratch pre post preserve).

Theorem lift : (@ZiResetCurWU.inflateReset_stmtU_cur_e_hW rc ZRepU.HK_FA req_fa) -> contract image.
Proof.
  intro H. apply Hooked.lift. intros s (Pre & Brk & Seq & Eq & Rep & Q & W & Bound & Live).
  eapply H; [exact Pre|exact Brk|exact Seq|exact Eq|exact Rep|exact Q|exact W|exact Bound|exact Live].
Qed.

Definition provider (H : (@ZiResetCurWU.inflateReset_stmtU_cur_e_hW rc ZRepU.HK_FA req_fa)) : Total.implementation Spec.model :=
  Total.link Spec.model image (lift H) semantics.

Theorem lower : contract image -> (@ZiResetCurWU.inflateReset_stmtU_cur_e_hW rc ZRepU.HK_FA req_fa).
Proof.
  intro H. intros until h. intros Pre Brk Seq Eq Rep Q Window Bound Live.
  Leaf.with_registers ltac:(fun rs tag k =>
    exact (Hooked.lower _ _ H
      (pack d st LB LBL HA rs lo ab pv errv (locate ist z s' S W h))
      (conj Pre (conj Brk (conj Seq (conj Eq (conj Rep (conj Q (conj Window (conj Bound Live)))))))))).
Qed.

Definition reset (H : (@ZiResetCurWU.inflateReset_stmtU_cur_e_hW rc ZRepU.HK_FA req_fa)) := lower (Total.verified (provider H)).
End Direct.
