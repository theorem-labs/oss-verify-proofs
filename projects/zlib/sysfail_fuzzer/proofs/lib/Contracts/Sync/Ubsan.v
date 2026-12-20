(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Ports Borrow Resource Channel.
From Stdlib Require Import ZArith List Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateInvW InflateCarReq.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Agreement Project.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Sync Require Import Spec Cursors.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Direct.
Import ListNotations.
Open Scope Z_scope.

Section Direct.
Context {rc : runConstT}.
Variable rep : heap -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.

#[local] Abbreviation entry := (@site cursors).
Definition pre (s : entry) :=
  let r := regs s in let c := argument s in let i := logical c in let st := process s in
  let inp := source c in let inb := bytes i in let ist := initial i in
  zi_hook_pre (initial_world s) st (blocks s) (owned s) (mem r) (err s) (x1 r) (x2 r) (x4 r) (fc r) (low s) (aux s) /\
  Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried /\
  rep (mem r) (owners s) (handles s) (ptr s) (stream i) ist /\
  InflateCarReq.CARq ist /\ InflateCarReq.CARw ist /\ InflateInvW.WCL ist /\ is_bits ist < 40 /\
  ptr s + ZSTRM_SIZE' <= aux s /\
  (exists b,
     (In b (blocks s) \/ (In b (owned s) /\ forall k, In k (LibInvD.inf_blks ist) -> owners s k <> Some b)) /\
     blk_addr b <= ptr s /\ ptr s + ZSTRM_SIZE' <= blk_addr b + blk_size b) /\
  zi_cursors (mem r) (ptr s) inp (zlength inb) (output c) (space c) /\
  bytes_at psegsUS (mem r) inp (to_bytes inb) /\ Forall (fun b => 0 <= b < 256) inb /\ zlength inb < 2^32 /\
  (forall a, inp <= a < inp + zlength inb ->
    ~ fp_strm (ptr s) a /\ ~ fp_blks (owners s) (LibInvD.inf_blks ist) a) /\
  rclient_range (blocks s ++ owned s) (bv_unsigned (x2 r)) inp (zlength inb) /\ inp + zlength inb <= aux s.

Definition clients (s : entry) a :=
  forall kept, rclient_addr (blocks s ++ kept) (bv_unsigned (x2 (regs s))) a.
Definition writes (s : entry) a :=
  fp_strm (ptr s) a \/ fp_blks (owners s) (LibInvD.inf_blks (initial (logical (argument s)))) a.

Definition post (s : entry) (out : @response result) :=
  let '(((next, zr), d'), st', ms) := out in
  let c := argument s in let i := logical c in let r := regs s in let n := zlength (bytes i) in
  zi_hook_post_e (writes s) (initial_world s) (process s) (blocks s) (owned s) (mem r) (err s)
    (x1 r) (x2 r) (x3 r) (x4 r) (x8 r) (x9 r) (x18 r) (x19 r) (x20 r) (x21 r)
    (x22 r) (x23 r) (x24 r) (x25 r) (x26 r) (x27 r) (low s) (aux s) (zr_rc zr) d' st'
    (fun m L nb freed => nb = [] /\
      freed = match is_window_blk (initial i), is_window_blk next with Some bw, None => [bw] | _, _ => [] end /\
      Permutation (LibInvD.inf_blks (initial i)) (freed ++ LibInvD.inf_blks next) /\
      rep m L (handles s) (ptr s) (zr_strm zr) next /\
      0 <= zr_consumed zr <= n /\
      zi_cursors m (ptr s) (source c + zr_consumed zr) (n - zr_consumed zr) (output c) (space c) /\
      InflateCarReq.CARq next) ms.

Definition start (s : entry) :=
  at_pc (seg_rom psegsUS) (regs s) (Z_to_bv 64 U_INFLATESYNC) (Z_to_bv 64 (ptr s)).

Definition scratch (s : entry) := Preserve.footprint (clients s) (writes s).

Lemma preserve : forall s r, post s r -> modifies (scratch s) (mem (regs s)) (ms_mem (snd r)).
Proof.
  intros s [[[[next zr] d] st] ms] Post. unfold post, zi_hook_post_e in Post.
  cbn beta iota zeta in Post.
  Operation.expose_memory Post ms. apply Preserve.preserve. intros a B C W.
  match goal with H : USpPres.rpres _ _ _ _ _ |- _ => exact (proj1 (H a B (C _) W)) end.
Qed.

Definition concrete := Direct.image psegsUS start scratch pre post preserve.
Definition abi := Project.image logical concrete.
Definition semantics : Agreement.interpreter abi :=
  Project.semantics logical concrete (Direct.semantics psegsUS start scratch pre post preserve).

Definition image : layout.
Proof.
  refine (Borrow.Build_layout bytes (abi) (fun s => source (argument s))
    (fun s => Resource.direct (seg_rom psegsUS)) _).
  intro s. Channel.resources pre s.
  Borrow.extract psegsUS (mem (regs s)) (source (argument s)) (bytes (logical (argument s)))
    True.
Defined.

End Direct.
