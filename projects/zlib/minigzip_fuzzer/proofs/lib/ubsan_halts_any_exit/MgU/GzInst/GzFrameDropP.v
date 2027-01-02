(** * GzInst.GzFrameDropP — law_frame_drop at gzio's plain frame (              , 2026-11-02,    )

    A caller may drop from a callee's footprint the part that lies in its own pushed frame [sp', sp) (         's
    gzgetc: the byte cell it hands gz_read).  The dropped part must lie in [sp', sp): every static and every block
    is below sp too, and the caller keeps those (                       ).  env puts statics and blocks below
    lo <= sp', so a kept byte in [sp', sp) cannot exist. *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Image Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Layout.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzEnv.
Import ListNotations.
Local Open Scope Z_scope.

Section WithCeiling.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

Theorem gframe_drop : forall c s s' m m' O (sp sp' tp : word) lo X X',
  genv c s m O sp tp lo -> lo <= bv_unsigned sp' ->
  gframe c s s' m m' sp' X -> bv_unsigned sp' <= bv_unsigned sp ->
  (forall x, outside X' x -> (bv_unsigned sp' <= x < bv_unsigned sp) \/ outside X x) ->
  gframe c s s' m m' sp X'.
Proof.
  intros c s s' m m' O sp sp' tp lo X X' Henv Hlo (Hk & H2) Hsp HX.
  split; [|exact H2].
  intros a Ha Hkept Hout.
  assert (Hk' : gkept c (bv_unsigned sp') a)
    by (destruct Hkept as [H|[H|H]]; [left; lia | right; left; exact H | right; right; exact H]).
  destruct (HX a Hout) as [Hin | HoX]; [|exact (Hk a Ha Hk' HoX)].
  exfalso. destruct Hkept as [H|[H|H]].
  - lia.
  - destruct H as (b & Hb & H1).
    pose proof (genv_block c s m O sp tp lo b Henv ltac:(apply in_or_app; right; exact Hb)) as (_ & _ & Hlt).
    lia.
  - unfold gstatic in H. destruct Henv as (_ & _ & _ & _ & _ & _ & _ & _ & HG & _). unfold GLOBALS_TOP in HG. lia.
Qed.

(** R0's law_client_below (GzReadContractsG 8c4878d1) at the plain client: a range of the frame just pushed below
    the caller's sp is the callee's stack client range. *)
Theorem gclient_below : forall c s m O (sp tp : word) lo (sp' : word) E n,
  genv c s m O sp tp lo -> bv_unsigned sp' <= E -> E + n <= bv_unsigned sp -> gclient c s sp' E n.
Proof.
  intros c s m O sp tp lo sp' E n Henv H1 H2. left.
  destruct Henv as (_ & _ & _ & HB & _). lia.
Qed.

(** R0's law_client_off_stack at the plain client. *)
Theorem gclient_off_stack : forall c s m O (sp tp : word) lo E n,
  genv c s m O sp tp lo -> gclient c s sp E n -> bv_unsigned sp <= E \/ E + n <= lo.
Proof.
  intros c s m O sp tp lo E n Henv [H|[H|H]].
  - left. lia.
  - right. destruct H as (b & Hb & H1 & H2).
    pose proof (genv_block c s m O sp tp lo b Henv ltac:(apply in_or_app; right; exact Hb)) as (_ & _ & Hlt & _).
    lia.
  - right. unfold gstatic in H. destruct Henv as (_ & _ & _ & _ & _ & _ & _ & _ & HG & _). unfold GLOBALS_TOP in HG.
    lia.
Qed.

End WithCeiling.
