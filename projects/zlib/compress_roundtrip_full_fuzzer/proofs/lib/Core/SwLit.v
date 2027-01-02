(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * SwLit — the literals-only token predicate and the stored-span bound (mmap-port,        D3 (a),           ).
    NEW.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

    [SpanOk ev]: a block whose start is still in the window spans fewer than 65536 bytes, the stored block's 16-bit
    length (ZREmitBody.ZR_SpanGuard at memory level 9).  Every walk family supplies it per event:
      - fast / rle / slow by the window argument, [span < 2 * w_size] (SwEntry), and [2 * w_size <= 65536]
        (SwTally.g2_u16): [spanok_of_win];
      - huff by its token count: deflate_huff tallies literals only, so its sym_buf holds literals only and a huff
        block's span is its token count, at most [dg_sym_end g / 3 <= 65533] (SwTally.g2_se_hi).  The window
        argument alone allows a huff span of exactly [2 * w_size] there.

    One definition, shared by both seats of D3 (a): g-residue threads [Forall LitTok toks] through the huff walk
    (Dh* and J2's huff-only files) in the clause form of D2's window clause ([WinOkTok]); mmap-port threads
    [Forall SpanOk evs] through J2 (WRun, m1_evs_ok) and [Forall LitTok toks] through J2's HR side invariant. *)

From Stdlib Require Import ZArith Lia List.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Chunk Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.SwEv Core.SwTally.
Local Open Scope Z_scope.

Definition LitTok (t : Tok) : Prop :=
  match t with
  | TLit _ => True
  | TMatch _ _ => False
  end.

Definition SpanOk (ev : FlushEv) : Prop :=
  0 <= ls_blockstart (d_ls (fe_s ev)) -> fe_end ev - fe_start ev < 65536.

(** The window form gives [SpanOk] once the window fits 16 bits. *)
Lemma spanok_of_win : forall g ev, 2 * dg_w_size g <= 65536 ->
  (0 <= ls_blockstart (d_ls (fe_s ev)) -> fe_end ev - fe_start ev < 2 * dg_w_size g) -> SpanOk ev.
Proof. unfold SpanOk. intros g ev Hu H Hb. specialize (H Hb). lia. Qed.

(** The same for a walk's events, from its geometry (SwTally.g2_u16). *)
Lemma spanok_all : forall g wbits hbits evs, GeomOk2 g wbits hbits ->
  Forall (fun ev => 0 <= ls_blockstart (d_ls (fe_s ev)) -> fe_end ev - fe_start ev < 2 * dg_w_size g) evs ->
  Forall SpanOk evs.
Proof.
  intros g wbits hbits evs Hg H. eapply Forall_impl; [|exact H].
  intros ev He. exact (spanok_of_win g ev (g2_u16 _ _ _ Hg) He).
Qed.
