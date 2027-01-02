(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.D4bEnd —        D4b's end face: a session's fin state wrote J1's frame of all it was fed, at every
      format and window the harness picks.

    OWNER: mmap-port (          ). NEW.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

    [m1_fin_j1]: M1Session's [m1_fin] at deflateInit2's windowBits [j1_wbits f w] gives [J1Frame f w] of the stream
    written ([zs_out ++] the queue).  The fin state's frame carries, since D1b, J1's block check at the stream's own
    window ([m1_framed]'s third body clause), and [m1_w (j1_wbits f w) = j1_weff w] ([m1_w_j1]) makes it J1Body's. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Checksum Core.Spec.PngModel.Chunk Core.Spec.PngModel.Bits Core.Spec.PngModel.ZBitsOut
  Core.Spec.PngModel.BwStream Core.Spec.PngModel.DeflateSpec Core.Spec.PngModel.Deflate Core.Spec.PngModel.Trees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.DeclIface Core.ZRepro Core.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Gap7Strict.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.J2M1.M1Session.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.J1Frame.
Import ListNotations.
Import SymbolIdDeclIface.
Unset Lia Cache.

Local Open Scope Z_scope.

(** The window M1Session keeps for deflateInit2's windowBits is J1's effective window. *)
Lemma m1_w_j1 : forall f w, j1_window_ok f w -> m1_w (j1_wbits f w) = j1_weff w.
Proof.
  intros f w H. unfold m1_w, j1_weff, j1_wbits. cbv zeta.
  destruct f; cbn [j1_window_ok] in H.
  - destruct (Z.ltb_spec (- w) 0); [|lia].
    replace (- - w) with w by lia. reflexivity.
  - destruct (Z.ltb_spec w 0); [lia|]. destruct (Z.ltb_spec 15 w); [lia|]. reflexivity.
  - destruct (Z.ltb_spec (16 + w) 0); [lia|]. destruct (Z.ltb_spec 15 (16 + w)); [|lia].
    replace (16 + w - 16) with w by lia. reflexivity.
Qed.

Theorem m1_fin_j1 : forall f w t fed, j1_window_ok f w -> m1_fin (j1_wbits f w) t fed ->
  J1Frame f w (zs_out (d_strm t) ++ bw_out (ts_bw (d_ts t))) fed.
Proof.
  intros f w t fed Hw (Hfr & Hfb & Hob & _).
  set (enc := zs_out (d_strm t) ++ bw_out (ts_bw (d_ts t))) in *.
  pose proof (m1_w_j1 f w Hw) as Ew.
  unfold J1Frame. split; [exact Hw|].
  destruct f; cbn [j1_wbits j1_window_ok] in Hfr, Hw, Ew |- *.
  - (* raw: the body is the whole stream *)
    destruct Hfr as [(E & _) | [(E & _) | (_ & Hstr & Hblk)]]; [lia | lia |].
    rewrite Ew in Hblk.
    split; [exact Hob|]. split; [|exact Hblk].
    destruct Hstr as (rem & E & Hr). exists rem. split; [|exact Hr].
    unfold DeflateSpec.dec_stream_rem. exact (Gap7Strict.dec_stream_from_strict_weaken _ _ _ _ E).
  - (* zlib *)
    destruct Hfr as [(_ & b0 & b1 & body & ad & HZF & Hok & Hstr & Htm & Hci & Hblk) | [(E & _) | (E & _)]];
      [| lia | lia].
    rewrite Ew in Hci, Hblk.
    pose proof HZF as HZF'. unfold ZlibFramed in HZF'. rewrite HZF' in Hob.
    apply Forall_app in Hob. destruct Hob as [Hh Hbe]. apply Forall_app in Hbe. destruct Hbe as [Hbody _].
    pose proof (Forall_inv Hh) as R0. pose proof (Forall_inv (Forall_inv_tail Hh)) as R1.
    exists b0, b1, body, ad.
    split; [exact HZF|]. split; [exact R0|]. split; [exact R1|]. split; [exact Hok|].
    split; [rewrite u8_id by exact R0; exact Hci|].
    split; [|exact Htm].
    split; [exact Hbody|]. split; [|exact Hblk].
    destruct Hstr as (rem & E & Hr). exists rem. split; [|exact Hr].
    unfold DeflateSpec.dec_stream_rem. exact (Gap7Strict.dec_stream_from_strict_weaken _ _ _ _ E).
  - (* gzip *)
    destruct Hfr as [(E & _) | [(_ & xfl & body & Hx & Henc & Hstr & Hblk) | (E & _)]]; [lia | | lia].
    rewrite Ew in Hblk.
    pose proof Henc as Henc'. rewrite Henc' in Hob.
    apply Forall_app in Hob. destruct Hob as [_ Hb']. apply Forall_app in Hb'. destruct Hb' as [Hbody _].
    exists [0; 0; 0; 0; xfl; OS_CODE], body.
    split; [rewrite Henc'; reflexivity|].
    split; [reflexivity|].
    split; [unfold j1_bytes; destruct Hx as [-> | [-> | ->]]; repeat constructor; unfold OS_CODE; lia|].
    split; [exact Hbody|]. split; [|exact Hblk].
    destruct Hstr as (rem & E & Hr). exists rem. split; [|exact Hr].
    unfold DeflateSpec.dec_stream_rem. exact (Gap7Strict.dec_stream_from_strict_weaken _ _ _ _ E).
Qed.
