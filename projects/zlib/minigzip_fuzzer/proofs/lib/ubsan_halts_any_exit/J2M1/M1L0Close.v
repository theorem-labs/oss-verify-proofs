(** * J2M1.M1L0Close — level 0's FINISH_STATE states (pc-inflate, 2026-11-03)

    - [m1_trailer_fin0]: a [m1_closing0] state's trailer call gives M1Session's [m1_fin], and with Z_STREAM_END
      [m1_ended].         's [M1Close.m1_trailer_fin] with the body from M1L0Dec: the stored blocks strictly decode to
      what was fed.
    - the closing state through the writes deflate makes before its trailer (set_last_flush, flush_pending). *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream DeflateSpec Deflate Trees StreamPos.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import
  DeclIface ZRepro SwWin SwTally SwInv SwEv SwStep SwDrain RtSession Gap7Strict.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J2M1 Require Import M1Session M1Trail M1Close M1L0Session M1L0Dec.
Import ListNotations.
Import SymbolIdDeclIface.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Lemma forall_concat : forall (P : Z -> Prop) (l : list (list Z)), Forall (Forall P) l -> Forall P (concat l).
Proof.
  intros P l H. induction H as [|x l Hx Hl IH]; [constructor|]. cbn [concat]. apply Forall_app. split; assumption.
Qed.

Lemma blks_bytes : forall blks, Forall st_blk_ok blks -> Forall (fun b => 0 <= b < 256) (concat blks).
Proof.
  intros blks H. apply forall_concat. apply (Forall_impl _ (fun d (Hd : st_blk_ok d) => proj2 Hd) H).
Qed.

Theorem m1_trailer_fin0 : forall wbits t fed c t2,
  (wbits = 15 \/ wbits = 31) -> m1_closing0 wbits t fed -> deflate_trailer t = DfRet c t2 ->
  m1_fin wbits t2 fed /\ (c = Z_STREAM_END -> m1_ended wbits t2 fed).
Proof.
  intros wbits t fed c t2 Hw Hc Htr.
  destruct Hc as (hdr & blks & fin & Hh & Hst & Hwr & Hout & Hv0 & Hwf & Hok & Hfed & Hla & Hin & Hdn & Hti & Hck
                  & Hcfg).
  pose proof (m1_hdr_bytes _ _ Hh) as Hhb.
  pose proof Hok as Hok'. apply Forall_app in Hok'. destruct Hok' as [Hokb Hokf].
  pose proof (Forall_inv Hokf) as Hfin.
  set (body := st_body blks ++ st_enc 1 fin).
  assert (Ebody : zs_out (d_strm t) ++ bw_out (ts_bw (d_ts t)) = hdr ++ body) by (rewrite Hout; reflexivity).
  assert (Hbb : Forall (fun b => 0 <= b < 256) body).
  { unfold body. apply Forall_app. split; [exact (st_body_bytes blks Hokb)|].
    exact (st_enc_bytes 1 fin (or_intror eq_refl) Hfin). }
  assert (Hstr : m1_body_strict body fed).
  { unfold body. rewrite <- Hfed. exact (st_body_strict (d_ts t) blks fin Hok). }
  assert (Hfb : Forall (fun b => 0 <= b < 256) fed).
  { rewrite <- Hfed. apply Forall_app. split; [exact (blks_bytes blks Hokb) | exact (proj2 Hfin)]. }
  destruct Hw as [-> | ->].
  - change (m1_wrap 15) with 1 in Hwr, Hck.
    destruct (trailer_z t c t2 Hv0 Hwr Htr) as (Hend & Ecat & Hv2 & Hw2 & Hst2 & Hls2 & Hin2 & Hdn2 & _).
    destruct Hh as [(_ & b0 & b1 & -> & Hok0 & Hb0 & Hb1) | (E & _)]; [| discriminate E].
    assert (Hfin2 : m1_fin 15 t2 fed).
    { split.
      { left. split; [reflexivity|]. exists b0, b1, body, (zs_adler (d_strm t)).
        split; [unfold ZlibFramed; rewrite Ecat, app_assoc, Ebody, <- app_assoc; reflexivity|].
        split; [exact Hok0|]. split; [exact Hstr|].
        unfold TrailerMatchesPayload, adler_init. rewrite ((proj1 Hck) eq_refl), Hdn. reflexivity. }
      split; [exact Hfb|].
      split.
      { rewrite Ecat, app_assoc, Ebody, <- app_assoc. apply Forall_app. split; [exact Hhb|].
        apply Forall_app. split; [exact Hbb | apply be32_bytes]. }
      split; [rewrite Hst2; exact Hst|]. split; [exact Hw2|]. split; [rewrite Hls2; exact Hla|].
      split; [rewrite Hin2; exact Hin|]. split; [rewrite Hdn2; exact Hdn | exact Hv2]. }
    split; [exact Hfin2 | intros E; exact (conj Hfin2 (Hend E))].
  - change (m1_wrap 31) with 2 in Hwr, Hck.
    destruct (trailer_g t c t2 Hv0 Hwr Htr) as (Hend & Ecat & Hv2 & Hw2 & Hst2 & Hls2 & Hin2 & Hdn2 & _).
    destruct Hh as [(E & _) | (_ & xfl & Hx & ->)]; [discriminate E|].
    assert (Hfin2 : m1_fin 31 t2 fed).
    { split.
      { right. split; [reflexivity|]. exists xfl, body.
        split; [exact Hx|]. split; [|exact Hstr].
        rewrite Ecat, app_assoc, Ebody, <- !app_assoc.
        rewrite ((proj2 Hck) eq_refl), Hdn, Hti. reflexivity. }
      split; [exact Hfb|].
      split.
      { rewrite Ecat, app_assoc, Ebody, <- app_assoc. apply Forall_app. split; [exact Hhb|].
        apply Forall_app. split; [exact Hbb|]. apply Forall_app. split; apply le32_bytes. }
      split; [rewrite Hst2; exact Hst|]. split; [exact Hw2|]. split; [rewrite Hls2; exact Hla|].
      split; [rewrite Hin2; exact Hin|]. split; [rewrite Hdn2; exact Hdn | exact Hv2]. }
    split; [exact Hfin2 | intros E; exact (conj Hfin2 (Hend E))].
Qed.
