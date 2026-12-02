(** * J2M1.M1L0Close — level 0's FINISH_STATE states (pc-inflate,           )

    - [m1_trailer_fin0]: a [m1_closing0] state's trailer call gives M1Session's [m1_fin], and with Z_STREAM_END
      [m1_ended].         's [M1Close.m1_trailer_fin] with the body from M1L0Dec: the stored blocks strictly decode to
      what was fed.
    - the closing state through the writes deflate makes before its trailer (set_last_flush, flush_pending). *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream DeflateSpec Deflate Trees StreamPos.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRepro OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwDrain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Gap7Strict.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require Import M1Session M1Trail M1Close M1L0Session M1L0Dec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require J1Frame.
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

(** D1b (mmap-port): J1's block check over level 0's stored blocks, at any window (a stored block passes it as
    soon as its 3 header bits are read; the walk is M1L0Dec.st_chain's, on the lenient decoder). *)
Lemma st_blk_ok_b : forall W last dat tail, (last = 0 \/ last = 1) ->
  J1Frame.blk_ok_b W (bytes_bits (st_enc last dat) ++ tail) = true.
Proof.
  intros W last dat tail Hl. unfold st_enc, ZReproL0.zr_stored_hdr.
  destruct Hl as [-> | ->]; first [reflexivity | (vm_compute; reflexivity)].
Qed.

Lemma st_chain_blocks : forall W (s : TSt) blks fin acc f, Forall st_blk_ok (blks ++ [fin]) ->
  (length blks < f)%nat ->
  J1Frame.blocks_ok_fuel f W (bytes_bits (st_body blks ++ st_enc 1 fin)) acc = true.
Proof.
  intros W s blks. induction blks as [|b bs IH]; intros fin acc f Hok Hf.
  - destruct f as [|f]; [cbn in Hf; lia|].
    cbn [J1Frame.blocks_ok_fuel].
    change (st_body []) with (@nil Z). cbn [app].
    rewrite <- (app_nil_r (bytes_bits (st_enc 1 fin))).
    rewrite (Gap7Strict.dec_blk_strict_weaken _ _ _ _ _
               (st_dec_blk s 1 fin [] acc (or_intror eq_refl) (Forall_inv Hok) eq_refl)).
    cbv beta iota.
    rewrite (st_blk_ok_b W 1 fin [] (or_intror eq_refl)). reflexivity.
  - destruct f as [|f]; [cbn in Hf; lia|].
    rewrite st_body_cons, <- app_assoc, bytes_bits_app.
    cbn [J1Frame.blocks_ok_fuel].
    rewrite (Gap7Strict.dec_blk_strict_weaken _ _ _ _ _
               (st_dec_blk s 0 b _ acc (or_introl eq_refl) (Forall_inv Hok) (bytes_bits_mod8 _))).
    cbv beta iota.
    rewrite (st_blk_ok_b W 0 b _ (or_introl eq_refl)), andb_true_l.
    change (Z.eqb 0 1) with false. cbv iota.
    exact (IH fin (acc ++ b) f (Forall_inv_tail Hok) ltac:(cbn in Hf; lia)).
Qed.

Theorem st_body_blocks : forall W (s : TSt) blks fin, Forall st_blk_ok (blks ++ [fin]) ->
  J1Frame.blocks_ok_b W (bytes_bits (st_body blks ++ st_enc 1 fin)) = true.
Proof.
  intros W s blks fin Hok. unfold J1Frame.blocks_ok_b.
  apply (st_chain_blocks W s blks fin [] _ Hok).
  rewrite bytes_bits_length, length_app. pose proof (st_body_length blks). lia.
Qed.

Theorem m1_trailer_fin0 : forall wbits t fed c t2,
  m1_wb_ok wbits -> 0 <= wbits -> m1_closing0 wbits t fed -> deflate_trailer t = DfRet c t2 ->
  m1_fin wbits t2 fed /\ (c = Z_STREAM_END -> m1_ended wbits t2 fed).
Proof.
  intros wbits t fed c t2 Hw Hnn Hc Htr.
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
  assert (Hblk : J1Frame.blocks_ok_b (2 ^ m1_w wbits) (bytes_bits body) = true).
  { unfold body. exact (st_body_blocks _ (d_ts t) blks fin Hok). }
  assert (Hfb : Forall (fun b => 0 <= b < 256) fed).
  { rewrite <- Hfed. apply Forall_app. split; [exact (blks_bytes blks Hokb) | exact (proj2 Hfin)]. }
  destruct (Z_le_gt_dec wbits 15) as [Hz15 | Hg15].
  - assert (Ew : m1_wrap wbits = 1) by (apply m1_wrap_z; lia).
    rewrite Ew in Hwr, Hck.
    destruct (trailer_z t c t2 Hv0 Hwr Htr) as (Hend & Ecat & Hv2 & Hw2 & Hst2 & Hls2 & Hin2 & Hdn2 & _).
    destruct Hh as [(_ & b0 & b1 & -> & Hok0 & Hb0 & Hb1 & Hci) | [(E & _) | (E & _)]]; [| lia | lia].
    assert (Hfin2 : m1_fin wbits t2 fed).
    { split.
      { left. split; [lia|]. exists b0, b1, body, (zs_adler (d_strm t)).
        split; [unfold ZlibFramed; rewrite Ecat, app_assoc, Ebody, <- app_assoc; reflexivity|].
        split; [exact Hok0|]. split; [exact Hstr|].
        split; [unfold TrailerMatchesPayload, adler_init; rewrite ((proj1 Hck) eq_refl), Hdn; reflexivity|].
        split; [exact Hci | exact Hblk]. }
      split; [exact Hfb|].
      split.
      { rewrite Ecat, app_assoc, Ebody, <- app_assoc. apply Forall_app. split; [exact Hhb|].
        apply Forall_app. split; [exact Hbb | apply be32_bytes]. }
      split; [rewrite Hst2; exact Hst|]. split; [rewrite Ew; exact Hw2|]. split; [rewrite Hls2; exact Hla|].
      split; [rewrite Hin2; exact Hin|]. split; [rewrite Hdn2; exact Hdn | exact Hv2]. }
    split; [exact Hfin2 | intros E; exact (conj Hfin2 (Hend E))].
  - assert (Ew : m1_wrap wbits = 2) by (apply m1_wrap_g; lia).
    rewrite Ew in Hwr, Hck.
    destruct (trailer_g t c t2 Hv0 Hwr Htr) as (Hend & Ecat & Hv2 & Hw2 & Hst2 & Hls2 & Hin2 & Hdn2 & _).
    destruct Hh as [(E & _) | [(_ & xfl & Hx & ->) | (E & _)]]; [lia | | lia].
    assert (Hfin2 : m1_fin wbits t2 fed).
    { split.
      { right; left. split; [lia|]. exists xfl, body.
        split; [exact Hx|]. split; [|split; [exact Hstr | exact Hblk]].
        rewrite Ecat, app_assoc, Ebody, <- !app_assoc.
        rewrite ((proj2 Hck) eq_refl), Hdn, Hti. reflexivity. }
      split; [exact Hfb|].
      split.
      { rewrite Ecat, app_assoc, Ebody, <- app_assoc. apply Forall_app. split; [exact Hhb|].
        apply Forall_app. split; [exact Hbb|]. apply Forall_app. split; apply le32_bytes. }
      split; [rewrite Hst2; exact Hst|]. split; [rewrite Ew; exact Hw2|]. split; [rewrite Hls2; exact Hla|].
      split; [rewrite Hin2; exact Hin|]. split; [rewrite Hdn2; exact Hdn | exact Hv2]. }
    split; [exact Hfin2 | intros E; exact (conj Hfin2 (Hend E))].
Qed.

(** D1 r7 (mmap-port,           ): raw writes no header and no trailer, so a level-0 closing state is already fin *)
Theorem m1_closing0_raw_fin : forall wbits t fed, wbits < 0 -> m1_closing0 wbits t fed -> m1_fin wbits t fed.
Proof.
  intros wbits t fed Hneg Hc.
  destruct Hc as (hdr & blks & fin & Hh & Hst & Hwr & Hout & Hv0 & Hwf & Hok & Hfed & Hla & Hin & Hdn & Hti & Hck
                  & Hcfg).
  pose proof Hok as Hok'. apply Forall_app in Hok'. destruct Hok' as [Hokb Hokf].
  pose proof (Forall_inv Hokf) as Hfin.
  set (body := st_body blks ++ st_enc 1 fin).
  assert (Ebody : zs_out (d_strm t) ++ bw_out (ts_bw (d_ts t)) = hdr ++ body) by (rewrite Hout; reflexivity).
  assert (Hbb : Forall (fun b => 0 <= b < 256) body).
  { unfold body. apply Forall_app. split; [exact (st_body_bytes blks Hokb)|].
    exact (st_enc_bytes 1 fin (or_intror eq_refl) Hfin). }
  assert (Hstr : m1_body_strict body fed).
  { unfold body. rewrite <- Hfed. exact (st_body_strict (d_ts t) blks fin Hok). }
  assert (Hblk : J1Frame.blocks_ok_b (2 ^ m1_w wbits) (bytes_bits body) = true).
  { unfold body. exact (st_body_blocks _ (d_ts t) blks fin Hok). }
  assert (Hfb : Forall (fun b => 0 <= b < 256) fed).
  { rewrite <- Hfed. apply Forall_app. split; [exact (blks_bytes blks Hokb) | exact (proj2 Hfin)]. }
  destruct Hh as [(E & _) | [(E & _) | (_ & ->)]]; [lia | lia |].
  split; [right; right; split; [exact Hneg | rewrite Ebody; split; [exact Hstr | exact Hblk]]|].
  split; [exact Hfb|].
  split; [rewrite Ebody; exact Hbb|].
  split; [exact Hst|]. split; [rewrite Hwr, (m1_wrap_r wbits Hneg); reflexivity|].
  split; [exact Hla|]. split; [exact Hin|]. split; [exact Hdn | exact Hv0].
Qed.
