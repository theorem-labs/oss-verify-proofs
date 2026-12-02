(** * J2M1.M1L0Frame — level 0's open and closing states through the writes around a call (pc-inflate,           ):
      gzio's next call (next_in / avail_in / avail_out), set_last_flush, and flush_pending (which only moves queued
      bytes out: [zs_out ++ bw_out] stays). *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream DeflateSpec Deflate Trees.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRepro OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require Import M1Session M1Trail M1Init M1L0Session.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. The window and checksum facts read only done / in / total_in / adler *)

Lemma wininv_strm : forall g slid l st st', WinInv g slid l st ->
  zs_done st' = zs_done st -> zs_totalin st' = zs_totalin st -> zs_in st' = zs_in st -> WinInv g slid l st'.
Proof.
  intros g slid l st st' [A B C D E F G H I J] Ed Et Ei.
  constructor; try assumption; rewrite ?Ed, ?Et, ?Ei; assumption.
Qed.

Lemma ckinv_strm : forall w st st', CkInv w st -> zs_adler st' = zs_adler st -> zs_done st' = zs_done st ->
  CkInv w st'.
Proof. intros w st st' [A B] Ea Ed. split; intros E; rewrite Ea, Ed; [exact (A E) | exact (B E)]. Qed.

(** ** 2. set_last_flush *)

Lemma open0_lastflush : forall wbits t fed f, m1_open0 wbits t fed -> m1_open0 wbits (setD_lastflush f t) fed.
Proof.
  intros wbits t fed f (hdr & blks & slid & H). exists hdr, blks, slid. exact H.
Qed.

Lemma closing0_lastflush : forall wbits t fed f, m1_closing0 wbits t fed -> m1_closing0 wbits (setD_lastflush f t) fed.
Proof.
  intros wbits t fed f (hdr & blks & fin & H). exists hdr, blks, fin. exact H.
Qed.

(** ** 3. flush_pending *)

Lemma open0_fp : forall wbits t fed, m1_open0 wbits t fed -> m1_open0 wbits (flush_pending t) fed.
Proof.
  intros wbits t fed (hdr & blks & slid & Hh & Hst & Hw & Hout & Hv & Hb & Hok & Hcat & Hwin & Hbs & Hla & Hck & Hfed
                      & Hcfg).
  destruct (flush_pending_frame t) as (Els & Ecfg & Ewr & Estat & Ein & Edone & Ead & Etin & _).
  destruct (flush_pending_cat t Hv) as (Ecat & Hv').
  pose proof (fp_bw0 t Hv) as Hb'.
  exists hdr, blks, slid.
  split; [exact Hh|]. split; [rewrite Estat; exact Hst|]. split; [rewrite Ewr; exact Hw|].
  split; [rewrite Ecat; exact Hout|]. split; [exact Hv'|]. split; [rewrite Hb'; exact Hb|].
  split; [exact Hok|]. split; [rewrite Els, Edone; exact Hcat|].
  split; [rewrite Els, Ecfg; exact (wininv_strm _ _ _ _ _ Hwin Edone Etin Ein)|].
  split; [rewrite Els; exact Hbs|]. split; [rewrite Els; exact Hla|].
  split; [exact (ckinv_strm _ _ _ Hck Ead Edone)|].
  split; [rewrite Edone, Ein; exact Hfed | rewrite Ecfg; exact Hcfg].
Qed.

Lemma closing0_fp : forall wbits t fed, m1_closing0 wbits t fed -> m1_closing0 wbits (flush_pending t) fed.
Proof.
  intros wbits t fed (hdr & blks & fin & Hh & Hst & Hw & Hout & Hv & Hb & Hok & Hfed & Hla & Hin & Hdn & Hti & Hck
                      & Hcfg).
  destruct (flush_pending_frame t) as (Els & Ecfg & Ewr & Estat & Ein & Edone & Ead & Etin & _).
  destruct (flush_pending_cat t Hv) as (Ecat & Hv').
  pose proof (fp_bw0 t Hv) as Hb'.
  exists hdr, blks, fin.
  split; [exact Hh|]. split; [rewrite Estat; exact Hst|]. split; [rewrite Ewr; exact Hw|].
  split; [rewrite Ecat; exact Hout|]. split; [exact Hv'|]. split; [rewrite Hb'; exact Hb|].
  split; [exact Hok|]. split; [exact Hfed|]. split; [rewrite Els; exact Hla|].
  split; [rewrite Ein; exact Hin|]. split; [rewrite Edone; exact Hdn|]. split; [rewrite Etin; exact Hti|].
  split; [exact (ckinv_strm _ _ _ Hck Ead Edone) | rewrite Ecfg; exact Hcfg].
Qed.

(** ** 4. gzio's next call *)

Lemma open0_ncr : forall wbits t fed extra ao, m1_open0 wbits t fed -> Forall (fun b => 0 <= b < 256) extra ->
  m1_open0 wbits (next_call_rt t (zs_in (d_strm t) ++ extra) ao) (fed ++ extra).
Proof.
  intros wbits t fed extra ao (hdr & blks & slid & Hh & Hst & Hw & Hout & Hv & Hb & Hok & Hcat & Hwin & Hbs & Hla
                               & Hck & Hfed & Hcfg) Hex.
  exists hdr, blks, slid.
  split; [exact Hh|]. split; [exact Hst|]. split; [exact Hw|]. split; [exact Hout|]. split; [exact Hv|].
  split; [exact Hb|]. split; [exact Hok|]. split; [exact Hcat|].
  split.
  { destruct Hwin as [A B C D E F G H I J]. constructor; try assumption.
    cbn [next_call_rt setD_strm setZ_availout setZ_in d_strm zs_in]. apply Forall_app. split; assumption. }
  split; [exact Hbs|]. split; [exact Hla|]. split; [exact Hck|].
  split; [cbn [next_call_rt setD_strm setZ_availout setZ_in d_strm zs_in zs_done]; rewrite app_assoc, Hfed;
          reflexivity | exact Hcfg].
Qed.

Lemma closing0_ncr : forall wbits t fed ao, m1_closing0 wbits t fed ->
  m1_closing0 wbits (next_call_rt t (zs_in (d_strm t) ++ []) ao) fed.
Proof.
  intros wbits t fed ao (hdr & blks & fin & Hh & Hst & Hw & Hout & Hv & Hb & Hok & Hfed & Hla & Hin & H).
  exists hdr, blks, fin.
  do 9 (split; [assumption|]).
  split; [cbn [next_call_rt setD_strm setZ_availout setZ_in d_strm zs_in]; rewrite Hin; reflexivity | exact H].
Qed.
