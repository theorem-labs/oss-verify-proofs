(* SPDX-License-Identifier: MIT *)
(** THE MODEL LEMMA.
    A successful deflateInit2_m (ZDeflate/Deflate.v, the model the deflate walks are stated over) returns
    a state whose setting fields are the general sizes of drepg_form.v (DSFg) at the effective settings of the call
    (dset_of_init), and those settings are inside dset_ok.  The accept test of the model gives every range: memory level
    1..9 (all nine), window bits 9..15 after the 8 -> 9 rule, level 0..9 after the -1 -> 6 rule, strategy 0..4, wrap
    0..2, method 8.
    Built with the model run of ZDeflate/RefDeflSafeI5b.v (dinit_some, reset_S5g) and ZDeflate/RefDeflateInitLib.v. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import ZProg ZIface DeflateState Trees DeflateLz Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import DeflateSafe RefDeflateInitLib RefDeflSafeI5b.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflateWalk.CovSrc Require Import drepg_form.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** * 1. The effective settings: the model's helpers are the form's (definitional) *)
Lemma dini_w_eq : forall wb, di_wb9 wb = init_w wb.
Proof. intros wb. reflexivity. Qed.

Lemma dini_wrap_eq : forall wb, di_wrap wb = init_wrap wb.
Proof. intros wb. reflexivity. Qed.

Lemma dini_level_eq : forall level, di_level level = init_level level.
Proof. intros level. reflexivity. Qed.

(** * 2. The accept test: a successful deflateInit2_m call has its parameters in range *)
Lemma dini_accept : forall zc level method wb ml strat chs s zr,
  dpure (deflateInit2_m dhooks zc level method wb ml strat) chs = Some (Some s, zr) ->
  1 <= ml <= 9 /\ method = 8 /\ -1 <= level <= 9 /\ 0 <= init_level level <= 9 /\ 0 <= strat <= 4
  /\ 9 <= init_w wb <= 15 /\ 0 <= init_wrap wb <= 2.
Proof.
  intros zc level method wb ml strat chs s zr H.
  destruct (dinit_some zc level method wb ml strat chs s zr H) as [Hbad _].
  unfold di_bad in Hbad. apply Bool.orb_false_iff in Hbad as [Hb0 Hc].
  unfold di_chk, MAX_MEM_LEVEL, Z_DEFLATED, Z_FIXED in Hc.
  apply Bool.orb_false_iff in Hc as [Hc C10].
  apply Bool.orb_false_iff in Hc as [Hc C9]. apply Z.ltb_ge in C9.
  apply Bool.orb_false_iff in Hc as [Hc C8]. apply Z.ltb_ge in C8.
  apply Bool.orb_false_iff in Hc as [Hc C7]. apply Z.ltb_ge in C7.
  apply Bool.orb_false_iff in Hc as [Hc C6]. apply Z.ltb_ge in C6.
  apply Bool.orb_false_iff in Hc as [Hc C5]. apply Z.ltb_ge in C5.
  apply Bool.orb_false_iff in Hc as [Hc C4]. apply Z.ltb_ge in C4.
  apply Bool.orb_false_iff in Hc as [Hc C3]. apply Bool.negb_false_iff in C3. apply Z.eqb_eq in C3.
  apply Bool.orb_false_iff in Hc as [C1 C2]. apply Z.ltb_ge in C1. apply Z.ltb_ge in C2.
  pose proof (di_wrap_range wb) as Hwr.
  assert (H9 : 9 <= di_wb9 wb <= 15).
  { unfold di_wb9. destruct (Z.eqb_spec (di_wb wb) 8) as [E8|N8]; lia. }
  assert (HL : -1 <= level <= 9).
  { revert C6 C7. unfold di_level, Z_DEFAULT_COMPRESSION. destruct (Z.eqb_spec level (-1)) as [E|N]; cbv beta iota; lia. }
  rewrite <- (dini_level_eq level), <- (dini_w_eq wb), <- (dini_wrap_eq wb).
  repeat split; lia.
Qed.

(** * 3. THE MODEL LEMMA: the result satisfies DSFg at dset_of_init, and dset_ok holds *)
Lemma dini_cfg : forall lv,
  configuration_table lv = (cfg_good lv, cfg_lazy lv, cfg_nice lv, cfg_chain lv).
Proof.
  intros lv. unfold cfg_good, cfg_lazy, cfg_nice, cfg_chain.
  destruct (configuration_table lv) as [[[a b] c] d]. reflexivity.
Qed.

Theorem dini_DSFg : forall zc level method wb ml strat chs s zr,
  dpure (deflateInit2_m dhooks zc level method wb ml strat) chs = Some (Some s, zr) ->
  dset_ok (dset_of_init level wb ml strat) /\ DSFg (dset_of_init level wb ml strat) s.
Proof.
  intros zc level method wb ml strat chs s zr H.
  pose proof (dini_accept zc level method wb ml strat chs s zr H) as (Hml & Hm & HL & Hlv & Hst & Hw & Hwr).
  destruct (dinit_some zc level method wb ml strat chs s zr H) as [_ (b0 & g0 & bw & gw & bp & gp & bh & gh & bb & gb & Es)].
  rewrite reset_S5g in Es by (pose proof (di_wrap_range wb); lia).
  cbn [fst] in Es. subst s.
  split.
  - unfold dset_ok, dset_of_init; cbn [dz_wbits dz_mlev dz_level dz_strat dz_wrap]. lia.
  - unfold dFg.
    constructor;
      unfold g_wsz, g_wmask, g_hmask, g_hshift, g_pbs, g_symend, g_wsize, g_hsize, g_hbits, g_litb, dset_of_init;
      cbn [ds_w_bits ds_w_size ds_w_mask ds_window_size ds_hash_bits ds_hash_size ds_hash_mask ds_hash_shift
           ds_lit_bufsize ds_pending_buf_size ds_sym_end ds_level ds_strategy ds_wrap ds_good_match ds_max_lazy_match
           ds_nice_match ds_max_chain_length dz_wbits dz_mlev dz_level dz_strat dz_wrap];
      rewrite ?dini_w_eq, ?dini_wrap_eq, ?dini_level_eq;
      first
        [ reflexivity
        | (left; reflexivity)
        | (rewrite !Z.shiftl_mul_pow2 by lia; lia)
        | (unfold MIN_MATCH; f_equal; lia)
        | (apply dini_cfg) ].
Qed.

(** the default deflateInit_ call (MAX_WBITS 15, DEF_MEM_LEVEL 8) lands on the bridge case of drepg_form.v *)
Corollary dini_DSFg_158 : forall zc level method strat chs s zr,
  dpure (deflateInit2_m dhooks zc level method 15 8 strat) chs = Some (Some s, zr) ->
  dz_wbits (dset_of_init level 15 8 strat) = 15 /\ dz_mlev (dset_of_init level 15 8 strat) = 8
  /\ DSFg (dset_of_init level 15 8 strat) s.
Proof.
  intros zc level method strat chs s zr H.
  destruct (dini_DSFg zc level method 15 8 strat chs s zr H) as [_ D].
  split; [reflexivity| split; [reflexivity| exact D]].
Qed.

Print Assumptions dini_accept.

Print Assumptions dini_DSFg.

Print Assumptions dini_DSFg_158.
