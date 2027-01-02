(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * RtGzEntry — the gzip header walk at EVERY level's header (J2-G1, g-residue,           ).

    Q6GzipEntry (the zlib-rt campaign's q6 lane) walks the inflater from init at windowBits 31 to M_TYPE over the
    level-9 header [zr_gzip_header 9].  The walk reads the two magic bytes (HEAD), CM and FLG (FLAGS), and then only
    counts MTIME (4 bytes) and XFL + OS (2 bytes): with FLG = 0 neither value is used and no header CRC is kept.  So
    the same walk holds over [zr_gzip_header lv] for every [lv], whose XFL byte ([zr_gzip_xfl lv]) is the only
    level-dependent byte.  This file is Q6GzipEntry's walk with [9] generalised to [lv]; the header-independent pieces
    (the state [zr_gist], the init [zr_init_31], the five flag-off skips) are Q6GzipEntry's own, imported.

    TRUST BOUNDARY: pure Gallina, image-independent. *)

From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Checksum Core.Spec.PngModel.Chunk Core.Spec.PngModel.Bits Core.Spec.PngModel.BwStream
  Core.Spec.PngModel.ZBitsIn Core.Spec.PngModel.Inflate Core.Spec.PngModel.Codec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZRepro Core.ZReproL0C
  Core.Q6GzipEntry.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

Lemma rtgz_hdr_len : forall lv, zlen (zr_gzip_header lv) = 10.
Proof. intros lv. reflexivity. Qed.

(** Header-region reads, pinned to their values in the goal's spelling. *)
Lemma rtgz_byte : forall lv rest k v,
  0 <= k < 10 ->
  zlist (zr_gzip_header lv) k = v ->
  zlist (zr_gzip_header lv ++ rest) k = v.
Proof.
  intros lv rest k v Hk Hv. unfold zlist in *.
  rewrite app_nth1; [exact Hv|].
  unfold zr_gzip_header. cbn [length]. lia.
Qed.

(** ---- step 1: HEAD takes the gzip-magic branch, 2 bytes. ---- *)
Lemma rtgz_step_head : forall lv z rest obuf put cap, exists z',
  inf_step zr_ic (zrq (zr_gist M_HEAD 0 (-1) 0 0) z
                      (zr_gzip_header lv ++ rest) 0 obuf put cap)
  = InfCont (zrq (zr_gist M_FLAGS 0 (-1) zr_gz_ck2 0) z'
                 (zr_gzip_header lv ++ rest) 2 obuf put cap).
Proof.
  intros lv z rest obuf put cap.
  assert (Hr : 0 <= zlen rest) by (unfold zlen; lia).
  pose proof (rtgz_hdr_len lv) as HL.
  assert (Hlen : zlen (zr_gzip_header lv ++ rest) = 10 + zlen rest)
    by (rewrite zlen_app, HL; reflexivity).
  eexists.
  unfold inf_step.
  replace (q_mode (zrq (zr_gist M_HEAD 0 (-1) 0 0) z
                       (zr_gzip_header lv ++ rest) 0 obuf put cap))
    with M_HEAD by reflexivity.
  unfold inf_HEAD. cbv zeta.
  unfold zrq. cbn [q_st q_br].
  replace (h_wrap (s_hdr (zr_gist M_HEAD 0 (-1) 0 0))) with 6 by reflexivity.
  replace (6 =? 0) with false by reflexivity.
  rewrite inf_nb_pull2 by lia.
  rewrite (rtgz_byte lv rest 0 31 ltac:(lia) eq_refl).
  rewrite (rtgz_byte lv rest (0 + 1) 139 ltac:(lia) eq_refl).
  cbn [br_hold br_bits br_in br_next br_have].
  replace (Z.shiftl 31 0 + Z.shiftl 139 8) with 35615 by reflexivity.
  replace (Z.land 6 2) with 2 by reflexivity.
  replace (2 =? 0) with false by reflexivity.
  replace (35615 =? 35615) with true by reflexivity.
  cbn [negb andb].
  replace (w_wbits (s_win (zr_gist M_HEAD 0 (-1) 0 0))) with 15 by reflexivity.
  replace (15 =? 0) with false by reflexivity.
  replace (Z.land 35615 255) with 31 by reflexivity.
  replace (Z.land (Z.shiftr 35615 8) 255) with 139 by reflexivity.
  unfold qmode, qset_br, qset_st, set_check, set_mode, br_initbits.
  cbn [q_st q_z q_br q_ob q_in q_out q_ret
       br_in br_have br_next br_hold br_bits
       s_hdr s_win s_cur s_tab s_bld s_hold s_bits
       h_mode h_last h_wrap h_havedict h_flags h_dmax h_check h_total h_head].
  f_equal.
Qed.

(** ---- step 2, factored per arm, the next arm kept OPAQUE (Q6GzipEntry's factoring). ---- *)
Lemma rtgz_flags_arm : forall lv z rest obuf put cap,
  inf_FLAGS (zrq (zr_gist M_FLAGS 0 (-1) zr_gz_ck2 0) z
                 (zr_gzip_header lv ++ rest) 2 obuf put cap)
  = inf_TIME (zrq (zr_gist M_TIME 0 8 zr_gz_ck2 0) z
                  (zr_gzip_header lv ++ rest) 4 obuf put cap).
Proof.
  intros lv z rest obuf put cap.
  assert (Hr : 0 <= zlen rest) by (unfold zlen; lia).
  assert (Hlen : zlen (zr_gzip_header lv ++ rest) = 10 + zlen rest)
    by (rewrite zlen_app, rtgz_hdr_len; reflexivity).
  unfold inf_FLAGS.
  unfold zrq at 1. cbn [q_st q_br].
  rewrite inf_nb_pull2 by lia.
  rewrite (rtgz_byte lv rest 2 8 ltac:(lia) eq_refl).
  rewrite (rtgz_byte lv rest (2 + 1) 0 ltac:(lia) eq_refl).
  cbn [br_hold br_bits br_in br_next br_have].
  replace (Z.shiftl 8 0 + Z.shiftl 0 8) with 8 by reflexivity.
  unfold set_flags. cbn [q_st s_hdr h_flags h_mode h_last h_wrap h_havedict
                         h_dmax h_check h_total h_head zr_gist].
  replace (Z.land 8 255) with 8 by reflexivity.
  replace (8 =? Z_DEFLATED) with true by reflexivity.
  replace (Z.land 8 57344) with 0 by reflexivity.
  replace (Z.land 8 512) with 0 by reflexivity.
  replace (0 =? 0) with true by reflexivity.
  cbn [negb andb].
  f_equal.
  unfold qmode, qset_br, qset_st, set_mode, set_flags, br_initbits, zrq, zr_gist.
  cbn [q_st q_z q_br q_ob q_in q_out q_ret
       br_in br_have br_next br_hold br_bits
       s_hdr s_win s_cur s_tab s_bld s_hold s_bits
       h_mode h_last h_wrap h_havedict h_flags h_dmax h_check h_total h_head].
  f_equal; first [reflexivity | lia | f_equal; first [reflexivity | lia]].
Qed.

Lemma rtgz_time_arm : forall lv z rest obuf put cap,
  inf_TIME (zrq (zr_gist M_TIME 0 8 zr_gz_ck2 0) z
                (zr_gzip_header lv ++ rest) 4 obuf put cap)
  = inf_OS (zrq (zr_gist M_OS 0 8 zr_gz_ck2 0) z
                (zr_gzip_header lv ++ rest) 8 obuf put cap).
Proof.
  intros lv z rest obuf put cap.
  assert (Hr : 0 <= zlen rest) by (unfold zlen; lia).
  assert (Hlen : zlen (zr_gzip_header lv ++ rest) = 10 + zlen rest)
    by (rewrite zlen_app, rtgz_hdr_len; reflexivity).
  unfold inf_TIME.
  unfold zrq at 1. cbn [q_st q_br].
  rewrite inf_nb_pull4 by lia.
  cbn [s_hdr h_flags zr_gist].
  replace (Z.land 8 512) with 0 by reflexivity.
  replace (0 =? 0) with true by reflexivity.
  cbn [negb andb].
  f_equal.
  unfold qmode, qset_br, qset_st, set_mode, set_flags, br_initbits, zrq, zr_gist.
  cbn [q_st q_z q_br q_ob q_in q_out q_ret
       br_in br_have br_next br_hold br_bits
       s_hdr s_win s_cur s_tab s_bld s_hold s_bits
       h_mode h_last h_wrap h_havedict h_flags h_dmax h_check h_total h_head].
  f_equal; first [reflexivity | lia | f_equal; first [reflexivity | lia]].
Qed.

Lemma rtgz_os_arm : forall lv z rest obuf put cap,
  inf_OS (zrq (zr_gist M_OS 0 8 zr_gz_ck2 0) z
              (zr_gzip_header lv ++ rest) 8 obuf put cap)
  = inf_EXLEN (zrq (zr_gist M_EXLEN 0 8 zr_gz_ck2 0) z
                   (zr_gzip_header lv ++ rest) 10 obuf put cap).
Proof.
  intros lv z rest obuf put cap.
  assert (Hr : 0 <= zlen rest) by (unfold zlen; lia).
  assert (Hlen : zlen (zr_gzip_header lv ++ rest) = 10 + zlen rest)
    by (rewrite zlen_app, rtgz_hdr_len; reflexivity).
  unfold inf_OS.
  unfold zrq at 1. cbn [q_st q_br].
  rewrite inf_nb_pull2 by lia.
  cbn [s_hdr h_flags zr_gist].
  replace (Z.land 8 512) with 0 by reflexivity.
  replace (0 =? 0) with true by reflexivity.
  cbn [negb andb].
  f_equal.
  unfold qmode, qset_br, qset_st, set_mode, set_flags, br_initbits, zrq, zr_gist.
  cbn [q_st q_z q_br q_ob q_in q_out q_ret
       br_in br_have br_next br_hold br_bits
       s_hdr s_win s_cur s_tab s_bld s_hold s_bits
       h_mode h_last h_wrap h_havedict h_flags h_dmax h_check h_total h_head].
  f_equal; first [reflexivity | lia | f_equal; first [reflexivity | lia]].
Qed.

(** ---- step 2 composed: one [inf_step] from M_FLAGS to M_TYPE. ---- *)
Lemma rtgz_step_flags : forall lv z rest obuf put cap, exists z',
  inf_step zr_ic (zrq (zr_gist M_FLAGS 0 (-1) zr_gz_ck2 0) z
                      (zr_gzip_header lv ++ rest) 2 obuf put cap)
  = InfCont (zrq (zr_gist M_TYPE 0 8 (crc32_z 0 true 0 []) 0) z'
                 (zr_gzip_header lv ++ rest) 10 obuf put cap).
Proof.
  intros lv z rest obuf put cap.
  eexists.
  unfold inf_step.
  replace (q_mode (zrq (zr_gist M_FLAGS 0 (-1) zr_gz_ck2 0) z
                       (zr_gzip_header lv ++ rest) 2 obuf put cap))
    with M_FLAGS by reflexivity.
  cbv iota.
  rewrite rtgz_flags_arm, rtgz_time_arm, rtgz_os_arm.
  rewrite zr_gz_exlen_skip, zr_gz_extra_skip, zr_gz_name_skip,
          zr_gz_comment_skip, zr_gz_hcrc_skip.
  reflexivity.
Qed.

(** ---- THE entry at level [lv]: init at 31, two steps, ten bytes, M_TYPE. ---- *)
Lemma rtgz_entry : forall lv z rest obuf put cap, exists z2,
  inf_iter 2 zr_ic (zrq (zr_gist M_HEAD 0 (-1) 0 0) z
                        (zr_gzip_header lv ++ rest) 0 obuf put cap)
  = Some (zrq (zr_gist M_TYPE 0 8 (crc32_z 0 true 0 []) 0) z2
              (zr_gzip_header lv ++ rest) 10 obuf put cap).
Proof.
  intros lv z rest obuf put cap.
  destruct (rtgz_step_head lv z rest obuf put cap) as [z1 S1].
  destruct (rtgz_step_flags lv z1 rest obuf put cap) as [z2 S2].
  exists z2.
  cbn [inf_iter]. rewrite S1. cbv iota. rewrite S2. cbv iota. reflexivity.
Qed.
