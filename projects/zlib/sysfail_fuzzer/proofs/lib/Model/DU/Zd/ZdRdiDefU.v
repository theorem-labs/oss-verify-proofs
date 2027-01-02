(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState DeflateSetters.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require RefDeflateRel DeflateInv DeflateDeqLz AdlerModel.
Local Open Scope Z_scope.



Definition r_hst (st : Z) : Z :=
  if (st =? EXTRA_STATE) || (st =? NAME_STATE) || (st =? COMMENT_STATE) || (st =? HCRC_STATE) then BUSY_STATE else st.
Definition r_sg (v g : Z) (s : deflate_state) : deflate_state := set_gzhead (set_status s v) g.
Definition r_zb (s : deflate_state) : deflate_state := set_bi_valid (set_bi_buf s 0) 0.
Definition r_hdr4 (st : Z) : bool := (st =? EXTRA_STATE) || (st =? NAME_STATE) || (st =? COMMENT_STATE) || (st =? HCRC_STATE).
Definition r_hz (s : deflate_state) : bool :=
  r_hdr4 (ds_status s)
  || (negb (ds_pending s =? 0) && (ds_bi_valid s <? 8) && negb ((ds_status s =? INIT_STATE) || (ds_status s =? GZIP_STATE))).
Definition r_hs (s : deflate_state) : deflate_state := r_sg (r_hst (ds_status s)) 0 s.
Definition r_hn (s : deflate_state) : deflate_state := if r_hz s then r_zb (r_hs s) else r_hs s.
Definition r_DIG (s : deflate_state) : Prop :=
  DeflateInv.DI (r_hn s) /\ 0 <= ds_bi_valid s <= 16 /\ 0 <= ds_bi_buf s < 2 ^ 16
  /\ (r_hdr4 (ds_status s) = true -> ds_bi_valid s < 8 /\ ds_sym_next s = 0 /\ ds_wrap s = 2)
  /\ (ds_status s = GZIP_STATE -> ds_bi_valid s < 8).

 
Definition r_dadler2 (wrap a : Z) : Prop := 0 <= a < 2 ^ 32 /\ (wrap = 1 -> AdlerModel.adler_canon a).



Definition r_slowlz (ds : deflate_state) : Prop := 4 <= ds_level ds /\ DeflateInv.lz_strat ds.
Definition r_lz0s (ds : deflate_state) : Prop :=
  (ds_match_length ds = 0 \/ 2 <= ds_match_length ds)
  /\ (ds_prev_length ds = 0 \/ 2 <= ds_prev_length ds)
  /\ (ds_lookahead ds = 0 \/ ~ r_slowlz ds -> ds_match_length ds < MIN_MATCH /\ ds_prev_length ds < MIN_MATCH)
  /\ (ds_match_available ds <> 0 -> ds_block_start ds < ds_strstart ds)
  /\ (MIN_MATCH <= ds_prev_length ds -> ds_prev_length ds < ds_match_length ds).

Definition dsk_rdi (ds : deflate_state) (z : zstrm) : Prop :=
  (ds_gzhead ds = 0 -> RefDeflateRel.dwf ds)
  /\ (ds_gzhead ds = 0 -> DeflateInv.DI ds)
  /\ (ds_gzhead ds <> 0 -> r_DIG ds /\ (ds_status ds <> FINISH_STATE -> ds_wrap ds = 2)
                           /\ (ds_wrap ds = 2 \/ ds_wrap ds = -2))
  /\ DeflateDeqLz.HWI ds
  /\ r_dadler2 (ds_wrap ds) (zs_adler z)
  /\ r_lz0s ds.

 
Lemma lz0s_lf2 : forall ds, r_lz0s ds ->
  ds_last_flush ds = -2 -> ds_strstart ds = ds_block_start ds -> ds_lookahead ds = 0 ->
  ds_match_available ds = 0 /\ ds_match_length ds < MIN_MATCH
  /\ (ds_prev_length ds = 0 \/ ds_prev_length ds = MIN_MATCH - 1).
Proof.
  intros ds (ML & PL & LA & MA & PM) _ SS L0. unfold MIN_MATCH in *.
  destruct (LA (or_introl L0)) as (ML3 & PL3).
  split; [destruct (Z.eq_dec (ds_match_available ds) 0) as [E|E]; [exact E| specialize (MA E); lia]|].
  split; [exact ML3|]. lia.
Qed.
