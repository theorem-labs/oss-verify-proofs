(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Deflate DeflateApi2 GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd Require Import ZdRawU.
Import ListNotations.
Open Scope Z_scope.

 
Lemma deflateStateCheck_false : forall s, deflateStateCheck s = false <-> dstatus_ok (ds_status s).
Proof.
  intros s. unfold deflateStateCheck, dstatus_ok.
  unfold INIT_STATE, GZIP_STATE, EXTRA_STATE, NAME_STATE, COMMENT_STATE, HCRC_STATE, BUSY_STATE, FINISH_STATE.
  rewrite Bool.negb_false_iff, !Bool.orb_true_iff, !Z.eqb_eq. cbn [In]. intuition congruence.
Qed.

 
Lemma deflatePending_m_ok : forall s, deflateStateCheck s = false -> deflatePending_m s = (Z_OK, ds_pending s, ds_bi_valid s).
Proof. intros s C. unfold deflatePending_m. rewrite C. reflexivity. Qed.

 
Lemma deflatePending_m_bad : forall s, deflateStateCheck s = true -> deflatePending_m s = (Z_STREAM_ERROR, 0, 0).
Proof. intros s C. unfold deflatePending_m. rewrite C. reflexivity. Qed.



Lemma deflatePending14_m_ok : forall s, deflateStateCheck s = false -> 0 <= ds_pending s < 2^32 ->
  deflatePending14_m s = (Z_OK, ds_pending s, ds_bi_valid s).
Proof. intros s C R. rewrite <- (deflatePending_m_14 s R). exact (deflatePending_m_ok s C). Qed.

Lemma deflatePending14_m_bad : forall s, deflateStateCheck s = true -> deflatePending14_m s = (Z_STREAM_ERROR, 0, 0).
Proof. intros s C. unfold deflatePending14_m. rewrite C. reflexivity. Qed.

Lemma shiftr_rng : forall n k, 0 <= n -> 0 <= k -> 0 <= Z.shiftr n k <= n.
Proof.
  intros n k Hn Hk. rewrite Z.shiftr_div_pow2 by exact Hk.
  pose proof (Z.pow_le_mono_r 2 0 k ltac:(lia) Hk) as P. change (2 ^ 0) with 1 in P.
  split; [apply Z.div_pos; lia|]. apply Z.div_le_upper_bound; nia.
Qed.





Lemma sat_bound64_small : forall n v, 0 <= n <= v -> v < 2^64 -> sat_bound64 n v = v.
Proof.
  intros n v H1 H2. unfold sat_bound64. rewrite wrap64_mod, Z.mod_small by lia.
  destruct (Z.ltb_spec v n); [lia | reflexivity].
Qed.
Lemma sat_add64_small : forall b k, 0 <= b -> 0 <= k -> b + k < 2^64 -> sat_add64 b k = b + k.
Proof.
  intros b k H1 H2 H3. unfold sat_add64. rewrite wrap64_mod, Z.mod_small by lia.
  destruct (Z.ltb_spec (b + k) b); [lia | reflexivity].
Qed.

Lemma deflateBound_gm_bad : forall (gzh : gz_header) (s : deflate_state) (n : Z),
  deflateStateCheck s = true -> 0 <= n < 2^32 -> deflateBound_gm gzh s n = dbound_bad n.
Proof.
  intros gzh s n C N. unfold deflateBound_gm. cbv zeta. rewrite C. cbv iota.
  unfold dbound_bad, dbound_fixed, dbound_store.
  pose proof (shiftr_rng n 3 ltac:(lia) ltac:(lia)). pose proof (shiftr_rng n 8 ltac:(lia) ltac:(lia)).
  pose proof (shiftr_rng n 9 ltac:(lia) ltac:(lia)). pose proof (shiftr_rng n 5 ltac:(lia) ltac:(lia)).
  pose proof (shiftr_rng n 7 ltac:(lia) ltac:(lia)). pose proof (shiftr_rng n 11 ltac:(lia) ltac:(lia)).
  rewrite !(sat_bound64_small n) by lia.
  rewrite (Z.mod_small (n + Z.shiftr n 3 + Z.shiftr n 8 + Z.shiftr n 9 + 4)) by lia.
  rewrite (Z.mod_small (n + Z.shiftr n 5 + Z.shiftr n 7 + Z.shiftr n 11 + 7)) by lia.
  match goal with |- context [if ?c then _ else _] => destruct c end;
    rewrite sat_add64_small by lia; rewrite Z.mod_small by lia; reflexivity.
Qed.



Lemma deflateBound_gm_eq : forall (gzh : gz_header) (s : deflate_state) (n ex xl nm cm hc : Z) (nbs cbs : list byte),
  deflateStateCheck s = false -> 0 <= n < 2^32 ->
  0 <= dwrap (ds_wrap s) (ds_strstart s) (ds_gzhead s) ex xl nm nbs cm cbs hc < 2^33 ->
  (Z.abs (ds_wrap s) = 2 -> ds_gzhead s <> 0 ->
     (match gzh_extra gzh with Some _ => wrap32 (2 + wrap32 (gzh_extra_len gzh)) | None => 0 end) = (if ex =? 0 then 0 else (xl + 2) mod 2^32)
     /\ gz_strlen1 (gzh_name gzh) = gz_strl nm nbs /\ gz_strlen1 (gzh_comment gzh) = gz_strl cm cbs
     /\ (if negb (gzh_hcrc gzh =? 0) then 2 else 0) = (if hc =? 0 then 0 else 2)) ->
  deflateBound_gm gzh s n
  = dbound_res n (dwrap (ds_wrap s) (ds_strstart s) (ds_gzhead s) ex xl nm nbs cm cbs hc) (ds_w_bits s) (ds_hash_bits s) (ds_level s).
Proof.
  intros gzh s n ex xl nm cm hc nbs cbs C N DW H.
  unfold deflateBound_gm. rewrite C. cbv zeta.
   
  assert (WL : (if Z.abs (ds_wrap s) =? 0 then 0
                else if Z.abs (ds_wrap s) =? 1 then 6 + (if negb (ds_strstart s =? 0) then 4 else 0)
                else if Z.abs (ds_wrap s) =? 2 then
                  if ds_gzhead s =? 0 then 18
                  else 18 + (match gzh_extra gzh with Some _ => wrap32 (2 + wrap32 (gzh_extra_len gzh)) | None => 0 end)
                       + gz_strlen1 (gzh_name gzh) + gz_strlen1 (gzh_comment gzh)
                       + (if negb (gzh_hcrc gzh =? 0) then 2 else 0)
                else 18)
               = dwrap (ds_wrap s) (ds_strstart s) (ds_gzhead s) ex xl nm nbs cm cbs hc).
  { unfold dwrap, dwrap_nohdr, dwrap_hdr.
    destruct (Z.eqb_spec (Z.abs (ds_wrap s)) 2) as [W2|W2].
    - rewrite W2. cbn [Z.eqb Pos.eqb andb].
      destruct (Z.eqb_spec (ds_gzhead s) 0) as [G0|G0]; [reflexivity|].
      cbn [negb andb]. destruct (H W2 G0) as (HX & HN & HC & HH). rewrite HX, HN, HC, HH. ring.
    - cbn [andb].
      destruct (Z.eqb_spec (Z.abs (ds_wrap s)) 0) as [W0|W0]; [reflexivity|].
      destruct (Z.eqb_spec (Z.abs (ds_wrap s)) 1) as [W1|W1]; [|reflexivity].
      destruct (Z.eqb_spec (ds_strstart s) 0); reflexivity. }
  rewrite WL. clear WL.
  set (w := dwrap (ds_wrap s) (ds_strstart s) (ds_gzhead s) ex xl nm nbs cm cbs hc) in *.
  unfold dbound_res, dbound_fixed, dbound_store. change (8 + 7) with 15.
  pose proof (shiftr_rng n 3 ltac:(lia) ltac:(lia)). pose proof (shiftr_rng n 8 ltac:(lia) ltac:(lia)).
  pose proof (shiftr_rng n 9 ltac:(lia) ltac:(lia)). pose proof (shiftr_rng n 5 ltac:(lia) ltac:(lia)).
  pose proof (shiftr_rng n 7 ltac:(lia) ltac:(lia)). pose proof (shiftr_rng n 11 ltac:(lia) ltac:(lia)).
  pose proof (shiftr_rng n 12 ltac:(lia) ltac:(lia)). pose proof (shiftr_rng n 14 ltac:(lia) ltac:(lia)).
  pose proof (shiftr_rng n 25 ltac:(lia) ltac:(lia)).
  rewrite !(sat_bound64_small n) by lia.
  destruct (Z.eqb_spec (ds_w_bits s) 15) as [WB|WB]; destruct (Z.eqb_spec (ds_hash_bits s) 15) as [HB|HB];
    cbn [negb orb andb].
  1: { rewrite Z.mod_small by lia. ring. }
   
  1: destruct (Z.leb_spec (ds_w_bits s) (ds_hash_bits s)); destruct (Z.ltb_spec (ds_hash_bits s) (ds_w_bits s));
     destruct (Z.eqb_spec (ds_level s) 0); cbn [andb orb negb]; try lia;
     rewrite sat_add64_small by lia; rewrite Z.mod_small by lia; reflexivity.
  1: destruct (Z.leb_spec (ds_w_bits s) (ds_hash_bits s)); destruct (Z.ltb_spec (ds_hash_bits s) (ds_w_bits s));
     destruct (Z.eqb_spec (ds_level s) 0); cbn [andb orb negb]; try lia;
     rewrite sat_add64_small by lia; rewrite Z.mod_small by lia; reflexivity.
  all: destruct (Z.leb_spec (ds_w_bits s) (ds_hash_bits s)); destruct (Z.ltb_spec (ds_hash_bits s) (ds_w_bits s));
       destruct (Z.eqb_spec (ds_level s) 0); cbn [andb orb negb]; try lia;
       rewrite sat_add64_small by lia; rewrite Z.mod_small by lia; reflexivity.
Qed.
