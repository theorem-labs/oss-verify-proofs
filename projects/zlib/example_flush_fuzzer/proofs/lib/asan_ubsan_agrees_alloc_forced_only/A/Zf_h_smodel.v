(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState Inflate HarnessSmall ZApiInst ZInflF InflateSync ZSyncInst.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefZApi RefInflateSafeD RefInflateSafeS2 RefInflateEqS RefInflateEqB InflateCall.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import DeflateSafe DeflateTaintTop ZApiOk ZSyncStep.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(* inflate(strm, fl) on the API stream: avail_out / total_out always, total_in / avail_in on Z_OK, the rc range *)
Lemma ts_infl_acct : forall c x ain aout fl x' ai' ao' bs rc,
  zi_inflateF c x ain aout true fl = (x', ai', ao', bs, rc) ->
  INV (iz_s x) -> bytes_ok c -> 0 <= zs_total_in (iz_z x) -> 0 <= ain -> zs_total_in (iz_z x) + ain <= zlength c -> ain < 2^32 ->
  0 <= aout < 2^32 -> 0 <= zs_total_out (iz_z x) -> zs_total_out (iz_z x) + aout < 2^64 -> zs_total_in (iz_z x) + ain < 2^64 ->
  ao' = aout - zlength bs /\ 0 <= zlength bs <= aout /\ - 2^31 <= rc < 2^31
  /\ (rc = Z_OK -> zs_total_in (iz_z x') + ai' = zs_total_in (iz_z x) + ain /\ 0 <= ai' <= ain
                  /\ zs_total_out (iz_z x') = zs_total_out (iz_z x) + zlength bs).
Proof.
  intros c x ain aout fl x' ai' ao' bs rc E HI Hb T0 A0 TA AH O0 TO0 TOH TIH.
  unfold zi_inflateF in E. cbv zeta in E.
  assert (LIN : zlength (zc_input (zi_zcall c x ain aout)) = ain) by (unfold zi_zcall; cbn [zc_input]; apply zlen_first_skip; lia).
  assert (Hz : ZC (zi_zcall c x ain aout)).
  { unfold ZC. split; [unfold zi_zcall; cbn [zc_avail_out]; lia|]. split; [lia|].
    unfold zi_zcall. cbn [zc_input]. apply bytes_okP_zfirstn, bytes_okP_zskipn'. exact Hb. }
  remember (zi_zcall c x ain aout) as zc eqn:Ezc.
  assert (EZ : zc_strm zc = iz_z x) by (rewrite Ezc; reflexivity).
  assert (EA : zc_avail_out zc = aout) by (rewrite Ezc; reflexivity).
  pose proof (inflate_p_pure (wans true) (iz_s x) zc fl (INV_check _ HI)) as EP.
  pose proof (inflate_m_post fl (iz_s x) zc (wans true) _ HI Hz EP) as (P1 & P2).
  pose proof (inflate_m_post2 fl (iz_s x) zc (wans true) _ HI Hz EP) as (Q1 & Q2).
  destruct (inflate_p (wans true) (iz_s x) zc fl) as [[s' zr] asked]. cbn [fst snd] in P1, P2, Q1, Q2.
  cbv beta iota in E. injection E as <- <- <- <- <-. cbn [iz_z].
  rewrite EZ in P2, Q1. rewrite EA in P1. rewrite LIN in Q1 |- *.
  split; [reflexivity|]. split; [exact P1|]. split; [exact Q2|].
  intros ROK. destruct (Q1 ROK) as (C1 & C2 & C3).
  rewrite C2, (P2 (or_introl ROK)). rewrite !wrap64_id by lia.
  split; [lia|]. split; [lia| reflexivity].
Qed.

Lemma ts_ssl_len : forall buf got next, next <= snd (syncsearch_loop buf got next) <= next + zlength buf.
Proof.
  induction buf as [|b rest IH]; intros got next; cbn [syncsearch_loop].
  - cbn [snd]. unfold zlength. cbn [length Z.of_nat]. lia.
  - destruct (got <? 4).
    + match goal with |- context [syncsearch_loop rest ?g (next + 1)] => specialize (IH g (next + 1)) end.
      unfold zlength in *. cbn [length]. rewrite Nat2Z.inj_succ. lia.
    + cbn [snd]. unfold zlength. cbn [length]. lia.
Qed.

(* inflateSync(strm) on the API stream, with no window free reachable (wbits = reqbits <> 0): the rc range, and on
   Z_OK the input accounting with total_out kept *)
Lemma ts_sync_acct : forall c x ain x' ai' rc, zi_sync c x ain = (x', ai', rc) ->
  INV (iz_s x) -> is_wbits (iz_s x) = is_reqbits (iz_s x) -> is_wbits (iz_s x) <> 0 ->
  0 <= zs_total_in (iz_z x) -> 0 <= ain -> zs_total_in (iz_z x) + ain <= zlength c -> zs_total_in (iz_z x) + ain < 2^64 ->
  - 2^31 <= rc < 2^31
  /\ (rc = Z_OK -> zs_total_in (iz_z x') + ai' = zs_total_in (iz_z x) + ain /\ 0 <= ai' <= ain
                  /\ zs_total_out (iz_z x') = zs_total_out (iz_z x)).
Proof.
  intros c x ain x' ai' rc E HI W1 W2 T0 A0 TA TH.
  unfold zi_sync in E. cbv zeta in E.
  rewrite (inflateSync_p_pure (iz_s x) _ (INV_check _ HI) W1 W2) in E.
  assert (LIN : zlength (zc_input (zi_zcall c x ain 0)) = ain) by (unfold zi_zcall; cbn [zc_input]; apply zlen_first_skip; lia).
  remember (zi_zcall c x ain 0) as zc eqn:Ezc.
  assert (EZ : zc_strm zc = iz_z x) by (rewrite Ezc; reflexivity).
  unfold sync_pure in E. cbv zeta in E.
  destruct (Z.eqb (zlength (zc_input zc)) 0 && Z.ltb (is_bits (iz_s x)) 8).
  { cbv beta iota in E. injection E as <- <- <-. cbn [zr_rc]. split; [unfold Z_BUF_ERROR; lia| intros H; discriminate H]. }
  destruct (syncsearch (is_have (sync_enter (iz_s x))) (zc_input zc)) as [got len] eqn:SS.
  assert (LB : 0 <= len <= ain).
  { pose proof (ts_ssl_len (zc_input zc) (is_have (sync_enter (iz_s x))) 0) as L. unfold syncsearch in SS. rewrite SS in L.
    cbn [snd] in L. lia. }
  cbv beta iota in E.
  destruct (negb (is_have (iset_have (sync_enter (iz_s x)) got) =? 4)).
  { injection E as <- <- <-. cbn [zr_rc]. split; [unfold Z_DATA_ERROR; lia| intros H; discriminate H]. }
  destruct (inflateReset_tail ivar_ref _ _) as [[s2 z2] r2]. cbv beta iota in E.
  injection E as <- <- <-. cbn [zr_rc zr_consumed zr_strm iz_z].
  split; [unfold Z_OK; lia|]. intros _.
  rewrite LIN. cbn [zs_total_in zs_total_out zs_set_total_in zs_set_total_out]. rewrite EZ.
  rewrite wrap64_id by lia. split; [lia|]. split; [lia| reflexivity].
Qed.
