(*                      (row A_A26; the arm-26 route file; api r2         , ASan pin         , lps         ): the r2 TWIN of
   the 11-15 route file D17b/DUA/Sp/A26_agreeA.v (           relabel e12 base, replay count 0), same names
   (adler26_agreeA, crc26_agreeA, ranges26A, vals26_agreeA), RE-FITTED to the r2 calls text D17b/DUA/Tr2/Sp/A26_callsA.v:
   there the staged bytes are a list byte [staged] (the site record CkCallA_r2's form) and the values A26_callsA.vA26_*
   are the cks models over [map bv_unsigned staged] (11-15: a list Z [inb] with its byte-range premise and bs1 / bs2).
   So every statement here takes [staged : list byte] and speaks of the model at [map bv_unsigned staged]; the byte
   range comes from A26_callsA.bytes_map_unsigned; firstn / skipn commute with the map (firstn_map / skipn_map). The
   proofs are the 11-15 ones otherwise. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface ZChecksum ZApiMisc DeflateState InflateState.
Import -(notations) ZIface ZChecksum ZApiMisc DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.cks Require Import CkTables CkModel CkXt CkMathCrc CkMathAdler CkMultmodp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Import CkZAgree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require A26_modelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A26_callsA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma adler26_agreeA : forall l, Forall (fun b => 0 <= b < 256) l ->
  adler32_z_model 1 l = adler32_m (adler32_m 0 None) (Some l).
Proof. intros l FB. cbn [adler32_m]. apply adler32_z_agree; [apply adler_ok_1| exact FB]. Qed.

Lemma crc26_agreeA : forall adr l, Forall (fun b => 0 <= b < 256) l ->
  crc32_z_model adr 0 l = crc32_m (crc32_m 0 None) (Some l).
Proof. intros adr l FB. cbn [crc32_m]. rewrite (crc32_m_agree adr 0 l FB). reflexivity. Qed.

(** the seven kit values are 32-bit *)
Lemma ranges26A : forall (DI n cut : Z) (staged : list byte),
  Z.of_nat (length staged) = n -> 0 <= cut <= n ->
  0 <= A26_callsA.vA26_a staged < 2^32 /\ 0 <= A26_callsA.vA26_c DI staged < 2^32
  /\ 0 <= A26_callsA.vA26_a1 cut staged < 2^32 /\ 0 <= A26_callsA.vA26_a2 cut staged < 2^32
  /\ 0 <= A26_callsA.vA26_c1 DI cut staged < 2^32 /\ 0 <= A26_callsA.vA26_c2 DI cut staged < 2^32
  /\ 0 <= A26_callsA.vA26_ac n cut staged < 2^32.
Proof.
  intros DI n cut staged LEN CUT.
  pose proof (A26_callsA.bytes_map_unsigned staged) as FB.
  pose proof (A26_callsA.bytes_map_unsigned (firstn (Z.to_nat cut) staged)) as B1.
  pose proof (A26_callsA.bytes_map_unsigned (skipn (Z.to_nat cut) staged)) as B2.
  unfold A26_callsA.vA26_a, A26_callsA.vA26_c, A26_callsA.vA26_a1, A26_callsA.vA26_a2, A26_callsA.vA26_c1,
    A26_callsA.vA26_c2, A26_callsA.vA26_ac.
  split; [apply adler32_z_model_range; exact FB|]. split; [apply crc32_z_model_range; exact FB|].
  split; [apply adler32_z_model_range; exact B1|]. split; [apply adler32_z_model_range; exact B2|].
  split; [apply crc32_z_model_range; exact B1|]. split; [apply crc32_z_model_range; exact B2|].
  exact (adler32_combine_model_range _ _ (n - cut) (adler32_z_model_ok 1 _ adler_ok_1 B1)
           (adler32_z_model_ok 1 _ adler_ok_1 B2)).
Qed.

(** the eight values the notes print, and the three combine values, are the model's (at the staged bytes' values) *)
Lemma vals26_agreeA : forall (DI n cut : Z) (staged : list byte) (vcc vgen vcg : Z),
  Z.of_nat (length staged) = n -> 0 <= cut <= n ->
  vcc = crc32_combine (A26_callsA.vA26_c1 DI cut staged) (A26_callsA.vA26_c2 DI cut staged) (n - cut) ->
  vgen = crc32_combine_gen (n - cut) ->
  vcg = crc32_combine_op (A26_callsA.vA26_c1 DI cut staged) (A26_callsA.vA26_c2 DI cut staged) vgen ->
  A26_callsA.vA26_a staged = A26_modelA.ck26_a (map bv_unsigned staged)
  /\ A26_callsA.vA26_c DI staged = A26_modelA.ck26_c (map bv_unsigned staged)
  /\ A26_callsA.vA26_a1 cut staged = A26_modelA.ck26_a1 (map bv_unsigned staged) cut
  /\ A26_callsA.vA26_a2 cut staged = A26_modelA.ck26_a2 (map bv_unsigned staged) cut
  /\ A26_callsA.vA26_c1 DI cut staged = A26_modelA.ck26_c1 (map bv_unsigned staged) cut
  /\ A26_callsA.vA26_c2 DI cut staged = A26_modelA.ck26_c2 (map bv_unsigned staged) cut
  /\ A26_callsA.vA26_ac n cut staged = A26_modelA.ck26_ac (map bv_unsigned staged) cut
  /\ vcc = A26_modelA.ck26_cc (map bv_unsigned staged) cut /\ vgen = A26_modelA.ck26_gen (map bv_unsigned staged) cut
  /\ vcg = A26_modelA.ck26_cg (map bv_unsigned staged) cut.
Proof.
  intros DI n cut staged vcc vgen vcg LEN CUT Ecc Egen Ecg.
  pose proof (A26_callsA.bytes_map_unsigned staged) as FB.
  assert (LN : Z.of_N (lengthN (map bv_unsigned staged)) = n)
    by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl.DslLemmas.lengthN_length, length_map; rewrite nat_N_Z; exact LEN).
  assert (FB1 : Forall (fun b => 0 <= b < 256) (zfirstn cut (map bv_unsigned staged)))
    by (unfold zfirstn; rewrite firstn_map; apply A26_callsA.bytes_map_unsigned).
  assert (FB2 : Forall (fun b => 0 <= b < 256) (zskipn cut (map bv_unsigned staged)))
    by (unfold zskipn; rewrite skipn_map; apply A26_callsA.bytes_map_unsigned).
  assert (EA1 : A26_callsA.vA26_a1 cut staged = A26_modelA.ck26_a1 (map bv_unsigned staged) cut).
  { unfold A26_callsA.vA26_a1, A26_modelA.ck26_a1. rewrite <- adler26_agreeA by exact FB1.
    unfold zfirstn. rewrite firstn_map. reflexivity. }
  assert (EA2 : A26_callsA.vA26_a2 cut staged = A26_modelA.ck26_a2 (map bv_unsigned staged) cut).
  { unfold A26_callsA.vA26_a2, A26_modelA.ck26_a2. rewrite <- adler26_agreeA by exact FB2.
    unfold zskipn. rewrite skipn_map. reflexivity. }
  assert (EC1 : A26_callsA.vA26_c1 DI cut staged = A26_modelA.ck26_c1 (map bv_unsigned staged) cut).
  { unfold A26_callsA.vA26_c1, A26_modelA.ck26_c1. rewrite <- (crc26_agreeA DI) by exact FB1.
    unfold zfirstn. rewrite firstn_map. reflexivity. }
  assert (EC2 : A26_callsA.vA26_c2 DI cut staged = A26_modelA.ck26_c2 (map bv_unsigned staged) cut).
  { unfold A26_callsA.vA26_c2, A26_modelA.ck26_c2. rewrite <- (crc26_agreeA (DI + cut)) by exact FB2.
    unfold zskipn. rewrite skipn_map. reflexivity. }
  assert (RC1 : 0 <= A26_callsA.vA26_c1 DI cut staged < 2^32)
    by (unfold A26_callsA.vA26_c1; apply crc32_z_model_range; apply A26_callsA.bytes_map_unsigned).
  assert (EGEN : vgen = A26_modelA.ck26_gen (map bv_unsigned staged) cut)
    by (rewrite Egen; unfold A26_modelA.ck26_gen; rewrite LN; apply crc32_combine_gen_agree).
  assert (RGEN : 0 <= vgen) by (rewrite Egen; unfold crc32_combine_gen, crc32_combine_gen64;
                                pose proof (x2nmodp_range_any (n - cut) 3); destruct (n - cut <? 0); lia).
  split; [unfold A26_callsA.vA26_a, A26_modelA.ck26_a; apply adler26_agreeA; exact FB|].
  split; [unfold A26_callsA.vA26_c, A26_modelA.ck26_c; apply crc26_agreeA; exact FB|].
  split; [exact EA1|]. split; [exact EA2|]. split; [exact EC1|]. split; [exact EC2|].
  split; [unfold A26_callsA.vA26_ac, A26_modelA.ck26_ac; rewrite adler32_combine_agree, EA1, EA2, LN; reflexivity|].
  split; [rewrite Ecc; unfold A26_modelA.ck26_cc; rewrite crc32_combine_agree by exact RC1; rewrite EC1, EC2, LN;
          reflexivity|].
  split; [exact EGEN|].
  rewrite Ecg. unfold A26_modelA.ck26_cg. rewrite crc32_combine_op_agree by (first [exact RC1| exact RGEN]).
  rewrite EC1, EC2, EGEN. reflexivity.
Qed.
