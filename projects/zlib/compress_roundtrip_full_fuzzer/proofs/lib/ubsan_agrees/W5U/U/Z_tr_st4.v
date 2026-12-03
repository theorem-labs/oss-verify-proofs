(*          conv_large_r1: TACTIC text from main example_large_fuzzer lib/ubsan_halts_any_exit/U/Z_tr_st4.v (md5                                 ), relocated to the round trip UBSan image; head (module paths) from the replayed text it replaces. *)
(* w5u-carry (       ): U/Z_tr_st4.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_tr_emit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface DeflateState.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Lemma wrap16_eqm16 : forall V V', V' mod 2^16 = V mod 2^16 -> wrap16 V' = wrap16 V.
Proof. intros V V' H. rewrite !wrap16_mod. exact H. Qed.

Lemma nbv_eqm : forall BB k V V', V' mod 2^16 = V mod 2^16 -> nbv BB k V' = nbv BB k V.
Proof. intros BB k V V' H. unfold nbv. rewrite (wrap16_eqm16 V V' H). reflexivity. Qed.


