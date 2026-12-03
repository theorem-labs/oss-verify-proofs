(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState DeflInitLib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd Require ZdInitModelU ZdInitOkU.
Import -(notations) ZIface DeflateState.
Local Open Scope Z_scope.

Lemma init_result_grants garb bit cs n wr wb9 ml lv st0 :
  bit n = false -> bit (ZdInitModelU.tk1 n) = false -> bit (ZdInitModelU.tk2 n) = false ->
  bit (ZdInitModelU.tk3 n) = false -> bit (ZdInitModelU.tk4 n) = false -> 0 <= wr <= 2 ->
  ZdInitModelU.di_res garb bit cs n wr wb9 ml lv st0 =
  let ds := DeflInitLib.sLM (garb n) (garb (ZdInitModelU.tk1 n)) (garb (ZdInitModelU.tk2 n))
               (garb (ZdInitModelU.tk3 n)) (garb (ZdInitModelU.tk4 n)) (Z.to_N n) (Z.to_N (ZdInitModelU.tk1 n))
               (Z.to_N (ZdInitModelU.tk2 n)) (Z.to_N (ZdInitModelU.tk3 n)) (Z.to_N (ZdInitModelU.tk4 n))
               cs wr wb9 ml lv st0 Z_DEFLATED in
  (Some ds, zret_of_cs (ds_strm ds) Z_OK).
Proof.
  intros B0 B1 B2 B3 B4 WR. unfold ZdInitModelU.di_res. rewrite B0.
  unfold ZdInitModelU.anyd. rewrite B1,B2,B3,B4,!Bool.orb_false_l.
  rewrite (ZdInitOkU.di_s5_ok garb bit cs n wr wb9 ml lv st0 B1 B2 B3 B4 WR). reflexivity.
Qed.
