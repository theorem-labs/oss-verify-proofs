(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState DeflInitLib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require InitResultA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd Require ZdResetU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdInitModelU ZdResetU.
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
Proof. exact (InitResultA.init_result_grants garb bit cs n wr wb9 ml lv st0). Qed.

Lemma staged_reset (X : deflate_state) (z : zstrm) :
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdResetU.rk_end X z =
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetU.rk_end X z.
Proof. reflexivity. Qed.
