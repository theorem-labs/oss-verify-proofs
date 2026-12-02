(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Deflate DeflateLz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateInvHash.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require A_drStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd Require ZdEnvA.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Definition dp_rowA (X : deflate_state) (nl : Z) : deflate_state :=
  set_max_chain_length
    (set_nice_match (set_good_match (set_max_lazy_match (set_level X nl) (A_drStmt.cfgA_lazy nl)) (A_drStmt.cfgA_good nl))
                    (A_drStmt.cfgA_nice nl)) (A_drStmt.cfgA_chain nl).
Lemma slide_loop_getA : forall a n ws i, n = arr_len a -> 0 <= ws ->
  (forall j, 0 <= j < arr_len a -> 0 <= arr_get a j < 65536) -> 0 <= i < n ->
  arr_get (slide_hash_loop (Z.to_nat n) a n ws) i = (if ws <=? arr_get a i then arr_get a i - ws else 0).
Proof.
  intros a n ws i En Hws R Hi. rewrite (DeflateInvHash.slide_hash_loop_get (Z.to_nat n) a n ws i) by first [lia | exact R].
  replace ((0 <=? i) && (i <? n)) with true by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
  reflexivity.
Qed.
