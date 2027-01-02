(*                     (                   ; C5 DUA group A10,                  ): r2 port of         D17b/DUA/Zd/ZdParamsKitA.v by           's relabel_a1 + repath_a1 (base md5         ); no hand edit; BYTECMP: the deflate functions of api-driver.asan are equal to               ; statements and proofs as 11-15. *)
(*        (zlib 1.4 port,           ): the two model-level items of U's DU/Zd/ZdParamsU that the ASan deflateParams
   lift's representation steps (ZdParamsA8, A10, A11, A12) read, in a text without walk or image, so those steps do not
   wait for U's own deflateParams walk (DU/Zd/ZdParamsRawU / ZdReset2U, red at 1.4):
   - [dp_rowA]: ZdParamsU.dp_row word for word, over DUA/Zd/A_drStmt's cfgA_good / lazy / nice / chain (the bodies of
     ZdReset2RawU's cfg_good / lazy / nice / chain), so `ZdParamsU.dp_row X nl` and `dp_rowA X nl` are convertible;
   - [slide_loop_getA]: ZdParamsU.slide_loop_get, with ZdParamsRawU.slid's body written out.
   NEW. No statement of another text changes. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Deflate DeflateLz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require DeflateInvHash.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require A_drStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Zd Require ZdEnvA.   (* the lift cone's load-time Ltac environment *)
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** the level's configuration_table row in the state (deflateParams' `s->level = level` and the four table fields) *)
Definition dp_rowA (X : deflate_state) (nl : Z) : deflate_state :=
  set_max_chain_length
    (set_nice_match (set_good_match (set_max_lazy_match (set_level X nl) (A_drStmt.cfgA_lazy nl)) (A_drStmt.cfgA_good nl))
                    (A_drStmt.cfgA_nice nl)) (A_drStmt.cfgA_chain nl).

(** an entry of slide_hash's loop over an array of u16 values *)
Lemma slide_loop_getA : forall a n ws i, n = arr_len a -> 0 <= ws ->
  (forall j, 0 <= j < arr_len a -> 0 <= arr_get a j < 65536) -> 0 <= i < n ->
  arr_get (slide_hash_loop (Z.to_nat n) a n ws) i = (if ws <=? arr_get a i then arr_get a i - ws else 0).
Proof.
  intros a n ws i En Hws R Hi. rewrite (DeflateInvHash.slide_hash_loop_get (Z.to_nat n) a n ws i) by first [lia | exact R].
  replace ((0 <=? i) && (i <? n)) with true by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
  reflexivity.
Qed.
