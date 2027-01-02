(*                                                (         /            ): the old-image import and the declarations stated over the old image removed (carried only: no cone text uses them); every surviving declaration unchanged *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout MemFill FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel
  RefFlushPend1 RefDeflateHdr1 RefDeflateHdr2 RefDeflateHdr3 RefDeflateHdr5 RefDeflateTrl1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import Segs6 DS6 Callee6 CalleeKits6_free DeflBlkApi6_free DeflSlow6_1_free DeflSlow6_2_free DeflSlow6_4_free DeflSlow6_6_free Defl6_1_free Defl6_5_free. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import TreesRod.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.

(*         efl cut: a copy of the image-free definitions of                that the dsl side uses, so it can import them without the efl image. *)

Section FXG.
Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word) (sp : Z).
Variable SSAFE : deflate_state -> Z -> Prop.
Lemma tsb0_window : forall s, ds_window (tr_stored_block s None 0 0) = ds_window s.
Proof. intros. exact (k_tr_stored_block ds_window true true keeps_window eq_refl s None 0 0). Qed.
Lemma tsb0_prev : forall s, ds_prev (tr_stored_block s None 0 0) = ds_prev s.
Proof. intros. exact (k_tr_stored_block ds_prev true true DeflSlow6_1_free.keeps_prev eq_refl s None 0 0). Qed.
Lemma tsb0_head : forall s, ds_head (tr_stored_block s None 0 0) = ds_head s.
Proof. intros. exact (k_tr_stored_block ds_head true true DeflSlow6_1_free.keeps_head eq_refl s None 0 0). Qed.
Lemma tsb0_strm : forall s, ds_strm (tr_stored_block s None 0 0) = ds_strm s.
Proof. intros. exact (k_tr_stored_block ds_strm true true keeps_strm eq_refl s None 0 0). Qed.
Lemma tsb0_sizes : forall s, DeflSlow6_1_free.ds_sizes (tr_stored_block s None 0 0) = DeflSlow6_1_free.ds_sizes s.
Proof. intros. exact (k_tr_stored_block DeflSlow6_1_free.ds_sizes true true DeflSlow6_1_free.keeps_sizes eq_refl s None 0 0). Qed.
Lemma keeps_lookahead : keeps ds_lookahead true true.
Proof. constructor; intros; try match goal with tt : tree_id |- _ => destruct tt end; match goal with ss : deflate_state |- _ => destruct ss; reflexivity end. Qed.
Lemma tsb0_lookahead : forall s, ds_lookahead (tr_stored_block s None 0 0) = ds_lookahead s.
Proof. intros. exact (k_tr_stored_block ds_lookahead true true keeps_lookahead eq_refl s None 0 0). Qed.
Lemma tsb0_hash_size : forall s, ds_hash_size (tr_stored_block s None 0 0) = ds_hash_size s.
Proof. intros. exact (k_tr_stored_block ds_hash_size true true DeflSlow6_1_free.keeps_hash_size eq_refl s None 0 0). Qed.
Lemma arr_fill_head_eq : forall (hd : arr) k i, 0 <= k -> 0 <= i < arr_len hd ->
  arr_get (arr_fill hd 0 k 0) i = (if i <? k then 0 else arr_get hd i).
Proof.
  intros hd k i Hk Hi. rewrite arr_get_fill. rewrite Z.max_r by lia. rewrite Z.add_0_l.
  replace (arr_inb hd i) with true by (symmetry; apply arr_inb_spec; lia).
  destruct (Z.leb_spec 0 i); [| lia]. cbn [andb]. destruct (i <? k); reflexivity.
Qed.
Lemma bd_reset_eq : forall s : deflate_state,
  set_insert (set_strstart (set_block_start s 0) 0) 0 = set_insert (set_block_start (set_strstart s 0) 0) 0.
Proof. intros s. destruct s; reflexivity. Qed.
Definition bd_reset (X : deflate_state) : deflate_state :=
  if ds_lookahead X =? 0 then set_insert (set_block_start (set_strstart X 0) 0) 0 else X.
End Walk.
End FXG.
