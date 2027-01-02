(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate DeflSlow6_3_free to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/D6S/DeflSlow6_3.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require Import Segs6 DS6 Callee6 DeflBlkApi6_free DeflSlow6_1_free DeflSlow6_2_free. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import TreesRod.
Import ListNotations.
Local Open Scope Z_scope.
 
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.

 

Section FXG.
Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Lemma sx32_u64_le_wrap : forall d k, 0 <= k < 2 ^ 31 -> (szwrap 32 d mod 2 ^ 64 <= k <-> wrap32 d <= k).
Proof.
  intros d k Hk. rewrite <- (szwrap_mod 32 d) by lia. rewrite wrap32_mod.
  pose proof (Z.mod_pos_bound d (2 ^ 32) ltac:(lia)) as Hd. set (d' := d mod 2 ^ 32) in *. clearbody d'.
  unfold szwrap. change (2 ^ (32 - 1)) with (2 ^ 31).
  destruct (Z_lt_le_dec d' (2 ^ 31)) as [L|G].
  - rewrite (Z.mod_small (d' + 2 ^ 31)) by lia. replace (d' + 2 ^ 31 - 2 ^ 31) with d' by lia.
    rewrite Z.mod_small by lia. tauto.
  - replace ((d' + 2 ^ 31) mod 2 ^ 32) with (d' + 2 ^ 31 - 2 ^ 32).
    2: { rewrite <- (Z.mod_add _ (-1)) by lia. symmetry. rewrite Z.mod_small by lia. lia. }
    rewrite zmod64_neg by lia. split; intros; lia.
Qed.
Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word) (sp : Z).
Definition lm_filter (X : deflate_state) (ml : Z) : bool :=
  (ml <=? 5) && ((ds_strategy X =? 1) || ((ml =? 3) && (4096 <? wrap32 (ds_strstart X - ds_match_start X)))).
Definition dec_cond (X : deflate_state) : bool := (3 <=? ds_prev_length X) && (ds_match_length X <=? ds_prev_length X).
Definition avail0_st (X : deflate_state) : deflate_state :=
  set_lookahead (set_strstart (set_match_available X 1) (ds_strstart X + 1)) (ds_lookahead X - 1).
Definition slit1 (X : deflate_state) : deflate_state :=
  let sn := ds_sym_next X in
  let lb := ds_lit_bufsize X in
  let c := arr_get (ds_window X) (ds_strstart X - 1) in
  let X1 := set_sym_next X (sn + 1) in
  let X2 := set_pending_buf X1 (arr_set (ds_pending_buf X) (lb + sn) (wrap8 0)) in
  let X3 := set_sym_next X2 (sn + 2) in
  let X4 := set_pending_buf X3 (arr_set (ds_pending_buf X2) (lb + sn + 1) (wrap8 0)) in
  let X5 := set_sym_next X4 (sn + 3) in
  let X6 := set_pending_buf X5 (arr_set (ds_pending_buf X4) (lb + sn + 2) (wrap8 (wrap8 c))) in
  set_dyn_ltree_fc X6 (arr_set (ds_dyn_ltree_fc X) (wrap8 c) (wrap16 (arr_get (ds_dyn_ltree_fc X) (wrap8 c) + 1))).
End Walk.
End FXG.
