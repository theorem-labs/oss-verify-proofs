(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import Segs6 DS6 Callee6 DeflBlkApi6_free DeflSlow6_1_free. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import TreesRod.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.

(*         efl cut: a copy of the image-free definitions of                   that the dsl side uses, so it can import them without the efl image. *)

Section FXG.
Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Definition hidden (P : Prop) : Prop := P.
Lemma hide : forall P : Prop, P -> hidden P. Proof. intros P H; exact H. Qed.
Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word) (sp : Z).
Lemma le_bytes_sx32 : forall x, Z_to_le_bytes 4 (szwrap 32 x) = Z_to_le_bytes 4 x.
Proof. intros x. apply Z_to_le_bytes_mod_eq. apply szwrap_eqm. lia. Qed.
Lemma sx32_cases : forall a, 0 <= a < 2 ^ 32 ->
  (a < 2 ^ 31 /\ szwrap 32 a mod 2 ^ 64 = a) \/ (2 ^ 31 <= a /\ szwrap 32 a mod 2 ^ 64 = a + 2 ^ 64 - 2 ^ 32).
Proof using Type. clear mem ra.
  intros a Ha. unfold szwrap. change (2 ^ (32 - 1)) with 2147483648. change (2 ^ 32) with 4294967296 in *.
  change (2 ^ 31) with 2147483648. change (2 ^ 64) with 18446744073709551616.
  destruct (Z_lt_le_dec a 2147483648).
  - left. split; [lia|]. rewrite (Z.mod_small (a + 2147483648)) by lia. rewrite Z.mod_small by lia. lia.
  - right. split; [lia|]. replace ((a + 2147483648) mod 4294967296) with (a + 2147483648 - 4294967296) by (Z.to_euclidean_division_equations; lia).
    Z.to_euclidean_division_equations; lia.
Qed.
Lemma sx32_u64_ge : forall a q, 0 <= a < 2 ^ 32 -> 0 <= q < 2 ^ 31 -> q <= a -> q <= szwrap 32 a mod 2 ^ 64.
Proof using Type. clear mem ra. intros a q Ha Hp Hle. destruct (sx32_cases a Ha) as [[? E]|[? E]]; rewrite E; lia. Qed.
Lemma sx32_u64_nz : forall a, 0 < a < 2 ^ 32 -> szwrap 32 a mod 2 ^ 64 <> 0.
Proof using Type. clear mem ra. intros a Ha. destruct (sx32_cases a ltac:(lia)) as [[? E]|[? E]]; rewrite E; lia. Qed.
Definition ltail_st (X : deflate_state) : deflate_state :=
  set_lookahead (set_strstart X (ds_strstart X + 1)) (ds_lookahead X - 1).
Definition ins_str (X : deflate_state) (str : Z) : deflate_state :=
  let h := update_hash X (ds_ins_h X) (arr_get (ds_window X) (str + 2)) in
  set_head (set_prev (set_ins_h X h) (arr_set (ds_prev X) (Z.land str (ds_w_mask X)) (arr_get (ds_head X) h)))
           (arr_set (ds_head X) h (wrap16 str)).
Lemma ins_str_eq : forall X str, insert_string X str = (ins_str X str, arr_get (ds_head X) (update_hash X (ds_ins_h X) (arr_get (ds_window X) (str + 2)))).
Proof. intros X str. unfold insert_string, ins_str, MIN_MATCH. cbv zeta. dsred. reflexivity. Qed.
Definition PLR (R : bvmap 5 word) (X : deflate_state) : Prop :=
  getr R 10 = zw (ds_match_length X) /\ getr R 12 = zw (ds_prev_length X).
Definition prev_st (X : deflate_state) : deflate_state :=
  set_prev_length (set_prev_match (set_match_length X 2) (ds_match_start X)) (ds_match_length X).
Definition hash_st (X : deflate_state) : deflate_state :=
  let str := ds_strstart X in
  let h := update_hash X (ds_ins_h X) (arr_get (ds_window X) (str + 2)) in
  let hh := arr_get (ds_head X) h in
  set_prev_length (set_prev_match (set_match_length (set_ins_h
    (set_head (set_prev X (arr_set (ds_prev X) (Z.land str (ds_w_mask X)) hh)) (arr_set (ds_head X) h (wrap16 str))) h) 2)
    (ds_match_start X)) (ds_match_length X).
End Walk.
End FXG.
