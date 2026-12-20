(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.PngModel Require Import Base.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.PngModel Require Import ZBitsIn.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.PngModel Require Import Inftrees.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.PngModel Require Import InflateFast.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.PngModel Require Import Checksum.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.PngModel Require Import Inflate.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.PngModel Require Import InflateThy.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import GtItTotal.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import GtLenProv.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import CfgBitsTblLeaf.
(* The leaf-positivity theory for [rc_leafpos] -- ItGTblLeafPos (LeafPosE/LeafPosT,
   it_model_leafpos for DISTS) and its generalisation ItGTblLeafPosX (LENS / CODES / any type, codes_wb, fixed tables). *)
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.PngModel Require Import ItGTblLeafPos ItGTblLeafPosX.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.PngModel Require ItGSubCover.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.PngModel Require ItGTblSortWin.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_StepReach () := "I47Corelib7Numbers7BinNums1Z00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel4Base4ztblI:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel8Inftrees5ItCtx00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel8Inftrees4ItSt00C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z01I47Corelib4Init5Logic3and00K47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive03K47Corelib7Numbers7BinNums8positive01C56Stdlib6ZArith6BinInt1Z2ltI47Corelib4Init5Logic2eq00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel8Inftrees5ItPre00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel8Inftrees6it_preK:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel8Inftrees5ItPre04C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel8Inftrees8it_countC56Stdlib6ZArith6BinInt1Z6to_natC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel4Base5zzeroC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel4Base4zarrC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel8Inftrees:it_findmaxK47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel8Inftrees7MAXBITSC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel=ItGTblSortWin=findmax_rangeI47Corelib4Init5Logic2or00C56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z6of_natC47Corelib4Init5Logic3notK47Corelib4Init5Logic2eq01K47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega3Op201K46Stdlib9micromega7EnvRing5PExpr01K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundI47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC56Stdlib6ZArith6BinInt1Z;le_gt_casesC47Corelib4Init5Logic9False_indC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel9StepReachCit_count_zero_aboveC47Corelib4Init5Logic6eq_indC56Stdlib6ZArith4Znat5Z2Nat2idC46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith6BinInt1Z3maxC46Stdlib9micromega;ZifyClasses9and_morphC46Stdlib9micromega;ZifyClasses6eq_iffC46Stdlib9micromega;ZifyClasses5mkrelC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses5mkappI47Corelib4Init9Datatypes3nat00C46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqC46Stdlib9micromega;ZifyClasses6mkapp2C46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega8ZifyInst7Inj_Z_ZC56Stdlib6ZArith6BinInt1Z8max_specC56Stdlib6ZArith6BinInt1Z3addK46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega=RingMicromega3Op205K47Corelib7Numbers7BinNums8positive02K46Stdlib9micromega7EnvRing5PExpr03K47Corelib4Init9Datatypes4list02K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega:ZMicromega;ZArithProof01C56Stdlib6ZArith6BinInt1Z8eqb_specI47Corelib4Init9Datatypes7reflect00C56Stdlib6ZArith6BinInt1Z3eqbK:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel8Inftrees5ItPre02C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel4Base4tsetC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel4Base7mkCodeTI47Corelib4Init9Datatypes6option00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel8Inftrees8it_kraftC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel8Inftrees=it_incompleteK:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel8Inftrees5ItPre01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel8Inftrees9it_enoughC56Stdlib6ZArith6BinInt1Z6shiftlC56Stdlib6ZArith6BinInt1Z3ltbC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel8Inftrees:it_findminK:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel8Inftrees5ItPre03K:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel8Inftrees5ItCtx01C47Corelib4Init9Datatypes3sndC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel8Inftrees7it_sortC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel8Inftrees7it_offsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel4Base4zsetC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel8Inftrees7CT_LENSC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel8Inftrees5lbaseC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel8Inftrees8CT_DISTSC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel8Inftrees5dbaseC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel8Inftrees4lextC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel8Inftrees4dextK:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel8Inftrees4ItSt01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel8Inftrees6x_rootI47Corelib4Init9Datatypes:comparison00C56Stdlib6ZArith6BinInt1Z7compareK47Corelib4Init9Datatypes:comparison03I47Corelib4Init5Logic5False00I47Corelib4Init5Logic4True00K47Corelib4Init5Logic4True01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel=ItGTblSortWin:findmin_leK46Stdlib9micromega5Tauto8GFormula06K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula07K47Corelib4Init9Datatypes6option01K47Corelib4Init9Datatypes4bool02C47Corelib4Init5Logic7f_equal".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.
Local Open Scope bool_scope.

(** * The fixed-table half of the live-table contract (Q4 discharge lap)

    [inflate.c:245-290] [fixedtables] installs [lenfix]/[distfix] with
    [lenbits = 9] / [distbits = 5].  Every clause of [if_wf_tbl] +
    [LcSide] + [TblSide] is DECIDABLE over the two literal tables, so this
    half of the discharge is a [vm_compute] over the 512 + 32 entries plus
    one analysis of [tbl_of_list]'s out-of-range default ([mkCode 0 0 0]:
    its [op] is literal-shaped, so every conditional clause is exempt; the
    one clause it genuinely participates in — [dc_chains 0 = true] — jumps
    to index 0, whose entry is a distance base, and the pair fits). *)

Definition code_of3 (t : Z * Z * Z) : Code :=
  let '(op, b, v) := t in mkCode op b v.

Lemma tbl_of_list_eq : forall l i,
  tbl_of_list l i = code_of3 (nth (Z.to_nat i) l (0, 0, 0)).
Proof. reflexivity. Qed.

(** Scoped transport: a boolean check that holds on every LIST entry holds
    at every in-range index of the table function. *)
Lemma tbl_of_list_below :
  forall (Pb : Code -> bool) l,
    forallb (fun t => Pb (code_of3 t)) l = true ->
    forall i, 0 <= i < Z.of_nat (length l) -> Pb (tbl_of_list l i) = true.
Proof.
  intros Pb l Hall i Hi. rewrite tbl_of_list_eq.
  apply (proj1 (forallb_forall _ _) Hall).
  apply nth_In. lia.
Qed.

(** Unscoped transport, when the default passes the check too. *)
Lemma tbl_of_list_all :
  forall (Pb : Code -> bool) l,
    forallb (fun t => Pb (code_of3 t)) l = true ->
    Pb (code_of3 (0, 0, 0)) = true ->
    forall i, Pb (tbl_of_list l i) = true.
Proof.
  intros Pb l Hall Hd i. rewrite tbl_of_list_eq.
  destruct (Nat.lt_ge_cases (Z.to_nat i) (length l)) as [Hlt|Hge].
  - apply (proj1 (forallb_forall _ _) Hall). apply nth_In. exact Hlt.
  - rewrite nth_overflow by exact Hge. exact Hd.
Qed.

(** ** The boolean checkers, with their soundness bridges *)

Definition chk_wid115 (e : Code) : bool :=
  (1 <=? c_bits e) && (c_bits e <=? 15).
Lemma chk_wid115_sound : forall e, chk_wid115 e = true -> 1 <= c_bits e <= 15.
Proof.
  intros e H. apply andb_prop in H as [H1 H2].
  apply Z.leb_le in H1. apply Z.leb_le in H2. lia.
Qed.

Definition chk_wid015 (e : Code) : bool :=
  (0 <=? c_bits e) && (c_bits e <=? 15).
Lemma chk_wid015_sound : forall e, chk_wid015 e = true -> 0 <= c_bits e <= 15.
Proof.
  intros e H. apply andb_prop in H as [H1 H2].
  apply Z.leb_le in H1. apply Z.leb_le in H2. lia.
Qed.

Definition chk_lext5 (e : Code) : bool :=
  if Z.eqb (Z.land (c_op e) 16) 0 then true else Z.land (c_op e) 15 <=? 5.
Lemma chk_lext5_sound : forall e, chk_lext5 e = true ->
  Z.land (c_op e) 16 <> 0 -> Z.land (c_op e) 15 <= 5.
Proof.
  intros e H Hne. unfold chk_lext5 in H.
  destruct (Z.eqb (Z.land (c_op e) 16) 0) eqn:E.
  - apply Z.eqb_eq in E. contradiction.
  - apply Z.leb_le in H. exact H.
Qed.

Definition chk_dext13 (e : Code) : bool :=
  if Z.eqb (Z.land (c_op e) 16) 0 then true else Z.land (c_op e) 15 <=? 13.
Lemma chk_dext13_sound : forall e, chk_dext13 e = true ->
  Z.land (c_op e) 16 <> 0 -> Z.land (c_op e) 15 <= 13.
Proof.
  intros e H Hne. unfold chk_dext13 in H.
  destruct (Z.eqb (Z.land (c_op e) 16) 0) eqn:E.
  - apply Z.eqb_eq in E. contradiction.
  - apply Z.leb_le in H. exact H.
Qed.

Definition chk_tblside (e : Code) : bool :=
  (0 <=? c_bits e) && (c_bits e <=? 15)
  && (0 <=? c_val e) && (c_val e <? 65536).
Lemma chk_tblside_sound : forall e, chk_tblside e = true ->
  (0 <= c_bits e <= 15) /\ (0 <= c_val e < 65536).
Proof.
  intros e H.
  apply andb_prop in H as [H H4]. apply andb_prop in H as [H H3].
  apply andb_prop in H as [H1 H2].
  apply Z.leb_le in H1. apply Z.leb_le in H2. apply Z.leb_le in H3.
  apply Z.ltb_lt in H4. lia.
Qed.

Definition chk_lcside (e : Code) : bool :=
  (0 <=? c_bits e)
  && (if Z.eqb (Z.land (c_op e) 32) 0 then true else 1 <=? c_bits e)
  && (if Z.eqb (c_op e) 0 then true
      else if negb (Z.eqb (Z.land (c_op e) 32) 0) then true
      else if negb (Z.eqb (Z.land (c_op e) 64) 0) then true
      else 1 <=? c_val e).
Lemma chk_lcside_sound : forall e, chk_lcside e = true ->
  (0 <= c_bits e)
  /\ (Z.land (c_op e) 32 <> 0 -> 1 <= c_bits e)
  /\ (c_op e <> 0 -> Z.land (c_op e) 32 = 0 -> Z.land (c_op e) 64 = 0 ->
        1 <= c_val e).
Proof.
  intros e H.
  apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply Z.leb_le in H1.
  split; [lia|]. split.
  - intros Hne.
    destruct (Z.eqb (Z.land (c_op e) 32) 0) eqn:E;
      [apply Z.eqb_eq in E; contradiction|].
    apply Z.leb_le in H2. lia.
  - intros Hop H32 H64.
    destruct (Z.eqb (c_op e) 0) eqn:E0;
      [apply Z.eqb_eq in E0; contradiction|].
    rewrite H32, H64 in H3. cbn in H3.
    apply Z.leb_le in H3. lia.
Qed.

Definition chk_nochain_l (e : Code) : bool := negb (lc_chains (c_op e)).
Definition chk_nochain_d (e : Code) : bool := negb (dc_chains (c_op e)).

(** ** The list-level facts, one [vm_compute] each *)

Lemma lenfix_len : Z.of_nat (length lenfix_list) = 512.
Proof. vm_compute. reflexivity. Qed.
Lemma distfix_len : Z.of_nat (length distfix_list) = 32.
Proof. vm_compute. reflexivity. Qed.

Lemma lenfix_chk_wid : forallb (fun t => chk_wid115 (code_of3 t)) lenfix_list = true.
Proof. vm_compute. reflexivity. Qed.
Lemma lenfix_chk_lext : forallb (fun t => chk_lext5 (code_of3 t)) lenfix_list = true.
Proof. vm_compute. reflexivity. Qed.
Lemma lenfix_chk_lenok : forallb (fun t => lc_len_okb (code_of3 t)) lenfix_list = true.
Proof. vm_compute. reflexivity. Qed.
Lemma lenfix_chk_nochain : forallb (fun t => chk_nochain_l (code_of3 t)) lenfix_list = true.
Proof. vm_compute. reflexivity. Qed.
Lemma lenfix_chk_lcside : forallb (fun t => chk_lcside (code_of3 t)) lenfix_list = true.
Proof. vm_compute. reflexivity. Qed.

Lemma distfix_chk_wid : forallb (fun t => chk_wid015 (code_of3 t)) distfix_list = true.
Proof. vm_compute. reflexivity. Qed.
Lemma distfix_chk_dext : forallb (fun t => chk_dext13 (code_of3 t)) distfix_list = true.
Proof. vm_compute. reflexivity. Qed.
Lemma distfix_chk_nochain : forallb (fun t => chk_nochain_d (code_of3 t)) distfix_list = true.
Proof. vm_compute. reflexivity. Qed.
Lemma distfix_chk_tblside : forallb (fun t => chk_tblside (code_of3 t)) distfix_list = true.
Proof. vm_compute. reflexivity. Qed.

(** the default passes the unscoped checks *)
Lemma default_wid015 : chk_wid015 (code_of3 (0,0,0)) = true.
Proof. reflexivity. Qed.
Lemma default_dext : chk_dext13 (code_of3 (0,0,0)) = true.
Proof. reflexivity. Qed.
Lemma default_tblside : chk_tblside (code_of3 (0,0,0)) = true.
Proof. reflexivity. Qed.
Lemma default_lcside : chk_lcside (code_of3 (0,0,0)) = true.
Proof. reflexivity. Qed.
Lemma default_nochain_l : chk_nochain_l (code_of3 (0,0,0)) = true.
Proof. reflexivity. Qed.

(** ** Table-level facts *)

Lemma lenfix_wid_below : forall i, 0 <= i < 512 -> 1 <= c_bits (lenfix i) <= 15.
Proof.
  intros i Hi. apply chk_wid115_sound.
  apply (tbl_of_list_below _ _ lenfix_chk_wid). rewrite lenfix_len. lia.
Qed.

Lemma lenfix_lext_below : forall i, 0 <= i < 512 ->
  Z.land (c_op (lenfix i)) 16 <> 0 -> Z.land (c_op (lenfix i)) 15 <= 5.
Proof.
  intros i Hi. apply chk_lext5_sound.
  apply (tbl_of_list_below _ _ lenfix_chk_lext). rewrite lenfix_len. lia.
Qed.

Lemma lenfix_lenok_below : forall i, 0 <= i < 512 -> lc_len_ok (lenfix i).
Proof.
  intros i Hi. apply lc_len_okb_sound.
  apply (tbl_of_list_below _ _ lenfix_chk_lenok). rewrite lenfix_len. lia.
Qed.

Lemma lenfix_nochain : forall i, lc_chains (c_op (lenfix i)) = false.
Proof.
  intros i.
  pose proof (tbl_of_list_all _ _ lenfix_chk_nochain default_nochain_l i) as H.
  unfold chk_nochain_l in H. apply negb_true_iff in H. exact H.
Qed.

Lemma lenfix_lcside_all : forall i,
  (0 <= c_bits (lenfix i))
  /\ (Z.land (c_op (lenfix i)) 32 <> 0 -> 1 <= c_bits (lenfix i))
  /\ (c_op (lenfix i) <> 0 -> Z.land (c_op (lenfix i)) 32 = 0 ->
        Z.land (c_op (lenfix i)) 64 = 0 -> 1 <= c_val (lenfix i)).
Proof.
  intros i. apply chk_lcside_sound.
  apply (tbl_of_list_all _ _ lenfix_chk_lcside default_lcside).
Qed.

Lemma distfix_wid_all : forall i, 0 <= c_bits (distfix i) <= 15.
Proof.
  intros i. apply chk_wid015_sound.
  apply (tbl_of_list_all _ _ distfix_chk_wid default_wid015).
Qed.

Lemma distfix_dext_all : forall i,
  Z.land (c_op (distfix i)) 16 <> 0 -> Z.land (c_op (distfix i)) 15 <= 13.
Proof.
  intros i. apply chk_dext13_sound.
  apply (tbl_of_list_all _ _ distfix_chk_dext default_dext).
Qed.

Lemma distfix_tblside : TblSide distfix.
Proof.
  intros i. apply chk_tblside_sound.
  apply (tbl_of_list_all _ _ distfix_chk_tblside default_tblside).
Qed.

(** [distfix]'s in-range entries never chain; the OUT-OF-RANGE default
    ([op = 0]) IS [dc_chains]-shaped, and its jump target is index 0
    ([c_val 0 + if_low 0 s = 0]), whose entry is a distance base — so the
    two-level and fit facts hold THROUGH the default rather than despite
    it. *)
Lemma if_low_0 : forall s, if_low 0 s = 0.
Proof.
  intros s. unfold if_low. cbn. apply Z.land_0_r.
Qed.

Lemma distfix_inrange_nochain : forall i, 0 <= i < 32 ->
  dc_chains (c_op (distfix i)) = false.
Proof.
  intros i Hi.
  pose proof (tbl_of_list_below _ _ distfix_chk_nochain i
                ltac:(rewrite distfix_len; lia)) as H.
  unfold chk_nochain_d in H. apply negb_true_iff in H. exact H.
Qed.

(** For an ARBITRARY index (negatives clamp to entry 0 via [Z.to_nat]),
    every [distfix] read is either a checked in-list entry (never
    [dc_chains]-shaped) or the out-of-range default. *)
Lemma distfix_nochain_or_default : forall i,
  dc_chains (c_op (distfix i)) = false \/ distfix i = mkCode 0 0 0.
Proof.
  intros i. unfold distfix. rewrite tbl_of_list_eq.
  destruct (Nat.lt_ge_cases (Z.to_nat i) (length distfix_list)) as [Hlt|Hge].
  - left.
    pose proof (proj1 (forallb_forall _ _) distfix_chk_nochain
                  (nth (Z.to_nat i) distfix_list (0,0,0))
                  (nth_In _ _ Hlt)) as H.
    unfold chk_nochain_d in H. apply negb_true_iff in H.
    exact H.
  - right. rewrite nth_overflow by exact Hge. reflexivity.
Qed.

Lemma lenfix_nochain_all : forall i,
  lc_chains (c_op (lenfix i)) = false.
Proof. exact lenfix_nochain. Qed.

Lemma distfix_chain_fit : chain_fit dc_chains distfix 31.
Proof.
  intros v x s _ Hch.
  destruct (distfix_nochain_or_default v) as [Hnc|Hd].
  - rewrite Hnc in Hch. discriminate.
  - rewrite Hd. cbn [c_bits c_op c_val].
    rewrite if_low_0.
    assert (H0 : c_bits (distfix (0 + 0)) = 5) by (vm_compute; reflexivity).
    rewrite H0. lia.
Qed.

Lemma distfix_two_level_gen : forall v s,
  dc_chains (c_op (distfix v)) = true ->
  dc_chains (c_op (distfix (c_val (distfix v)
                            + if_low (c_op (distfix v)) s))) = false.
Proof.
  intros v s Hch.
  destruct (distfix_nochain_or_default v) as [Hnc|Hd].
  - rewrite Hnc in Hch. discriminate.
  - rewrite Hd. cbn [c_op c_val].
    rewrite if_low_0.
    vm_compute (dc_chains (c_op (distfix (0 + 0)))). reflexivity.
Qed.

Lemma lenfix_chain_fit : chain_fit lc_chains lenfix 511.
Proof.
  intros v x s _ Hch. rewrite lenfix_nochain in Hch. discriminate.
Qed.

(** ** The state-level bundle at the fixed configuration

    [fixedtables] ([inflate.c:245-290], transcribed at [Inflate.v]) writes
    exactly this configuration; TYPEDO's fixed arm is its only producer. *)
Definition fixed_cfg (st : IState) : Prop :=
  t_lencode (s_tab st) = TRlenfix
  /\ t_lenbits (s_tab st) = 9
  /\ t_distcode (s_tab st) = TRdistfix
  /\ t_distbits (s_tab st) = 5.

Lemma fixed_lcode_eq : forall q, t_lencode (s_tab (q_st q)) = TRlenfix ->
  a_lcode (len_args q) = lenfix.
Proof.
  intros q H. cbn [len_args a_lcode]. rewrite H. reflexivity.
Qed.

Lemma fixed_dcode_eq : forall q, t_distcode (s_tab (q_st q)) = TRdistfix ->
  a_dcode (len_args q) = distfix.
Proof.
  intros q H. cbn [len_args a_dcode]. rewrite H. reflexivity.
Qed.

Lemma fixed_lcode_index_range :
  forall q, fixed_cfg (q_st q) -> lcode_index_range 512 (if_ctx (len_args q)).
Proof.
  intros q (Hlc & Hlb & Hdc & Hdb). split.
  - intros s. cbn [if_ctx f_lmask len_args a_lenbits]. rewrite Hlb.
    pose proof (land_ones_range (f_hold s) 9 ltac:(lia)) as H.
    change (2 ^ 9) with 512 in H. exact H.
  - intros v s Hv Hch. exfalso.
    revert Hch. cbn [if_ctx f_lcode]. rewrite (fixed_lcode_eq q Hlc).
    rewrite lenfix_nochain. discriminate.
Qed.

Lemma fixed_lcode_upto :
  forall q, fixed_cfg (q_st q) ->
    lcode_len_bounded_upto (if_ctx (len_args q)) 512.
Proof.
  intros q (Hlc & Hlb & Hdc & Hdb) v Hv.
  cbn [if_ctx f_lcode]. rewrite (fixed_lcode_eq q Hlc).
  apply lenfix_lenok_below. exact Hv.
Qed.

Theorem fixed_if_wf_tbl :
  forall q, fixed_cfg (q_st q) -> if_wf_tbl (len_args q).
Proof.
  intros q Hcfg. pose proof Hcfg as (Hlc & Hlb & Hdc & Hdb).
  pose proof (fixed_lcode_eq q Hlc) as EL.
  pose proof (fixed_dcode_eq q Hdc) as ED.
  split.
  { exists 512.
    split; [exact (fixed_lcode_upto q Hcfg)|].
    split; [exact (fixed_lcode_index_range q Hcfg)|].
    split.
    - rewrite EL. exact lenfix_wid_below.
    - rewrite EL. exact lenfix_lext_below. }
  split; [rewrite ED; exact distfix_wid_all|].
  split.
  { rewrite EL.
    replace (f_lmask (if_ctx (len_args q))) with 511;
      [exact lenfix_chain_fit|].
    cbn [if_ctx f_lmask len_args a_lenbits]. rewrite Hlb. reflexivity. }
  split.
  { rewrite ED.
    replace (f_dmask (if_ctx (len_args q))) with 31;
      [exact distfix_chain_fit|].
    cbn [if_ctx f_dmask len_args a_distbits]. rewrite Hdb. reflexivity. }
  rewrite ED. exact distfix_dext_all.
Qed.

Theorem fixed_lcside :
  forall q, fixed_cfg (q_st q) ->
    LcSide (tbl_of (q_st q) (t_lencode (s_tab (q_st q)))).
Proof.
  intros q (Hlc & _ & _ & _).
  rewrite Hlc.
  assert (E : tbl_of (q_st q) TRlenfix = lenfix) by reflexivity.
  rewrite E.
  split; [intros i; exact (proj1 (lenfix_lcside_all i))|].
  split; [intros i; exact (proj1 (proj2 (lenfix_lcside_all i)))|].
  intros i. exact (proj2 (proj2 (lenfix_lcside_all i))).
Qed.

Theorem fixed_tblside_d :
  forall q, fixed_cfg (q_st q) ->
    TblSide (tbl_of (q_st q) (t_distcode (s_tab (q_st q)))).
Proof.
  intros q (_ & _ & Hdc & _). rewrite Hdc.
  assert (E : tbl_of (q_st q) TRdistfix = distfix) by reflexivity.
  rewrite E. exact distfix_tblside.
Qed.

Theorem fixed_two_levels :
  forall q, fixed_cfg (q_st q) ->
    lcode_two_level (if_ctx (len_args q))
    /\ dcode_two_level (if_ctx (len_args q)).
Proof.
  intros q (Hlc & Hlb & Hdc & Hdb).
  pose proof (fixed_lcode_eq q Hlc) as EL.
  pose proof (fixed_dcode_eq q Hdc) as ED.
  split.
  - intros v x s _ Hch. exfalso. revert Hch.
    cbn [if_ctx f_lcode]. rewrite EL. rewrite lenfix_nochain. discriminate.
  - intros v x s _ Hch. revert Hch.
    cbn [if_ctx f_dcode]. rewrite ED.
    apply distfix_two_level_gen.
Qed.

Theorem fixed_lcode_len_bounded :
  forall q, fixed_cfg (q_st q) -> lcode_len_bounded (if_ctx (len_args q)).
Proof.
  intros q Hcfg. exists 512.
  split; [exact (fixed_lcode_upto q Hcfg)|].
  exact (fixed_lcode_index_range q Hcfg).
Qed.


Definition lcode_root_opshape (t : ztbl) (rb : Z) : Prop :=
  forall x,
    c_op (t (Z.land x (Z.shiftl 1 rb - 1))) <> 0 ->
    Z.land (c_op (t (Z.land x (Z.shiftl 1 rb - 1)))) 240 <> 0 ->
    Z.land (c_op (t (Z.land x (Z.shiftl 1 rb - 1)))) 32 = 0 ->
    Z.land (c_op (t (Z.land x (Z.shiftl 1 rb - 1)))) 64 = 0 ->
    Z.land (c_op (t (Z.land x (Z.shiftl 1 rb - 1)))) 16 <> 0.

Definition chk_root_opshape (e : Code) : bool :=
  (c_op e =? 0) || (Z.land (c_op e) 240 =? 0)
  || negb (Z.land (c_op e) 32 =? 0) || negb (Z.land (c_op e) 64 =? 0)
  || negb (Z.land (c_op e) 16 =? 0).

Lemma chk_root_opshape_sound : forall e, chk_root_opshape e = true ->
  c_op e <> 0 -> Z.land (c_op e) 240 <> 0 -> Z.land (c_op e) 32 = 0 ->
  Z.land (c_op e) 64 = 0 -> Z.land (c_op e) 16 <> 0.
Proof.
  intros e H Hop H240 H32 H64. unfold chk_root_opshape in H.
  repeat (apply orb_prop in H; destruct H as [H|H]).
  - apply Z.eqb_eq in H. contradiction.
  - apply Z.eqb_eq in H. contradiction.
  - rewrite negb_true_iff in H. apply Z.eqb_neq in H. congruence.
  - rewrite negb_true_iff in H. apply Z.eqb_neq in H. congruence.
  - rewrite negb_true_iff in H. apply Z.eqb_neq in H. exact H.
Qed.

Lemma lenfix_root_chk :
  forallb (fun t => chk_root_opshape (code_of3 t)) lenfix_list = true.
Proof. vm_compute. reflexivity. Qed.

Lemma default_root_opshape : chk_root_opshape (code_of3 (0, 0, 0)) = true.
Proof. reflexivity. Qed.

Lemma lenfix_root_opshape : lcode_root_opshape lenfix 9.
Proof.
  intros x. apply chk_root_opshape_sound.
  unfold lenfix.
  apply (tbl_of_list_all _ _ lenfix_root_chk default_root_opshape).
Qed.

Theorem fixed_root_opshape :
  forall q, fixed_cfg (q_st q) ->
    lcode_root_opshape (tbl_of (q_st q) (t_lencode (s_tab (q_st q))))
                       (t_lenbits (s_tab (q_st q))).
Proof.
  intros q (Hlc & Hlb & _ & _).
  rewrite Hlc, Hlb.
  assert (E : tbl_of (q_st q) TRlenfix = lenfix) by reflexivity.
  rewrite E. exact lenfix_root_opshape.
Qed.

(** * The reachability layer: [ReachSt] and the dispatch (Q4 discharge lap)

    [ReachSt] is the state invariant the discharge carries; its clauses
    are exactly the named side conditions of [step_ok_covered], grouped as
    an unconditional core plus the mode-conditioned block.  The live-table
    bundle [LenTblSide] appears mode-conditioned on the five LEN-side
    modes: unconditionally it would be UNINHABITABLE at header-time states
    (the initial codes array is all-zero, exactly the defect the
    relativisation lap repaired), and no mode outside the five reads the
    tables. *)

Definition LenTblSide (q : InfSt) : Prop :=
  if_wf_tbl (len_args q)
  /\ LcSide (tbl_of (q_st q) (t_lencode (s_tab (q_st q))))
  /\ TblSide (tbl_of (q_st q) (t_distcode (s_tab (q_st q))))
  /\ lcode_two_level (if_ctx (len_args q))
  /\ dcode_two_level (if_ctx (len_args q))
  /\ lcode_len_bounded (if_ctx (len_args q))
  /\ 1 <= t_lenbits (s_tab (q_st q)) <= 15
  /\ 1 <= t_distbits (s_tab (q_st q)) <= 15
  /\ lcode_root_opshape (tbl_of (q_st q) (t_lencode (s_tab (q_st q))))
       (t_lenbits (s_tab (q_st q))).

(** The fixed configuration inhabits the whole bundle — closing the
    fixed-block path of the discharge outright. *)
Theorem fixed_len_tbl_side :
  forall q, fixed_cfg (q_st q) -> LenTblSide q.
Proof.
  intros q Hcfg. pose proof Hcfg as (Hlc & Hlb & Hdc & Hdb).
  split; [exact (fixed_if_wf_tbl q Hcfg)|].
  split; [exact (fixed_lcside q Hcfg)|].
  split; [exact (fixed_tblside_d q Hcfg)|].
  split; [exact (proj1 (fixed_two_levels q Hcfg))|].
  split; [exact (proj2 (fixed_two_levels q Hcfg))|].
  split; [exact (fixed_lcode_len_bounded q Hcfg)|].
  split; [rewrite Hlb; lia|].
  split; [rewrite Hdb; lia|].
  exact (fixed_root_opshape q Hcfg).
Qed.

(** The unconditional core. *)
Record ReachCore (q : InfSt) : Prop := mkReachCore {
  rc_pos    : q_pos q;
  rc_bits39 : br_bits (q_br q) <= 39;
  rc_bytes  : forall j, 0 <= br_in (q_br q) j < 256;
  rc_hold   : 0 <= br_hold (q_br q);
  rc_win    : forall j, 0 <= w_win (s_win (q_st q)) j < 256;
  rc_wnext  : 0 <= w_wnext (s_win (q_st q)) <= w_wsize (s_win (q_st q));
  rc_whave  : 0 <= w_whave (s_win (q_st q)) <= w_wsize (s_win (q_st q));
  rc_sane   : t_sane (s_tab (q_st q)) = 1;
  rc_len0   : 0 <= u_length (s_cur (q_st q));
  rc_inbud  : 8 * br_have (q_br q) + br_bits (q_br q) <= 34359738320;
  rc_leftu32 : o_left (q_ob q) <= 4294967295;
  rc_lens   : lens_ok (b_lens (s_bld (q_st q)));
  rc_bhave  : 0 <= b_have (s_bld (q_st q));
  rc_bnlen  : 0 <= b_nlen (s_bld (q_st q));
  rc_bndist : 0 <= b_ndist (s_bld (q_st q));
  rc_amb    : amb_ok (t_codes (s_tab (q_st q)));
  rc_outb   : forall j, 0 <= o_buf (q_ob q) j < 256;
  rc_wcoup  : w_whave (s_win (q_st q)) = w_wsize (s_win (q_st q))
              \/ w_whave (s_win (q_st q)) = w_wnext (s_win (q_st q));
  rc_out0   : o_left (q_ob q) <= q_out q;
  rc_outcap : q_out q <= 4294967295;
  rc_next_bits : br_bits (q_br q) <= 8 * (q_in q - br_have (q_br q)) + 39;
  rc_holdclean : br_hold (q_br q) < 2 ^ br_bits (q_br q);
  rc_leafpos : LeafPosT (t_codes (s_tab (q_st q)));
  rc_walloc0 : w_alloc (s_win (q_st q)) = false -> w_wsize (s_win (q_st q)) = 0
}.

(** The mode-conditioned block (each clause = a [step_ok_covered]
    premise's source; the LEN-side table bundle covers the five modes
    that read the live tables). *)
Definition TblWid (t : ztbl) (rb : Z) : Prop :=
  forall i, 0 <= i < 2 ^ rb -> Z.land (c_op (t i)) 240 = 0 -> c_op (t i) <> 0 ->
    0 < c_op (t i) /\ (forall j, 0 <= j < 2 ^ c_op (t i) -> c_bits (t i) + c_bits (t (c_val (t i) + j)) <= 15).
Definition TblWidSide (q : InfSt) : Prop :=
  TblWid (tbl_of (q_st q) (t_lencode (s_tab (q_st q)))) (t_lenbits (s_tab (q_st q)))
  /\ TblWid (tbl_of (q_st q) (t_distcode (s_tab (q_st q)))) (t_distbits (s_tab (q_st q)))
  /\ (forall i, 0 <= i < 2 ^ t_distbits (s_tab (q_st q)) ->
        c_op (tbl_of (q_st q) (t_distcode (s_tab (q_st q))) i) <> 0).

Definition DistSubLeaf (t : ztbl) (rb : Z) : Prop :=
  forall i, 0 <= i < 2 ^ rb -> Z.land (c_op (t i)) 240 = 0 -> 0 < c_op (t i) ->
    forall j, 0 <= j < 2 ^ (c_op (t i)) -> Z.land (c_op (t (c_val (t i) + j))) 240 <> 0.
Definition DistSubSide (q : InfSt) : Prop :=
  DistSubLeaf (tbl_of (q_st q) (t_distcode (s_tab (q_st q)))) (t_distbits (s_tab (q_st q))).

Record ReachMode (q : InfSt) : Prop := mkReachMode {
  rm_match  : q_mode q = M_MATCH -> match_side q;
  rm_len1   : q_mode q = M_LENEXT \/ q_mode q = M_DIST \/ q_mode q = M_DISTEXT ->
              1 <= u_length (s_cur (q_st q));
  rm_extra  : q_mode q = M_LENEXT \/ q_mode q = M_DISTEXT ->
              0 <= u_extra (s_cur (q_st q)) <= 15;
  rm_offext : q_mode q = M_DISTEXT ->
              0 <= u_offset (s_cur (q_st q))
              /\ u_offset (s_cur (q_st q))
                 + Z.shiftl 1 (u_extra (s_cur (q_st q))) <= 4294967296;
  rm_lenub  : (q_mode q = M_LENEXT -> u_length (s_cur (q_st q)) <= 65535)
              /\ (q_mode q = M_DIST \/ q_mode q = M_DISTEXT
                  \/ q_mode q = M_MATCH ->
                  u_length (s_cur (q_st q)) <= 98303);
  rm_tblL   : q_mode q = M_LEN \/ q_mode q = M_LEN_
              \/ q_mode q = M_LENEXT \/ q_mode q = M_DIST
              \/ q_mode q = M_DISTEXT \/ q_mode q = M_MATCH
              \/ q_mode q = M_LIT ->
              LenTblSide q;
  rm_tblCL  : q_mode q = M_CODELENS ->
              TblSide (tbl_of (q_st q) (t_lencode (s_tab (q_st q))));
  (* Where nlen/ndist live in [1,288]/[1,32]: written by TABLE's own
     5-bit reads (+257/+1, gated at 286/30), read by the two build arms.
     TABLE itself needs no bound — [reach_TABLE] constructs it. *)
  rm_bldrng : q_mode q = M_LENLENS \/ q_mode q = M_CODELENS ->
              0 < b_nlen (s_bld (q_st q)) <= 288
              /\ 0 < b_ndist (s_bld (q_st q)) <= 32;
  rm_lens7  : q_mode q = M_LENLENS ->
              forall h, 0 <= h < b_have (s_bld (q_st q)) ->
              0 <= b_lens (s_bld (q_st q)) (inf_order h) <= 7;
  rm_back   : (q_mode q = M_LENEXT -> 0 <= u_back (s_cur (q_st q)) <= 30)
              /\ (q_mode q = M_DIST -> 0 <= u_back (s_cur (q_st q)) <= 45)
              /\ (q_mode q = M_DISTEXT -> 0 <= u_back (s_cur (q_st q)) <= 75);
  rm_nlen257 : q_mode q = M_LENLENS \/ q_mode q = M_CODELENS ->
              257 <= b_nlen (s_bld (q_st q)) <= 286
              /\ 1 <= b_ndist (s_bld (q_st q)) <= 30;
  rm_tblpd : q_mode q = M_LEN \/ q_mode q = M_LEN_ \/ q_mode q = M_LENEXT \/ q_mode q = M_DIST \/ q_mode q = M_DISTEXT
             \/ q_mode q = M_MATCH \/ q_mode q = M_LIT ->
             TblPD (tbl_of (q_st q) (t_lencode (s_tab (q_st q)))) (t_lenbits (s_tab (q_st q)))
             /\ TblPD (tbl_of (q_st q) (t_distcode (s_tab (q_st q)))) (t_distbits (s_tab (q_st q)));
  rm_tblpdCL : q_mode q = M_CODELENS ->
               TblPD (tbl_of (q_st q) (t_lencode (s_tab (q_st q)))) (t_lenbits (s_tab (q_st q)))
               /\ t_lenbits (s_tab (q_st q)) <= 7;
  rm_bits14 : q_mode q = M_TYPE \/ q_mode q = M_TYPEDO \/ q_mode q = M_TABLE \/ q_mode q = M_LENLENS \/ q_mode q = M_CODELENS
              \/ q_mode q = M_LEN_ \/ q_mode q = M_LEN \/ q_mode q = M_LENEXT \/ q_mode q = M_DIST \/ q_mode q = M_DISTEXT
              \/ q_mode q = M_MATCH \/ q_mode q = M_LIT ->
              br_bits (q_br q) <= 14;
  rm_bits0 : (q_mode q = M_HEAD -> h_wrap (s_hdr (q_st q)) = 0 -> br_bits (q_br q) = 0)
           /\ (q_mode q = M_EXLEN -> Z.land (h_flags (s_hdr (q_st q))) 1024 = 0 -> br_bits (q_br q) = 0)
           /\ (q_mode q = M_EXTRA \/ q_mode q = M_NAME \/ q_mode q = M_COMMENT -> br_bits (q_br q) = 0)
           /\ (q_mode q = M_HCRC -> Z.land (h_flags (s_hdr (q_st q))) 512 = 0 -> br_bits (q_br q) = 0)
           /\ (q_mode q = M_DICT \/ q_mode q = M_COPY_ \/ q_mode q = M_COPY -> br_bits (q_br q) = 0);
  rm_tblwid : q_mode q = M_LEN \/ q_mode q = M_LEN_ \/ q_mode q = M_LENEXT \/ q_mode q = M_DIST \/ q_mode q = M_DISTEXT
              \/ q_mode q = M_MATCH \/ q_mode q = M_LIT ->
              TblWidSide q;
  rm_off16 : q_mode q = M_DISTEXT -> u_offset (s_cur (q_st q)) < 65536;
  rm_dsub   : q_mode q = M_LEN \/ q_mode q = M_LEN_ \/ q_mode q = M_LENEXT \/ q_mode q = M_DIST \/ q_mode q = M_DISTEXT
              \/ q_mode q = M_MATCH \/ q_mode q = M_LIT ->
              DistSubLeaf (tbl_of (q_st q) (t_distcode (s_tab (q_st q)))) (t_distbits (s_tab (q_st q)));
  rm_off1   : (q_mode q = M_DISTEXT -> 1 <= u_offset (s_cur (q_st q)))
              /\ (q_mode q = M_MATCH -> 1 <= u_offset (s_cur (q_st q)));
  rm_wrote0 : q_mode q = M_HEAD -> q_out q - o_left (q_ob q) = 0;
  rm_tblCL0 : q_mode q = M_CODELENS -> t_lencode (s_tab (q_st q)) = TRcodes 0;
  rm_tblCL1 : q_mode q = M_CODELENS -> 1 <= t_lenbits (s_tab (q_st q));
  rm_tblCL2 : q_mode q = M_CODELENS -> 2 ^ t_lenbits (s_tab (q_st q)) <= t_next (s_tab (q_st q));
  rm_tblCL3 : q_mode q = M_CODELENS -> forall i, 0 <= i < 2 ^ t_lenbits (s_tab (q_st q)) -> 0 <= c_op (t_codes (s_tab (q_st q)) i) < 256
}.

Definition ReachSt (q : InfSt) : Prop := ReachCore q /\ ReachMode q.

(** ** The dispatch: [ReachSt] discharges every [step_ok_covered] premise
    except the two in-call tail obligations of the TABLE chain, which are
    carried through (their elimination is the knot lap: the TABLE-chain
    arms re-proved with THREADED callee premises, fed by the it_model
    output contracts — see the lap report). *)
Theorem step_ok_reachable :
  forall c q,
    ReachSt q ->
    (q_mode q = M_TABLE \/ q_mode q = M_LENLENS ->
       forall q', q_mode q' = M_CODELENS -> q_pos q' ->
         arm_ok q' (inf_CODELENS c q')) ->
    (q_mode q = M_CODELENS ->
       forall q', q_mode q' = M_LEN_ -> q_pos q' ->
         arm_ok q' (inf_LEN_ q')) ->
    step_ok c q.
Proof.
  intros c q (Hcore & Hmode) HCL HLEN.
  destruct Hcore as [Hpos Hbits Hbytes Hhold Hwin Hwnext Hwhave Hsane
                     Hlen0 Hinbud Hleft24 Hlens Hbhave Hbnlen Hbndist
                     Hamb].
  destruct Hmode as [Hmatch Hlen1 Hextra Hoffext Hlenub HtblL HtblCL
                     Hbldrng Hlens7].
  assert (Hhave24 : br_have (q_br q) <= 4294967290)
    by (destruct Hpos as (_ & Hb0 & _); lia).
  apply step_ok_covered.
  - exact Hpos.
  - exact Hlen0.
  - exact Hmatch.
  - intros _. split; [intros j; exact (proj1 (Hbytes j)) | exact Hhold].
  - intros Hm. split; [exact (Hlen1 Hm) | exact (proj1 Hwnext)].
  - exact Hextra.
  - intros Hm.
    assert (HL : LenTblSide q).
    { apply HtblL.
      destruct Hm as [Hm|Hm]; [right; right; left; exact Hm
                              | right; right; right; left; exact Hm]. }
    exact (proj1 (proj2 (proj2 HL))).
  - exact Hoffext.
  - intros Hm.
    assert (HL : LenTblSide q).
    { apply HtblL.
      destruct Hm as [Hm|Hm]; [left; exact Hm | right; left; exact Hm]. }
    destruct HL as (Htbl & Hlcs & Htds & Hlt & Hdt & Hlbnd & Hlb & Hdb & Hroot0).
    split.
    { intros Hgate.
      apply andb_prop in Hgate as [G1 G2].
      apply Z.leb_le in G1. apply Z.leb_le in G2.
      pose proof Hpos as (Hh & Hb & Hl).
      assert (Hb40 : 0 <= a_bits (len_args q) <= 40)
        by (cbn [len_args a_bits]; lia).
      split.
      { split; [exact G1|]. split; [exact G2|].
        split; [exact Hb40|].
        split; [exact Hlb|]. split; [exact Hdb|].
        split; [exact Hsane|].
        split; [exact Hwhave|]. split; [exact Hwnext|].
        split; [exact Hbytes|]. split; [exact Hwin|].
        split; [exact Hlt|]. split; [exact Hdt|]. exact Hlbnd. }
      split; [exact Htbl|].
      split; [exact Hhave24 | exact Hleft24]. }
    split; [exact Hlcs|]. split; [exact Htds|]. exact (proj1 Hwnext).
  - intros _. exact Hlens.
  - exact HCL.
  - intros Hm.
    split; [exact (HtblCL Hm)|].
    split; [exact Hbhave|]. split; [exact Hbnlen|].
    split; [exact Hbndist|].
    exact (HLEN Hm).
Qed.


(** ** [inf_nb] *)

Lemma inf_nb_go_bits39 :
  forall f n b b',
    n <= 32 -> br_bits b <= 39 ->
    inf_nb_go f n b = NBOk b' -> br_bits b' <= 39.
Proof.
  induction f as [|f IH]; intros n b b' Hn Hb H; cbn [inf_nb_go] in H.
  - destruct (Z.ltb (br_bits b) n); [discriminate|].
    injection H as <-. exact Hb.
  - destruct (Z.ltb (br_bits b) n) eqn:E; [|injection H as <-; exact Hb].
    apply Z.ltb_lt in E.
    unfold br_pullbyte in H.
    destruct (Z.eqb (br_have b) 0); [discriminate|].
    apply IH in H; [exact H | exact Hn |].
    cbn [br_bits]. lia.
Qed.

Lemma inf_nb_bits39 :
  forall n b b',
    n <= 32 -> br_bits b <= 39 ->
    inf_nb n b = NBOk b' -> br_bits b' <= 39.
Proof. intros n b b'; apply inf_nb_go_bits39. Qed.

(** ** [inf_fetch] / [inf_fetch2] *)

Lemma inf_fetch_go_in :
  forall f t nb b h b',
    inf_fetch_go f t nb b = FetchOk h b' -> br_in b' = br_in b.
Proof.
  induction f as [|f IH]; intros t nb b h b' H; cbn [inf_fetch_go] in H;
    [discriminate|].
  destruct (Z.leb (c_bits (t (br_bits_of nb b))) (br_bits b));
    [now injection H as <- <-|].
  unfold br_pullbyte in H.
  destruct (Z.eqb (br_have b) 0); [discriminate|].
  apply IH in H. rewrite H. reflexivity.
Qed.

Lemma inf_fetch_in :
  forall t nb b h b',
    inf_fetch t nb b = FetchOk h b' -> br_in b' = br_in b.
Proof. intros t nb b h b'; apply inf_fetch_go_in. Qed.

Lemma inf_fetch_go_hold :
  forall f t nb b h b',
    0 <= br_hold b -> 0 <= br_bits b -> (forall j, 0 <= br_in b j) ->
    inf_fetch_go f t nb b = FetchOk h b' -> 0 <= br_hold b'.
Proof.
  induction f as [|f IH]; intros t nb b h b' Hh Hb Hin H;
    cbn [inf_fetch_go] in H; [discriminate|].
  destruct (Z.leb (c_bits (t (br_bits_of nb b))) (br_bits b));
    [now injection H as <- <-|].
  unfold br_pullbyte in H.
  destruct (Z.eqb (br_have b) 0); [discriminate|].
  apply IH in H; [exact H| | |].
  - cbn [br_hold]. pose proof (Hin (br_next b)).
    pose proof (Z.shiftl_nonneg (br_in b (br_next b)) (br_bits b)). lia.
  - cbn [br_bits]. lia.
  - cbn [br_in]. exact Hin.
Qed.

Lemma inf_fetch_hold :
  forall t nb b h b',
    0 <= br_hold b -> 0 <= br_bits b -> (forall j, 0 <= br_in b j) ->
    inf_fetch t nb b = FetchOk h b' -> 0 <= br_hold b'.
Proof. intros t nb b h b'; apply inf_fetch_go_hold. Qed.

Lemma inf_fetch_go_bits39 :
  forall f t nb b h b',
    (forall i, c_bits (t i) <= 15) ->
    br_bits b <= 39 ->
    inf_fetch_go f t nb b = FetchOk h b' -> br_bits b' <= 39.
Proof.
  induction f as [|f IH]; intros t nb b h b' Ht Hb H;
    cbn [inf_fetch_go] in H; [discriminate|].
  destruct (Z.leb (c_bits (t (br_bits_of nb b))) (br_bits b)) eqn:E;
    [now injection H as <- <-|].
  apply Z.leb_gt in E.
  pose proof (Ht (br_bits_of nb b)).
  unfold br_pullbyte in H.
  destruct (Z.eqb (br_have b) 0); [discriminate|].
  apply IH in H; [exact H | exact Ht |].
  cbn [br_bits]. lia.
Qed.

Lemma inf_fetch_bits39 :
  forall t nb b h b',
    (forall i, c_bits (t i) <= 15) ->
    br_bits b <= 39 ->
    inf_fetch t nb b = FetchOk h b' -> br_bits b' <= 39.
Proof. intros t nb b h b'; apply inf_fetch_go_bits39. Qed.

Lemma inf_fetch2_go_in :
  forall f t lst b h b',
    inf_fetch2_go f t lst b = FetchOk h b' -> br_in b' = br_in b.
Proof.
  induction f as [|f IH]; intros t lst b h b' H; cbn [inf_fetch2_go] in H;
    [discriminate|].
  match type of H with
  | context[Z.leb ?a ?bb] => destruct (Z.leb a bb)
  end; [now injection H as <- <-|].
  unfold br_pullbyte in H.
  destruct (Z.eqb (br_have b) 0); [discriminate|].
  apply IH in H. rewrite H. reflexivity.
Qed.

Lemma inf_fetch2_in :
  forall t lst b h b',
    inf_fetch2 t lst b = FetchOk h b' -> br_in b' = br_in b.
Proof. intros t lst b h b'; apply inf_fetch2_go_in. Qed.

Lemma inf_fetch2_go_hold :
  forall f t lst b h b',
    0 <= br_hold b -> 0 <= br_bits b -> (forall j, 0 <= br_in b j) ->
    inf_fetch2_go f t lst b = FetchOk h b' -> 0 <= br_hold b'.
Proof.
  induction f as [|f IH]; intros t lst b h b' Hh Hb Hin H;
    cbn [inf_fetch2_go] in H; [discriminate|].
  match type of H with
  | context[Z.leb ?a ?bb] => destruct (Z.leb a bb)
  end; [now injection H as <- <-|].
  unfold br_pullbyte in H.
  destruct (Z.eqb (br_have b) 0); [discriminate|].
  apply IH in H; [exact H| | |].
  - cbn [br_hold]. pose proof (Hin (br_next b)).
    pose proof (Z.shiftl_nonneg (br_in b (br_next b)) (br_bits b)). lia.
  - cbn [br_bits]. lia.
  - cbn [br_in]. exact Hin.
Qed.

Lemma inf_fetch2_hold :
  forall t lst b h b',
    0 <= br_hold b -> 0 <= br_bits b -> (forall j, 0 <= br_in b j) ->
    inf_fetch2 t lst b = FetchOk h b' -> 0 <= br_hold b'.
Proof. intros t lst b h b'; apply inf_fetch2_go_hold. Qed.

Lemma inf_fetch2_go_bits39 :
  forall f t lst b h b',
    c_bits lst <= 15 ->
    (forall i, c_bits (t i) <= 15) ->
    br_bits b <= 39 ->
    inf_fetch2_go f t lst b = FetchOk h b' -> br_bits b' <= 39.
Proof.
  induction f as [|f IH]; intros t lst b h b' Hl Ht Hb H;
    cbn [inf_fetch2_go] in H; [discriminate|].
  match type of H with
  | context[Z.leb ?a ?bb] => destruct (Z.leb a bb) eqn:E
  end; [now injection H as <- <-|].
  apply Z.leb_gt in E.
  pose proof (Ht (c_val lst
                  + Z.shiftr (br_bits_of (c_bits lst + c_op lst) b)
                      (c_bits lst))) as Hix.
  unfold br_pullbyte in H.
  destruct (Z.eqb (br_have b) 0); [discriminate|].
  apply IH in H; [exact H | exact Hl | exact Ht |].
  cbn [br_bits]. lia.
Qed.

Lemma inf_fetch2_bits39 :
  forall t lst b h b',
    c_bits lst <= 15 ->
    (forall i, c_bits (t i) <= 15) ->
    br_bits b <= 39 ->
    inf_fetch2 t lst b = FetchOk h b' -> br_bits b' <= 39.
Proof. intros t lst b h b'; apply inf_fetch2_go_bits39. Qed.

(** ** [inf_decode]: composition of the two fetches and two drops *)

Lemma dropbits_in : forall n b, br_in (br_dropbits n b) = br_in b.
Proof. reflexivity. Qed.

Lemma dropbits_hold_nonneg : forall n b,
  0 <= br_hold b -> 0 <= br_hold (br_dropbits n b).
Proof.
  intros n b H. cbn [br_dropbits br_hold]. apply Z.shiftr_nonneg. exact H.
Qed.

Lemma inf_decode_env :
  forall sub t rb b h b2 nb,
    (forall i, 0 <= c_bits (t i) <= 15) ->
    0 <= br_hold b -> 0 <= br_bits b -> (forall j, 0 <= br_in b j) ->
    br_bits b <= 39 ->
    inf_decode sub t rb b = DecOk h b2 nb ->
    br_in b2 = br_in b /\ 0 <= br_hold b2 /\ br_bits b2 <= 39.
Proof.
  intros sub t rb b h b2 nb Ht Hh Hb Hin H39 H. unfold inf_decode in H.
  assert (Htu : forall i, c_bits (t i) <= 15)
    by (intros i; exact (proj2 (Ht i))).
  destruct (inf_fetch t rb b) as [h0 b0|b0|] eqn:Ef;
    [|discriminate|discriminate].
  pose proof (inf_fetch_in _ _ _ _ _ Ef) as Fin.
  pose proof (inf_fetch_hold _ _ _ _ _ Hh Hb Hin Ef) as Fh.
  pose proof (inf_fetch_bits39 _ _ _ _ _ Htu H39 Ef) as F39.
  pose proof (inf_fetch_ok_bits _ _ _ _ _ Ef) as Fcov.
  destruct (inf_fetch_go_entry _ _ _ _ _ _ Ef) as (i0 & ->).
  destruct (sub (t i0)).
  - destruct (inf_fetch2 t (t i0) b0) as [h1 b1|b1|] eqn:Ef2;
      [|discriminate|discriminate].
    pose proof (inf_fetch2_in _ _ _ _ _ Ef2) as F2in.
    assert (Hin0 : forall j, 0 <= br_in b0 j)
      by (intros j; rewrite Fin; apply Hin).
    assert (Hb0 : 0 <= br_bits b0)
      by (pose proof (proj1 (Ht i0)); lia).
    pose proof (inf_fetch2_hold _ _ _ _ _ Fh Hb0 Hin0 Ef2) as F2h.
    pose proof (inf_fetch2_bits39 _ _ _ _ _ (Htu i0) Htu F39 Ef2) as F239.
    destruct (inf_fetch2_go_entry _ _ _ _ _ _ Ef2) as (i1 & ->).
    pose proof (proj1 (Ht i0)) as W0. pose proof (proj1 (Ht i1)) as W1.
    injection H as <- <- <-.
    cbn [br_dropbits br_in br_hold br_bits].
    split; [rewrite F2in; exact Fin|].
    split; [do 2 apply Z.shiftr_nonneg; exact F2h|].
    lia.
  - pose proof (proj1 (Ht i0)) as W0.
    injection H as <- <- <-.
    cbn [br_dropbits br_in br_hold br_bits].
    split; [exact Fin|].
    split; [apply Z.shiftr_nonneg; exact Fh|].
    lia.
Qed.

(** ** [cl_step] / [cl_loop] / [ll_go]: the same three clauses *)

Lemma inf_nb_env :
  forall n b b',
    n <= 32 ->
    0 <= br_hold b -> 0 <= br_bits b -> (forall j, 0 <= br_in b j) ->
    br_bits b <= 39 ->
    inf_nb n b = NBOk b' ->
    br_in b' = br_in b /\ 0 <= br_hold b' /\ br_bits b' <= 39.
Proof.
  intros n b b' Hn Hh Hb Hin H39 H.
  split; [exact (inf_nb_in _ _ _ H)|].
  split; [exact (inf_nb_hold _ _ _ Hh Hb Hin H)|].
  exact (inf_nb_bits39 _ _ _ Hn H39 H).
Qed.

Definition br_env (b b' : BR) : Prop :=
  br_in b' = br_in b /\ 0 <= br_hold b' /\ br_bits b' <= 39
  /\ 0 <= br_bits b'.

Lemma cl_step_env :
  forall t nb tot s,
    TblSide t ->
    0 <= br_have (cl_br s) -> 0 <= br_bits (cl_br s) ->
    0 <= br_hold (cl_br s) -> (forall j, 0 <= br_in (cl_br s) j) ->
    br_bits (cl_br s) <= 39 ->
    match cl_step t nb tot s with
    | ClCont s' | ClDone s' | ClBad s' _ =>
        br_env (cl_br s) (cl_br s')
    | ClLeave _ => True
    | ClFuel => False
    end.
Proof.
  intros t nb tot s Htbl Hh Hb Hhold Hin H39. unfold br_env. unfold cl_step.
  assert (Ht2 : forall i, 0 <= c_bits (t i) <= 15)
    by (intros i; exact (proj1 (Htbl i))).
  assert (Htu : forall i, c_bits (t i) <= 15)
    by (intros i; exact (proj2 (Ht2 i))).
  destruct (Z.leb tot (cl_have s)); cbv beta iota.
  { repeat split; try assumption; lia. }
  destruct (inf_fetch t nb (cl_br s)) as [h b|b|] eqn:Ef; cbv beta iota.
  2:{ exact I. }
  2:{ exfalso. exact (inf_fetch_no_fuel _ _ _ Hh Ef). }
  destruct (inf_fetch_go_entry _ _ _ _ _ _ Ef) as (i0 & Hhe).
  assert (Hcb : 0 <= c_bits h <= 15) by (rewrite Hhe; exact (Ht2 i0)).
  pose proof (inf_fetch_ok_bits _ _ _ _ _ Ef) as Hble.
  pose proof (inf_fetch_in _ _ _ _ _ Ef) as Fin.
  pose proof (inf_fetch_hold _ _ _ _ _ Hhold Hb Hin Ef) as Fh.
  pose proof (inf_fetch_bits39 _ _ _ _ _ Htu H39 Ef) as F39.
  destruct (Z.ltb (c_val h) 16) eqn:Ev16.
  { cbn [cl_br cl_lens cl_have].
    rewrite dropbits_in, dropbits_bits.
    split; [exact Fin|].
    split; [apply dropbits_hold_nonneg; exact Fh|].
    split; lia. }
  destruct (inf_nb (if Z.eqb (c_val h) 16 then c_bits h + 2
                    else if Z.eqb (c_val h) 17 then c_bits h + 3
                    else c_bits h + 7) b) as [b'|b'] eqn:Enb; [|exact I].
  assert (Hneed : (if Z.eqb (c_val h) 16 then c_bits h + 2
                   else if Z.eqb (c_val h) 17 then c_bits h + 3
                   else c_bits h + 7) <= 32)
    by (destruct (Z.eqb (c_val h) 16); destruct (Z.eqb (c_val h) 17); lia).
  assert (Hinb : forall j, 0 <= br_in b j)
    by (intros j; rewrite Fin; apply Hin).
  destruct (inf_nb_env _ _ _ Hneed Fh ltac:(lia) Hinb F39 Enb)
    as (Nin & Nh & N39).
  pose proof (inf_nb_ok _ _ _ Enb) as Nok.
  cbv zeta.
  destruct (Z.eqb (c_val h) 16) eqn:E16v; cbv beta iota.
  { destruct (Z.eqb (cl_have s) 0); cbv beta iota.
    { cbn [cl_br cl_lens cl_have].
      rewrite dropbits_in, dropbits_bits.
      repeat split; try lia.
      - rewrite Nin. exact Fin.
      - apply dropbits_hold_nonneg. exact Nh. }
    destruct (Z.ltb tot (cl_have s
                + (3 + br_bits_of 2 (br_dropbits (c_bits h) b'))));
      cbv beta iota;
      cbn [cl_br cl_lens cl_have];
      rewrite !dropbits_in, !dropbits_bits;
      (repeat split; try lia);
      [ rewrite Nin; exact Fin
      | do 2 apply dropbits_hold_nonneg; exact Nh
      | rewrite Nin; exact Fin
      | do 2 apply dropbits_hold_nonneg; exact Nh ]. }
  destruct (Z.eqb (c_val h) 17) eqn:E17v; cbv beta iota.
  { destruct (Z.ltb tot (cl_have s
                + (3 + br_bits_of 3 (br_dropbits (c_bits h) b'))));
      cbv beta iota;
      cbn [cl_br cl_lens cl_have];
      rewrite !dropbits_in, !dropbits_bits;
      (repeat split; try lia);
      [ rewrite Nin; exact Fin
      | do 2 apply dropbits_hold_nonneg; exact Nh
      | rewrite Nin; exact Fin
      | do 2 apply dropbits_hold_nonneg; exact Nh ]. }
  destruct (Z.ltb tot (cl_have s
              + (11 + br_bits_of 7 (br_dropbits (c_bits h) b'))));
    cbv beta iota;
    cbn [cl_br cl_lens cl_have];
    rewrite !dropbits_in, !dropbits_bits;
    (repeat split; try lia);
    [ rewrite Nin; exact Fin
    | do 2 apply dropbits_hold_nonneg; exact Nh
    | rewrite Nin; exact Fin
    | do 2 apply dropbits_hold_nonneg; exact Nh ].
Qed.

Lemma br_env_trans : forall b0 b1 b2,
  br_env b0 b1 -> br_env b1 b2 -> br_env b0 b2.
Proof.
  intros b0 b1 b2 (I1 & H1 & B1 & N1) (I2 & H2 & B2 & N2).
  split; [rewrite I2; exact I1|]. split; [exact H2|].
  split; [exact B2 | exact N2].
Qed.

Lemma cl_loop_env :
  forall m t nb tot s r,
    TblSide t ->
    0 <= br_have (cl_br s) -> 0 <= br_bits (cl_br s) ->
    0 <= br_hold (cl_br s) -> (forall j, 0 <= br_in (cl_br s) j) ->
    br_bits (cl_br s) <= 39 ->
    lens_ok (cl_lens s) ->
    cl_loop m t nb tot s = Some r ->
    match r with
    | ClDone s' | ClBad s' _ => br_env (cl_br s) (cl_br s')
    | _ => True
    end.
Proof.
  induction m as [|m IH]; intros t nb tot s r Htbl Hh Hb Hhold Hin H39 Hlens H;
    [cbn [cl_loop] in H; discriminate|].
  rewrite cl_loop_S in H.
  pose proof (cl_step_env t nb tot s Htbl Hh Hb Hhold Hin H39) as HE.
  pose proof (cl_step_walk t nb tot s Htbl Hh Hb Hlens) as HW.
  destruct (cl_step t nb tot s) as [s1|s1|s1 m1|s1|] eqn:ES.
  - destruct HE as (E1 & E2 & E3 & E4).
    destruct HW as (W1 & W2 & W3 & W4).
    assert (Hin1 : forall j, 0 <= br_in (cl_br s1) j)
      by (intros j; rewrite E1; apply Hin).
    pose proof (IH t nb tot s1 r Htbl W2 W3 E2 Hin1 E3 W4 H) as HR.
    destruct r as [s'|s'|s' m2|s'|]; try exact HR.
    + refine (br_env_trans _ _ _ _ HR).
      split; [exact E1|]. split; [exact E2|]. split; [exact E3 | exact E4].
    + refine (br_env_trans _ _ _ _ HR).
      split; [exact E1|]. split; [exact E2|]. split; [exact E3 | exact E4].
  - injection H as H; subst r. cbv beta iota. exact HE.
  - injection H as H; subst r. cbv beta iota. exact HE.
  - injection H as H; subst r. cbv beta iota. exact I.
  - contradiction HE.
Qed.

Lemma ll_go_env :
  forall f ncode have lens b,
    0 <= br_have b -> 0 <= br_bits b -> 0 <= br_hold b ->
    (forall j, 0 <= br_in b j) -> br_bits b <= 39 ->
    match ll_go f ncode have lens b with
    | LlOk _ _ b' => br_env b b'
    | LlLeave _ _ _ => True
    end.
Proof.
  induction f as [|f IH]; intros ncode have lens b Hh Hb Hhold Hin H39;
    cbn [ll_go].
  - repeat split; try assumption; lia.
  - destruct (Z.ltb have ncode); cbv beta iota;
      [|repeat split; try assumption; lia].
    destruct (inf_nb 3 b) as [b'|b'] eqn:Enb; cbv beta iota; [|exact I].
    destruct (inf_nb_env 3 b b' ltac:(lia) Hhold Hb Hin H39 Enb)
      as (Nin & Nh & N39).
    pose proof (inf_nb_ok _ _ _ Enb) as N3.
    pose proof (inf_nb_bud _ _ _ Enb) as (NB & NBmono & NHave).
    specialize (NHave Hh).
    assert (Hin' : forall j, 0 <= br_in (br_dropbits 3 b') j)
      by (intros j; rewrite dropbits_in, Nin; apply Hin).
    pose proof (IH ncode (have + 1)
                  (zset lens (inf_order have) (br_bits_of 3 b'))
                  (br_dropbits 3 b')
                  ltac:(rewrite dropbits_have; lia)
                  ltac:(rewrite dropbits_bits; lia)
                  ltac:(apply dropbits_hold_nonneg; exact Nh)
                  Hin'
                  ltac:(rewrite dropbits_bits; lia)) as HR.
    destruct (ll_go f ncode (have + 1)
                (zset lens (inf_order have) (br_bits_of 3 b'))
                (br_dropbits 3 b')) as [hv ls b2|hv ls b2]; [|exact I].
    refine (br_env_trans _ _ _ _ HR).
    unfold br_env. rewrite dropbits_in, dropbits_bits.
    split; [exact Nin|].
    split; [apply dropbits_hold_nonneg; exact Nh|].
    split; lia.
Qed.


Definition br_hc (b : BR) : Prop :=
  0 <= br_bits b /\ br_hold b < 2 ^ br_bits b.

(** The ONE spelling bridge to [ZBitsIn.br_wf]'s row 2 (ZBitsIn.v:93),
    which spells the same fact as [br_hold b < Z.shiftl 1 (br_bits b)]. *)
Lemma holdclean_shiftl :
  forall b, br_hold b < 2 ^ br_bits b <-> br_hold b < Z.shiftl 1 (br_bits b).
Proof. intros b. rewrite Z.shiftl_1_l. reflexivity. Qed.

Lemma br_wf_hc : forall b, br_wf b -> br_hc b.
Proof.
  intros b (Hbits & Hhold & _ & _). split; [lia|].
  apply holdclean_shiftl. exact (proj2 Hhold).
Qed.

Lemma hc_of : forall b, br_hc b -> br_hold b < 2 ^ br_bits b.
Proof. intros b [_ H]. exact H. Qed.

Lemma hc_of_core : forall q, ReachCore q -> br_hc (q_br q).
Proof.
  intros q HC. split.
  - exact (proj1 (proj2 (rc_pos q HC))).
  - exact (rc_holdclean q HC).
Qed.

Lemma shiftr_lt_pow2 :
  forall h w n, h < 2 ^ w -> 0 <= n <= w -> Z.shiftr h n < 2 ^ (w - n).
Proof.
  intros h w n Hh Hn. rewrite Z.shiftr_div_pow2 by lia.
  apply Z.div_lt_upper_bound; [apply Z.pow_pos_nonneg; lia|].
  rewrite <- Z.pow_add_r by lia. replace (n + (w - n)) with w by lia.
  exact Hh.
Qed.

Lemma land7_range_hc : forall x, 0 <= x -> 0 <= Z.land x 7 <= x.
Proof.
  intros x Hx.
  replace (Z.land x 7) with (x mod 8)
    by (replace 7 with (Z.ones 3) by reflexivity;
        symmetry; apply Z.land_ones; lia).
  pose proof (Z.mod_pos_bound x 8 ltac:(lia)).
  pose proof (Z.div_mod x 8 ltac:(lia)).
  pose proof (Z.div_pos x 8 Hx ltac:(lia)).
  lia.
Qed.

Lemma initbits_hc : forall b, br_hc (br_initbits b).
Proof.
  intros b. split; cbn [br_initbits br_bits br_hold]; [lia | reflexivity].
Qed.

Lemma dropbits_hc :
  forall n b, br_hc b -> 0 <= n <= br_bits b -> br_hc (br_dropbits n b).
Proof.
  intros n b [Hb Hh] Hn. split; cbn [br_dropbits br_bits br_hold].
  - lia.
  - apply shiftr_lt_pow2; [exact Hh | lia].
Qed.

Lemma bytebits_hc : forall b, br_hc b -> br_hc (br_bytebits b).
Proof.
  intros b Hhc. unfold br_bytebits. apply dropbits_hc; [exact Hhc|].
  destruct Hhc as [Hb _]. exact (land7_range_hc (br_bits b) Hb).
Qed.

Lemma pullbyte_hc :
  forall b b', (forall j, 0 <= br_in b j < 256) -> br_hc b ->
    br_pullbyte b = Some b' ->
    br_hc b' /\ (forall j, 0 <= br_in b' j < 256).
Proof.
  intros b b' Hin [Hb Hh] Hp. unfold br_pullbyte in Hp.
  destruct (Z.eqb (br_have b) 0); [discriminate|]. injection Hp as <-.
  unfold br_hc. cbn [br_bits br_hold br_in]. split; [split; [lia|] | exact Hin].
  rewrite Z.shiftl_mul_pow2 by exact Hb. rewrite Z.pow_add_r by lia.
  change (2 ^ 8) with 256.
  pose proof (Z.pow_pos_nonneg 2 (br_bits b) ltac:(lia) Hb) as Hpos.
  pose proof (Hin (br_next b)) as Hbyte.
  assert (Hm : br_in b (br_next b) * 2 ^ br_bits b <= 255 * 2 ^ br_bits b)
    by (apply Z.mul_le_mono_nonneg_r; lia).
  lia.
Qed.

(** ** [inf_nb] *)
Definition nb_br (r : NB) : BR := match r with NBOk b | NBLeave b => b end.

Lemma inf_nb_go_hc :
  forall f n b r, (forall j, 0 <= br_in b j < 256) -> br_hc b ->
    inf_nb_go f n b = r ->
    br_hc (nb_br r) /\ (forall j, 0 <= br_in (nb_br r) j < 256).
Proof.
  induction f as [|f IH]; intros n b r Hin Hhc H; cbn [inf_nb_go] in H.
  - destruct (Z.ltb (br_bits b) n); subst r; exact (conj Hhc Hin).
  - destruct (Z.ltb (br_bits b) n); [|subst r; exact (conj Hhc Hin)].
    destruct (br_pullbyte b) as [b1|] eqn:Ep; [|subst r; exact (conj Hhc Hin)].
    destruct (pullbyte_hc b b1 Hin Hhc Ep) as (H1 & In1).
    exact (IH n b1 r In1 H1 H).
Qed.

Lemma inf_nb_hc :
  forall n b r, (forall j, 0 <= br_in b j < 256) -> br_hc b ->
    inf_nb n b = r -> br_hc (nb_br r).
Proof.
  intros n b r Hin Hhc H. exact (proj1 (inf_nb_go_hc _ _ _ _ Hin Hhc H)).
Qed.

(** ** [inf_fetch] / [inf_fetch2] *)
Definition fetch_br (r : Fetch) : option BR :=
  match r with FetchOk _ b | FetchLeave b => Some b | FetchFuel => None end.

Lemma inf_fetch_go_hc :
  forall f t nb b r, (forall j, 0 <= br_in b j < 256) -> br_hc b ->
    inf_fetch_go f t nb b = r ->
    forall b', fetch_br r = Some b' ->
    br_hc b' /\ (forall j, 0 <= br_in b' j < 256).
Proof.
  induction f as [|f IH]; intros t nb b r Hin Hhc H b' Hr;
    cbn [inf_fetch_go] in H.
  - subst r. discriminate.
  - destruct (Z.leb (c_bits (t (br_bits_of nb b))) (br_bits b)).
    + subst r. cbn [fetch_br] in Hr. injection Hr as <-. exact (conj Hhc Hin).
    + destruct (br_pullbyte b) as [b1|] eqn:Ep.
      * destruct (pullbyte_hc b b1 Hin Hhc Ep) as (H1 & In1).
        exact (IH t nb b1 r In1 H1 H b' Hr).
      * subst r. cbn [fetch_br] in Hr. injection Hr as <-. exact (conj Hhc Hin).
Qed.

Lemma inf_fetch2_go_hc :
  forall f t lst b r, (forall j, 0 <= br_in b j < 256) -> br_hc b ->
    inf_fetch2_go f t lst b = r ->
    forall b', fetch_br r = Some b' ->
    br_hc b' /\ (forall j, 0 <= br_in b' j < 256).
Proof.
  induction f as [|f IH]; intros t lst b r Hin Hhc H b' Hr;
    cbn [inf_fetch2_go] in H.
  - subst r. discriminate.
  - match type of H with
    | context[Z.leb ?a ?bb] => destruct (Z.leb a bb)
    end.
    + subst r. cbn [fetch_br] in Hr. injection Hr as <-. exact (conj Hhc Hin).
    + destruct (br_pullbyte b) as [b1|] eqn:Ep.
      * destruct (pullbyte_hc b b1 Hin Hhc Ep) as (H1 & In1).
        exact (IH t lst b1 r In1 H1 H b' Hr).
      * subst r. cbn [fetch_br] in Hr. injection Hr as <-. exact (conj Hhc Hin).
Qed.

(** ** [inf_decode] *)
Definition dec_br (r : Dec) : option BR :=
  match r with DecOk _ b _ | DecLeave b => Some b | DecFuel => None end.

Lemma inf_decode_hc :
  forall sub t rb b r,
    (forall i, 0 <= c_bits (t i)) ->
    (forall j, 0 <= br_in b j < 256) -> br_hc b ->
    inf_decode sub t rb b = r ->
    forall b', dec_br r = Some b' -> br_hc b'.
Proof.
  intros sub t rb b r Ht Hin Hhc H b' Hr. unfold inf_decode in H.
  destruct (inf_fetch t rb b) as [h0 b0|b0|] eqn:Ef; cbv beta iota in H.
  - destruct (inf_fetch_go_hc _ _ _ _ _ Hin Hhc Ef b0 eq_refl) as (H0 & In0).
    pose proof (inf_fetch_ok_bits _ _ _ _ _ Ef) as Hle0.
    destruct (inf_fetch_go_entry _ _ _ _ _ _ Ef) as (i0 & Hhe0).
    assert (Hc0 : 0 <= c_bits h0) by (rewrite Hhe0; apply Ht).
    destruct (sub h0); cbv beta iota in H.
    + destruct (inf_fetch2 t h0 b0) as [h1 b1|b1|] eqn:Ef2; cbv beta iota in H.
      * destruct (inf_fetch2_go_hc _ _ _ _ _ In0 H0 Ef2 b1 eq_refl) as (H1 & In1).
        pose proof (inf_fetch2_ok_bits _ _ _ _ _ Ef2) as Hle1.
        destruct (inf_fetch2_go_entry _ _ _ _ _ _ Ef2) as (i1 & Hhe1).
        assert (Hc1 : 0 <= c_bits h1) by (rewrite Hhe1; apply Ht).
        subst r. cbn [dec_br] in Hr. injection Hr as <-.
        apply dropbits_hc; [apply dropbits_hc; [exact H1 | lia] |].
        rewrite dropbits_bits. lia.
      * subst r. cbn [dec_br] in Hr. injection Hr as <-.
        exact (proj1 (inf_fetch2_go_hc _ _ _ _ _ In0 H0 Ef2 b1 eq_refl)).
      * subst r. discriminate.
    + subst r. cbn [dec_br] in Hr. injection Hr as <-.
      apply dropbits_hc; [exact H0 | lia].
  - subst r. cbn [dec_br] in Hr. injection Hr as <-.
    exact (proj1 (inf_fetch_go_hc _ _ _ _ _ Hin Hhc Ef b0 eq_refl)).
  - subst r. discriminate.
Qed.

(** ** [cl_step] / [cl_loop] *)
Definition cl_br_of (r : ClStep) : option BR :=
  match r with
  | ClCont s | ClDone s | ClBad s _ | ClLeave s => Some (cl_br s)
  | ClFuel => None
  end.

Lemma cl_step_hc :
  forall t nb tot s,
    (forall i, 0 <= c_bits (t i)) ->
    (forall j, 0 <= br_in (cl_br s) j < 256) -> br_hc (cl_br s) ->
    forall b', cl_br_of (cl_step t nb tot s) = Some b' ->
    br_hc b' /\ (forall j, 0 <= br_in b' j < 256).
Proof.
  intros t nb tot s Ht Hin Hhc b' Hr. unfold cl_step in Hr.
  destruct (Z.leb tot (cl_have s)); cbv beta iota in Hr.
  { cbn [cl_br_of] in Hr. injection Hr as <-. exact (conj Hhc Hin). }
  destruct (inf_fetch t nb (cl_br s)) as [h b|b|] eqn:Ef; cbv beta iota in Hr;
    [ | cbn [cl_br_of cl_br] in Hr; injection Hr as <-;
        exact (inf_fetch_go_hc _ _ _ _ _ Hin Hhc Ef b eq_refl)
      | discriminate ].
  destruct (inf_fetch_go_hc _ _ _ _ _ Hin Hhc Ef b eq_refl) as (Hb & Inb).
  pose proof (inf_fetch_ok_bits _ _ _ _ _ Ef) as Hle.
  destruct (inf_fetch_go_entry _ _ _ _ _ _ Ef) as (i0 & Hhe).
  assert (Hc0 : 0 <= c_bits h) by (rewrite Hhe; apply Ht).
  destruct (Z.ltb (c_val h) 16); cbv beta iota in Hr.
  { cbn [cl_br_of cl_br] in Hr. injection Hr as <-.
    split; [apply dropbits_hc; [exact Hb | lia] | exact Inb]. }
  cbv zeta in Hr.
  destruct (inf_nb (if Z.eqb (c_val h) 16 then c_bits h + 2
                    else if Z.eqb (c_val h) 17 then c_bits h + 3
                    else c_bits h + 7) b) as [b1|b1] eqn:Enb; cbv beta iota in Hr.
  2:{ cbn [cl_br_of cl_br] in Hr. injection Hr as <-.
      exact (inf_nb_go_hc _ _ _ _ Inb Hb Enb). }
  destruct (inf_nb_go_hc _ _ _ _ Inb Hb Enb) as (H1 & In1).
  cbn [nb_br] in H1, In1.
  pose proof (inf_nb_ok _ _ _ Enb) as Nok.
  assert (Hb2 : br_hc (br_dropbits (c_bits h) b1)).
  { apply dropbits_hc; [exact H1|]. split; [exact Hc0|].
    destruct (Z.eqb (c_val h) 16); [lia|].
    destruct (Z.eqb (c_val h) 17); lia. }
  assert (In2 : forall j, 0 <= br_in (br_dropbits (c_bits h) b1) j < 256)
    by (intros j; rewrite dropbits_in; apply In1).
  destruct (Z.eqb (c_val h) 16) eqn:E16; cbv beta iota in Hr.
  { destruct (Z.eqb (cl_have s) 0); cbv beta iota in Hr.
    { cbn [cl_br_of cl_br] in Hr. injection Hr as <-. exact (conj Hb2 In2). }
    match type of Hr with
    | context[Z.ltb ?a ?bb] => destruct (Z.ltb a bb)
    end; cbv beta iota in Hr; cbn [cl_br_of cl_br] in Hr; injection Hr as <-;
      (split; [apply dropbits_hc; [exact Hb2 | rewrite dropbits_bits; lia]
             | intros j; rewrite dropbits_in; apply In2]). }
  destruct (Z.eqb (c_val h) 17) eqn:E17; cbv beta iota in Hr.
  { match type of Hr with
    | context[Z.ltb ?a ?bb] => destruct (Z.ltb a bb)
    end; cbv beta iota in Hr; cbn [cl_br_of cl_br] in Hr; injection Hr as <-;
      (split; [apply dropbits_hc; [exact Hb2 | rewrite dropbits_bits; lia]
             | intros j; rewrite dropbits_in; apply In2]). }
  match type of Hr with
  | context[Z.ltb ?a ?bb] => destruct (Z.ltb a bb)
  end; cbv beta iota in Hr; cbn [cl_br_of cl_br] in Hr; injection Hr as <-;
    (split; [apply dropbits_hc; [exact Hb2 | rewrite dropbits_bits; lia]
           | intros j; rewrite dropbits_in; apply In2]).
Qed.

Lemma cl_loop_hc :
  forall m t nb tot s r,
    (forall i, 0 <= c_bits (t i)) ->
    (forall j, 0 <= br_in (cl_br s) j < 256) -> br_hc (cl_br s) ->
    cl_loop m t nb tot s = Some r ->
    forall b', cl_br_of r = Some b' -> br_hc b'.
Proof.
  induction m as [|m IH]; intros t nb tot s r Ht Hin Hhc H b' Hr;
    [cbn [cl_loop] in H; discriminate|].
  rewrite cl_loop_S in H.
  destruct (cl_step t nb tot s) as [s1|s1|s1 m1|s1|] eqn:ES.
  - destruct (cl_step_hc t nb tot s Ht Hin Hhc (cl_br s1)) as (H1 & In1);
      [rewrite ES; reflexivity|].
    exact (IH t nb tot s1 r Ht In1 H1 H b' Hr).
  - injection H as H; subst r. cbn [cl_br_of] in Hr. injection Hr as <-.
    exact (proj1 (cl_step_hc t nb tot s Ht Hin Hhc (cl_br s1)
                    ltac:(rewrite ES; reflexivity))).
  - injection H as H; subst r. cbn [cl_br_of] in Hr. injection Hr as <-.
    exact (proj1 (cl_step_hc t nb tot s Ht Hin Hhc (cl_br s1)
                    ltac:(rewrite ES; reflexivity))).
  - injection H as H; subst r. cbn [cl_br_of] in Hr. injection Hr as <-.
    exact (proj1 (cl_step_hc t nb tot s Ht Hin Hhc (cl_br s1)
                    ltac:(rewrite ES; reflexivity))).
  - injection H as H; subst r. discriminate.
Qed.

(** ** [ll_go] *)
Definition ll_br (r : LlRes) : BR :=
  match r with LlOk _ _ b | LlLeave _ _ b => b end.

Lemma ll_go_hc :
  forall f ncode have lens b,
    (forall j, 0 <= br_in b j < 256) -> br_hc b ->
    br_hc (ll_br (ll_go f ncode have lens b)).
Proof.
  induction f as [|f IH]; intros ncode have lens b Hin Hhc; cbn [ll_go].
  - exact Hhc.
  - destruct (Z.ltb have ncode); cbv beta iota; [|exact Hhc].
    destruct (inf_nb 3 b) as [b'|b'] eqn:Enb; cbv beta iota.
    2:{ exact (proj1 (inf_nb_go_hc _ _ _ _ Hin Hhc Enb)). }
    destruct (inf_nb_go_hc _ _ _ _ Hin Hhc Enb) as (H1 & In1).
    cbn [nb_br] in H1, In1.
    pose proof (inf_nb_ok _ _ _ Enb) as N3.
    apply IH; [intros j; rewrite dropbits_in; apply In1
              | apply dropbits_hc; [exact H1 | lia]].
Qed.

(** ** [br_have] monotonicity (pullbyte-only loops never grow [have]) *)

Lemma inf_nb_have_mono :
  forall n b b', inf_nb n b = NBOk b' -> br_have b' <= br_have b.
Proof.
  intros n b b' H. unfold inf_nb in H.
  revert b H. generalize (Z.to_nat n) as f. induction f as [|f IH];
    intros b H; cbn [inf_nb_go] in H.
  - destruct (Z.ltb (br_bits b) n); [discriminate|].
    injection H as <-. lia.
  - destruct (Z.ltb (br_bits b) n); [|injection H as <-; lia].
    unfold br_pullbyte in H.
    destruct (Z.eqb (br_have b) 0); [discriminate|].
    apply IH in H. cbn [br_have] in H. lia.
Qed.

Lemma inf_fetch_go_have_mono :
  forall f t nb b h b',
    inf_fetch_go f t nb b = FetchOk h b' -> br_have b' <= br_have b.
Proof.
  induction f as [|f IH]; intros t nb b h b' H; cbn [inf_fetch_go] in H;
    [discriminate|].
  destruct (Z.leb (c_bits (t (br_bits_of nb b))) (br_bits b));
    [injection H as <- <-; lia|].
  unfold br_pullbyte in H.
  destruct (Z.eqb (br_have b) 0); [discriminate|].
  apply IH in H. cbn [br_have] in H. lia.
Qed.

Lemma inf_fetch_have_mono :
  forall t nb b h b',
    inf_fetch t nb b = FetchOk h b' -> br_have b' <= br_have b.
Proof. intros t nb b h b'; apply inf_fetch_go_have_mono. Qed.

Lemma cl_step_have_mono :
  forall t nb tot s,
    match cl_step t nb tot s with
    | ClCont s' | ClDone s' | ClBad s' _ =>
        br_have (cl_br s') <= br_have (cl_br s)
    | _ => True
    end.
Proof.
  intros t nb tot s. unfold cl_step.
  destruct (Z.leb tot (cl_have s)); cbv beta iota; [lia|].
  destruct (inf_fetch t nb (cl_br s)) as [h b|b|] eqn:Ef; cbv beta iota;
    [|exact I|exact I].
  pose proof (inf_fetch_have_mono _ _ _ _ _ Ef) as Fm.
  destruct (Z.ltb (c_val h) 16).
  { cbn [cl_br]. rewrite dropbits_have. lia. }
  destruct (inf_nb (if Z.eqb (c_val h) 16 then c_bits h + 2
                    else if Z.eqb (c_val h) 17 then c_bits h + 3
                    else c_bits h + 7) b) as [b'|b'] eqn:Enb; [|exact I].
  pose proof (inf_nb_have_mono _ _ _ Enb) as Nm.
  cbv zeta.
  destruct (Z.eqb (c_val h) 16); cbv beta iota.
  { destruct (Z.eqb (cl_have s) 0); cbv beta iota.
    { cbn [cl_br]. rewrite dropbits_have. lia. }
    destruct (Z.ltb tot (cl_have s
                + (3 + br_bits_of 2 (br_dropbits (c_bits h) b'))));
      cbv beta iota; cbn [cl_br]; rewrite !dropbits_have; lia. }
  destruct (Z.eqb (c_val h) 17); cbv beta iota.
  { destruct (Z.ltb tot (cl_have s
                + (3 + br_bits_of 3 (br_dropbits (c_bits h) b'))));
      cbv beta iota; cbn [cl_br]; rewrite !dropbits_have; lia. }
  destruct (Z.ltb tot (cl_have s
              + (11 + br_bits_of 7 (br_dropbits (c_bits h) b'))));
    cbv beta iota; cbn [cl_br]; rewrite !dropbits_have; lia.
Qed.

Lemma cl_loop_have_mono :
  forall m t nb tot s r,
    cl_loop m t nb tot s = Some r ->
    match r with
    | ClDone s' | ClBad s' _ =>
        br_have (cl_br s') <= br_have (cl_br s)
    | _ => True
    end.
Proof.
  induction m as [|m IH]; intros t nb tot s r H;
    [cbn [cl_loop] in H; discriminate|].
  rewrite cl_loop_S in H.
  pose proof (cl_step_have_mono t nb tot s) as HS.
  destruct (cl_step t nb tot s) as [s1|s1|s1 m1|s1|] eqn:ES.
  - pose proof (IH t nb tot s1 r H) as HR.
    destruct r as [s'|s'|s' m2|s'|]; try exact I; lia.
  - injection H as H; subst r. cbv beta iota. exact HS.
  - injection H as H; subst r. cbv beta iota. exact HS.
  - injection H as H; subst r. cbv beta iota. exact I.
  - injection H as H; subst r. cbv beta iota. exact I.
Qed.

Lemma ll_go_have_mono :
  forall f ncode have lens b,
    match ll_go f ncode have lens b with
    | LlOk _ _ b' => br_have b' <= br_have b
    | LlLeave _ _ _ => True
    end.
Proof.
  induction f as [|f IH]; intros ncode have lens b; cbn [ll_go]; [lia|].
  destruct (Z.ltb have ncode); cbv beta iota; [|lia].
  destruct (inf_nb 3 b) as [b'|b'] eqn:Enb; cbv beta iota; [|exact I].
  pose proof (inf_nb_have_mono _ _ _ Enb) as Nm.
  pose proof (IH ncode (have + 1)
                (zset lens (inf_order have) (br_bits_of 3 b'))
                (br_dropbits 3 b')) as HR.
  destruct (ll_go f ncode (have + 1)
              (zset lens (inf_order have) (br_bits_of 3 b'))
              (br_dropbits 3 b')) as [hv ls b2|hv ls b2]; [|exact I].
  rewrite dropbits_have in HR. lia.
Qed.


Lemma cl_step_inbud :
  forall t nb tot s,
    (forall i, 0 <= c_bits (t i)) ->
    match cl_step t nb tot s with
    | ClCont s' | ClDone s' | ClBad s' _ =>
        8 * br_have (cl_br s') + br_bits (cl_br s')
          <= 8 * br_have (cl_br s) + br_bits (cl_br s)
    | _ => True
    end.
Proof.
  intros t nb tot s Hw. unfold cl_step.
  destruct (Z.leb tot (cl_have s)); cbv beta iota; [lia|].
  destruct (inf_fetch t nb (cl_br s)) as [h b|b|] eqn:Ef; cbv beta iota;
    [|exact I|exact I].
  destruct (inf_fetch_go_entry _ _ _ _ _ _ Ef) as (i0 & Hhe).
  assert (Hcb : 0 <= c_bits h) by (rewrite Hhe; exact (Hw i0)).
  apply inf_fetch_bud in Ef as (E0 & _).
  destruct (Z.ltb (c_val h) 16).
  { cbn [cl_br]. rewrite dropbits_have, dropbits_bits. lia. }
  destruct (inf_nb (if Z.eqb (c_val h) 16 then c_bits h + 2
                    else if Z.eqb (c_val h) 17 then c_bits h + 3
                    else c_bits h + 7) b) as [b'|b'] eqn:Enb; [|exact I].
  apply inf_nb_bud in Enb as (E1 & _ & _).
  cbv zeta.
  destruct (Z.eqb (c_val h) 16); cbv beta iota.
  { destruct (Z.eqb (cl_have s) 0); cbv beta iota.
    { cbn [cl_br]. rewrite !dropbits_have, !dropbits_bits. lia. }
    destruct (Z.ltb tot (cl_have s
                + (3 + br_bits_of 2 (br_dropbits (c_bits h) b'))));
      cbv beta iota; cbn [cl_br]; rewrite !dropbits_have, !dropbits_bits;
      lia. }
  destruct (Z.eqb (c_val h) 17); cbv beta iota.
  { destruct (Z.ltb tot (cl_have s
                + (3 + br_bits_of 3 (br_dropbits (c_bits h) b'))));
      cbv beta iota; cbn [cl_br]; rewrite !dropbits_have, !dropbits_bits;
      lia. }
  destruct (Z.ltb tot (cl_have s
              + (11 + br_bits_of 7 (br_dropbits (c_bits h) b'))));
    cbv beta iota; cbn [cl_br]; rewrite !dropbits_have, !dropbits_bits;
    lia.
Qed.

Lemma cl_loop_inbud :
  forall m t nb tot s r,
    (forall i, 0 <= c_bits (t i)) ->
    cl_loop m t nb tot s = Some r ->
    match r with
    | ClDone s' | ClBad s' _ =>
        8 * br_have (cl_br s') + br_bits (cl_br s')
          <= 8 * br_have (cl_br s) + br_bits (cl_br s)
    | _ => True
    end.
Proof.
  induction m as [|m IH]; intros t nb tot s r Hw H;
    [cbn [cl_loop] in H; discriminate|].
  rewrite cl_loop_S in H.
  pose proof (cl_step_inbud t nb tot s Hw) as HS.
  destruct (cl_step t nb tot s) as [s1|s1|s1 m1|s1|] eqn:ES.
  - pose proof (IH t nb tot s1 r Hw H) as HR.
    destruct r as [s'|s'|s' m2|s'|]; try exact I; lia.
  - injection H as H; subst r. cbv beta iota. exact HS.
  - injection H as H; subst r. cbv beta iota. exact HS.
  - injection H as H; subst r. cbv beta iota. exact I.
  - injection H as H; subst r. cbv beta iota. exact I.
Qed.

Lemma ll_go_inbud :
  forall f ncode have lens b,
    match ll_go f ncode have lens b with
    | LlOk _ _ b' =>
        8 * br_have b' + br_bits b' <= 8 * br_have b + br_bits b
    | LlLeave _ _ _ => True
    end.
Proof.
  induction f as [|f IH]; intros ncode have lens b; cbn [ll_go]; [lia|].
  destruct (Z.ltb have ncode); cbv beta iota; [|lia].
  destruct (inf_nb 3 b) as [b'|b'] eqn:Enb; cbv beta iota; [|exact I].
  apply inf_nb_bud in Enb as (E1 & _ & _).
  pose proof (IH ncode (have + 1)
                (zset lens (inf_order have) (br_bits_of 3 b'))
                (br_dropbits 3 b')) as HR.
  destruct (ll_go f ncode (have + 1)
              (zset lens (inf_order have) (br_bits_of 3 b'))
              (br_dropbits 3 b')) as [hv ls b2|hv ls b2]; [|exact I].
  rewrite dropbits_have, dropbits_bits in HR. lia.
Qed.


Lemma ct_lens_ne_codes : CT_LENS = CT_CODES -> False.
Proof. discriminate. Qed.
Lemma ct_dists_ne_codes : CT_DISTS = CT_CODES -> False.
Proof. discriminate. Qed.

Definition inf_order_cover_chk : bool :=
  forallb (fun i => existsb
                      (fun h => Z.eqb (inf_order (Z.of_nat h)) (Z.of_nat i))
                      (seq 0 19))
          (seq 0 19).

Lemma inf_order_cover_chk_true : inf_order_cover_chk = true.
Proof. vm_compute. reflexivity. Qed.

Lemma inf_order_covers :
  forall i, 0 <= i < 19 -> exists h, 0 <= h < 19 /\ inf_order h = i.
Proof.
  intros i Hi.
  pose proof inf_order_cover_chk_true as Hc.
  unfold inf_order_cover_chk in Hc.
  rewrite forallb_forall in Hc.
  specialize (Hc (Z.to_nat i) ltac:(apply in_seq; lia)).
  apply existsb_exists in Hc as (h & Hhin & Hb).
  apply in_seq in Hhin. apply Z.eqb_eq in Hb.
  rewrite Z2Nat.id in Hb by lia.
  exists (Z.of_nat h). split; [lia | exact Hb].
Qed.

Lemma ll_go_le7 :
  forall f ncode have lens b,
    (forall h, 0 <= h < have -> 0 <= lens (inf_order h) <= 7) ->
    match ll_go f ncode have lens b with
    | LlOk hv ls _ =>
        have <= hv
        /\ (forall h, 0 <= h < hv -> 0 <= ls (inf_order h) <= 7)
    | LlLeave _ _ _ => True
    end.
Proof.
  induction f as [|f IH]; intros ncode have lens b Hpre; cbn [ll_go].
  - split; [lia | exact Hpre].
  - destruct (Z.ltb have ncode); cbv beta iota;
      [|split; [lia | exact Hpre]].
    destruct (inf_nb 3 b) as [b'|b'] eqn:Enb; cbv beta iota; [|exact I].
    pose proof (bits_of_range 3 b' ltac:(lia)) as Hb3.
    change (2 ^ 3) with 8 in Hb3.
    pose proof (IH ncode (have + 1)
                  (zset lens (inf_order have) (br_bits_of 3 b'))
                  (br_dropbits 3 b')) as HR.
    lapply HR.
    2:{ intros h Hh. unfold zset.
        destruct (Z.eqb_spec (inf_order h) (inf_order have)) as [E|NE];
          [lia|].
        apply Hpre.
        assert (h <> have) by (intro; subst; congruence).
        lia. }
    clear HR; intros HR.
    destruct (ll_go f ncode (have + 1)
                (zset lens (inf_order have) (br_bits_of 3 b'))
                (br_dropbits 3 b')) as [hv ls b2|hv ls b2]; [|exact I].
    destruct HR as (Hge & Hp). split; [lia | exact Hp].
Qed.

Lemma ll_zero_le7 :
  forall f have lens,
    (forall h, 0 <= h < have -> 0 <= lens (inf_order h) <= 7) ->
    19 - have <= Z.of_nat f ->
    forall h, 0 <= h < 19 ->
      0 <= snd (ll_zero f have lens) (inf_order h) <= 7.
Proof.
  induction f as [|f IH]; intros have lens Hpre Hf h Hh;
    cbn [ll_zero snd].
  - apply Hpre. cbn [Z.of_nat] in Hf. lia.
  - destruct (Z.ltb_spec have 19) as [Hlt|Hge]; cbv beta iota.
    + apply IH; [| lia | exact Hh].
      intros h' Hh'. unfold zset.
      destruct (Z.eqb_spec (inf_order h') (inf_order have)) as [E|NE];
        [lia|].
      apply Hpre.
      assert (h' <> have) by (intro; subst; congruence).
      lia.
    + cbn [snd]. apply Hpre. lia.
Qed.


(** The two accepted builds of one CODELENS trip, as data + equations.
    [db_cs] is the codes array BEFORE the builds; the LENS build lands at
    offset 0, the DISTS build at [o_used] of the first. *)
Record DynBuild : Type := mkDynBuild {
  db_cs    : ztbl;
  db_lens  : zarr;
  db_nlen  : Z;
  db_ndist : Z;
  db_o1    : ItOut;
  db_o2    : ItOut
}.

Definition db_ok (d : DynBuild) : Prop :=
  amb_ok (db_cs d)
  /\ it_wf CT_LENS (db_lens d) (db_nlen d) 9
  /\ it_model CT_LENS (db_lens d) (db_nlen d) 9
       (fun i => db_cs d (0 + i)) = Some (db_o1 d)
  /\ o_ret (db_o1 d) = 0
  /\ it_wf CT_DISTS (fun i => db_lens d (i + db_nlen d)) (db_ndist d) 6
  /\ it_model CT_DISTS (fun i => db_lens d (i + db_nlen d)) (db_ndist d) 6
       (fun i => codes_wb (db_cs d) 0 (o_tbl (db_o1 d))
                   ((0 + o_used (db_o1 d)) + i)) = Some (db_o2 d)
  /\ o_ret (db_o2 d) = 0.

(** The state shape CODELENS installs from an accepted pair. *)
Definition db_installed (d : DynBuild) (q' : InfSt) : Prop :=
  t_lencode (s_tab (q_st q')) = TRcodes 0
  /\ t_lenbits (s_tab (q_st q')) = o_bits (db_o1 d)
  /\ t_distcode (s_tab (q_st q')) = TRcodes (0 + o_used (db_o1 d))
  /\ t_distbits (s_tab (q_st q')) = o_bits (db_o2 d)
  /\ t_codes (s_tab (q_st q'))
     = codes_wb (codes_wb (db_cs d) 0 (o_tbl (db_o1 d)))
         (0 + o_used (db_o1 d)) (o_tbl (db_o2 d)).

(** THE residual record. *)
Record DynTblOk : Prop := mkDynTblOk {
  dyn_codes_tblside :
    forall lens codes root0 cs o,
      amb_ok cs ->
      it_wf CT_CODES lens codes root0 ->
      it_model CT_CODES lens codes root0 (fun i => cs (0 + i)) = Some o ->
      o_ret o = 0 ->
      TblSide (fun i => codes_wb cs 0 (o_tbl o) (0 + i));
  (* amb_ok preservation through ONE build (any ctype, offset k): the
     written region by entry-shape provenance, the rest by [amb_ok cs]
     and the o_tbl/t0 frame fact of the fill.  NO acceptance premise
     (pres repair 2026-08-19): CODELENS/LENLENS install [codes_wb]
     BEFORE testing the build's return, so the qbad successors of
     REJECTED builds consume this too. *)
  dyn_amb_wb :
    forall ty lens codes root0 cs k o,
      amb_ok cs ->
      it_wf ty lens codes root0 ->
      (ty = CT_CODES -> forall i, 0 <= i < codes -> lens i <= root0) ->
      it_model ty lens codes root0 (fun i => cs (k + i)) = Some o ->
      amb_ok (codes_wb cs k (o_tbl o));
  dyn_wf_tbl :
    forall d q', db_ok d -> db_installed d q' -> if_wf_tbl (len_args q');
  dyn_lcside :
    forall d q', db_ok d -> db_installed d q' ->
      LcSide (tbl_of (q_st q') (t_lencode (s_tab (q_st q'))));
  dyn_tblside_d :
    forall d q', db_ok d -> db_installed d q' ->
      TblSide (tbl_of (q_st q') (t_distcode (s_tab (q_st q'))));
  dyn_two_l :
    forall d q', db_ok d -> db_installed d q' ->
      lcode_two_level (if_ctx (len_args q'));
  dyn_two_d :
    forall d q', db_ok d -> db_installed d q' ->
      dcode_two_level (if_ctx (len_args q'));
  dyn_lenbits : forall d, db_ok d -> 1 <= o_bits (db_o1 d) <= 15;
  dyn_distbits : forall d, db_ok d -> 1 <= o_bits (db_o2 d) <= 15;
  dyn_root_opshape :
    forall d q', db_ok d -> db_installed d q' ->
      lcode_root_opshape (tbl_of (q_st q') (t_lencode (s_tab (q_st q'))))
        (t_lenbits (s_tab (q_st q')))
}.

(** [if_wf_tbl]'s bundled package IS the length bound. *)
Lemma wf_tbl_len_bounded :
  forall a, if_wf_tbl a -> lcode_len_bounded (if_ctx a).
Proof.
  intros a ((n & Hup & Hir & _ & _) & _).
  exists n. split; [exact Hup | exact Hir].
Qed.

(** The unconditional core the knot threads (a projection of [ReachCore]
    that the constructed tail states can carry). *)
Definition CoreFacts (q : InfSt) : Prop :=
  q_pos q
  /\ br_bits (q_br q) <= 39
  /\ (forall j, 0 <= br_in (q_br q) j < 256)
  /\ (forall j, 0 <= w_win (s_win (q_st q)) j < 256)
  /\ 0 <= w_wnext (s_win (q_st q)) <= w_wsize (s_win (q_st q))
  /\ 0 <= w_whave (s_win (q_st q)) <= w_wsize (s_win (q_st q))
  /\ t_sane (s_tab (q_st q)) = 1
  /\ 8 * br_have (q_br q) + br_bits (q_br q) <= 34359738320
  /\ o_left (q_ob q) <= 4294967295
  /\ 0 <= br_hold (q_br q)
  /\ amb_ok (t_codes (s_tab (q_st q))).

Lemma core_of_reach : forall q, ReachCore q -> CoreFacts q.
Proof.
  intros q [Hpos Hbits Hbytes Hhold Hwin Hwnext Hwhave Hsane Hlen0 Hh24
            Hl24 Hlens Hbh Hbn Hbd Hamb].
  split; [exact Hpos|]. split; [exact Hbits|]. split; [exact Hbytes|].
  split; [exact Hwin|]. split; [exact Hwnext|]. split; [exact Hwhave|].
  split; [exact Hsane|]. split; [exact Hh24|]. split; [exact Hl24|].
  split; [exact Hhold|]. exact Hamb.
Qed.

(** The discharged bottom of the chain: LEN_ from the threaded facts. *)
Lemma tail_LEN_ok :
  forall q', q_mode q' = M_LEN_ -> CoreFacts q' -> LenTblSide q' ->
    arm_ok q' (inf_LEN_ q').
Proof.
  intros q' Hm (Hpos & Hbits & Hbytes & Hwin & Hwnext & Hwhave & Hsane
                & Hh24 & Hl24 & Hhold & Hamb) HL.
  destruct HL as (Htbl & Hlcs & Htds & Hlt & Hdt & Hlbnd & Hlb & Hdb & Hroot0).
  apply arm_LEN_; try assumption.
  2:{ exact (proj1 Hwnext). }
  - intros Hgate.
    apply andb_prop in Hgate as [G1 G2].
    apply Z.leb_le in G1. apply Z.leb_le in G2.
    pose proof Hpos as (Hh & Hb & Hl).
    assert (Hb40 : 0 <= a_bits (len_args q') <= 40)
      by (cbn [len_args a_bits]; lia).
    split.
    { split; [exact G1|]. split; [exact G2|].
      split; [exact Hb40|].
      split; [exact Hlb|]. split; [exact Hdb|].
      split; [exact Hsane|].
      split; [exact Hwhave|]. split; [exact Hwnext|].
      split; [exact Hbytes|]. split; [exact Hwin|].
      split; [exact Hlt|]. split; [exact Hdt|]. exact Hlbnd. }
    split; [exact Htbl|].
    split; [lia | exact Hl24].
Qed.

(** [bsimp] plus the table/build projections the tail states read. *)
Ltac ksimp :=
  bsimp;
  cbn [t_sane t_lencode t_lenbits t_distcode t_distbits t_codes t_next
       b_lens b_have b_nlen b_ndist].

Section Knot.

Variable Hdyn : DynTblOk.

(** [inf_CODELENS] with the LEN_ tail DISCHARGED: where
    [arm_CODELENS] carries the tail as a quantified premise (the coverage
    ledger), this one hands the constructed state to
    [tail_LEN_ok], with the table bundle produced by [Hdyn] at the
    [DynBuild] the arm itself just accepted. *)
Lemma reach_CODELENS :
  forall c q,
    q_mode q = M_CODELENS ->
    CoreFacts q ->
    lens_ok (b_lens (s_bld (q_st q))) ->
    0 <= b_have (s_bld (q_st q)) ->
    0 < b_nlen (s_bld (q_st q)) <= 288 ->
    0 < b_ndist (s_bld (q_st q)) <= 32 ->
    TblSide (tbl_of (q_st q) (t_lencode (s_tab (q_st q)))) ->
    arm_ok q (inf_CODELENS c q).
Proof.
  intros c q Hm Hcore Hlens Hhave Hnlen Hndist Htl.
  pose proof Hcore as (Hp & H39 & Hbytes & Hwinb & Hwnext & Hwhave & Hsane
                       & Hh24 & Hl24 & Hhold & Hamb).
  pose proof Hp as (Hh & Hb & Hl).
  assert (Hnlen0 : 0 <= b_nlen (s_bld (q_st q))) by lia.
  assert (Hndist0 : 0 <= b_ndist (s_bld (q_st q))) by lia.
  unfold inf_CODELENS. cbv zeta beta.
  destruct (cl_loop_at_codelens_fuel
              (tbl_of (q_st q) (t_lencode (s_tab (q_st q))))
              (t_lenbits (s_tab (q_st q)))
              (b_nlen (s_bld (q_st q)) + b_ndist (s_bld (q_st q)))
              {| cl_have := b_have (s_bld (q_st q));
                 cl_lens := b_lens (s_bld (q_st q));
                 cl_br := q_br q |}
              ltac:(cbn [cl_br]; lia) ltac:(cbn [cl_have]; lia))
    as (r & Hr & Hexit).
  rewrite Hr. cbv beta iota.
  pose proof (cl_loop_walk
                (S (Z.to_nat (b_nlen (s_bld (q_st q))
                              + b_ndist (s_bld (q_st q)))))
                (tbl_of (q_st q) (t_lencode (s_tab (q_st q))))
                (t_lenbits (s_tab (q_st q)))
                (b_nlen (s_bld (q_st q)) + b_ndist (s_bld (q_st q)))
                {| cl_have := b_have (s_bld (q_st q));
                   cl_lens := b_lens (s_bld (q_st q));
                   cl_br := q_br q |} r Htl Hh Hb Hlens Hr) as HW.
  cbn [cl_br cl_lens cl_have] in HW.
  pose proof (cl_loop_env
                (S (Z.to_nat (b_nlen (s_bld (q_st q))
                              + b_ndist (s_bld (q_st q)))))
                (tbl_of (q_st q) (t_lencode (s_tab (q_st q))))
                (t_lenbits (s_tab (q_st q)))
                (b_nlen (s_bld (q_st q)) + b_ndist (s_bld (q_st q)))
                {| cl_have := b_have (s_bld (q_st q));
                   cl_lens := b_lens (s_bld (q_st q));
                   cl_br := q_br q |} r Htl Hh Hb Hhold
                (fun j => proj1 (Hbytes j)) H39 Hlens Hr) as HE.
  cbn [cl_br cl_lens cl_have] in HE.
  pose proof (cl_loop_have_mono
                (S (Z.to_nat (b_nlen (s_bld (q_st q))
                              + b_ndist (s_bld (q_st q)))))
                (tbl_of (q_st q) (t_lencode (s_tab (q_st q))))
                (t_lenbits (s_tab (q_st q)))
                (b_nlen (s_bld (q_st q)) + b_ndist (s_bld (q_st q)))
                {| cl_have := b_have (s_bld (q_st q));
                   cl_lens := b_lens (s_bld (q_st q));
                   cl_br := q_br q |} r Hr) as HM.
  cbn [cl_br cl_lens cl_have] in HM.
  pose proof (cl_loop_inbud
                (S (Z.to_nat (b_nlen (s_bld (q_st q))
                              + b_ndist (s_bld (q_st q)))))
                (tbl_of (q_st q) (t_lencode (s_tab (q_st q))))
                (t_lenbits (s_tab (q_st q)))
                (b_nlen (s_bld (q_st q)) + b_ndist (s_bld (q_st q)))
                {| cl_have := b_have (s_bld (q_st q));
                   cl_lens := b_lens (s_bld (q_st q));
                   cl_br := q_br q |} r
                (fun i => proj1 (proj1 (Htl i))) Hr) as HBgt.
  cbn [cl_br cl_lens cl_have] in HBgt.
  destruct r as [s1|s1|s1 m1|s1|]; cbn [cl_exit] in Hexit;
    try contradiction; [| |exact I].
  - (* ClDone: the two builds, then the DISCHARGED LEN_ tail *)
    destruct HW as (W1 & W2 & W3 & W4).
    destruct HE as (Ein & Ehold & E39 & E0b).
    cbv beta iota in HM.
    destruct (Z.eqb (cl_lens s1 256) 0).
    { cbn [arm_ok]. split.
      - unfold q_pos. bsimp. repeat split; lia.
      - apply rank2_lt' with (m := M_CODELENS) (m' := M_BAD);
          [exact Hm | bsimp; reflexivity | apply q_pos_bud, Hp |].
        cbn [inf_mrank]. unfold inf_budget. bsimp. lia. }
    unfold inf_table.
    assert (HLB1 : GtItTotal.LensBounded (cl_lens s1) (b_nlen (s_bld (q_st q))))
      by (intros i _; apply W4).
    match goal with
    | |- context [it_model CT_LENS ?l ?cs ?rt ?t0] =>
        remember (it_model CT_LENS l cs rt t0) as R1 eqn:EI1
    end.
    destruct R1 as [o1|].
    2:{ exfalso.
        exact (it_model_total _ _ _ _ _ Hnlen0 HLB1 (eq_sym EI1)). }
    cbv beta iota zeta.
    destruct (negb (Z.eqb (o_ret o1) 0)) eqn:Er1.
    { cbn [arm_ok]. split.
      - unfold q_pos. bsimp. repeat split; lia.
      - apply rank2_lt' with (m := M_CODELENS) (m' := M_BAD);
          [exact Hm | bsimp; reflexivity | apply q_pos_bud, Hp |].
        cbn [inf_mrank]. unfold inf_budget. bsimp. lia. }
    apply Bool.negb_false_iff in Er1. apply Z.eqb_eq in Er1.
    assert (HLB2 : GtItTotal.LensBounded
                     (fun i => cl_lens s1 (i + b_nlen (s_bld (q_st q))))
                     (b_ndist (s_bld (q_st q))))
      by (intros i _; cbv beta; apply W4).
    match goal with
    | |- context [it_model CT_DISTS ?l ?cs ?rt ?t0] =>
        remember (it_model CT_DISTS l cs rt t0) as R2 eqn:EI2
    end.
    destruct R2 as [o2|].
    2:{ exfalso.
        exact (it_model_total _ _ _ _ _ Hndist0 HLB2 (eq_sym EI2)). }
    cbv beta iota zeta.
    destruct (negb (Z.eqb (o_ret o2) 0)) eqn:Er2.
    { cbn [arm_ok]. split.
      - unfold q_pos. bsimp. repeat split; lia.
      - apply rank2_lt' with (m := M_CODELENS) (m' := M_BAD);
          [exact Hm | bsimp; reflexivity | apply q_pos_bud, Hp |].
        cbn [inf_mrank]. unfold inf_budget. bsimp. lia. }
    apply Bool.negb_false_iff in Er2. apply Z.eqb_eq in Er2.
    destruct (Z.eqb (n_flush c) Z_TREES); [exact I|].
    (* The accepted build, named *)
    assert (HWF1 : it_wf CT_LENS (cl_lens s1) (b_nlen (s_bld (q_st q))) 9).
    { split; [lia|]. split; [intros i _; apply W4|].
      split; [unfold MAXBITS; lia|].
      right; left; split; [reflexivity | lia]. }
    assert (HWF2 : it_wf CT_DISTS
                     (fun i => cl_lens s1 (i + b_nlen (s_bld (q_st q))))
                     (b_ndist (s_bld (q_st q))) 6).
    { split; [lia|]. split; [intros i _; cbv beta; apply W4|].
      split; [unfold MAXBITS; lia|].
      right; right; split; [reflexivity | lia]. }
    set (d := {| db_cs := t_codes (s_tab (q_st q));
                 db_lens := cl_lens s1;
                 db_nlen := b_nlen (s_bld (q_st q));
                 db_ndist := b_ndist (s_bld (q_st q));
                 db_o1 := o1; db_o2 := o2 |}).
    assert (Hdok : db_ok d).
    { split; [exact Hamb|].
      split; [exact HWF1|].
      split; [exact (eq_sym EI1)|].
      split; [exact Er1|].
      split; [exact HWF2|].
      split; [exact (eq_sym EI2)|].
      exact Er2. }
    match goal with
    | |- arm_ok _ (inf_LEN_ ?qq) =>
        assert (Hinst : db_installed d qq) by (repeat split; reflexivity)
    end.
    eapply (arm_ok_mono _ q).
    2:{ apply tail_LEN_ok.
        - bsimp; reflexivity.
        - (* CoreFacts at the constructed tail *)
          split. { unfold q_pos. ksimp. repeat split; lia. }
          split. { ksimp. lia. }
          split. { intros j. ksimp. rewrite Ein. exact (Hbytes j). }
          split. { intros j. ksimp. exact (Hwinb j). }
          split. { ksimp. lia. }
          split. { ksimp. lia. }
          split. { exact Hsane. }
          split. { ksimp. lia. }
          split. { ksimp. lia. }
          split. { ksimp. exact Ehold. }
          exact (dyn_amb_wb Hdyn CT_DISTS
                   (fun i => cl_lens s1 (i + b_nlen (s_bld (q_st q))))
                   (b_ndist (s_bld (q_st q))) 6
                   (codes_wb (t_codes (s_tab (q_st q))) 0 (o_tbl o1))
                   (0 + o_used o1) o2
                   (dyn_amb_wb Hdyn CT_LENS (cl_lens s1)
                      (b_nlen (s_bld (q_st q))) 9
                      (t_codes (s_tab (q_st q))) 0 o1
                      Hamb HWF1
                      (fun Hty => False_ind _ (ct_lens_ne_codes Hty))
                      (eq_sym EI1))
                   HWF2
                   (fun Hty => False_ind _ (ct_dists_ne_codes Hty))
                   (eq_sym EI2)).
        - (* LenTblSide at the constructed tail, from [Hdyn] at [d] *)
          split. { exact (dyn_wf_tbl Hdyn d _ Hdok Hinst). }
          split. { exact (dyn_lcside Hdyn d _ Hdok Hinst). }
          split. { exact (dyn_tblside_d Hdyn d _ Hdok Hinst). }
          split. { exact (dyn_two_l Hdyn d _ Hdok Hinst). }
          split. { exact (dyn_two_d Hdyn d _ Hdok Hinst). }
          split. { exact (wf_tbl_len_bounded _
                            (dyn_wf_tbl Hdyn d _ Hdok Hinst)). }
          split. { exact (dyn_lenbits Hdyn d Hdok). }
          split. { exact (dyn_distbits Hdyn d Hdok). }
          exact (dyn_root_opshape Hdyn d _ Hdok Hinst). }
    apply rank2_le' with (m := M_CODELENS) (m' := M_LEN_);
      [exact Hm | bsimp; reflexivity |].
    cbn [inf_mrank]. unfold inf_budget. bsimp. lia.
  - (* ClBad -> BAD (ascends, budget non-increasing) *)
    destruct HW as (W1 & W2 & W3 & W4).
    cbn [arm_ok]. split.
    + unfold q_pos. bsimp. repeat split; lia.
    + apply rank2_lt' with (m := M_CODELENS) (m' := M_BAD);
        [exact Hm | bsimp; reflexivity | apply q_pos_bud, Hp |].
      cbn [inf_mrank]. unfold inf_budget. bsimp. lia.
Qed.

(** [inf_LENLENS] with the CODELENS tail discharged: the freshly built
    CODES table's [TblSide] is [dyn_codes_tblside] at the accepted
    [it_model CT_CODES] output; everything else threads. *)
Lemma reach_LENLENS :
  forall c q,
    q_mode q = M_LENLENS ->
    CoreFacts q ->
    lens_ok (b_lens (s_bld (q_st q))) ->
    (forall h, 0 <= h < b_have (s_bld (q_st q)) ->
       0 <= b_lens (s_bld (q_st q)) (inf_order h) <= 7) ->
    0 <= b_have (s_bld (q_st q)) ->
    0 < b_nlen (s_bld (q_st q)) <= 288 ->
    0 < b_ndist (s_bld (q_st q)) <= 32 ->
    arm_ok q (inf_LENLENS c q).
Proof.
  intros c q Hm Hcore Hlens Hpre7 Hbh0 Hnlen Hndist.
  pose proof Hcore as (Hp & H39 & Hbytes & Hwinb & Hwnext & Hwhave & Hsane
                       & Hh24 & Hl24 & Hhold & Hamb).
  pose proof Hp as (Hh & Hb & Hl).
  unfold inf_LENLENS. cbv zeta.
  pose proof (ll_go_walk 19 (b_ncode (s_bld (q_st q)))
                (b_have (s_bld (q_st q))) (b_lens (s_bld (q_st q)))
                (q_br q) Hh Hb Hlens) as HW.
  pose proof (ll_go_env 19 (b_ncode (s_bld (q_st q)))
                (b_have (s_bld (q_st q))) (b_lens (s_bld (q_st q)))
                (q_br q) Hh Hb Hhold (fun j => proj1 (Hbytes j)) H39) as HE.
  pose proof (ll_go_have_mono 19 (b_ncode (s_bld (q_st q)))
                (b_have (s_bld (q_st q))) (b_lens (s_bld (q_st q)))
                (q_br q)) as HM.
  pose proof (ll_go_inbud 19 (b_ncode (s_bld (q_st q)))
                (b_have (s_bld (q_st q))) (b_lens (s_bld (q_st q)))
                (q_br q)) as HBgt.
  pose proof (ll_go_le7 19 (b_ncode (s_bld (q_st q)))
                (b_have (s_bld (q_st q))) (b_lens (s_bld (q_st q)))
                (q_br q) Hpre7) as HL7.
  match goal with
  | |- context [ll_go ?f ?nc ?hv0 ?ls0 ?b0] =>
      remember (ll_go f nc hv0 ls0 b0) as LG eqn:ELG
  end.
  destruct LG as [hv ls b|hv ls b]; [|exact I].
  destruct HW as (W1 & W2 & W3 & W4).
  destruct HE as (Ein & Ehold & E39 & E0b).
  cbv beta iota in HM.
  remember (ll_zero 19 hv ls) as LZ eqn:EZ.
  destruct LZ as [hv1 ls1]. cbv beta iota.
  assert (Hls1 : lens_ok ls1).
  { pose proof (ll_zero_walk 19 hv ls W4) as HZ. rewrite <- EZ in HZ.
    exact HZ. }
  cbv beta iota in HL7. destruct HL7 as (Hhvge & Hp7).
  assert (Hg7 : forall h, 0 <= h < 19 -> 0 <= ls1 (inf_order h) <= 7).
  { intros h Hh19.
    pose proof (ll_zero_le7 19 hv ls Hp7
                  ltac:(cbn [Z.of_nat]; lia) h Hh19) as HZ7.
    rewrite <- EZ in HZ7. cbn [snd] in HZ7. exact HZ7. }
  assert (Hguard : CT_CODES = CT_CODES ->
                   forall i, 0 <= i < 19 -> ls1 i <= 7).
  { intros _ i Hi.
    destruct (inf_order_covers i Hi) as (h & Hh19 & E).
    rewrite <- E. exact (proj2 (Hg7 h Hh19)). }
  unfold inf_table.
  assert (HLB : GtItTotal.LensBounded ls1 19) by (intros i _; apply Hls1).
  match goal with
  | |- context [it_model CT_CODES ?l ?cs ?rt ?t0] =>
      remember (it_model CT_CODES l cs rt t0) as R1 eqn:EI1
  end.
  destruct R1 as [o1|].
  2:{ exfalso.
      assert (Hc19 : 0 <= 19) by lia.
      exact (it_model_total _ _ _ _ _ Hc19 HLB (eq_sym EI1)). }
  cbv beta iota zeta.
  destruct (negb (Z.eqb (o_ret o1) 0)) eqn:Er1.
  { cbn [arm_ok]. split.
    - unfold q_pos. bsimp. repeat split; lia.
    - apply rank2_lt' with (m := M_LENLENS) (m' := M_BAD);
        [exact Hm | bsimp; reflexivity | apply q_pos_bud, Hp |].
      cbn [inf_mrank]. unfold inf_budget. bsimp. lia. }
  apply Bool.negb_false_iff in Er1. apply Z.eqb_eq in Er1.
  assert (HWFC : it_wf CT_CODES ls1 19 7).
  { split; [lia|]. split; [intros i _; apply Hls1|].
    split; [unfold MAXBITS; lia|].
    left; split; [reflexivity | lia]. }
  eapply (arm_ok_mono _ q).
  2:{ apply reach_CODELENS.
      - bsimp; reflexivity.
      - (* CoreFacts at the constructed tail *)
        split. { unfold q_pos. ksimp. repeat split; lia. }
        split. { ksimp. lia. }
        split. { intros j. ksimp. rewrite Ein. exact (Hbytes j). }
        split. { intros j. ksimp. exact (Hwinb j). }
        split. { ksimp. lia. }
        split. { ksimp. lia. }
        split. { ksimp. exact Hsane. }
        split. { ksimp. lia. }
        split. { ksimp. lia. }
        split. { ksimp. exact Ehold. }
        ksimp.
        exact (dyn_amb_wb Hdyn CT_CODES ls1 19 7
                 (t_codes (s_tab (q_st q))) 0 o1
                 Hamb HWFC Hguard (eq_sym EI1)).
      - ksimp. exact Hls1.
      - ksimp. lia.
      - ksimp. lia.
      - ksimp. lia.
      - (* TblSide at the freshly built CODES table *)
        exact (dyn_codes_tblside Hdyn ls1 19 7
                 (t_codes (s_tab (q_st q))) o1 Hamb HWFC (eq_sym EI1)
                 Er1). }
  apply rank2_le' with (m := M_LENLENS) (m' := M_CODELENS);
    [exact Hm | bsimp; reflexivity |].
  cbn [inf_mrank]. unfold inf_budget. bsimp. lia.
Qed.

(** [inf_TABLE] with the LENLENS tail discharged.  The b_nlen/b_ndist
    bounds at the tail are CONSTRUCTED here ([bits_of_range 5] on the two
    5-bit reads), not carried — TABLE is where they are born. *)
Lemma reach_TABLE :
  forall c q,
    q_mode q = M_TABLE ->
    CoreFacts q ->
    lens_ok (b_lens (s_bld (q_st q))) ->
    arm_ok q (inf_TABLE c q).
Proof.
  intros c q Hm Hcore Hlens.
  pose proof Hcore as (Hp & H39 & Hbytes & Hwinb & Hwnext & Hwhave & Hsane
                       & Hh24 & Hl24 & Hhold & Hamb).
  pose proof Hp as (Hh & Hb & Hl).
  unfold inf_TABLE.
  destruct (inf_nb 14 (q_br q)) as [b|b] eqn:Enb; [|exact I].
  pose proof (inf_nb_ok _ _ _ Enb) as E14.
  pose proof (inf_nb_env 14 (q_br q) b ltac:(lia) Hhold Hb
                (fun j => proj1 (Hbytes j)) H39 Enb) as (Nin & Nhold & N39).
  pose proof (inf_nb_have_mono _ _ _ Enb) as NM.
  apply inf_nb_bud in Enb as (E1 & E2 & E3). specialize (E3 Hh).
  pose proof (bits_of_range 5 b ltac:(lia)) as B1.
  change (2 ^ 5) with 32 in B1.
  pose proof (bits_of_range 5 (br_dropbits 5 b) ltac:(lia)) as B2.
  change (2 ^ 5) with 32 in B2.
  cbv zeta.
  destruct (Z.ltb 286 (br_bits_of 5 b + 257)
            || Z.ltb 30 (br_bits_of 5 (br_dropbits 5 b) + 1)).
  { cbn [arm_ok]. split.
    - unfold q_pos. bsimp. repeat split; lia.
    - apply rank2_lt' with (m := M_TABLE) (m' := M_BAD);
        [exact Hm | bsimp; reflexivity | apply q_pos_bud, Hp |].
      cbn [inf_mrank]. unfold inf_budget. bsimp. lia. }
  eapply (arm_ok_mono _ q).
  2:{ apply reach_LENLENS.
      - bsimp; reflexivity.
      - (* CoreFacts at the constructed tail *)
        split. { unfold q_pos. bsimp. repeat split; lia. }
        split. { bsimp. lia. }
        split. { intros j. bsimp. rewrite Nin. exact (Hbytes j). }
        split. { intros j. bsimp. exact (Hwinb j). }
        split. { bsimp. lia. }
        split. { bsimp. lia. }
        split. { ksimp. exact Hsane. }
        split. { bsimp. lia. }
        split. { bsimp. lia. }
        split.
        { exact (dropbits_hold_nonneg 4 (br_dropbits 5 (br_dropbits 5 b))
                   (dropbits_hold_nonneg 5 (br_dropbits 5 b)
                      (dropbits_hold_nonneg 5 b Nhold))). }
        ksimp. exact Hamb.
      - ksimp. exact Hlens.
      - ksimp. intros h Hh0. lia.
      - ksimp. lia.
      - ksimp. lia.
      - ksimp. lia. }
  apply rank2_le' with (m := M_TABLE) (m' := M_LENLENS);
    [exact Hm | bsimp; reflexivity |].
  cbn [inf_mrank]. unfold inf_budget. bsimp. lia.
Qed.

(** ** The result: [step_ok] at every reachable state, ONE residual
    ([DynTblOk] — see its header).  The 29 non-TABLE-chain modes route
    through [step_ok_reachable], whose two carried callee obligations are
    vacuous off the chain (congruence on the mode); TABLE / LENLENS /
    CODELENS take the discharged arms above. *)
Theorem step_ok_reach :
  forall c q, ReachSt q -> step_ok c q.
Proof.
  intros c q HR.
  pose proof HR as (Hcore & Hmode).
  pose proof (core_of_reach q Hcore) as HCF.
  pose proof (rc_lens q Hcore) as Hlens.
  pose proof (rc_bhave q Hcore) as Hbh.
  pose proof (rm_bldrng q Hmode) as Hbld.
  pose proof (rm_tblCL q Hmode) as HtblCL.
  pose proof (rm_lens7 q Hmode) as Hl7.
  destruct (q_mode q) eqn:Hm;
    try (apply (step_ok_reachable c q HR);
         [ intros [F|F]; exfalso; congruence
         | intros F; exfalso; congruence ]).
  - (* M_TABLE *)
    unfold step_ok, inf_step. rewrite Hm. cbv beta iota.
    exact (reach_TABLE c q Hm HCF Hlens).
  - (* M_LENLENS *)
    unfold step_ok, inf_step. rewrite Hm. cbv beta iota.
    destruct (Hbld (or_introl eq_refl)) as [Hnl Hnd].
    exact (reach_LENLENS c q Hm HCF Hlens (Hl7 eq_refl) Hbh Hnl Hnd).
  - (* M_CODELENS *)
    unfold step_ok, inf_step. rewrite Hm. cbv beta iota.
    destruct (Hbld (or_intror eq_refl)) as [Hnl Hnd].
    exact (reach_CODELENS c q Hm HCF Hlens Hbh Hnl Hnd (HtblCL eq_refl)).
Qed.

End Knot.


Lemma uback_set_back : forall st v, u_back (s_cur (set_back st v)) = v.
Proof. reflexivity. Qed.
Lemma uback_set_length : forall st v,
  u_back (s_cur (set_length st v)) = u_back (s_cur st).
Proof. reflexivity. Qed.
Lemma uback_set_offset : forall st v,
  u_back (s_cur (set_offset st v)) = u_back (s_cur st).
Proof. reflexivity. Qed.
Lemma uback_set_extra : forall st v,
  u_back (s_cur (set_extra st v)) = u_back (s_cur st).
Proof. reflexivity. Qed.
Lemma uback_set_was : forall st v,
  u_back (s_cur (set_was st v)) = u_back (s_cur st).
Proof. reflexivity. Qed.
Lemma uback_set_mode : forall st m,
  u_back (s_cur (set_mode st m)) = u_back (s_cur st).
Proof. reflexivity. Qed.

(** Reduce a [u_back] read through the cursor setters and the [q_st] wrappers. *)
#[local] Ltac ubk :=
  cbn [q_st qset_st qset_br qset_ob qmode qbad];
  repeat first [ rewrite uback_set_back | rewrite uback_set_length
               | rewrite uback_set_offset | rewrite uback_set_extra
               | rewrite uback_set_was | rewrite uback_set_mode ].

(** The two-level decode adds at most two table entries' [c_bits] to [back]. *)
Lemma inf_decode_nb_le30 :
  forall sub t rb b h b2 nb,
    (forall i, c_bits (t i) <= 15) ->
    inf_decode sub t rb b = DecOk h b2 nb ->
    nb <= 30.
Proof.
  intros sub t rb b h b2 nb Ht H. unfold inf_decode in H.
  destruct (inf_fetch t rb b) as [h0 b0|b0|] eqn:Ef; [|discriminate|discriminate].
  destruct (inf_fetch_go_entry _ _ _ _ _ _ Ef) as (i0 & ->).
  destruct (sub (t i0)).
  - destruct (inf_fetch2 t (t i0) b0) as [h1 b1|b1|] eqn:Ef2;
      [|discriminate|discriminate].
    destruct (inf_fetch2_go_entry _ _ _ _ _ _ Ef2) as (i1 & ->).
    injection H as _ _ Hnb. subst nb.
    pose proof (Ht i0). pose proof (Ht i1). lia.
  - injection H as _ _ Hnb. subst nb. pose proof (Ht i0). lia.
Qed.


(* ===== root fetch and decode lemmas ===== *)
(** Root fetch from an arbitrary bit count. *)
Lemma fetch_root_le : forall t rb b h b', TblPD t rb -> inf_fetch t rb b = FetchOk h b' ->
  (exists i, 0 <= i < 2 ^ rb /\ t i = h) /\ c_bits h <= br_bits b' /\
  (br_bits b' = br_bits b \/ br_bits b' < c_bits h + 8).
Proof.
  intros t rb b h b' Hpd Hf.
  destruct (Z.leb (c_bits (t (br_bits_of rb b))) (br_bits b)) eqn:Hle.
  - unfold inf_fetch in Hf. cbn [inf_fetch_go] in Hf. cbv zeta in Hf. rewrite Hle in Hf.
    injection Hf as Hh Hb. subst h b'.
    split; [exists (br_bits_of rb b); split; [apply (cbt_idx_range t rb Hpd) | reflexivity] |].
    split; [apply Z.leb_le, Hle |]. left; reflexivity.
  - apply Z.leb_gt in Hle.
    assert (Hinv : FInv t rb b) by (unfold FInv; right; lia).
    destruct (fetch_go_lt8 t rb Hpd _ b h b' Hinv Hf) as (Hex & Hlo & Hhi).
    split; [exact Hex |]. split; [exact Hlo |]. right; exact Hhi.
Qed.

(** Second-level fetch from an arbitrary bit count (>= the root entry's width). *)
Lemma fetch2_root_le : forall t rb lst b h b', TblPD t rb -> (exists i, 0 <= i < 2 ^ rb /\ t i = lst) ->
  Z.land (c_op lst) 240 = 0 -> 0 <= c_op lst -> (c_op lst = 0 -> 0 <= c_bits (t (c_val lst))) ->
  c_bits lst <= br_bits b -> inf_fetch2 t lst b = FetchOk h b' ->
  c_bits lst + c_bits h <= br_bits b' /\
  ((br_bits b' = br_bits b /\ 0 <= c_bits h) \/ br_bits b' < c_bits lst + c_bits h + 8).
Proof.
  intros t rb lst b h b' Hpd Hroot H240 Hnn H0 Hcb Hf.
  pose proof (cbt_entry_nonneg t rb lst Hpd Hroot H240 Hnn H0 b) as Hnn1.
  destruct (Z.leb (c_bits lst + c_bits (t (c_val lst + Z.shiftr (br_bits_of (c_bits lst + c_op lst) b) (c_bits lst))))
                  (br_bits b)) eqn:Hle.
  - unfold inf_fetch2 in Hf. cbn [inf_fetch2_go] in Hf. cbv zeta in Hf. rewrite Hle in Hf.
    injection Hf as Hh Hb. subst h b'. apply Z.leb_le in Hle.
    split; [exact Hle |]. left; split; [reflexivity | exact Hnn1].
  - apply Z.leb_gt in Hle.
    assert (Hinv : F2Inv t lst b) by (unfold F2Inv; split; [exact Hcb | right; lia]).
    destruct (fetch2_go_lt8 t rb lst Hpd Hroot H240 Hnn H0 _ b h b' Hinv Hf) as (Hlo & Hhi).
    split; [exact Hlo |]. right; exact Hhi.
Qed.

(** THE decode bound: post <= max (pre - 1) 7, for any entry bit count. *)
Lemma inf_decode_le : forall sub t rb b h b' nb, TblPD t rb -> SubGuardGen sub t rb ->
  inf_decode sub t rb b = DecOk h b' nb -> br_bits b' <= br_bits b - 1 \/ br_bits b' < 8.
Proof.
  intros sub t rb b h b' nb Hpd Hg Hd. unfold inf_decode in Hd.
  destruct (inf_fetch t rb b) as [h0 b0 | b0 |] eqn:Hf; try discriminate.
  destruct (fetch_root_le t rb b h0 b0 Hpd Hf) as ((i & Hi & Hti) & Hlo0 & Hc0).
  assert (Hw0 : 1 <= c_bits h0).
  { destruct Hpd as (_ & _ & Hw & _). specialize (Hw i Hi). rewrite Hti in Hw. lia. }
  destruct (sub h0) eqn:Hs.
  - destruct (inf_fetch2 t h0 b0) as [h1 b1 | b1 |] eqn:Hf2; try discriminate.
    injection Hd as Hh Hb Hn. subst b' nb.
    assert (Hs' : sub (t i) = true) by (rewrite Hti; exact Hs).
    destruct (Hg i Hi Hs') as (H240 & Hnn & H0). rewrite Hti in H240, Hnn, H0.
    destruct (fetch2_root_le t rb h0 b0 h1 b1 Hpd (ex_intro _ i (conj Hi Hti)) H240 Hnn H0 Hlo0 Hf2)
      as (Hlo1 & Hc1).
    rewrite !br_dropbits_bits. lia.
  - injection Hd as Hh Hb Hn. subst b' nb. rewrite br_dropbits_bits. lia.
Qed.

(** The (D') row shape: entry <= 14 gives post <= 13 (so <= 14). *)
Corollary inf_decode_le14 : forall sub t rb b h b' nb, TblPD t rb -> SubGuardGen sub t rb ->
  br_bits b <= 14 -> inf_decode sub t rb b = DecOk h b' nb -> br_bits b' <= 13.
Proof. intros sub t rb b h b' nb Hpd Hg Hb Hd. destruct (inf_decode_le sub t rb b h b' nb Hpd Hg Hd) as [Hx|Hx]; lia. Qed.

Corollary inf_decode_le14_ptr : forall sub t rb b h b' nb, TblPD t rb -> SubGuardPtr sub t rb ->
  br_bits b <= 14 -> inf_decode sub t rb b = DecOk h b' nb -> br_bits b' <= 14.
Proof. intros sub t rb b h b' nb Hpd Hg Hb Hd. pose proof (inf_decode_le14 sub t rb b h b' nb Hpd (subguard_ptr_gen _ _ _ Hg) Hb Hd); lia. Qed.
(** (A) root fetch: the entry is [t (br_bits_of rb bk)] for the reader [bk] of the successful trip *)
Lemma inf_fetch_go_entry_idx :
  forall f t nb b h b', inf_fetch_go f t nb b = FetchOk h b' ->
    exists bk, h = t (br_bits_of nb bk).
Proof.
  induction f as [|f IH]; intros t nb b h b' H; cbn [inf_fetch_go] in H; [discriminate|].
  destruct (Z.leb (c_bits (t (br_bits_of nb b))) (br_bits b)).
  - injection H as <- _. exists b. reflexivity.
  - destruct (br_pullbyte b) as [b1|]; [exact (IH _ _ _ _ _ H) | discriminate].
Qed.

(** (A) sub fetch: the entry is [t (c_val lst + shiftr (br_bits_of (c_bits lst + c_op lst) bk) (c_bits lst))] *)
Lemma inf_fetch2_go_entry_idx :
  forall f t lst b h b', inf_fetch2_go f t lst b = FetchOk h b' ->
    exists bk, h = t (c_val lst + Z.shiftr (br_bits_of (c_bits lst + c_op lst) bk) (c_bits lst)).
Proof.
  induction f as [|f IH]; intros t lst b h b' H; cbn [inf_fetch2_go] in H; [discriminate|].
  match type of H with
  | context[Z.leb ?a ?bb] => destruct (Z.leb a bb)
  end.
  - injection H as <- _. exists b. reflexivity.
  - destruct (br_pullbyte b) as [b1|]; [exact (IH _ _ _ _ _ H) | discriminate].
Qed.

(** the sub index lies inside the pointer's window [0, 2^op) *)
Lemma sub_index_range :
  forall cb op x, 0 <= cb -> 0 <= op -> 0 <= x < 2 ^ (cb + op) ->
    0 <= Z.shiftr x cb < 2 ^ op.
Proof.
  intros cb op x Hcb Hop Hx.
  rewrite Z.shiftr_div_pow2 by exact Hcb.
  assert (Hp : 0 < 2 ^ cb) by (apply Z.pow_pos_nonneg; lia).
  split.
  - apply Z.div_pos; lia.
  - apply Z.div_lt_upper_bound; [exact Hp|].
    rewrite <- Z.pow_add_r by lia. lia.
Qed.

(** (B) a successful dist decode returns a LEAF entry *)
Lemma inf_decode_dist_leaf240 :
  forall t rb b h b2 nb,
    0 <= rb ->
    (forall i, 0 <= c_bits (t i)) ->
    (forall i, 0 <= i < 2 ^ rb -> Z.land (c_op (t i)) 240 = 0 -> 0 < c_op (t i)) ->
    DistSubLeaf t rb ->
    inf_decode sub_dist t rb b = DecOk h b2 nb ->
    Z.land (c_op h) 240 <> 0.
Proof.
  intros t rb b h b2 nb Hrb Hbits Hptr Hds H.
  unfold inf_decode in H.
  destruct (inf_fetch t rb b) as [h0 b0|b0|] eqn:Ef; [|discriminate|discriminate].
  unfold inf_fetch in Ef.
  destruct (inf_fetch_go_entry_idx _ _ _ _ _ _ Ef) as (bk & Eh0).
  destruct (sub_dist h0) eqn:Es; cbv iota zeta in H.
  - (* level 2: h0 is a pointer, h is one of its sub-table entries *)
    destruct (inf_fetch2 t h0 b0) as [h1 b1|b1|] eqn:Ef2; cbv iota zeta in H; [|discriminate|discriminate].
    injection H as <- _ _.
    unfold inf_fetch2 in Ef2.
    destruct (inf_fetch2_go_entry_idx _ _ _ _ _ _ Ef2) as (bk2 & Eh1).
    unfold sub_dist in Es. apply Z.eqb_eq in Es.
    pose proof (bits_of_range rb bk Hrb) as Hi0.
    set (i0 := br_bits_of rb bk) in *.
    rewrite Eh0 in Es.
    pose proof (Hptr i0 Hi0 Es) as Hop.
    pose proof (Hbits i0) as Hcb.
    pose proof (bits_of_range (c_bits (t i0) + c_op (t i0)) bk2 ltac:(lia)) as Hx.
    pose proof (sub_index_range (c_bits (t i0)) (c_op (t i0)) _ Hcb ltac:(lia) Hx) as Hj.
    rewrite Eh1, Eh0.
    exact (Hds i0 Hi0 Es Hop _ Hj).
  - (* root leaf: sub_dist h0 = false is exactly land 240 <> 0 *)
    injection H as <- _ _.
    unfold sub_dist in Es. apply Z.eqb_neq in Es. exact Es.
Qed.

(** (C) the positive value: LeafPosT (rc_leafpos, shifted / distfix) at the decoded entry on the non-BAD branch *)
Lemma dist_val_pos :
  forall t rb b h b2 nb,
    LeafPosT t ->
    (forall i, 0 <= c_bits (t i)) ->
    inf_decode sub_dist t rb b = DecOk h b2 nb ->
    Z.land (c_op h) 240 <> 0 -> Z.land (c_op h) 64 = 0 ->
    1 <= c_val h.
Proof.
  intros t rb b h b2 nb HL Hbits H H240 H64.
  destruct (inf_decode_ok_facts _ _ _ _ _ _ _ Hbits H) as ((i & ->) & _).
  exact (HL i H240 H64).
Qed.

(** the DIST arm's supply, assembled: what pres_DIST hands to pres_DISTEXT's [1 <= u_offset] premise *)
Corollary dist_offset_pos :
  forall t rb b h b2 nb,
    0 <= rb ->
    LeafPosT t ->
    (forall i, 0 <= c_bits (t i)) ->
    (forall i, 0 <= i < 2 ^ rb -> Z.land (c_op (t i)) 240 = 0 -> 0 < c_op (t i)) ->
    DistSubLeaf t rb ->
    inf_decode sub_dist t rb b = DecOk h b2 nb ->
    Z.land (c_op h) 64 = 0 ->
    1 <= c_val h.
Proof.
  intros t rb b h b2 nb Hrb HL Hbits Hptr Hds H H64.
  exact (dist_val_pos t rb b h b2 nb HL Hbits H (inf_decode_dist_leaf240 t rb b h b2 nb Hrb Hbits Hptr Hds H) H64).
Qed.
(* ===== end of transplant ===== *)

(** [op & 0xf0 = 0] clears bits 4 and 6 — a pointer shape is never a leaf shape. *)
Lemma land240_16 : forall op, Z.land op 240 = 0 -> Z.land op 16 = 0.
Proof. intros op H. replace 16 with (Z.land 240 16) by reflexivity. rewrite Z.land_assoc, H. reflexivity. Qed.
Lemma land240_64 : forall op, Z.land op 240 = 0 -> Z.land op 64 = 0.
Proof. intros op H. replace 64 with (Z.land 240 64) by reflexivity. rewrite Z.land_assoc, H. reflexivity. Qed.

(** NEEDBITS(n) from ANY count: no pull keeps the count, a pull ends below n + 8. *)
Lemma inf_nb_go_le : forall f n b b', inf_nb_go f n b = NBOk b' ->
  br_bits b' = br_bits b \/ br_bits b' < n + 8.
Proof.
  induction f as [|f IH]; intros n b b' H; cbn [inf_nb_go] in H.
  - destruct (Z.ltb (br_bits b) n); [discriminate|]. injection H as <-. left; reflexivity.
  - destruct (Z.ltb (br_bits b) n) eqn:Hlt.
    + destruct (br_pullbyte b) as [b1|] eqn:Hp; [|discriminate].
      apply Z.ltb_lt in Hlt.
      destruct (br_pullbyte_step b b1 Hp) as (_ & _ & Hb1 & _).
      destruct (IH n b1 b' H) as [E|E]; right; lia.
    + injection H as <-. left; reflexivity.
Qed.
Lemma inf_nb_ok_le : forall n b b', inf_nb n b = NBOk b' -> br_bits b' = br_bits b \/ br_bits b' < n + 8.
Proof. intros n b b' H. exact (inf_nb_go_le _ _ _ _ H). Qed.

(** TblPD reads a table only at [0, 2^rb) and inside each pointer's window: transport along agreement there. *)
Lemma tblpd_ext : forall t t' rb,
  TblPD t rb ->
  (forall i, 0 <= i < 2 ^ rb -> t' i = t i) ->
  (forall i, 0 <= i < 2 ^ rb -> Z.land (c_op (t i)) 240 = 0 -> c_op (t i) <> 0 ->
     forall j, 0 <= j < 2 ^ c_op (t i) -> t' (c_val (t i) + j) = t (c_val (t i) + j)) ->
  TblPD t' rb.
Proof.
  intros t t' rb (Hrb & Hpd & Hw & Hsub) Hroot Hwin.
  split; [exact Hrb|]. split.
  - intros i j k Hi Hj Hk Hle Hm.
    rewrite (Hroot i Hi) in Hle. rewrite (Hroot i Hi), (Hroot j Hj).
    exact (Hpd i j k Hi Hj Hk Hle Hm).
  - split.
    + intros i Hi. rewrite (Hroot i Hi). exact (Hw i Hi).
    + intros i Hi H240 Hnz. rewrite (Hroot i Hi) in H240, Hnz. rewrite (Hroot i Hi).
      destruct (Hsub i Hi H240 Hnz) as (Hspd & Hsw).
      pose proof (Hwin i Hi H240 Hnz) as Hw'.
      split.
      * intros a b k Ha Hb Hk Hle Hm. cbv beta in Hle |- *.
        rewrite (Hw' a Ha) in Hle. rewrite (Hw' a Ha), (Hw' b Hb).
        exact (Hspd a b k Ha Hb Hk Hle Hm).
      * intros j Hj. cbv beta. rewrite (Hw' j Hj). exact (Hsw j Hj).
Qed.

(** The CODELENS loop keeps [bits <= 14] over a TblPD codes table: root fetch, NEEDBITS(bits + {2,3,7}), drops. *)
Lemma cl_step_bits14 : forall t nb tot s,
  TblPD t nb -> br_bits (cl_br s) <= 14 ->
  match cl_step t nb tot s with
  | ClCont s' | ClDone s' | ClBad s' _ => br_bits (cl_br s') <= 14
  | _ => True
  end.
Proof.
  intros t nb tot s Hpd Hb. unfold cl_step.
  destruct (Z.leb tot (cl_have s)); cbv beta iota; [exact Hb|].
  destruct (inf_fetch t nb (cl_br s)) as [h b|b|] eqn:Ef; cbv beta iota; [|exact I|exact I].
  destruct (fetch_root_le t nb (cl_br s) h b Hpd Ef) as ((i & Hi & Hti) & Hlo & Hc).
  assert (Hw : 1 <= c_bits h).
  { destruct Hpd as (_ & _ & Hw & _). specialize (Hw i Hi). rewrite Hti in Hw. lia. }
  destruct (Z.ltb (c_val h) 16).
  { cbn [cl_br]. rewrite br_dropbits_bits. lia. }
  destruct (inf_nb (if Z.eqb (c_val h) 16 then c_bits h + 2
                    else if Z.eqb (c_val h) 17 then c_bits h + 3
                    else c_bits h + 7) b) as [b'|b'] eqn:Enb; [|exact I].
  apply inf_nb_ok_le in Enb.
  (* the NEEDBITS count is at most c_bits h + 7, whichever repeat code fired *)
  assert (Hneed : (if Z.eqb (c_val h) 16 then c_bits h + 2
                   else if Z.eqb (c_val h) 17 then c_bits h + 3
                   else c_bits h + 7) <= c_bits h + 7)
    by (destruct (Z.eqb (c_val h) 16); [lia|]; destruct (Z.eqb (c_val h) 17); lia).
  assert (Hb' : br_bits b' <= 14 \/ br_bits b' < c_bits h + 15) by lia.
  clear Enb Hneed.
  cbv zeta.
  destruct (Z.eqb (c_val h) 16); cbv beta iota.
  { destruct (Z.eqb (cl_have s) 0); cbv beta iota; [cbn [cl_br]; rewrite br_dropbits_bits; lia|].
    destruct (Z.ltb tot (cl_have s + (3 + br_bits_of 2 (br_dropbits (c_bits h) b'))));
      cbv beta iota; cbn [cl_br]; rewrite !br_dropbits_bits; lia. }
  destruct (Z.eqb (c_val h) 17); cbv beta iota.
  { destruct (Z.ltb tot (cl_have s + (3 + br_bits_of 3 (br_dropbits (c_bits h) b'))));
      cbv beta iota; cbn [cl_br]; rewrite !br_dropbits_bits; lia. }
  destruct (Z.ltb tot (cl_have s + (11 + br_bits_of 7 (br_dropbits (c_bits h) b'))));
    cbv beta iota; cbn [cl_br]; rewrite !br_dropbits_bits; lia.
Qed.

Lemma cl_loop_bits14 : forall m t nb tot s r,
  TblPD t nb -> br_bits (cl_br s) <= 14 ->
  cl_loop m t nb tot s = Some r ->
  match r with
  | ClDone s' | ClBad s' _ => br_bits (cl_br s') <= 14
  | _ => True
  end.
Proof.
  induction m as [|m IH]; intros t nb tot s r Hpd Hb H; [cbn [cl_loop] in H; discriminate|].
  rewrite cl_loop_S in H.
  pose proof (cl_step_bits14 t nb tot s Hpd Hb) as HS.
  destruct (cl_step t nb tot s) as [s1|s1|s1 m1|s1|] eqn:ES.
  - exact (IH t nb tot s1 r Hpd HS H).
  - injection H as H; subst r. exact HS.
  - injection H as H; subst r. exact HS.
  - injection H as H; subst r. exact I.
  - injection H as H; subst r. exact I.
Qed.

Corollary codelens_exit_bits14 : forall m t nb tot s s',
  TblPD t nb -> br_bits (cl_br s) <= 14 -> cl_loop m t nb tot s = Some (ClDone s') -> br_bits (cl_br s') <= 14.
Proof. intros m t nb tot s s' Hpd Hb H. exact (cl_loop_bits14 m t nb tot s (ClDone s') Hpd Hb H). Qed.

(** The LENLENS loop keeps [bits <= 14] (NEEDBITS(3) + DROPBITS(3) per code length). *)
Lemma ll_go_bits14 : forall f ncode have lens b,
  br_bits b <= 14 ->
  match ll_go f ncode have lens b with
  | LlOk _ _ b' => br_bits b' <= 14
  | LlLeave _ _ _ => True
  end.
Proof.
  induction f as [|f IH]; intros ncode have lens b Hb; cbn [ll_go]; [exact Hb|].
  destruct (Z.ltb have ncode); [|exact Hb].
  destruct (inf_nb 3 b) as [b'|b'] eqn:Enb; [|exact I].
  apply inf_nb_ok_le in Enb.
  apply IH. rewrite br_dropbits_bits. lia.
Qed.

(** The installed CODES view (LENLENS: [codes_wb cs 0 (o_tbl o)] read at offset 0) inherits the build's TblPD;
    the window indices are nonnegative by the installed array's own [amb_ok]. *)
Lemma tblpd_codes_wb0 : forall cs o rb,
  TblPD (o_tbl o) rb ->
  amb_ok (codes_wb cs 0 (o_tbl o)) ->
  TblPD (fun i => codes_wb cs 0 (o_tbl o) (0 + i)) rb.
Proof.
  intros cs o rb Hpd Hamb.
  apply (tblpd_ext (o_tbl o) _ rb Hpd).
  - intros i Hi. cbv beta. unfold codes_wb.
    destruct (Z.leb 0 (0 + i)) eqn:E; [replace (0 + i - 0) with i by lia; reflexivity | apply Z.leb_gt in E; lia].
  - intros i Hi H240 Hnz j Hj. cbv beta.
    assert (Hv : 0 <= c_val (o_tbl o i)).
    { destruct (Hamb (0 + i)) as (_ & Hv & _). unfold codes_wb in Hv.
      destruct (Z.leb 0 (0 + i)) eqn:E; cbv beta iota in Hv; [|apply Z.leb_gt in E; lia].
      replace (0 + i - 0) with i in Hv by lia. lia. }
    unfold codes_wb.
    destruct (Z.leb 0 (0 + (c_val (o_tbl o i) + j))) eqn:E;
      [replace (0 + (c_val (o_tbl o i) + j) - 0) with (c_val (o_tbl o i) + j) by lia; reflexivity
      | apply Z.leb_gt in E; lia].
Qed.

(** The two installed dynamic tables (CODELENS's [db_installed] view) carry TblPD: [it_tblpd_wf] on each build, transported
    through [codes_wb] by [it_covers_all]'s RootEntry (pointer windows sit inside the used extent; leaves are never pointers). *)
Lemma tblpd_installed_len : forall d q', db_ok d -> db_installed d q' ->
  TblPD (tbl_of (q_st q') (t_lencode (s_tab (q_st q')))) (t_lenbits (s_tab (q_st q'))).
Proof.
  intros d q' Hok Hin.
  pose proof Hok as (Hamb & Hwf1 & Hm1 & Hr1 & _).
  destruct (ItGSubCover.it_covers_all CT_LENS (db_lens d) (db_nlen d) 9 _ (db_o1 d)
              (or_introl eq_refl) Hwf1 Hm1 Hr1) as (Hcov & Hroot & _).
  pose proof Hwf1 as (Hc0 & Hlens & Hroot0 & Hty).
  assert (Hpd : TblPD (o_tbl (db_o1 d)) (o_bits (db_o1 d))).
  { apply (it_tblpd_wf CT_LENS (db_lens d) (db_nlen d) 9 (fun i => db_cs d (0 + i)) (db_o1 d));
      [lia | | lia | exact Hty | exact Hm1 | exact Hr1].
    intros i Hi. specialize (Hlens i Hi). unfold MAXBITS in Hlens. lia. }
  destruct Hin as (Hlc & Hlb & _ & _ & Hcs).
  rewrite Hlc, Hlb. unfold tbl_of. rewrite Hcs.
  apply (tblpd_ext (o_tbl (db_o1 d)) _ (o_bits (db_o1 d)) Hpd).
  - intros i Hi. cbv beta. unfold codes_wb.
    destruct (Z.leb (0 + o_used (db_o1 d)) (0 + i)) eqn:E1; [apply Z.leb_le in E1; lia|].
    destruct (Z.leb 0 (0 + i)) eqn:E2; [replace (0 + i - 0) with i by lia; reflexivity | apply Z.leb_gt in E2; lia].
  - intros i Hi H240 Hnz j Hj. cbv beta.
    destruct (Hroot i Hi) as [(Hleaf & _) | (_ & Hop & Hv & _ & Hvu)].
    + exfalso. destruct Hleaf as ([H0|[H16|H64]] & _);
        [exact (Hnz H0) | exact (H16 (land240_16 _ H240)) | exact (H64 (land240_64 _ H240))].
    + unfold codes_wb.
      destruct (Z.leb (0 + o_used (db_o1 d)) (0 + (c_val (o_tbl (db_o1 d) i) + j))) eqn:E1; [apply Z.leb_le in E1; lia|].
      destruct (Z.leb 0 (0 + (c_val (o_tbl (db_o1 d) i) + j))) eqn:E2;
        [replace (0 + (c_val (o_tbl (db_o1 d) i) + j) - 0) with (c_val (o_tbl (db_o1 d) i) + j) by lia; reflexivity
        | apply Z.leb_gt in E2; lia].
Qed.

Lemma tblpd_installed_dist : forall d q', db_ok d -> db_installed d q' ->
  TblPD (tbl_of (q_st q') (t_distcode (s_tab (q_st q')))) (t_distbits (s_tab (q_st q'))).
Proof.
  intros d q' Hok Hin.
  pose proof Hok as (Hamb & Hwf1 & Hm1 & Hr1 & Hwf2 & Hm2 & Hr2).
  destruct (ItGSubCover.it_covers_all CT_DISTS _ (db_ndist d) 6 _ (db_o2 d)
              (or_intror eq_refl) Hwf2 Hm2 Hr2) as (Hcov & Hroot & _).
  pose proof Hwf2 as (Hc0 & Hlens & Hroot0 & Hty).
  assert (Hpd : TblPD (o_tbl (db_o2 d)) (o_bits (db_o2 d))).
  { apply (it_tblpd_wf CT_DISTS (fun i => db_lens d (i + db_nlen d)) (db_ndist d) 6
             (fun i => codes_wb (db_cs d) 0 (o_tbl (db_o1 d)) ((0 + o_used (db_o1 d)) + i)) (db_o2 d));
      [lia | | lia | exact Hty | exact Hm2 | exact Hr2].
    intros i Hi. specialize (Hlens i Hi). unfold MAXBITS in Hlens. lia. }
  destruct Hin as (_ & _ & Hdc & Hdb & Hcs).
  rewrite Hdc, Hdb. unfold tbl_of. rewrite Hcs.
  apply (tblpd_ext (o_tbl (db_o2 d)) _ (o_bits (db_o2 d)) Hpd).
  - intros i Hi. cbv beta. unfold codes_wb.
    destruct (Z.leb (0 + o_used (db_o1 d)) (0 + o_used (db_o1 d) + i)) eqn:E1;
      [replace (0 + o_used (db_o1 d) + i - (0 + o_used (db_o1 d))) with i by lia; reflexivity
      | apply Z.leb_gt in E1; lia].
  - intros i Hi H240 Hnz j Hj. cbv beta.
    destruct (Hroot i Hi) as [(Hleaf & _) | (_ & Hop & Hv & _ & Hvu)].
    + exfalso. destruct Hleaf as ([H0|[H16|H64]] & _);
        [exact (Hnz H0) | exact (H16 (land240_16 _ H240)) | exact (H64 (land240_64 _ H240))].
    + unfold codes_wb.
      destruct (Z.leb (0 + o_used (db_o1 d)) (0 + o_used (db_o1 d) + (c_val (o_tbl (db_o2 d) i) + j))) eqn:E1;
        [replace (0 + o_used (db_o1 d) + (c_val (o_tbl (db_o2 d) i) + j) - (0 + o_used (db_o1 d)))
           with (c_val (o_tbl (db_o2 d) i) + j) by lia; reflexivity
        | apply Z.leb_gt in E1; lia].
Qed.


(** [TblWid] reads [t] only at the root window and inside each pointer's window (same footprint as [tblpd_ext]). *)
Lemma tblwid_ext : forall t t' rb,
  TblWid t rb ->
  (forall i, 0 <= i < 2 ^ rb -> t' i = t i) ->
  (forall i, 0 <= i < 2 ^ rb -> Z.land (c_op (t i)) 240 = 0 -> c_op (t i) <> 0 ->
     forall j, 0 <= j < 2 ^ c_op (t i) -> t' (c_val (t i) + j) = t (c_val (t i) + j)) ->
  TblWid t' rb.
Proof.
  intros t t' rb Hw E1 E2 i Hi H240 Hnz.
  rewrite (E1 i Hi) in H240, Hnz |- *.
  destruct (Hw i Hi H240 Hnz) as (Hpos & Hs).
  split; [exact Hpos|]. intros j Hj. rewrite (E2 i Hi H240 Hnz j Hj). exact (Hs j Hj).
Qed.

(** the it_covers_all shape gives TblWid directly: a root pointer has width [root] and a positive [op], and every entry of its
    window is a SubEntry of width <= 15 - root. *)
Lemma tblwid_of_cover : forall ty o,
  2 ^ o_bits o <= o_used o ->
  (forall j, 0 <= j < 2 ^ o_bits o -> ItGSubCover.RootEntry ty (o_bits o) (o_used o) (o_tbl o j)) ->
  (forall i, 2 ^ o_bits o <= i < o_used o -> ItGSubCover.SubEntry ty (o_bits o) (o_tbl o i)) ->
  TblWid (o_tbl o) (o_bits o).
Proof.
  intros ty o Hcov Hroot Hsub i Hi H240 Hnz.
  destruct (Hroot i Hi) as [(Hleaf & _) | (Hb & Hop & Hv & Hlo & Hhi)].
  - exfalso. destruct Hleaf as ([H0|[H16|H64]] & _);
      [exact (Hnz H0) | exact (H16 (land240_16 _ H240)) | exact (H64 (land240_64 _ H240))].
  - split; [lia|]. intros j Hj.
    destruct (Hsub (c_val (o_tbl o i) + j) ltac:(lia)) as (_ & Hsb).
    lia.
Qed.

(** the dist table's root entries are never [op = 0] ([LeafShape]: [ty = CT_DISTS -> c_op e <> 0]; a pointer has [1 <= c_op]). *)
Lemma dist_root_nz_of_cover : forall o,
  (forall j, 0 <= j < 2 ^ o_bits o -> ItGSubCover.RootEntry CT_DISTS (o_bits o) (o_used o) (o_tbl o j)) ->
  forall i, 0 <= i < 2 ^ o_bits o -> c_op (o_tbl o i) <> 0.
Proof.
  intros o Hroot i Hi.
  destruct (Hroot i Hi) as [((_ & Hd & _) & _) | (_ & Hop & _)]; [exact (Hd eq_refl) | lia].
Qed.

(** The installed dynamic pair carries [TblWidSide] (STOP #7's establishment at the CODELENS install). *)
Lemma tblwid_installed : forall d q', db_ok d -> db_installed d q' -> TblWidSide q'.
Proof.
  intros d q' Hok Hin.
  pose proof Hok as (Hamb & Hwf1 & Hm1 & Hr1 & Hwf2 & Hm2 & Hr2).
  destruct (ItGSubCover.it_covers_all CT_LENS (db_lens d) (db_nlen d) 9 _ (db_o1 d)
              (or_introl eq_refl) Hwf1 Hm1 Hr1) as (Hcov1 & Hroot1 & Hsub1).
  destruct (ItGSubCover.it_covers_all CT_DISTS _ (db_ndist d) 6 _ (db_o2 d)
              (or_intror eq_refl) Hwf2 Hm2 Hr2) as (Hcov2 & Hroot2 & Hsub2).
  pose proof (tblwid_of_cover CT_LENS (db_o1 d) Hcov1 Hroot1 Hsub1) as Hw1.
  pose proof (tblwid_of_cover CT_DISTS (db_o2 d) Hcov2 Hroot2 Hsub2) as Hw2.
  pose proof (dist_root_nz_of_cover (db_o2 d) Hroot2) as Hnz2.
  destruct Hin as (Hlc & Hlb & Hdc & Hdb & Hcs).
  unfold TblWidSide. rewrite Hlc, Hlb, Hdc, Hdb. unfold tbl_of. rewrite Hcs.
  (* the two view equations, as in tblpd_installed_len/dist *)
  assert (V1 : forall i, 0 <= i < o_used (db_o1 d) ->
            codes_wb (codes_wb (db_cs d) 0 (o_tbl (db_o1 d))) (0 + o_used (db_o1 d)) (o_tbl (db_o2 d)) (0 + i)
            = o_tbl (db_o1 d) i).
  { intros i Hi. unfold codes_wb.
    destruct (Z.leb (0 + o_used (db_o1 d)) (0 + i)) eqn:E1; [apply Z.leb_le in E1; lia|].
    destruct (Z.leb 0 (0 + i)) eqn:E2; [replace (0 + i - 0) with i by lia; reflexivity | apply Z.leb_gt in E2; lia]. }
  assert (V2 : forall i, 0 <= i ->
            codes_wb (codes_wb (db_cs d) 0 (o_tbl (db_o1 d))) (0 + o_used (db_o1 d)) (o_tbl (db_o2 d))
              (0 + o_used (db_o1 d) + i)
            = o_tbl (db_o2 d) i).
  { intros i Hi. unfold codes_wb.
    destruct (Z.leb (0 + o_used (db_o1 d)) (0 + o_used (db_o1 d) + i)) eqn:E1;
      [replace (0 + o_used (db_o1 d) + i - (0 + o_used (db_o1 d))) with i by lia; reflexivity
      | apply Z.leb_gt in E1; lia]. }
  split; [|split].
  - apply (tblwid_ext (o_tbl (db_o1 d)) _ (o_bits (db_o1 d)) Hw1).
    + intros i Hi. cbv beta. apply V1. lia.
    + intros i Hi H240 Hnz j Hj. cbv beta.
      destruct (Hroot1 i Hi) as [(Hleaf & _) | (_ & Hop & Hv & Hlo & Hhi)].
      * exfalso. destruct Hleaf as ([H0|[H16|H64]] & _);
          [exact (Hnz H0) | exact (H16 (land240_16 _ H240)) | exact (H64 (land240_64 _ H240))].
      * apply V1. lia.
  - apply (tblwid_ext (o_tbl (db_o2 d)) _ (o_bits (db_o2 d)) Hw2).
    + intros i Hi. cbv beta. apply V2. lia.
    + intros i Hi H240 Hnz j Hj. cbv beta.
      destruct (Hroot2 i Hi) as [(Hleaf & _) | (_ & Hop & Hv & Hlo & Hhi)].
      * exfalso. destruct Hleaf as ([H0|[H16|H64]] & _);
          [exact (Hnz H0) | exact (H16 (land240_16 _ H240)) | exact (H64 (land240_64 _ H240))].
      * apply V2. lia.
  - intros i Hi. cbv beta. rewrite V2 by lia. exact (Hnz2 i Hi).
Qed.

(** TYPEDO's fixed tables: no entry has [0 < op < 16] (a level-2 pointer), so [TblWid] is vacuous; every distfix root entry has
    [op <> 0].  Decided by evaluation over the finite root windows (the leaf's [cbt_zseq] enumerator). *)
Definition nowid_b (t : ztbl) (rb : Z) : bool :=
  forallb (fun i => negb (Z.eqb (Z.land (c_op (t i)) 240) 0) || Z.eqb (c_op (t i)) 0) (cbt_zseq (2 ^ rb)).
Definition opnz_b (t : ztbl) (rb : Z) : bool :=
  forallb (fun i => negb (Z.eqb (c_op (t i)) 0)) (cbt_zseq (2 ^ rb)).
Lemma nowid_sound : forall t rb, nowid_b t rb = true -> TblWid t rb.
Proof.
  intros t rb H i Hi H240 Hnz.
  pose proof (proj1 (forallb_forall _ _) H i (cbt_zseq_in _ _ Hi)) as Hb. cbv beta in Hb.
  apply Bool.orb_true_iff in Hb. destruct Hb as [Hb|Hb].
  - apply Bool.negb_true_iff in Hb. apply Z.eqb_neq in Hb. contradiction.
  - apply Z.eqb_eq in Hb. contradiction.
Qed.
Lemma opnz_sound : forall t rb, opnz_b t rb = true -> forall i, 0 <= i < 2 ^ rb -> c_op (t i) <> 0.
Proof.
  intros t rb H i Hi.
  pose proof (proj1 (forallb_forall _ _) H i (cbt_zseq_in _ _ Hi)) as Hb. cbv beta in Hb.
  apply Bool.negb_true_iff in Hb. apply Z.eqb_neq in Hb. exact Hb.
Qed.
Lemma fix_tblwid : TblWid lenfix 9 /\ TblWid distfix 5 /\ (forall i, 0 <= i < 2 ^ 5 -> c_op (distfix i) <> 0).
Proof.
  split; [|split].
  - apply nowid_sound. vm_compute. reflexivity.
  - apply nowid_sound. vm_compute. reflexivity.
  - apply opnz_sound. vm_compute. reflexivity.
Qed.

(** ** cand13: [DistSubLeaf] — view transport, the cover shape, the CODELENS install, the fixed table *)

(** the contrapositives of [land240_16] / [land240_64] *)
Lemma land16_240 : forall op, Z.land op 16 <> 0 -> Z.land op 240 <> 0.
Proof. intros op H16 H240. exact (H16 (land240_16 op H240)). Qed.
Lemma land64_240 : forall op, Z.land op 64 <> 0 -> Z.land op 240 <> 0.
Proof. intros op H64 H240. exact (H64 (land240_64 op H240)). Qed.

(** the row reads the root window and every pointer's sub-window: agreement there transfers it (the [tblwid_ext] shape) *)
Lemma dsub_ext : forall t t' rb,
  DistSubLeaf t rb ->
  (forall i, 0 <= i < 2 ^ rb -> t' i = t i) ->
  (forall i, 0 <= i < 2 ^ rb -> Z.land (c_op (t i)) 240 = 0 -> c_op (t i) <> 0 ->
     forall j, 0 <= j < 2 ^ c_op (t i) -> t' (c_val (t i) + j) = t (c_val (t i) + j)) ->
  DistSubLeaf t' rb.
Proof.
  intros t t' rb Hd E1 E2 i Hi H240 Hpos.
  rewrite (E1 i Hi) in H240, Hpos |- *.
  intros j Hj. rewrite (E2 i Hi H240 ltac:(lia) j Hj). exact (Hd i Hi H240 Hpos j Hj).
Qed.

(** the it_covers_all shape gives [DistSubLeaf] for the DIST table: a pointer-shaped root entry is a [RootPtr] (its [RootLeaf]
    alternative contradicts [land 240 = 0]), its window [c_val, c_val + 2^op) lies in [2^root, used), and every entry there is a
    [SubEntry] whose [LeafShape] conj 1-2 for CT_DISTS exclude [op = 0], leaving [land 16 <> 0] or [land 64 <> 0] — a leaf. *)
Lemma dsub_of_cover : forall o,
  2 ^ o_bits o <= o_used o ->
  (forall j, 0 <= j < 2 ^ o_bits o -> ItGSubCover.RootEntry CT_DISTS (o_bits o) (o_used o) (o_tbl o j)) ->
  (forall i, 2 ^ o_bits o <= i < o_used o -> ItGSubCover.SubEntry CT_DISTS (o_bits o) (o_tbl o i)) ->
  DistSubLeaf (o_tbl o) (o_bits o).
Proof.
  intros o Hcov Hroot Hsub i Hi H240 Hpos j Hj.
  destruct (Hroot i Hi) as [(Hleaf & _) | (Hb & Hop & Hv & Hlo & Hhi)].
  - exfalso. destruct Hleaf as ([H0|[H16|H64]] & _);
      [lia | exact (H16 (land240_16 _ H240)) | exact (H64 (land240_64 _ H240))].
  - destruct (Hsub (c_val (o_tbl o i) + j) ltac:(lia)) as (Hls & _).
    destruct Hls as ([H0|[H16|H64]] & Hnz & _).
    + exfalso. exact (Hnz eq_refl H0).
    + exact (land16_240 _ H16).
    + exact (land64_240 _ H64).
Qed.

(** The installed dynamic pair carries [DistSubSide] (the CODELENS install; the same it_covers_all instance [tblwid_installed] uses). *)
Lemma dsub_installed : forall d q', db_ok d -> db_installed d q' -> DistSubSide q'.
Proof.
  intros d q' Hok Hin.
  pose proof Hok as (Hamb & Hwf1 & Hm1 & Hr1 & Hwf2 & Hm2 & Hr2).
  destruct (ItGSubCover.it_covers_all CT_DISTS _ (db_ndist d) 6 _ (db_o2 d)
              (or_intror eq_refl) Hwf2 Hm2 Hr2) as (Hcov2 & Hroot2 & Hsub2).
  pose proof (dsub_of_cover (db_o2 d) Hcov2 Hroot2 Hsub2) as Hd2.
  destruct Hin as (Hlc & Hlb & Hdc & Hdb & Hcs).
  unfold DistSubSide. rewrite Hdc, Hdb. unfold tbl_of. rewrite Hcs.
  assert (V2 : forall i, 0 <= i ->
            codes_wb (codes_wb (db_cs d) 0 (o_tbl (db_o1 d))) (0 + o_used (db_o1 d)) (o_tbl (db_o2 d))
              (0 + o_used (db_o1 d) + i)
            = o_tbl (db_o2 d) i).
  { intros i Hi. unfold codes_wb.
    destruct (Z.leb (0 + o_used (db_o1 d)) (0 + o_used (db_o1 d) + i)) eqn:E1;
      [replace (0 + o_used (db_o1 d) + i - (0 + o_used (db_o1 d))) with i by lia; reflexivity
      | apply Z.leb_gt in E1; lia]. }
  apply (dsub_ext (o_tbl (db_o2 d)) _ (o_bits (db_o2 d)) Hd2).
  - intros i Hi. cbv beta. apply V2. lia.
  - intros i Hi H240 Hnz j Hj. cbv beta.
    destruct (Hroot2 i Hi) as [(Hleaf & _) | (_ & Hop & Hv & Hlo & Hhi)].
    + exfalso. destruct Hleaf as ([H0|[H16|H64]] & _);
        [exact (Hnz H0) | exact (H16 (land240_16 _ H240)) | exact (H64 (land240_64 _ H240))].
    + apply V2. lia.
Qed.

(** TYPEDO's fixed dist table has no pointer entries, so [DistSubLeaf distfix 5] is vacuous — decided by
    computation. *)
Lemma distfix_no_ptr : forall i, 0 <= i < 2 ^ 5 -> Z.land (c_op (distfix i)) 240 = 0 -> 0 < c_op (distfix i) -> False.
Proof.
  intros i Hi H240 Hop.
  assert (Hb : forallb (fun k => orb (negb (Z.eqb (Z.land (c_op (distfix (Z.of_nat k))) 240) 0)) (Z.leb (c_op (distfix (Z.of_nat k))) 0))
                       (seq 0 32) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in Hb.
  specialize (Hb (Z.to_nat i) ltac:(apply in_seq; lia)).
  rewrite Z2Nat.id in Hb by lia.
  rewrite H240 in Hb. cbn in Hb.
  apply Z.leb_le in Hb. lia.
Qed.
Corollary fix_dsub : DistSubLeaf distfix 5.
Proof. intros i Hi H240 Hop. exfalso. exact (distfix_no_ptr i Hi H240 Hop). Qed.

(** STOP #8's build-side fact: [inflate_table]'s root is [min root0 (max code length)] raised to the min code length, so with
    every length <= 7 and root0 = 7 the accepted CODES build has [o_bits <= 7]. *)
Lemma it_count_zero_above : forall n i lens cnt l,
  (forall k, 0 <= k < Z.of_nat n -> lens (i + k) < l) -> cnt l = 0 ->
  it_count n i lens cnt l = 0.
Proof.
  induction n as [|n IH]; intros i lens cnt l Hl Hc; cbn [it_count]; [exact Hc|].
  apply IH.
  - intros k Hk. replace (i + 1 + k) with (i + (k + 1)) by lia. apply Hl. rewrite Nat2Z.inj_succ in *. lia.
  - unfold zset. pose proof (Hl 0 ltac:(rewrite Nat2Z.inj_succ; lia)) as H0. replace (i + 0) with i in H0 by lia.
    destruct (Z.eqb_spec l (lens i)) as [E|E]; [lia | exact Hc].
Qed.

Lemma it_pre_root_le7 : forall ty lens codes root0 t0 c st,
  0 <= codes -> 1 <= root0 <= 7 ->
  (forall i, 0 <= i < codes -> lens i <= 7) ->
  it_pre ty lens codes root0 t0 = PreGo c st ->
  x_root c <= 7.
Proof.
  ltac2:(KReplay.run1 (kr_t_StepReach ()) [] "p%1p%2p%3p%4p%5p'2g0000S10Q10Q10i201xpB1120Q10Q10g000Ng001lS11g003QS12g0055S13g005QS14f4O2g005oS15Q13g006JS16g006hS17O1f4O2Q13f4Q16g007MS18Q18Q17O1O1S19O1S1:O2S1;O2Q10Q15Q13Q14f0O2S1<g0082S1=f0f7O2O2Q13f9f1O1Q1:O2pB1000i211ipB1121g008NS1>g008hS1?g00:Mf9f8f7f6f5O5g00<1S1@f4f3O2O3g00=Vg00?<S1Af8O1Q14f9g00?\S1BO4g00A;S1Cg00BYS1Dg00DAS1EQ1EQ1EQ1EQ1EQ1EQ1EQ1EQ1EQ1EQ1EQ1EQ1EQ1EQ1Eg00D`S1FO1O1S1GO1S1HO1S1IO1O1O1O1O1O1O1O1O1O1S1JO1S1Kg00E?S1Lf0O3Q10g00FdQ1KQ1Lf1O3g00HTS1MQ1>Q10Q1DQ1KQ1Lf1O3S1NQ14O3Q15Q15Q1=g00HnS1OQ1Lg00IKS1PQ1KO1S1QO2S1RQ1NO2Q13Q1NQ1LO2O2g00IkS1SQ1>Q10f1Q1NO1Q14O3O1O2O2Q1MQ1>Q10Q1DQ1KQ1Lf2O3S1TQ14O3Q15Q15Q1=Q1RQ1TO2Q13Q1TQ1LO2O2Q1SQ1>Q10f2Q1TO1Q14O3O1O2Q13f2Q1:O2f0Q1>Q10Q1DQ1KQ1Lf3O3S1UQ14O3g00JDS1VQ10Q1DQ1KQ1Lf4O3S1WO2Q1>Q10f3Q1WO3S1XeQ1XQ10g00J^S1Yg00K>S1ZO1g00KjS1[Q1ZO1g00LJS1\Q10f1O2S1]g00LhS1^Q10O1g00MFS1_g00MjS1`Q10O1g00NUS1ag00O4S1bQ1bg00OTS1cg00P4S1dQ1`Q10O1Q1aQ1bQ1bQ1cg00PXS1eQ10g00QCS1fQ10Q17O2S1gg00QfS1hg00RMS1iQ10Q14O2S1jO4g00S0S1kO7g00SPS1lQ1bO1Q1dQ1`Q10O1Q1aQ1bQ1bQ1cQ1eQ10Q1gg00T2S1mQ1iQ10Q1:O2S1nO4Q1kO7S1oO8g00TYQ1`Q10O1Q1cO2S1pg00U;f0f2Q1Vg00UmS1qg00VMS1rO2Q1>Q1qg00Vmf0f2O2Q1rO3dg00WYQ10Q14f1O3O4S1si224__ffpB2122i238__varmappB2123i245__witpB2124i254__x1pB0125Q10Q1>Q10f0Q14O3Q13f1Q1:O2S1tpB1000pB1125f0f5f2O2i267__arithpB2126i276heq_mxpB2127i282HzpB0128f0O1Q15Q15Q1=Q1RQ1UO2Q13Q1UQ1LO2O2Q1SQ1>Q10f3Q1UO1Q14O3O1O2Q15Q15Q1=Q1RQ1WO2Q13Q1WQ1LO2O2Q1SQ1>Q10f4Q1WO1Q14O3O1Q1;f0Q15Q1=Q1RQ1DQ1KQ1Lf6O3S1uO2Q13Q1uQ1LO2O2Q1SQ1>Q10f7Q1DQ1KQ1Lf7O3O1Q14O3O1g00X8f7Q1:O2Q1MQ13f7Q1:O2Q1=Q1:f7O2O2Q1MQ13f8Q1:O2Q1=Q1:f8O2Q13f9Q1:O2S1vf0Q1vf0i293HlepB0129f0O1Q1=Q1:f9O2g00X]S1wQ13f:Q1:O2f3g00Y<Q1AfDO1Q14fEQ1Bf:Q10Q15Q1<Q1=f0Q1PQ1AfEO1O1O2O2g00ZnS1xQ10Q1PQ1AfFO1O1Q10Q15Q13Q14f2O2S1yQ1=f2f0O2O2i2:1zpB012:f0fFg00[JfFQ1VQ10Q1DQ1KQ1Lf=O3S1zO2Q1>Q10f<Q1zO3S1{eQ1{g00[hS1|Q15Q1yQ1=f2Q1PQ1AfGO1O1S1}O2S1~O2Q15Q1yQ1=f2g00\OS20Q14fGO2O2O2S21g00\lS22Q1yQ1~Q1yQ1=f2Q10f0pB0120Q10Q20Q14f0O2pB0120S23fGO1S24O1S25O2g00]UQ1yQ1yQ1Vp-0Q1yO2Q1>p-0Q1yQ1yO3eO3g00^;S26Q10Q10Q1=Q10f0pB0120Q1=Q10Q10g00^`S27Q1=f1f0O2O1i2;1ypB012;pB0120S28f2f2Q1VQ10f2O2Q1}Q25g00_>S29g00_cS2:Q10Q10Q10Q1PQ1PQ10f0pB0120Q10f0pB0120Q2:Q1VQ10Q1Pf0O1O2pB0120S2;Q1AfGO1Q24Q29Q10Q2:Q10Q10Q1AQ10f0pB0120Q1PQ23g00`BfGfGQ1VQ10fGO2O<O<O<O6f1O4Q21Q1|Q15Q1=Q1Rf>O2S2<Q13f>Q1LO2S2=O2Q15Q1=Q1OQ1LQ16Q18Q19O1S2>O1S2?O2S2@f>O2Q2=O2S2AQ22Q2<Q2=Q1=Q1OQ1LQ10f0pB0120Q2?O1S2BO2S2Cf>O2Q2=Q26Q10Q10Q1=Q10f0pB0120Q1=Q28Q1RQ2Cg00`oQ10Q10Q10Q10Q10Q10Q1OQ10f0pB0120Q10f0pB0120Q10f0pB0120Q1OQ10Q10Q1VQ10g00aUQ10Q10g00b8Q1Of1f0O2O4O2i2<1mpB012<i2=1npB012=Q1LQ1LQ1VQ10Q1LO2Q1QQ2BQ29Q2:Q10Q10Q10Q1PQ1PQ10f0pB0120Q10f0pB0120Q2;Q1KQ2?Q1VQ10Q2?O2O<OBS2Df>f>Q1VQ10f>O2O<Q27Q2=O1O6f8O4S2EQ2Ag00b\S2FQ14fIO2Q1MQ15Q1=Q14fIO2Q1>Q10Q20Q14fIO2S2GfIO3O2Q15Q13fIQ14O2Q1>Q10Q2GQ14O3O2O2Q20Q14fJO2Q10Q10Q1YQ1ZO1Q1[Q1ZO1Q1]Q1^Q10O1Q1_Q1`Q10O1Q1aQ1bQ1bQ1cQ1dQ1`Q10O1Q1aQ1bQ1bQ1cQ1eQ10Q1jQ1mQ1gO4Q1kO7S2HQ1lQ1bO1Q2HO8Q1pQ1spB2122pB2123pB2124pB0125Q10Q1<Q13Q14f1O2S2IpB1000pB1125f0fLfGO2pB2126i2>2z1pB212>i2?2H1pB212?i2@5Hrng0pB212@i2A3Hk0pB212ApB2127O2O6Q15Q2IQ1=f1fFO2O2f@g00c>S2JQ14f2O2S2KQ1VQ10Q1DQ1KQ1Lf>O3S2LO2Q1>Q10f=Q2LO3S2MeQ2MQ2EQ2AQ10Q10Q1YQ1ZO1Q1[Q1ZO1g00c[S2NQ10Q1\Q10f2O2S2Of1g00d9S2PQ10O1O4S2QQ1^Q10O1Q1_Q1`Q10O1Q1aQ1bQ1bQ1cg00dWS2RQ1`Q10O1Q1aQ1bQ1bQ1cQ2HQ1dQ1`Q10O1Q1aQ1bQ1bQ1cQ1eQ10Q1gg00e;S2SQ1fQ10g00ebS2TQ17O1O2S2UO4Q1kO7S2VO7Q1lQ1bO1Q2RQ1`Q10O1Q1aQ1bQ1bQ1cQ1dQ1`Q10O1Q1aQ1bQ1bQ1cQ1eQ10Q1jQ1mg00fGQ10Q1jQ1gO3S2WO4Q1kO7Q1dQ1`Q10O1Q1aQ1bQ1bQ1cQ1eQ10Q2WQ2SQ2UO4Q1kO7O7O8Q1pQ1spB2122pB2123pB2124pB0125i2B4__x2pB012BQ10Q10Q15Q1<Q1=f0f1O2O2Q15Q13Q14Q2JQ14f1O2S2XO2Q1=Q2Xf2O2O2pB1000pB1125pB112Bf0fJf5f3O3pB2126pB212@pB2127O2Q13fHQ2KO1Q1:O2Q1VQ10Q1DQ1KQ1Lf?O3S2YO2Q1>Q10f>Q2YO3S2ZeQ2ZQ1|Q15Q1=Q1Rf?O2S2[Q13f?Q1LO2S2\O2Q15Q1=Q2@f?O2Q2\O2S2]Q22Q2[Q2\Q1=Q2Cf?O2Q2\Q26Q10Q10Q1=Q10f0pB0120Q1=Q28Q1RQ2CQ2Df?f?Q1VQ10f?O2O<Q27Q2\O1O6f9O4Q2]Q10Q10g00fjS2^Q1Zg00gJS2_g00h6S2`Q10g00h_S2aQ10Q1GO2Q2`Q10Q2aQ10Q1EQ1FO1O2Q2aQ10Q1FO2S2bO3S2cO3g00iHS2dO2Q1YQ1ZO1O3Q1[Q1ZO1Q2QQ1^Q10O1Q1_Q1`Q10O1Q1aQ1bQ1bQ1cQ1dQ1`Q10O1Q1aQ1bQ1bQ1cQ1eQ10Q1nQ2SQ2UO4Q1kO7Q1lQ1bO1Q1_Q1`Q10O1Q1aQ1bQ1bQ1cQ1oQ1lQ1bO1Q2VO8O8Q1pQ1spB2122pB2123pB2124pB0125pB012BQ10Q10Q1=Q1:f1O2Q1tQ1=f2f3O2pB1000pB1000pB1125pB112Bf0fAfLQ2JQ14f6O2O1f7f3O4pB2126pB212@pB2127i2C2HlpB212Ci2D2HkpB212DpB012Di2E1kpB012EQ1VQ10Q14O2O7Q1>Q10f;f:O1Q14O3eO1O2i2F3HgtpB012Ff0O1n200100000021000011000i2G1opB212Gi2H3HnzpB012Hi2I4HrngpB012If1f0O2n2101000000121000000i2J2H0pB012Jf0O1n201100000021100011000pB212GQ13f0Q1:O2S2eg00j4f1Q14O2g00jVS2fQ1>Q10f1Q14O3g00k9S2gf1Q14O2O2Q2gf2Q14O2Q1qQ2fQ1>Q10f3Q14O3S2hQ1>Q1?Q1qQ1?f1g00kVS2ig00m;S2jQ2jf=Q14g00nYQ16Q2TQ2TQ2TQ2TQ2TQ2TQ17O1O1S2kO1S2lO1O1O1S2mO1Q16Q17O1Q14O3S2nO3Q16Q17O1Q2nO3O1S2og010:S2pQ10Q1?g010\S2qQ1KQ16Q17O1Q16Q17O1f6O4Q1qQ1?g012BS2rfBf0f6O3g013mS2sQ1qQ1?g015RS2tfBg0179S2uQ16Q17O1Q1qQ10g017YS2vQ1qQ10Q2vf6f?O2f6f?n0100000020000S2wg0186S2xQ1EQ1KO1S2yQ16Q17O1f6f7O4S2zO2Q2zQ2wn0100000020000S2{O2S2|O2g019^S2}Q1@g01;CS2~fBf@fAQ2{f6Q1OQ2|Q16Q17O1O2g01<hS30Q1CQ1Cg01=ES31Q1Af@O1Q14fAg01>jS32Q1JQ16Q17O1f7g01@OS33Q1BQ16Q17O1Q14O3S34O4Q1BO5O3S35Q1qQ1CQ2gfBg01AmS36O2S37g01CRS38Q1qQ1CQ2gfBg01E5S39O2S3:g01F[S3;Q35n0100000020000n0100000020000Q1qQ1CQ37g01H>S3<Q1qQ1CQ3:g01I`S3=Q35n0100000020000n0100000020000Q1qQ10Q37Q16Q18Q2TQ2mO1O1O1S3>Q1qQ10Q3:Q14Q16Q2TQ2TQ18Q2TQ17O1O1S3?O1S3@O1O1S3An0100000020000n0100000020000O:g01KBS3BQ14Q14Q2zQ14Q2{Q14Q16Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q2>O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S3CQ2|Q2zf7f>O;O2n0100000020001n0100000020001Q2si2K3lftn10112000021112K00S3Dn0100000020001Q1@f<f;O2S3EO3Q13g01LfS3Ff=O1Q1:O2S3Gi2L1HpB112Lf1Q1>Q10f4Q14O3S3HQ1>Q1?Q2oQ3EO3Q1>g01NJS3Ig01O0S3JQ3Ff=O1Q1:O2g01OQS3KO3Q1xQ1?Q2iQ2jQ2jf?Q14Q2nO3Q16Q17O1Q2nO3O1Q1?Q1?p-0f0g01P7S3Lg01PTS3MQ3LQ3Li2M1ti2N1ci2O2stn011210004001012M002012N12Oi2P1epB012Pg01Q0S3NQ1@f>f=O2f1O6Q3LQ1wQ3Lf0O2S3OpB212?pB012JQ3GepB012LpB0128f0O1Q1SQ3HO1Q1>Q1?Q3DQ3EO3Q2zQ10g01QLQ2yQ16Q17O1f7f8O4Q13Q2xQ2yQ16Q17O1f7f8O4Q20Q16Q17O1f7O2O2Q1VQ10Q2xQ2yQ16Q17O1f8f9O4S3PO2Q1>Q10f1Q3PO3S3QeQ3QQ1VQ10Q1DQ1KQ1Lf:O3S3RO2Q1>Q10f9Q3RO3S3SeQ3SQ2FQ16Q17O1f:O2Q1MQ15Q1=Q16Q17O1f:O2Q1>Q10Q20Q16Q17O1f:O2S3Tf:O3O2Q15Q13f:Q16Q17O1O2Q1>Q10Q3TQ16Q17O1O3O2O2Q20Q16Q17O1f;O2Q10p-0Q10Q10Q10Q2^Q1ZQ2_Q2`Q10Q2aQ10Q1IO2S3UQ2`Q10Q2aQ10Q1HO2S3VQ2bO3O3Q2dO2S3WQ2^Q1ZQ3WQ2^Q1ZQ2_Q2`Q10Q3UQ2`Q10Q3VQ2cO3O3Q2dO2Q1YQ1ZO1O3O3O3Q1[Q1ZO1Q2NQ10Q2NQ10Q2Of3Q2PQ10O1O4f1Q2NQ10Q1\Q10f3O2f3Q2PQ10O1O4O4Q1^Q10O1Q1_Q1`Q10O1Q1aQ1bQ1bQ1cg01S9Q1`Q10O1Q1aQ1bQ1bQ1cQ2RQ1`Q10O1Q1aQ1bQ1bQ1cQ1dQ1`Q10O1Q1aQ1bQ1bQ1cQ1eQ10Q1iQ10Q16Q17O1O2S3XQ2SQ1fQ10Q2kO2S3YO4Q1kO7Q1dQ1`Q10O1Q1aQ1bQ1bQ1cQ1eQ10Q1fQ10Q3?O2S3ZQ1hQ3YO4Q1kO7O7Q2RQ1`Q10O1Q1aQ1bQ1bQ1cg01S]S3[Q1`Q10O1Q1aQ1bQ1bQ1cf5O6Q1dQ1`Q10O1Q1aQ1bQ1bQ1cQ1eQ10Q3ZQ1hQ3XO4Q1kO7O7O7Q1lQ1bO1Q1_Q1`Q10O1Q1aQ1bQ1bQ1cQ1dQ1`Q10O1Q1aQ1bQ1bQ1cQ1eQ10Q1gQ1mQ3ZO4Q1kO7Q1lQ1bO1Q1_Q1`Q10O1Q1aQ1bQ1bQ1cg01TAQ1`Q10O1Q1aQ1bQ1bQ1cQ1dQ1`Q10O1Q1aQ1bQ1bQ1cQ1eQ10Q3YQ1hQ1jO4Q1kO7O6Q1lQ1bO1Q1_Q1`Q10O1Q1aQ1bQ1bQ1cQ1dQ1`Q10O1Q1aQ1bQ1bQ1cQ1eQ10Q3YQ1mQ1nO4Q1kO7Q1lQ1bO1Q1oO8O8O8O8Q1pQ1spB2122pB2123pB2124pB0125pB012Bi2Q4__x3pB012Qi2R4__p1pB012Rp-0Q10Q10Q10Q1MQ15Q1=Q16Q17O1f1O2Q1>Q10f2f1O3O2Q15f3Q1>Q10f2Q16Q17O1O3O2O2Q13f1f3O2Q2hQ3LpB1000Q1;Q1;pB1000pB1000pB1000pB1000pB1125pB112BpB112QpB112Rf0Q13f=Q16Q17O1O2f1f=f6f2f5f8f<O8pB2126i2S2z8pB212Si2T2H8pB212TpB2127i2U6heq_mnpB212Ui2V2HfpB212VQ2eQ2qQ1KQ16Q17O1Q16Q17O1f9O4Q2pQ10O1Q1VQ2pQ10O1f0O2Q1>Q2pQ10O1Q2qQ1KQ16Q17O1Q16Q17O1f:O4f0O3Q2pQ10Q1>Q2pQ10O1Q2qQ1KQ16Q17O1Q16Q17O1f<O4f0O3Q1>Q1?Q2pQ10Q1?f1Q1qQ1?Q2rfIf0f=O3Q2sQ1qQ1?Q2tfIQ2uQ16Q17O1Q1qQ10Q2vQ1qQ10Q2vf=fFO2f=fFn0100000020000S3\f6O2f6Q3\n0100000020000S3]O2S3^O2Q2}Q1@Q2~fIfGfHQ3]f=Q1OQ3^Q16Q17O1O2Q30Q1CQ1CQ31Q1AfGO1Q14fHQ32Q1JQ16Q17O1f>Q34O4Q1BO5O3S3_Q1qQ1CQ2gfIQ36O2S3`Q38Q1qQ1CQ2gfIQ39O2S3aQ3;Q3_n0100000020000n0100000020000Q1qQ1CQ3`Q3<Q1qQ1CQ3aQ3=Q3_n0100000020000n0100000020000Q1qQ10Q3`Q3>Q1qQ10Q3aQ14Q3An0100000020000n0100000020000O:Q3BQ14Q14f6Q14Q3]Q14Q3CQ3^f6f>fEO;O2n0100000020001S3bn0100000020001Q2sn10112000021112K00Q1@fCfBO2O3Q13Q3FfDO1Q1:O2pB112LpB112Df1Q10Q1>Q2pQ10O1Q2qQ1KQ16Q17O1Q16Q17O1f=O4g01TeQ10f0O2O3Q1>Q1?Q1qQ1?Q2rfIf1f=O3Q2sQ3bn0100000020001Q1@fDfCO2S3cO3Q2rfJf2f>O3Q1qQ1VQ1qf0O2S3dQ1>Q1qQ2rfKf3f?O3f0O3Q1qQ1>Q1qQ2rfMf5fAO3f0O3Q1>Q1?Q1qQ1?f1Q2sQ1qQ1?Q2tfNQ2uQ16Q17O1Q1qQ10Q2vQ1qQ10Q2vfBfKO2fBfKn0100000020000S3ef;O2f;Q3en0100000020000S3fO2S3gO2S3hQ2}Q1@Q2~fNfLfMQ3ffBQ1OQ3gQ16Q17O1O2Q30Q1CQ1CQ31Q1AfLO1Q14fMQ32Q1JQ16Q17O1fCQ34O4Q1BO5O3S3iQ1qQ1CQ2gfNQ36O2S3jQ38Q1qQ1CQ2gfNQ39O2S3kQ3;Q3in0100000020000n0100000020000Q1qQ1CQ3jQ3<Q1qQ1CQ3kQ3=Q3in0100000020000n0100000020000Q1qQ10Q3jQ3>Q1qQ10Q3kQ14Q3An0100000020000n0100000020000O:Q3BQ14Q14f;Q14Q3fQ14Q3CQ3gf;fCfJO;O2n0100000020001n0100000020001Q1@fIfHO2O3Q13Q3FfJO1Q1:O2pB112Li2W2HipB112Wf1Q1>Q1qQ2rfLf4f@O3S3lQ1rO3Q1>Q1?Q2sQ1@fHfGO2S3mO3Q1>Q3IQ3JQ3FfIO1Q1:O2Q3KO3Q1xQ1?Q2sQ1?Q1?p-0f0Q3MQ3LQ3LQ3Ln011210004001012M002012N12OpB012PS3nQ3NQ1@fJfIO2f1O6Q3LQ3OpB212?pB012JQ13Q3FfIO1Q1:O2epB012LpB012WQ1>Q1qQ3lg01UGS3oO3Q1>Q1?Q1qQ1?Q2tfMQ2uQ16Q17O1Q1qQ10Q2vQ1qQ10Q2vfAfJO2fAfJn0100000020000S3pf:O2f:Q3pn0100000020000S3qO2S3rO2Q2}Q1@Q2~fMfKfLQ3qfAQ1OQ3rQ16Q17O1O2Q30Q1CQ1CQ31Q1AfKO1Q14fLQ32Q1JQ16Q17O1fBQ34O4Q1BO5O3S3sQ1qQ1CQ2gfMQ36O2S3tQ38Q1qQ1CQ2gfMQ39O2S3uQ3;Q3sn0100000020000n0100000020000Q1qQ1CQ3tQ3<Q1qQ1CQ3uQ3=Q3sn0100000020000n0100000020000Q1qQ10Q3tQ3>Q1qQ10Q3uQ14Q3An0100000020000n0100000020000O:Q3BQ14Q14f:Q14Q3qQ14Q3CQ3rf:fBfIO;O2n0100000020001Q3mO3Q3hQ1qQ3dQ1>Q1qQ2tfOQ2uQ16Q17O1Q1qQ10Q2vQ1qQ10Q2vfCfLO2fCfLn0100000020000S3vf<O2f<Q3vn0100000020000O2O2f0O3Q1qQ1>Q1qQ2tfQQ2uQ16Q17O1Q1qQ10Q2vQ1qQ10Q2vfEfNO2fEfNn0100000020000S3wf>O2f>Q3wn0100000020000S3xO2S3yO2f0O3Q1>Q1?Q1qQ1?f1Q2}Q1@Q2~fRfPfQQ1qQ10Q2vQ1qQ10Q2vfFfOO2fFfOn0100000020000S3zf?O2f?Q3zn0100000020000S3{fFQ1OQ2uQ16Q17O1Q3{O2S3|Q16Q17O1O2Q30Q1CQ1CQ31Q1AfPO1Q14fQQ32Q1JQ16Q17O1fGQ34O4Q1BO5O3S3}Q1qQ1CQ2gfRQ36O2S3~Q38Q1qQ1CQ2gfRQ39O2S40Q3;Q3}n0100000020000n0100000020000Q1qQ1CQ3~Q3<Q1qQ1CQ40Q3=Q3}n0100000020000n0100000020000Q1qQ10Q3~Q3>Q1qQ10Q40Q14Q3An0100000020000n0100000020000O:Q3BQ14Q14f?Q14Q3{Q14Q3CQ3|f?fGfNO;S41O2S42n0100000020001Q1@fMfLO2S43O3Q13Q3FfNO1Q1:O2pB112Li2X2HepB112Xf1Q1>Q1qQ2tfPQ2uQ16Q17O1Q1qQ10Q2vQ1qQ10Q2vfDfMO2fDfMn0100000020000S44f=O2f=Q44n0100000020000O2O2S45Q1rO3Q1>Q1?Q2}Q1@fLfKO2S46O3Q1>Q3IQ3JQ3FfMO1Q1:O2Q3KO3Q1xQ1?Q2}Q1?Q1?p-0f0Q3LQ3LQ3MQ3Ln011210004001012M002012N12OpB012PQ3NQ1@fNfMO2S47f1O6Q3LQ3OpB212?pB012JQ13Q3FfMO1Q1:O2epB012LpB012XQ1>Q1qQ45Q3oO3Q1>Q1?Q1@Q2~fQfOfPQ3xfEQ1OQ3yQ16Q17O1O2Q30Q1CQ1CQ31Q1AfOO1Q14fPQ32Q1JQ16Q17O1fFQ34O4Q1BO5O3S48Q1qQ1CQ2gfQQ36O2S49Q38Q1qQ1CQ2gfQQ39O2S4:Q3;Q48n0100000020000n0100000020000Q1qQ1CQ49Q3<Q1qQ1CQ4:Q3=Q48n0100000020000n0100000020000Q1qQ10Q49Q3>Q1qQ10Q4:Q14Q3An0100000020000n0100000020000O:Q3BQ14Q14f>Q14Q3xQ14Q3CQ3yf>fFfMO;O2Q46O3g01UgS4;Q1?Q12Q1?Q1?Q12f0Q3BQ14Q14f@Q14Q1qQ10Q2vQ1qQ10Q2vfGfPO2fGfPn0100000020000S4<f@O2f@Q4<n0100000020000S4=Q14Q3CQ2uQ16Q17O1Q4=O2S4>f@fHfOO;S4?Q3BQ14Q14fAQ14Q1qQ10Q2vQ1qQ10Q2vfHfQO2fHfQn0100000020000S4@fAO2fAQ4@n0100000020000S4AQ14Q3CQ2uQ16Q17O1Q4AO2S4BfAfIfPO;Q4?f0n011210004011112M012012N12OpB012PQ42Q43f0O6Q1>Q12Q41fLO3Q4;Q1?Q11Q1?Q1?Q11f0Q2~fTfRfSQ4AfHQ1OQ4BQ16Q17O1O2S4CQ30Q1CQ1CQ31Q1AfRO1Q14fSQ32Q1JQ16Q17O1fIQ34O4Q1BO5O3S4DQ1qQ1CQ2gfTQ36O2S4EQ38Q1qQ1CQ2gfTQ39O2S4FQ3;Q4Dn0100000020000n0100000020000Q1qQ1CQ4EQ3<Q1qQ1CQ4FQ3=Q4Dn0100000020000n0100000020000Q1qQ10Q4EQ3>Q1qQ10Q4FQ14Q3An0100000020000n0100000020000S4GO:S4HQ2~fUfSfTQ1qQ10Q2vQ1qQ10Q2vfIfRO2fIfRn0100000020000S4IfBO2fBQ4In0100000020000S4JfIQ1OQ2uQ16Q17O1Q4JO2S4KQ16Q17O1O2Q30Q1CQ1CQ31Q1AfSO1Q14fTQ32Q1JQ16Q17O1fJQ34O4Q1BO5O3S4LQ1qQ1CQ2gfUQ36O2S4MQ38Q1qQ1CQ2gfUQ39O2S4NQ3;Q4Ln0100000020000n0100000020000Q1qQ1CQ4MQ3<Q1qQ1CQ4NQ3=Q4Ln0100000020000n0100000020000Q1qQ10Q4MQ3>Q1qQ10Q4NQ14Q3An0100000020000n0100000020000O:Q4Hf1n011210004011112M012012N12OpB012PQ1@Q2~fSfQfRQ4=fGQ1OQ4>Q16Q17O1O2S4OQ30Q1CQ1CQ31Q1AfQO1Q14fRQ32Q1JQ16Q17O1fHQ34O4Q1BO5O3S4PQ1qQ1CQ2gfSQ36O2S4QQ38Q1qQ1CQ2gfSQ39O2S4RQ3;Q4Pn0100000020000n0100000020000Q1qQ1CQ4QQ3<Q1qQ1CQ4RQ3=Q4Pn0100000020000n0100000020000Q1qQ10Q4QQ3>Q1qQ10Q4RQ14Q3An0100000020000n0100000020000S4SO:Q4?O2Q47f1O6Q1>Q11Q2~fSfQfRQ4=fGQ4OQ30Q1CQ1CQ31Q1AfQO1Q14fRQ33Q33Q33Q33Q33Q33Q33Q33Q33Q33Q33Q33Q33Q33Q34Q16Q2TQ17O1O1S4TfHQ16Q17O1O1S4UO3S4VQ16Q18Q17O1O1S4WQ2JQ33Q34Q4TQ4UQ4TO4fHQ4TO1O2S4XO3S4YQ16Q2kO1S4ZQ2JQ33Q4VQ4WQ4XQ4WO4fHQ4WO1O2S4[O3S4\Q16Q3?O1S4]Q2JQ33Q4YQ4ZQ4[Q4ZO4fHQ4ZO1O2S4^O3S4_Q16Q2TQ18Q17O1O1S4`O1S4aQ2JQ33Q4\Q4]Q4^Q4]O4fHQ4]O1O2S4bO3S4cQ1:Q2JQ33Q4_Q4aQ4bQ4aO4fHQ4aO1O2S4dO3S4eQ16Q2lO1S4fQ2JQ33Q4cQ1:Q4dQ1:O4fHQ1:O1O2S4gO3S4hQ16Q18Q2kO1O1S4iQ2JQ33Q4eQ4fQ4gQ4fO4fHQ4fO1O2S4jO3S4kQ16Q3@O1S4lQ2JQ33Q4hQ4iQ4jQ4iO4fHQ4iO1O2S4mO3S4nQ16Q18Q3?O1O1S4oQ2JQ33Q4kQ4lQ4mQ4lO4fHQ4lO1O2S4pO3S4qQ16Q2TQ4`O1O1S4rQ2JQ33Q4nQ4oQ4pQ4oO4fHQ4oO1O2S4sO3S4tQ16Q18Q4`O1O1S4uQ2JQ33Q4qQ4rQ4sQ4rO4fHQ4rO1O2S4vO3S4wQ16Q2TQ19O1O1S4xQ2JQ33Q4tQ4uQ4vQ4uO4fHQ4uO1O2S4yO3Q2?Q2JQ33Q4wQ4xQ4yQ4xO4fHQ4xO1O2O3Q1BO5O3S4zQ1qQ1CQ4QQ38Q1qQ1CQ4RQ3;Q4zn0100000020001n0100000020001Q1qQ1CQ4QQ3<Q1qQ1CQ4RQ3=Q4zn0100000020001n0100000020001Q4SO:fNO3Q1>Q11Q2~fTfRfSQ4AfHQ4CQ30Q1CQ1CQ31Q1AfRO1Q14fSQ33Q33Q33Q33Q33Q33Q33Q33Q33Q33Q33Q33Q33Q33Q34Q4TfIQ16Q17O1O1S4{O3S4|Q4WQ2JQ33Q34Q4TQ4{Q4TO4fIQ4TO1O2S4}O3S4~Q4ZQ2JQ33Q4|Q4WQ4}Q4WO4fIQ4WO1O2S50O3S51Q4]Q2JQ33Q4~Q4ZQ50Q4ZO4fIQ4ZO1O2S52O3S53Q4aQ2JQ33Q51Q4]Q52Q4]O4fIQ4]O1O2S54O3S55Q1:Q2JQ33Q53Q4aQ54Q4aO4fIQ4aO1O2S56O3S57Q4fQ2JQ33Q55Q1:Q56Q1:O4fIQ1:O1O2S58O3S59Q4iQ2JQ33Q57Q4fQ58Q4fO4fIQ4fO1O2S5:O3S5;Q4lQ2JQ33Q59Q4iQ5:Q4iO4fIQ4iO1O2S5<O3S5=Q4oQ2JQ33Q5;Q4lQ5<Q4lO4fIQ4lO1O2S5>O3S5?Q4rQ2JQ33Q5=Q4oQ5>Q4oO4fIQ4oO1O2S5@O3S5AQ4uQ2JQ33Q5?Q4rQ5@Q4rO4fIQ4rO1O2S5BO3S5CQ4xQ2JQ33Q5AQ4uQ5BQ4uO4fIQ4uO1O2S5DO3Q2?Q2JQ33Q5CQ4xQ5DQ4xO4fIQ4xO1O2O3Q1BO5O3S5EQ1qQ1CQ4EQ38Q1qQ1CQ4FQ3;Q5En0100000020001n0100000020001Q1qQ1CQ4EQ3<Q1qQ1CQ4FQ3=Q5En0100000020001n0100000020001Q4GO:fOO3Q1>Q12Q3BQ14Q14fBQ14Q4JQ14Q3CQ4KfBfJfQO;fOO3Q1xQ11Q2~fVfTfUQ1qQ10Q2vQ1qQ10Q2vfJfSO2fJfSn0100000020000S5FfCO2S5GfCQ5Fn0100000020000S5HfJQ1OQ2uQ16Q17O1Q5HO2Q16Q17O1O2Q30Q1CQ1CQ31Q1AfTO1Q14fUQ33Q33Q33Q33Q33Q33Q33Q33Q33Q33Q33Q33Q33Q33Q34Q4TfKQ16Q17O1O1S5IO3S5JQ4WQ2JQ33Q34Q4TQ5IQ4TO4fKQ4TO1O2S5KO3S5LQ4ZQ2JQ33Q5JQ4WQ5KQ4WO4fKQ4WO1O2S5MO3S5NQ4]Q2JQ33Q5LQ4ZQ5MQ4ZO4fKQ4ZO1O2S5OO3S5PQ4aQ2JQ33Q5NQ4]Q5OQ4]O4fKQ4]O1O2S5QO3S5RQ1:Q2JQ33Q5PQ4aQ5QQ4aO4fKQ4aO1O2S5SO3S5TQ4fQ2JQ33Q5RQ1:Q5SQ1:O4fKQ1:O1O2S5UO3S5VQ4iQ2JQ33Q5TQ4fQ5UQ4fO4fKQ4fO1O2S5WO3S5XQ4lQ2JQ33Q5VQ4iQ5WQ4iO4fKQ4iO1O2S5YO3S5ZQ4oQ2JQ33Q5XQ4lQ5YQ4lO4fKQ4lO1O2S5[O3S5\Q4rQ2JQ33Q5ZQ4oQ5[Q4oO4fKQ4oO1O2S5]O3S5^Q4uQ2JQ33Q5\Q4rQ5]Q4rO4fKQ4rO1O2S5_O3S5`Q4xQ2JQ33Q5^Q4uQ5_Q4uO4fKQ4uO1O2S5aO3Q2?Q2JQ33Q5`Q4xQ5aQ4xO4fKQ4xO1O2O3Q1BO5O3S5bQ1qQ1CQ2gfVQ36O2S5cQ38Q1qQ1CQ2gfVQ39O2S5dQ3;Q5bn0100000020001n0100000020001Q1qQ1CQ5cQ3<Q1qQ1CQ5dQ3=Q5bn0100000020001n0100000020001Q1qQ10Q5cQ3>Q1qQ10Q5dQ14Q3An0100000020000n0100000020000O:S5eQ11Q13Q3Ff0O1Q1:O2pB012NQ5GQ1qQ1qQ1>Q1qQ2tfXQ2uQ16Q17O1Q1qQ10f0fEQ1qQ10Q2vfLfUO2S5ffLfUn0100000020000n0100000020000O2O2Q3oO3Q13Q1qQ10f1fFQ1qQ10Q2vfMfVO2fMfVn0100000020000n0100000020000Q1:O2pB112Xf0Q1>Q1qQ2tfWQ2uQ16Q17O1fDO2O2Q3oO3Q5fQ1qQ1qQ13fGQ1:O2f0Q1VQ10Q2xQ2yQ16Q17O1fMfNO4S5gO2Q1>Q10fFQ5gO3S5heQ5hQ1VQ10Q1DQ1KQ1LfOO3S5iO2Q1>Q10fNQ5iO3S5jeQ5jQ10Q1YQ1ZO1Q1[Q1ZO1Q1]Q1^Q10O1Q1_Q1`Q10O1Q1aQ1bQ1bQ1cQ1oQ1lQ1bO1Q1oO8Q1pQ1spB2122pB2123pB2124pB0125S5kQ10Q2eQ1tpB1000pB1125S5lf0fIfHO2pB2126pB2127pB212US5mQ5mi2Y1bn0112Y00020101pB212YpB012XQ1>Q1qQ2tfWQ2uQ16Q17O1Q1qQ10Q2vfKfTO2fKfTn0100000020000O2O2Q3oO3Q5fQ1qQ1qQ1>Q1qQ2tfZQ2uQ16Q17O1Q1qQ10f0fNfWn0100000020000O2O2Q3oO3Q13Q1qQ10f1fOfXn0100000020000Q1:O2pB112Xf0Q1>Q1qQ2tfYQ2uQ16Q17O1fMO2O2Q3oO3Q1VQ10Q2xQ2yQ16Q17O1fNfOO4S5nO2Q1>Q10fGQ5nO3S5oeS5pQ5oQ1VQ10Q1DQ1KQ1LfPO3S5qO2Q1>Q10fOQ5qO3S5reS5sQ5rQ5kQ5lf0fQfPO2pB2126pB2127pB212UpB012XQ1>Q1qQ2tfYQ2uQ16Q17O1fVO2O2Q3oO3Q5pQ5oQ5sQ5rp-0Q10Q1YQ1ZO1Q1[Q1ZO1Q1]Q1^Q10O1Q1_Q1`Q10O1Q1aQ1bQ1bQ1cQ2RQ1`Q10O1Q1aQ1bQ1bQ1cQ3[Q1`Q10O1Q1aQ1bQ1bQ1cf3O6Q1oO7Q1lQ1bO1Q1oO8Q1pQ1spB2122pB2123pB2124pB0125pB012Rp-0Q10Q15f1Q2eO2Q1tpB1000pB1125pB112Rf0Q13Q16Q17O1fZO2fZfUO3pB2126pB2127pB212UpB012Xn0112Y00020101f1O1pB212YpB012Xn0112Y00020101f6O1pB212YQ13Q3FQ5eO1Q1:O2efQf1O6i2Z2_HpB012Zi2[3Hc'pB012[f0O1pB212Jf0O1pB212JpB012LpB012Xn0112Y01020101f0f2O2pB212XpB212YpB012LpB012Wn0112Y01020101f0f2O2pB212WpB212YpB012LpB012DpB012Kf0O1Q1>Q2pQ10O1Q2qQ1KQ16Q17O1Q16Q17O1f;O4Q1lQ10O1O3Q1>Q1?Q2sQ1@fBfAO2O3Q1>Q3IQ3JQ3FfCO1Q1:O2Q3KO3Q1xQ1?Q2sQ3nQ3NQ3cf1O6Q3LQ3OpB212?pB012JQ13Q3FfCO1Q1:O2epB012LpB012Dn10112G01021112:01f0f4O2pB212DpB212Gi2\3HmnpB212\i2]2mnpB212]pB012LpB0128f0O1i2^1rn10212Y12^01021112P1112=f5O1pB212YpB212^i2_4Hmx7pB212_i2`2mxpB212`i2a4cnt0pB212apB012LpB012Ci2b2HrpB012bi2c2HcpB012cpB012OpB012Ni2d2t0pB012di2e5root0pB012ei2f5codespB012fi2g4lenspB012gi2h2typB012ho").
Qed.

Lemma codes_build_root7_gen : forall ty lens codes root0 t0 o,
  0 <= codes -> 1 <= root0 <= 7 ->
  (forall i, 0 <= i < codes -> lens i <= 7) ->
  it_model ty lens codes root0 t0 = Some o -> o_ret o = 0 -> o_bits o <= 7.
Proof.
  intros ty lens codes root0 t0 o Hc Hr Hl7 Hm Hret.
  unfold it_model in Hm.
  destruct (it_pre ty lens codes root0 t0) as [ | temp | | c st] eqn:Hpre.
  - injection Hm as <-. cbn [o_ret] in Hret. lia.
  - injection Hm as <-. cbn [o_bits]. lia.
  - injection Hm as <-. cbn [o_ret] in Hret. lia.
  - pose proof (it_pre_root_le7 ty lens codes root0 t0 c st Hc Hr Hl7 Hpre) as Hx.
    destruct (it_loop (S (Z.to_nat codes)) c st) as [[st'|st'|tt]|] eqn:Hlo; try discriminate Hm.
    + injection Hm as <-. cbn [o_bits]. exact Hx.
    + injection Hm as <-. cbn [o_ret] in Hret. lia.
Qed.

Lemma codes_build_root7 : forall lens t0 o,
  it_wf CT_CODES lens 19 7 -> (forall i, 0 <= i < 19 -> lens i <= 7) ->
  it_model CT_CODES lens 19 7 t0 = Some o -> o_ret o = 0 -> o_bits o <= 7.
Proof.
  intros lens t0 o _ Hl7 Hm Hret.
  exact (codes_build_root7_gen CT_CODES lens 19 7 t0 o ltac:(lia) ltac:(lia) Hl7 Hm Hret).
Qed.
