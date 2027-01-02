(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.PngModel Require Import
  Base Bits Chunk ZBitsOut BwStream Trees BtWin BtTerm CbEmit CbFold
  SendItems SendGo ScanCount ScanBase HuffCover ClStream
  BtBlSide BtCensus1 BtCensus2 BtSized BtPass1 BtPass2.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import ZReproL0 SwTally
  ZReproG6A ZReproG6C ZReproG6D ZReproG6E ZReproG6G ZReproG6N.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.ZHO Require Import ZHOStmt ZHOMain ZHOOl.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_ZHOCaseB () := "I47Corelib7Numbers7BinNums1Z00C47Corelib4Init5Logic8eq_ind_rC56Stdlib6ZArith6BinInt1Z3addC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5BtWin4wsumK47Corelib7Numbers7BinNums1Z01K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01C56Stdlib6ZArith6BinInt1Z6of_natC47Corelib4Init3Nat3addI47Corelib4Init5Logic2eq00K47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03K47Corelib7Numbers7BinNums8positive01K47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula04I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op201K47Corelib4Init9Datatypes4unit01C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7BtPass28wsum_appI:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Trees3TSt00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Trees3Tok00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Trees4cEncC56Stdlib6ZArith6BinInt1Z2leC47Corelib4Init9Datatypes6lengthI47Corelib4Init5Logic2or00C56Stdlib6ZArith6BinInt1Z2ltC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Trees:ts_blcountC89OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit7SwTally7FreqInvC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Trees5t_lenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Trees8ts_treesC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Trees4TK_DC47Corelib4Init5Logic5proj1I47Corelib4Init5Logic3and00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Trees7L_CODESC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Trees6t_freqC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Trees4TK_LC89OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit7SwTally7count_LC56Stdlib6ZArith6BinInt1Z3eqbC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Trees9END_BLOCKC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Trees7D_CODESC89OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit7SwTally7count_DC47Corelib4Init5Logic5proj2C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3ZHO8ZHOCaseB<zho_count256C56Stdlib6ZArith6BinInt1Z8eqb_reflC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegK46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega=RingMicromega3Op205C47Corelib4Init5Logic3notC47Corelib4Init5Logic6eq_symK47Corelib4Init9Datatypes4bool02C56Stdlib6ZArith6BinInt1Z7eqb_neqC47Corelib4Init5Logic6eq_indK46Stdlib9micromega5Tauto8GFormula08K47Corelib4Init9Datatypes6option02C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Trees8sd_elemsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Trees=sd_max_lengthC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z3powI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegK46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega7EnvRing5PExpr04K46Stdlib9micromega7EnvRing5PExpr07K47Corelib7Numbers7BinNums1N02C56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z3subC89OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit9ZReproG6G@build_tree_shapeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Trees:ts_maxcodeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Trees:build_treeI47Corelib4Init5Logic5False00K47Corelib4Init5Logic4True01C47Corelib4Init5Logic9False_indC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel8BtBlSideEbuild_tree_tree_otherI:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Trees4Tree00C56Stdlib6ZArith6BinInt1Z3lebC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5BtWin3indC47Corelib4Init9Datatypes4negbC56Stdlib6ZArith6BinInt1Z6leb_leC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3ZHO8ZHOCaseB?zho_ind_two_invI47Corelib4Init5Logic2ex00C46Stdlib4Bool4Bool=negb_true_iffC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Trees7bt_initC56Stdlib6ZArith6BinInt1Z6to_natC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Trees7ts_heapC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Trees8ts_depthK47Corelib7Numbers7BinNums1Z03I47Corelib4Init9Datatypes4prod00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel4Base4zarrK47Corelib4Init9Datatypes4prod01C46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith6BinInt1Z3maxC46Stdlib9micromega;ZifyClasses5mkrelC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses5mkappI47Corelib4Init9Datatypes3nat00C46Stdlib9micromega;ZifyClasses6mkapp2C56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addC46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqC56Stdlib6ZArith6BinInt1Z8max_specC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel9BtCensus2Cbt_init_census_callI:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel9BtCensus27InitOut00C56Stdlib6ZArith6BinInt1Z;lt_ge_casesC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel9BtCensus27io_gapzK46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega5Tauto8GFormula0:K46Stdlib9micromega5Tauto4kind02K46Stdlib9micromega5Tauto8GFormula01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel9BtCensus2:live_totalC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3ZHO8ZHOCaseB?zho_ind_two_ge2C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel9BtCensus26live_bC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel9BtCensus2;live_b_trueC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel9BtCensus28io_totalC56Stdlib6ZArith6BinInt1Z8le_transC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5BtWin7wsum_leC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5BtWin7ind_0_1K46Stdlib9micromega5Tauto8GFormula03C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7BtPass1;wsum_const1C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Trees9bt_force2C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Trees8sd_streeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Trees9ts_optlenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Trees:ts_statlenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Trees9t_setfreqC56Stdlib6ZArith6BinInt1Z3ltbC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel4Base4zsetC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Trees3u64I47Corelib4Init9Datatypes6option00C47Corelib4Init5Logic7f_equalC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Trees7bt_loopC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Trees9HEAP_SIZEK:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Trees4BtSt01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Trees:bt_heapifyC56Stdlib6ZArith6BinInt1Z3divI:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Trees4BtSt00K47Corelib4Init9Datatypes6option01C89OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit7SwTally>count_D_nonnegC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3ZHO8ZHOCaseB=zho_countD_leC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3ZHO8ZHOCaseB:zho_lm_totC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5BtWin;wsum_nonnegC89OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit7SwTally>count_L_nonnegC46Stdlib9micromega9SatDivModCZ_div_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z7div_modC56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC56Stdlib6ZArith6BinInt1Z=mod_neg_boundC56Stdlib5omega8PreOmega1Z;div_0_r_extC56Stdlib5omega8PreOmega1Z;mod_0_r_extK47Corelib4Init9Datatypes4list02K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega:ZMicromega;ZArithProof01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5BtWin8wsum_extC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3ZHO7ZHOStmt8zho_liveC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3ZHO8ZHOCaseB7zho_CD2C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3ZHO7ZHOMainHbuild_tree_cost_opt_mainC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3ZHO8ZHOCaseBCzho_kraft_CD2_boundC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3ZHO7ZHOStmt8zho_costC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3ZHO7ZHOStmt5ZHO_KC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3ZHO8ZHOCaseB>zho_wsum_scaleI46Stdlib;setoid_ring<Ring_polynom5PExpr00C46Stdlib;setoid_ring:ZArithRing>Zr_ring_lemma1C46Stdlib;setoid_ring8Ring_tac@ring_subst_niterK46Stdlib;setoid_ring<Ring_polynom5PExpr07K46Stdlib;setoid_ring<Ring_polynom5PExpr04K46Stdlib;setoid_ring<Ring_polynom5PExpr03C46Stdlib;setoid_ring<Ring_polynom>mk_monpol_listC56Stdlib6ZArith6BinInt1Z3oppC56Stdlib6ZArith6BinInt1Z7quotremI46Stdlib;setoid_ring<Ring_polynom3Mon00I46Stdlib;setoid_ring<Ring_polynom3Pol00C46Stdlib;setoid_ring<Ring_polynom3PeqC46Stdlib;setoid_ring<Ring_polynom:norm_substC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel6BtTermBbt_loop_terminatesC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Trees6b_hlenK46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01C56Stdlib6ZArith6BinInt1Z6leb_gtC56Stdlib6ZArith6BinInt1Z8eqb_specI47Corelib4Init9Datatypes7reflect00K47Corelib4Init5Logic2or01K47Corelib4Init5Logic2or02C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3ZHO8ZHOCaseB=zho_d_corner'K46Stdlib9micromega:ZMicromega;ZArithProof03K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega=RingMicromega5Psatz07C89OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit9ZReproG6N8toks_extC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Trees5TK_BLC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3ZHO8ZHOCaseB7zq_deadC47Corelib4Init9Datatypes3sndC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Trees=build_bl_treeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Trees;extra_lbitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Trees;extra_dbitsC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3ZHO5ZHOOl3S2MC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3ZHO5ZHOOl:zho_bldescC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3ZHO8ZHOCaseB5zq_t8C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3ZHO8ZHOCaseB8zq_mainLC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3ZHO8ZHOCaseB7zho_CL2C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3ZHO8ZHOCaseB8zq_mainDC46Stdlib9micromega;ZifyClasses:impl_morphC46Stdlib9micromega;ZifyClasses9and_morphC46Stdlib9micromega;ZifyClasses6eq_iffC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega8ZifyInst7Inj_Z_ZC89OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit9ZReproG6C:wsum_deltaC89OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit9ZReproG6C9wsum_plusK46Stdlib;setoid_ring<Ring_polynom5PExpr05C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3ZHO8ZHOCaseB:zho_bl_capC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3ZHO8ZHOCaseB;zho_dom_maxC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3ZHO8ZHOCaseB7zho_domC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3ZHO8ZHOCaseB=zho_dom_rangeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3ZHO8ZHOCaseB;zho_sec_maxC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3ZHO8ZHOCaseB7zho_secC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3ZHO8ZHOCaseB=zho_sec_rangeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3ZHO8ZHOCaseB8zho_certC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3ZHO8ZHOCaseB>zho_sec_ne_domC56Stdlib6ZArith6BinInt1Z6ltb_geC56Stdlib6ZArith6BinInt1Z6ltb_ltC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3ZHO8ZHOCaseB?zho_wsum_split3C89OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit9ZReproG6C<g6_wsum_zero".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** The comparison family (rank-adaptive) *)

(** the mass-dominant length code of the ENTRY L tree (>= 257 always) *)
Definition zho_dom (t : Tree) : Z :=
  fold_left (fun best c => if t_freq t best <? t_freq t c then c else best)
            (map Z.of_nat (seq 258 28)) 257.

Definition zho_CL (t : Tree) (n : Z) : Z :=
  if Z.eqb n (zho_dom t) then 2
  else if Z.eqb n 256 then 3
  else if Z.ltb n 256 then 9 else 10.

Definition zho_CD (n : Z) : Z := 5.

Lemma zho_fold_dom_in : forall (t : Tree) (l : list Z) (acc : Z),
  In (fold_left (fun best c => if t_freq t best <? t_freq t c then c else best)
        l acc) (acc :: l).
Proof.
  intros t l. induction l as [|c l IH]; intro acc.
  - left. reflexivity.
  - cbn [fold_left].
    destruct (t_freq t acc <? t_freq t c).
    + destruct (IH c) as [E|Hin]; [right; left; exact E | right; right; exact Hin].
    + destruct (IH acc) as [E|Hin]; [left; exact E | right; right; exact Hin].
Qed.

Lemma zho_fold_dom_ge : forall (t : Tree) (l : list Z) (acc x : Z),
  In x (acc :: l) ->
  t_freq t x
  <= t_freq t (fold_left
        (fun best c => if t_freq t best <? t_freq t c then c else best) l acc).
Proof.
  intros t l. induction l as [|c l IH]; intros acc x Hin.
  - destruct Hin as [<-|[]]. cbn [fold_left]. lia.
  - cbn [fold_left].
    destruct (Z.ltb_spec (t_freq t acc) (t_freq t c)) as [Hlt|Hge].
    + destruct Hin as [<-|[<-|Hin]].
      * eapply Z.le_trans; [apply Z.lt_le_incl; exact Hlt|].
        apply (IH c c). left; reflexivity.
      * apply (IH c c). left; reflexivity.
      * apply (IH c x). right; exact Hin.
    + destruct Hin as [<-|[<-|Hin]].
      * apply (IH acc acc). left; reflexivity.
      * eapply Z.le_trans; [exact Hge|].
        apply (IH acc acc). left; reflexivity.
      * apply (IH acc x). right; exact Hin.
Qed.

Lemma zho_dom_range : forall t, 257 <= zho_dom t <= 285.
Proof.
  intro t. unfold zho_dom.
  pose proof (zho_fold_dom_in t (map Z.of_nat (seq 258 28)) 257) as Hin.
  destruct Hin as [E|Hin].
  - rewrite <- E. lia.
  - apply in_map_iff in Hin. destruct Hin as (m & Em & Hm).
    apply in_seq in Hm. rewrite <- Em. lia.
Qed.

Lemma zho_dom_max : forall t c, 257 <= c <= 285 ->
  t_freq t c <= t_freq t (zho_dom t).
Proof.
  intros t c Hc. unfold zho_dom.
  apply zho_fold_dom_ge.
  destruct (Z.eqb_spec c 257) as [->|Hne].
  - left; reflexivity.
  - right. apply in_map_iff. exists (Z.to_nat c).
    split; [lia|]. apply in_seq. lia.
Qed.

(** the SECOND-ranked length code: argmax excluding [zho_dom] (coarse2
    family; countersigned repair of the {3,4} dominance-boundary kink) *)
Definition zho_sec (t : Tree) : Z :=
  fold_left (fun best c =>
               if Z.eqb c (zho_dom t) then best
               else if t_freq t best <? t_freq t c then c else best)
            (map Z.of_nat (seq 258 28))
            (if Z.eqb (zho_dom t) 257 then 258 else 257).

Lemma zho_fold_sec_inv : forall (t : Tree) (d : Z) (l : list Z) (acc : Z),
  acc <> d ->
  In (fold_left (fun best c => if Z.eqb c d then best
                               else if t_freq t best <? t_freq t c then c
                               else best) l acc) (acc :: l)
  /\ fold_left (fun best c => if Z.eqb c d then best
                              else if t_freq t best <? t_freq t c then c
                              else best) l acc <> d
  /\ t_freq t acc
     <= t_freq t (fold_left (fun best c => if Z.eqb c d then best
                                           else if t_freq t best <? t_freq t c
                                                then c else best) l acc)
  /\ (forall x, In x l -> x <> d ->
      t_freq t x
      <= t_freq t (fold_left (fun best c => if Z.eqb c d then best
                                            else if t_freq t best <? t_freq t c
                                                 then c else best) l acc)).
Proof.
  intros t d l. induction l as [|c l IH]; intros acc Hacc.
  - cbn [fold_left]. repeat split.
    + left; reflexivity.
    + exact Hacc.
    + lia.
    + intros x [] _.
  - cbn [fold_left].
    destruct (Z.eqb_spec c d) as [->|Hcd].
    + destruct (IH acc Hacc) as (Hin & Hnd & Hge & Hall).
      repeat split.
      * destruct Hin as [E|Hin'];
          [left; exact E | right; right; exact Hin'].
      * exact Hnd.
      * exact Hge.
      * intros x [->|Hx] Hxd; [congruence | exact (Hall x Hx Hxd)].
    + destruct (Z.ltb_spec (t_freq t acc) (t_freq t c)) as [Hlt|Hge0].
      * destruct (IH c Hcd) as (Hin & Hnd & Hge & Hall).
        repeat split.
        -- destruct Hin as [E|Hin'];
             [right; left; exact E | right; right; exact Hin'].
        -- exact Hnd.
        -- eapply Z.le_trans; [apply Z.lt_le_incl; exact Hlt | exact Hge].
        -- intros x [->|Hx] Hxd; [exact Hge | exact (Hall x Hx Hxd)].
      * destruct (IH acc Hacc) as (Hin & Hnd & Hge & Hall).
        repeat split.
        -- destruct Hin as [E|Hin'];
             [left; exact E | right; right; exact Hin'].
        -- exact Hnd.
        -- exact Hge.
        -- intros x [->|Hx] Hxd;
             [eapply Z.le_trans; [exact Hge0 | exact Hge]
             | exact (Hall x Hx Hxd)].
Qed.

Lemma zho_sec_init_ne : forall t,
  (if Z.eqb (zho_dom t) 257 then 258 else 257) <> zho_dom t.
Proof.
  intro t. destruct (Z.eqb_spec (zho_dom t) 257) as [E|Hne]; lia.
Qed.

Lemma zho_sec_range : forall t, 257 <= zho_sec t <= 285.
Proof.
  intro t. unfold zho_sec.
  destruct (zho_fold_sec_inv t (zho_dom t) (map Z.of_nat (seq 258 28))
              (if Z.eqb (zho_dom t) 257 then 258 else 257)
              (zho_sec_init_ne t)) as (Hin & _ & _ & _).
  destruct Hin as [E|Hin'].
  - rewrite <- E. destruct (Z.eqb_spec (zho_dom t) 257); lia.
  - apply in_map_iff in Hin'. destruct Hin' as (m & Em & Hm).
    apply in_seq in Hm. rewrite <- Em. lia.
Qed.

Lemma zho_sec_ne_dom : forall t, zho_sec t <> zho_dom t.
Proof.
  intro t. unfold zho_sec.
  destruct (zho_fold_sec_inv t (zho_dom t) (map Z.of_nat (seq 258 28))
              (if Z.eqb (zho_dom t) 257 then 258 else 257)
              (zho_sec_init_ne t)) as (_ & Hnd & _ & _).
  exact Hnd.
Qed.

Lemma zho_sec_max : forall t c, 257 <= c <= 285 -> c <> zho_dom t ->
  t_freq t c <= t_freq t (zho_sec t).
Proof.
  intros t c Hc Hcd. unfold zho_sec.
  (* decide the init literal FIRST so the invariant's instantiation and the
     goal share one spelling (unifying mismatched inits converts two huge
     folds and hangs) *)
  destruct (Z.eqb_spec (zho_dom t) 257) as [Ed|Hnd].
  - (* dom = 257: init = 258, and c <> 257 *)
    change (if true then 258 else 257) with 258.
    rewrite Ed in Hcd.
    destruct (zho_fold_sec_inv t (zho_dom t) (map Z.of_nat (seq 258 28))
                258 ltac:(lia)) as (_ & _ & _ & Hall).
    apply Hall; [|rewrite Ed; exact Hcd].
    apply in_map_iff. exists (Z.to_nat c).
    split; [lia|]. apply in_seq. lia.
  - (* dom <> 257: init = 257 *)
    change (if false then 258 else 257) with 257.
    destruct (zho_fold_sec_inv t (zho_dom t) (map Z.of_nat (seq 258 28))
                257 ltac:(lia)) as (_ & _ & Hge & Hall).
    destruct (Z.eqb_spec c 257) as [->|Hne257].
    + exact Hge.
    + apply Hall; [|exact Hcd].
      apply in_map_iff. exists (Z.to_nat c).
      split; [lia|]. apply in_seq. lia.
Qed.

(** sum helpers *)
Lemma zho_wsum_le_pt : forall (f g : Z -> Z) lo n,
  (forall i, lo <= i < lo + Z.of_nat n -> f i <= g i) ->
  wsum f lo n <= wsum g lo n.
Proof.
  intros f g lo n; revert lo; induction n as [|k IH]; intros lo Hpt;
    cbn [wsum]; [lia|].
  cbv beta.
  pose proof (Hpt lo ltac:(rewrite Nat2Z.inj_succ; lia)).
  pose proof (IH (lo + 1)
                ltac:(intros i Hi; apply Hpt; rewrite Nat2Z.inj_succ; lia)).
  lia.
Qed.

Lemma zho_ind_sum_le1 : forall (g : Z -> bool) lo n,
  (forall i j, lo <= i < lo + Z.of_nat n -> lo <= j < lo + Z.of_nat n ->
     i <> j -> g i = false \/ g j = false) ->
  wsum (fun i => ind (g i)) lo n <= 1.
Proof.
  intros g lo n; revert lo; induction n as [|k IH]; intros lo Hpw;
    cbn [wsum]; [lia|].
  cbv beta.
  destruct (g lo) eqn:Eg.
  - assert (Ht0 : wsum (fun i => ind (g i)) (lo + 1) k = 0).
    { apply g6_wsum_zero. intros p Hp.
      destruct (Hpw lo p ltac:(rewrite Nat2Z.inj_succ; lia)
                  ltac:(rewrite Nat2Z.inj_succ; lia) ltac:(lia)) as [E|E];
        [congruence | rewrite E; reflexivity]. }
    rewrite Ht0. cbn [ind]. lia.
  - cbn [ind].
    pose proof (IH (lo + 1)
                  ltac:(intros i j Hi Hj Hne;
                        apply Hpw; try (rewrite Nat2Z.inj_succ); lia)).
    lia.
Qed.

Lemma zho_ind_member_ge1 : forall (g : Z -> bool) lo n p,
  lo <= p < lo + Z.of_nat n -> g p = true ->
  1 <= wsum (fun i => ind (g i)) lo n.
Proof.
  intros g lo n; revert lo; induction n as [|k IH]; intros lo p Hp Hg.
  - cbn [Z.of_nat] in Hp. lia.
  - rewrite Nat2Z.inj_succ in Hp. cbn [wsum]. cbv beta.
    assert (Hnn : 0 <= wsum (fun i => ind (g i)) (lo + 1) k).
    { apply wsum_nonneg. intros i _. destruct (g i); cbn [ind]; lia. }
    destruct (Z.eq_dec p lo) as [->|Hne].
    + rewrite Hg. cbn [ind]. lia.
    + pose proof (IH (lo + 1) p ltac:(lia) Hg).
      destruct (g lo); cbn [ind]; lia.
Qed.

(** ** The tree-description cap *)

(** every send item carries exactly one code-length symbol *)
Lemma zho_items_syms_len : forall l,
  length (items_syms l) = length l.
Proof.
  induction l as [|it l IH]; [reflexivity|].
  unfold items_syms in *. cbn [flat_map].
  rewrite length_app, IH.
  destruct it; reflexivity.
Qed.

(** the per-symbol counts over [0,19) sum to at most the stream length *)
Lemma zho_hid_sum_le : forall (l : list Z),
  wsum (fun sy => hid_zcount sy l) 0 19 <= Z.of_nat (length l).
Proof.
  induction l as [|z l IH].
  - cbn [length]. cbn [Z.of_nat].
    rewrite (g6_wsum_zero (fun sy => hid_zcount sy []) 0 19); [lia|].
    intros p _. unfold hid_zcount. reflexivity.
  - cbn [length]. rewrite Nat2Z.inj_succ.
    rewrite (wsum_ext (fun sy => hid_zcount sy (z :: l))
               (fun sy => ind (Z.eqb z sy) + hid_zcount sy l) 0 19).
    2:{ intros p _. unfold hid_zcount.
        cbn [count_occ].
        destruct (Z.eq_dec z p) as [E|Hne];
          destruct (Z.eqb_spec z p) as [E'|Hne']; try congruence;
          cbn [ind]; lia. }
    rewrite wsum_plus.
    assert (Hle1 : wsum (fun sy => ind (Z.eqb z sy)) 0 19 <= 1).
    { apply zho_ind_sum_le1.
      intros i j _ _ Hne.
      destruct (Z.eqb_spec z i) as [->|Hzi]; [right|left].
      - destruct (Z.eqb_spec i j); [congruence | reflexivity].
      - destruct (Z.eqb_spec z i); [congruence | reflexivity]. }
    lia.
Qed.

(** the amortized item-count bound: at most one item per scanned slot *)
Lemma zho_send_items_len : forall fuel t maxc n prev next count mc mn,
  0 <= count -> 3 <= mn -> n <= maxc + 1 ->
  Z.of_nat (length (send_items fuel t maxc n prev next count mc mn))
  <= (maxc + 1 - n) + count + 1.
Proof.
  induction fuel as [|f IH]; intros t maxc n prev next count mc mn Hc Hmn Hn.
  - cbn [send_items length]. cbn [Z.of_nat]. lia.
  - cbn [send_items]. cbv zeta.
    destruct (Z.ltb_spec maxc n) as [Hlt|Hge].
    + cbn [length]. cbn [Z.of_nat]. lia.
    + destruct ((count + 1 <? mc) && (next =? t_len t (n + 1)))%bool eqn:Erun.
      * (* the run continues *)
        pose proof (IH t maxc (n + 1) prev (t_len t (n + 1)) (count + 1)
                      mc mn ltac:(lia) Hmn ltac:(lia)).
        lia.
      * (* a flush, then the tail *)
        rewrite length_app, Nat2Z.inj_add.
        set (mc' := if Z.eqb (t_len t (n + 1)) 0 then 138
                    else if Z.eqb next (t_len t (n + 1)) then 6 else 7) in *.
        set (mn' := if Z.eqb (t_len t (n + 1)) 0 then 3
                    else if Z.eqb next (t_len t (n + 1)) then 3 else 4) in *.
        assert (Hmn' : 3 <= mn').
        { unfold mn'.
          destruct (Z.eqb (t_len t (n + 1)) 0); [lia|].
          destruct (Z.eqb next (t_len t (n + 1))); lia. }
        pose proof (IH t maxc (n + 1) next (t_len t (n + 1)) 0
                      mc' mn' ltac:(lia) Hmn' ltac:(lia)) as Hrec.
        assert (Hit : Z.of_nat (length
                 (if count + 1 <? mn then
                    repeat (CLit (Z.to_nat next)) (Z.to_nat (count + 1))
                  else if negb (next =? 0) then
                    (if negb (next =? prev)
                     then [CLit (Z.to_nat next);
                           CRep (Z.to_nat next) (Z.to_nat (count + 1 - 1))]
                     else [CRep (Z.to_nat next) (Z.to_nat (count + 1))])
                  else if count + 1 <=? 10 then [CZ3 (Z.to_nat (count + 1))]
                  else [CZ11 (Z.to_nat (count + 1))]))
                <= count + 1).
        { destruct (Z.ltb_spec (count + 1) mn) as [Hsh|Hlong].
          - rewrite repeat_length. lia.
          - destruct (negb (next =? 0)).
            + destruct (negb (next =? prev)); cbn [length]; lia.
            + destruct (count + 1 <=? 10); cbn [length]; lia. }
        lia.
Qed.

Lemma zho_wsum_scale : forall (c : Z) (f : Z -> Z) lo n,
  wsum (fun i => c * f i) lo n = c * wsum f lo n.
Proof.
  intros c f lo n; revert lo; induction n as [|k IH]; intro lo;
    cbn [wsum]; [lia|].
  cbv beta. rewrite IH. lia.
Qed.

(** extra_blbits is at most 7 (the general range says 16; this sharpens it) *)
Definition zho_eblb_at (c : Z) : bool :=
  (0 <=? extra_blbits c) && (extra_blbits c <=? 7).

Lemma zho_eblb_all : forallb zho_eblb_at (zseq 19 0) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma zho_extra_blbits_le7 : forall c, 0 <= c < 19 ->
  0 <= extra_blbits c <= 7.
Proof.
  intros c Hc.
  pose proof (forallb_zseq' zho_eblb_at 19 19 c
                ltac:(vm_compute; reflexivity) zho_eblb_all Hc) as H.
  unfold zho_eblb_at in H.
  apply andb_true_iff in H as [H1 H2].
  apply Z.leb_le in H1. apply Z.leb_le in H2. lia.
Qed.

(** the generic per-tree description bound: nothing about T is needed *)
Lemma zho_bldesc_bound : forall (T : Tree) (maxc : Z) (blt : Tree),
  (forall sy, 0 <= sy < 19 -> 0 <= t_len blt sy <= 7) ->
  -1 <= maxc ->
  wsum (fun sy => hid_zcount sy (items_syms (send_tree_items T maxc))
                  * (t_len blt sy + extra_blbits sy)) 0 19
  <= 14 * (maxc + 2).
Proof.
  intros T maxc blt Hbl Hmc.
  eapply Z.le_trans.
  { apply (zho_wsum_le_pt
             (fun sy => hid_zcount sy (items_syms (send_tree_items T maxc))
                        * (t_len blt sy + extra_blbits sy))
             (fun sy => 14 * hid_zcount sy
                          (items_syms (send_tree_items T maxc)))
             0 19).
    intros sy Hsy.
    change (Z.of_nat 19) with 19 in Hsy.
    pose proof (hid_nonneg sy (items_syms (send_tree_items T maxc))).
    pose proof (Hbl sy ltac:(lia)).
    pose proof (zho_extra_blbits_le7 sy ltac:(lia)).
    nia. }
  rewrite zho_wsum_scale.
  eapply Z.le_trans.
  { apply Z.mul_le_mono_nonneg_l; [lia|].
    apply zho_hid_sum_le. }
  rewrite zho_items_syms_len.
  unfold send_tree_items.
  destruct (Z.eqb (t_len T 0) 0).
  - eapply Z.le_trans;
      [apply Z.mul_le_mono_nonneg_l;
        [lia | apply zho_send_items_len; lia] | lia].
  - eapply Z.le_trans;
      [apply Z.mul_le_mono_nonneg_l;
        [lia | apply zho_send_items_len; lia] | lia].
Qed.

Lemma zho_bl_cap : forall ts toks,
  ts_optlen ts = 0 -> ts_statlen ts = 0 ->
  (forall b, b < 0 \/ 15 < b -> ts_blcount ts b = 0) ->
  FreqInv toks ts -> cEnc toks ->
  Z.of_nat (length toks) <= 16383 ->
  (forall v, 0 <= v < 19 -> t_freq (ts_trees ts TK_BL) v = 0) ->
  (forall i, 0 <= t_len (ts_trees ts TK_L) i) ->
  (forall i, 0 <= t_len (ts_trees ts TK_D) i) ->
  (14 + 3 * (S2M ts + 1)) + zho_bldesc ts TK_L + zho_bldesc ts TK_D
  <= 4551.
Proof.
  intros ts toks Hol Hsl Hbl HFI Henc Hlen HblZ HnnL HnnD.
  destruct (dispatch_counters ts toks Hol Hsl Hbl HFI Henc Hlen HblZ HnnL HnnD)
    as (OL & SL & _ & _ & _ & _ & Hmbi & HmcL & HmcD285 & _).
  unfold zho_bldesc, S2P, S2M in *.
  set (BL' := build_tree TK_L ts) in *.
  set (BD' := build_tree TK_D BL') in *.
  (* blcount hygiene down the pipeline *)
  assert (HelL : 3 <= sd_elems TK_L <= 286)
    by (change (sd_elems TK_L) with 286; lia).
  assert (HML : 1 <= sd_max_length TK_L <= 15)
    by (change (sd_max_length TK_L) with 15; lia).
  assert (HKL : 4 * (sd_elems TK_L - 1) < 2 ^ sd_max_length TK_L)
    by (change (sd_elems TK_L) with 286;
        change (sd_max_length TK_L) with 15; lia).
  destruct (build_tree_shape TK_L ts HelL HML HKL Hbl) as (_ & _ & HblBL & _).
  assert (HelD : 3 <= sd_elems TK_D <= 286)
    by (change (sd_elems TK_D) with 30; lia).
  assert (HMD : 1 <= sd_max_length TK_D <= 15)
    by (change (sd_max_length TK_D) with 15; lia).
  assert (HKD : 4 * (sd_elems TK_D - 1) < 2 ^ sd_max_length TK_D)
    by (change (sd_elems TK_D) with 30;
        change (sd_max_length TK_D) with 15; lia).
  destruct (build_tree_shape TK_D BL' HelD HMD HKD HblBL)
    as (HmcD30 & _ & HblBD & _).
  fold BD' in HmcD30, HblBD.
  (* the build_bl_tree pipeline, destructured *)
  set (tL := ts_trees BD' TK_L) in *.
  set (mcL := ts_maxcode BD' TK_L) in *.
  set (bl0 := ts_trees BD' TK_BL) in *.
  set (p1 := scan_tree tL mcL bl0) in *.
  set (s1' := set_tree TK_BL (snd p1) (set_tree TK_L (fst p1) BD')) in *.
  set (tD := ts_trees s1' TK_D) in *.
  set (mcD := ts_maxcode s1' TK_D) in *.
  set (bl1 := ts_trees s1' TK_BL) in *.
  set (p2 := scan_tree tD mcD bl1) in *.
  set (s2' := set_tree TK_BL (snd p2) (set_tree TK_D (fst p2) s1')) in *.
  set (s3 := build_tree TK_BL s2') in *.
  set (mbi := bbl_scan (Z.to_nat BL_CODES + 1) (ts_trees s3 TK_BL)
                (BL_CODES - 1)) in *.
  assert (EP : build_bl_tree BD'
               = (mbi, set_optlen
                         (u64 (ts_optlen s3 + 3 * (mbi + 1) + 5 + 5 + 4))
                         s3)).
  { unfold build_bl_tree. cbv zeta. reflexivity. }
  (* the BL build's shape: lens in [0,7] *)
  assert (Hbls2 : forall b, b < 0 \/ 15 < b -> ts_blcount s2' b = 0).
  { intros b Hb. unfold s2', s1'.
    rewrite !g6_bc_settree. apply HblBD. exact Hb. }
  assert (HelB : 3 <= sd_elems TK_BL <= 286)
    by (change (sd_elems TK_BL) with 19; lia).
  assert (HMB : 1 <= sd_max_length TK_BL <= 15)
    by (change (sd_max_length TK_BL) with 7; lia).
  assert (HKB : 4 * (sd_elems TK_BL - 1) < 2 ^ sd_max_length TK_BL)
    by (change (sd_elems TK_BL) with 19;
        change (sd_max_length TK_BL) with 7; lia).
  destruct (build_tree_shape TK_BL s2' HelB HMB HKB Hbls2)
    as (_ & HlenBL7 & _ & _).
  fold s3 in HlenBL7.
  change (sd_elems TK_BL) with 19 in HlenBL7.
  change (sd_max_length TK_BL) with 7 in HlenBL7.
  (* frames onto the dispatch-state projections *)
  rewrite EP. cbn [fst snd].
  rewrite !g6_tr_setoptlen, !g6_mc_setoptlen.
  assert (EblT : ts_trees s3 TK_BL = ts_trees s3 TK_BL) by reflexivity.
  assert (EmcD : ts_maxcode s3 TK_D = ts_maxcode BD' TK_D).
  { unfold s3.
    rewrite (build_tree_maxcode_other TK_BL s2' TK_D)
      by (intro E; discriminate E).
    unfold s2', s1'. rewrite !g6_mc_settree. reflexivity. }
  rewrite EmcD.
  (* the two description bounds *)
  pose proof (zho_bldesc_bound (ts_trees s3 TK_L) (ts_maxcode s3 TK_L)
                (ts_trees s3 TK_BL) HlenBL7) as HB_L.
  pose proof (zho_bldesc_bound (ts_trees s3 TK_D) (ts_maxcode BD' TK_D)
                (ts_trees s3 TK_BL) HlenBL7) as HB_D.
  (* maxcode ranges: L from dispatch (frame its spelling), D sharp *)
  assert (HmcLs3 : 0 <= ts_maxcode s3 TK_L <= 285).
  { revert HmcL. fold BL' BD'. rewrite EP. cbn [snd].
    rewrite g6_mc_setoptlen. exact (fun H => H). }
  change (sd_elems TK_D) with 30 in HmcD30.
  eapply Z.le_trans.
  { apply Z.add_le_mono.
    - apply Z.add_le_mono.
      + (* header *) 
        assert (Hmbi' : 2 <= mbi <= 18).
        { revert Hmbi. fold BL' BD'. rewrite EP. cbn [fst].
          exact (fun H => H). }
        instantiate (1 := 14 + 3 * (18 + 1)). lia.
      + apply (Z.le_trans _ (14 * (ts_maxcode s3 TK_L + 2))).
        * apply HB_L. lia.
        * instantiate (1 := 14 * 287). lia.
    - apply (Z.le_trans _ (14 * (ts_maxcode BD' TK_D + 2))).
      + apply HB_D. lia.
      + instantiate (1 := 14 * 31). lia. }
  lia.
Qed.

(** ** The D-tree degenerate corner: at most one live distance code.
    The built tree then assigns the (possibly forced) live code length 1,
    so the distance data cost is at most the match count. *)

(** the corner, with the blcount-hygiene premise the pipeline machinery
    needs (see the defect note at [zho_d_corner] below) *)
Lemma zho_d_corner' : forall ts toks,
  FreqInv toks ts -> cEnc toks ->
  (forall b, b < 0 \/ 15 < b -> ts_blcount ts b = 0) ->
  (forall i, 0 <= t_len (ts_trees ts TK_D) i) ->
  (forall i j, 0 <= i < 30 -> 0 <= j < 30 -> i <> j ->
     t_freq (ts_trees ts TK_D) i = 0 \/ t_freq (ts_trees ts TK_D) j = 0) ->
  forall dynD,
  dynD = ts_trees (build_tree TK_D (build_tree TK_L ts)) TK_D ->
  wsum (fun n => t_freq (ts_trees ts TK_D) n * t_len dynD n)
       0 (Z.to_nat (sd_elems TK_D))
  <= wsum (fun n => t_freq (ts_trees ts TK_D) n) 0 (Z.to_nat (sd_elems TK_D)).
Proof.
  intros ts toks HFI Henc Hbl0ts Hlnn Hone dynD Edyn.
  set (BL' := build_tree TK_L ts) in *.
  set (f := t_freq (ts_trees ts TK_D)) in *.
  assert (NEQ_D_L : TK_D <> TK_L) by (intro E; discriminate E).
  assert (EtD : ts_trees BL' TK_D = ts_trees ts TK_D)
    by (unfold BL'; apply build_tree_tree_other; exact NEQ_D_L).
  assert (HelL : 3 <= sd_elems TK_L <= 286)
    by (change (sd_elems TK_L) with 286; lia).
  assert (HML : 1 <= sd_max_length TK_L <= 15)
    by (change (sd_max_length TK_L) with 15; lia).
  assert (HKL : 4 * (sd_elems TK_L - 1) < 2 ^ sd_max_length TK_L)
    by (change (sd_elems TK_L) with 286;
        change (sd_max_length TK_L) with 15; lia).
  destruct (build_tree_shape TK_L ts HelL HML HKL Hbl0ts)
    as (_ & _ & HblBL & _).
  destruct HFI as [_ HFD].
  assert (Hfnn : forall n, 0 <= n < 30 -> 0 <= f n).
  { intros n Hn. unfold f. rewrite (HFD n) by (unfold D_CODES; lia).
    apply count_D_nonneg. }
  assert (HelD : 3 <= sd_elems TK_D <= 286)
    by (change (sd_elems TK_D) with 30; lia).
  assert (HMD : 1 <= sd_max_length TK_D <= 15)
    by (change (sd_max_length TK_D) with 15; lia).
  (* any live? *)
  destruct (existsb (fun n => negb (f n =? 0)) (map Z.of_nat (seq 0 30)))
    eqn:Elive.
  2:{ (* all dead: both sums vanish pointwise *)
      assert (Hdead : forall n, 0 <= n < 30 -> f n = 0).
      { intros n Hn.
        destruct (Z.eqb_spec (f n) 0) as [E|Hnz]; [exact E|].
        exfalso.
        assert (Htrue : existsb (fun m => negb (f m =? 0))
                          (map Z.of_nat (seq 0 30)) = true).
        { apply existsb_exists. exists n. split.
          - apply in_map_iff. exists (Z.to_nat n).
            split; [lia|]. apply in_seq. lia.
          - apply negb_true_iff. apply Z.eqb_neq. exact Hnz. }
        congruence. }
      apply zho_wsum_le_pt.
      intros i Hi.
      change (Z.to_nat (sd_elems TK_D)) with 30%nat in Hi.
      rewrite Hdead by lia. lia. }
  (* a live distance code exists *)
  apply existsb_exists in Elive.
  destruct Elive as (i0 & Hin0 & Hnz0).
  apply in_map_iff in Hin0. destruct Hin0 as (m0 & Em0 & Hm0).
  apply in_seq in Hm0.
  apply negb_true_iff in Hnz0. apply Z.eqb_neq in Hnz0.
  assert (Hi0 : 0 <= i0 < 30) by lia.
  clear Em0 Hm0 m0.
  (* the D-build pipeline *)
  destruct (bt_init (Z.to_nat L_CODES + 2) 0 (sd_elems TK_D)
              (ts_trees BL' TK_D) (ts_heap BL') (ts_depth BL') 0 (-1))
    as [[[[t0 hp0] dep0] hlen0] maxc0] eqn:E0.
  destruct (bt_init_census_call (Z.to_nat L_CODES + 2) (sd_elems TK_D)
              (ts_trees BL' TK_D) (ts_heap BL') (ts_depth BL')
              t0 hp0 dep0 hlen0 maxc0 E0
              ltac:(change (Z.of_nat (Z.to_nat L_CODES + 2)) with 288; lia)
              ltac:(lia)) as [Hout0 Hfr0].
  assert (Efr0 : forall x, t_freq t0 x = f x)
    by (intro x; rewrite (Hfr0 x), EtD; reflexivity).
  assert (Hmc30 : -1 <= maxc0 < 30)
    by (pose proof (io_maxc _ _ _ _ _ Hout0) as Hm;
        change (sd_elems TK_D) with 30 in Hm; exact Hm).
  (* exactly one live: hlen0 = 1 *)
  assert (Hh01 : hlen0 = 1).
  { rewrite (io_total _ _ _ _ _ Hout0).
    unfold live_total.
    change (Z.to_nat (sd_elems TK_D)) with 30%nat.
    assert (Hle : wsum (fun s' => ind (live_b t0 maxc0 s')) 0 30 <= 1).
    { apply zho_ind_sum_le1.
      intros i j Hi Hj Hne.
      change (Z.of_nat 30) with 30 in Hi, Hj.
      destruct (Hone i j ltac:(lia) ltac:(lia) Hne) as [Hz|Hz];
        [left|right]; apply live_b_false_dead; rewrite Efr0; exact Hz. }
    assert (Hge : 1 <= wsum (fun s' => ind (live_b t0 maxc0 s')) 0 30).
    { apply (zho_ind_member_ge1 _ 0 30 i0);
        [change (Z.of_nat 30) with 30; lia|].
      apply live_b_true; [|rewrite Efr0; exact Hnz0].
      split; [lia|].
      destruct (Z.le_gt_cases i0 maxc0) as [|Hgt]; [assumption|].
      exfalso. apply Hnz0. rewrite <- Efr0.
      apply (io_gapz _ _ _ _ _ Hout0).
      change (sd_elems TK_D) with 30. lia. }
    lia. }
  subst hlen0.
  (* force2 *)
  destruct (bt_force2 3%nat (sd_stree TK_D) t0 hp0 dep0 1 maxc0
              (ts_optlen BL') (ts_statlen BL'))
    as [[[[[[t1 hp1] dep1] hlen1] maxc1] ol1] sl1] eqn:E2.
  destruct (zho_force2_one (sd_stree TK_D) t0 hp0 dep0 maxc0
              (ts_optlen BL') (ts_statlen BL')
              t1 hp1 dep1 hlen1 maxc1 ol1 sl1 E2)
    as (nd & End & Et1 & Emc1 & Eol1 & Esl1).
  pose proof (bt_sized TK_D BL' t0 hp0 dep0 1 maxc0
                t1 hp1 dep1 hlen1 maxc1 ol1 sl1
                ltac:(change (sd_elems TK_D) with 30; lia)
                ltac:(change (sd_elems TK_D) with 30; unfold L_CODES; lia)
                E0 E2) as Hsz.
  assert (HK1 : 4 * (hlen1 - 1) < 2 ^ sd_max_length TK_D)
    by (change (sd_max_length TK_D) with 15;
        unfold L_CODES in Hsz; lia).
  (* the loop terminates *)
  destruct (bt_loop (Z.to_nat HEAP_SIZE)
              {| b_tree := t1;
                 b_heap := bt_heapify (Z.to_nat HEAP_SIZE) t1 dep1 hp1 hlen1
                             (hlen1 / 2);
                 b_dep := dep1; b_hlen := hlen1; b_hmax := HEAP_SIZE;
                 b_node := sd_elems TK_D |}) as [stf|] eqn:Eloop.
  2:{ exfalso. revert Eloop. apply bt_loop_terminates.
      - cbn [b_hlen]. lia.
      - cbn [b_hlen].
        change (Z.of_nat (Z.to_nat HEAP_SIZE)) with 573.
        unfold L_CODES in Hsz. lia. }
  (* the unique live symbol is the heap's single entry *)
  set (w := hp0 1) in *.
  assert (Hlbw : live_b t0 maxc0 w = true).
  { pose proof (io_spec _ _ _ _ _ Hout0 w) as Hsp.
    unfold lcount, wcount in Hsp.
    change (Z.to_nat 1) with 1%nat in Hsp.
    cbn [wsum] in Hsp. cbv beta in Hsp.
    fold w in Hsp.
    rewrite Z.eqb_refl in Hsp. cbn [ind] in Hsp.
    destruct (live_b t0 maxc0 w); [reflexivity | cbn [ind] in Hsp; lia]. }
  assert (Hwr : 0 <= w <= maxc0 /\ f w <> 0).
  { unfold live_b in Hlbw.
    apply andb_true_iff in Hlbw. destruct Hlbw as [Hr Hnzb].
    apply andb_true_iff in Hr. destruct Hr as [H0w Hwm].
    apply Z.leb_le in H0w. apply Z.leb_le in Hwm.
    apply negb_true_iff in Hnzb. apply Z.eqb_neq in Hnzb.
    rewrite Efr0 in Hnzb. auto. }
  destruct Hwr as [[H0w Hwm0] Hfw].
  assert (Hwmc1 : w <= maxc1).
  { rewrite Emc1. destruct (Z.ltb_spec maxc0 2); lia. }
  (* witnesses for the two-coded-symbols cap *)
  assert (Hw2 : forall x, 0 <= x < sd_elems TK_D ->
                t_freq t1 x <> 0 -> x = w \/ x = nd).
  { intros x Hx Hnz.
    destruct (Z.eqb_spec x nd) as [->|Hne]; [right; reflexivity|].
    left.
    rewrite Et1 in Hnz.
    rewrite g6_t_freq_setfreq_other in Hnz by (intro E; exact (Hne E)).
    rewrite Efr0 in Hnz.
    change (sd_elems TK_D) with 30 in Hx.
    destruct (Z.eqb_spec x w) as [->|Hnew]; [reflexivity|].
    exfalso.
    destruct (Hone x w ltac:(lia) ltac:(lia) Hnew) as [Hz|Hz];
      [exact (Hnz Hz) | exact (Hfw Hz)]. }
  (* the length cap at the live symbol *)
  assert (Hlen1 : t_len (ts_trees (build_tree TK_D BL') TK_D) w <= 1).
  { apply (zho_len_le1 TK_D BL' t0 hp0 dep0 1 maxc0
             t1 hp1 dep1 hlen1 maxc1 ol1 sl1 stf
             HelD HMD HK1 HblBL E0 E2 Eloop w nd Hw2).
    split; [exact H0w | exact Hwmc1]. }
  (* the pointwise bound *)
  subst dynD.
  apply zho_wsum_le_pt.
  intros i Hi.
  change (Z.to_nat (sd_elems TK_D)) with 30%nat in Hi.
  change (Z.of_nat 30%nat) with 30 in Hi.
  destruct (Z.eqb_spec (f i) 0) as [Ez|Hnz].
  - rewrite Ez. lia.
  - assert (Ei : i = w).
    { destruct (Z.eqb_spec i w) as [->|Hne]; [reflexivity|].
      exfalso.
      destruct (Hone i w ltac:(lia) ltac:(lia) Hne) as [Hz|Hz];
        [exact (Hnz Hz) | exact (Hfw Hz)]. }
    subst i.
    pose proof (Hfnn w ltac:(lia)) as Hnnw.
    fold BL'.
    eapply Z.le_trans; [apply Z.mul_le_mono_nonneg_l; [exact Hnnw | exact Hlen1]|].
    lia.
Qed.

Lemma zho_d_corner : forall ts toks,
  FreqInv toks ts -> cEnc toks ->
  (forall b, b < 0 \/ 15 < b -> ts_blcount ts b = 0) ->
  (forall i, 0 <= t_len (ts_trees ts TK_D) i) ->
  (* at most one live distance code *)
  (forall i j, 0 <= i < 30 -> 0 <= j < 30 -> i <> j ->
     t_freq (ts_trees ts TK_D) i = 0 \/ t_freq (ts_trees ts TK_D) j = 0) ->
  forall dynD,
  dynD = ts_trees (build_tree TK_D (build_tree TK_L ts)) TK_D ->
  wsum (fun n => t_freq (ts_trees ts TK_D) n * t_len dynD n)
       0 (Z.to_nat (sd_elems TK_D))
  <= wsum (fun n => t_freq (ts_trees ts TK_D) n) 0 (Z.to_nat (sd_elems TK_D)).
Proof.
  intros ts toks HFI Henc Hbl Hnn Hone dynD EdynD.
  exact (zho_d_corner' ts toks HFI Henc Hbl Hnn Hone dynD EdynD).
Qed.

(** ** The LP certificate: the family's cost fits the budget.
    Stated over token counts; the caller ties counts to freqs (FreqInv)
    and the span to the extents (toks_ext).  Constants: literals 9, EOB 3,
    dominant 2 / others 10 (+ length extras), distances 5 (+ extras
    <= 13), caps 4551 (desc) + 6 (ZHOOl slop) + K_L 8192 + K_D 2048. *)

(** table facts for the certificate, by reflection.
    NOTE: the model's base_length[28] is 0 (zlib's own table quirk for
    code 285, whose true base length is 258); the certificate needs the
    TRUE bases, so we use a patched table. *)
Definition zho_base (k : Z) : Z :=
  if Z.eqb k 28 then 258 else base_length k + 3.

Definition zho_t1_at (m : Z) : bool :=
  zho_base (length_code m) <=? m + 3.
Lemma zho_t1_all : forallb zho_t1_at (zseq 256 0) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma zho_base_le_len : forall len, 3 <= len <= 258 ->
  zho_base (length_code (len - 3)) <= len.
Proof.
  intros len Hl.
  pose proof (forallb_zseq' zho_t1_at 256 256 (len - 3)
                ltac:(vm_compute; reflexivity) zho_t1_all ltac:(lia)) as H.
  unfold zho_t1_at in H. apply Z.leb_le in H. lia.
Qed.

Definition zho_t2_at (m : Z) : bool :=
  (0 <=? length_code m) && (length_code m <? 29).
Lemma zho_t2_all : forallb zho_t2_at (zseq 256 0) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma zho_lc_range : forall len, 3 <= len <= 258 ->
  0 <= length_code (len - 3) < 29.
Proof.
  intros len Hl.
  pose proof (forallb_zseq' zho_t2_at 256 256 (len - 3)
                ltac:(vm_compute; reflexivity) zho_t2_all ltac:(lia)) as H.
  unfold zho_t2_at in H.
  apply andb_true_iff in H as [H1 H2].
  apply Z.leb_le in H1. apply Z.ltb_lt in H2. lia.
Qed.

Definition zho_edb13_at (d : Z) : bool := extra_dbits d <=? 13.
Lemma zho_edb13_all : forallb zho_edb13_at (zseq 30 0) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma zho_extra_dbits_le13 : forall d, 0 <= d < 30 -> extra_dbits d <= 13.
Proof.
  intros d Hd.
  pose proof (forallb_zseq' zho_edb13_at 30 30 d
                ltac:(vm_compute; reflexivity) zho_edb13_all Hd) as H.
  unfold zho_edb13_at in H. apply Z.leb_le in H. lia.
Qed.

(** the summed certificate row (in c-257 coordinates):
    28 + xb <= 6*(base+3) + 3 + 7*[k=0] + [k=1] *)
Definition zho_row_at (k : Z) : bool :=
  28 + extra_lbits k
  <=? 6 * zho_base k + 3
      + (if k =? 0 then 7 else 0) + (if k =? 1 then 1 else 0).
Lemma zho_row_all : forallb zho_row_at (zseq 29 0) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma zho_row : forall k, 0 <= k < 29 ->
  28 + extra_lbits k
  <= 6 * zho_base k + 3
     + (if k =? 0 then 7 else 0) + (if k =? 1 then 1 else 0).
Proof.
  intros k Hk.
  pose proof (forallb_zseq' zho_row_at 29 29 k
                ltac:(vm_compute; reflexivity) zho_row_all Hk) as H.
  unfold zho_row_at in H. apply Z.leb_le in H. lia.
Qed.

(** the coarse2 summed certificate row, x2-scaled for integer multipliers
    (lambda1 = 11/2 etc.; rows verified numerically, const slack 5051):
    2*(28 + xb) <= 11*base + 7 + 16*[k=0] + 5*[k=1] *)
Definition zho_row2_at (k : Z) : bool :=
  2 * (28 + extra_lbits k)
  <=? 11 * zho_base k + 7
      + (if k =? 0 then 16 else 0) + (if k =? 1 then 5 else 0).
Lemma zho_row2_all : forallb zho_row2_at (zseq 29 0) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma zho_row2 : forall k, 0 <= k < 29 ->
  2 * (28 + extra_lbits k)
  <= 11 * zho_base k + 7
     + (if k =? 0 then 16 else 0) + (if k =? 1 then 5 else 0).
Proof.
  intros k Hk.
  pose proof (forallb_zseq' zho_row2_at 29 29 k
                ltac:(vm_compute; reflexivity) zho_row2_all Hk) as H.
  unfold zho_row2_at in H. apply Z.leb_le in H. lia.
Qed.

(** the LIVE comparison family (coarse2): dom -> 2, sec -> 3, EOB -> 4,
    literals -> 9, other length codes -> 10 *)
Definition zho_CL2 (t : Tree) (n : Z) : Z :=
  if Z.eqb n (zho_dom t) then 2
  else if Z.eqb n (zho_sec t) then 3
  else if Z.eqb n 256 then 4
  else if Z.ltb n 256 then 9 else 10.

Definition zho_CD2 (n : Z) : Z := 5.

(** ** Assembly support: counting, head tokens, window splits *)

Lemma zho_count256 : forall toks, cEnc toks -> count_L 256 toks = 0.
Proof.
  intros toks He. induction toks as [|t r IH].
  - reflexivity.
  - inversion He as [|? ? Ht Hr]; subst.
    destruct t as [b | len dist]; cbn [count_L].
    + destruct Ht as [Hb0 Hb1].
      replace (Z.eqb b 256) with false
        by (symmetry; apply Z.eqb_neq; lia).
      apply IH; exact Hr.
    + destruct Ht as [Hlen Hdist].
      pose proof (zho_lc_range len
                    ltac:(unfold MIN_MATCH, MAX_MATCH in Hlen; lia)).
      replace (Z.eqb (length_code (len - 3) + LITERALS + 1) 256) with false
        by (symmetry; apply Z.eqb_neq; unfold LITERALS; lia).
      apply IH; exact Hr.
Qed.

Lemma zho_toks_head : forall toks, cEnc toks -> 0 < toks_ext toks ->
  exists s, s <> 256 /\ 0 <= s < 286 /\ 1 <= count_L s toks.
Proof.
  intros toks He Hpos.
  destruct toks as [|t r]; [cbn [toks_ext] in Hpos; lia|].
  inversion He as [|? ? Ht Hr]; subst.
  destruct t as [b | len dist].
  - destruct Ht as [Hb0 Hb1].
    exists b. split; [lia|]. split; [lia|].
    cbn [count_L]. rewrite Z.eqb_refl.
    pose proof (count_L_nonneg b r). lia.
  - destruct Ht as [Hlen Hdist].
    set (c0 := length_code (len - 3) + LITERALS + 1).
    pose proof (zho_lc_range len
                  ltac:(unfold MIN_MATCH, MAX_MATCH in Hlen; lia)) as Hc0.
    exists c0. split; [unfold c0, LITERALS; lia|].
    split; [unfold c0, LITERALS; lia|].
    cbn [count_L]. fold c0. rewrite Z.eqb_refl.
    pose proof (count_L_nonneg c0 r). lia.
Qed.

(** two distinct true positions give an indicator sum of at least 2 *)
Lemma zho_ind_two_ge2 : forall (g : Z -> bool) lo n p q,
  lo <= p < lo + Z.of_nat n -> lo <= q < lo + Z.of_nat n -> p <> q ->
  g p = true -> g q = true ->
  2 <= wsum (fun i => ind (g i)) lo n.
Proof.
  intros g lo n; revert lo; induction n as [|k IH]; intros lo p q Hp Hq Hne Hgp Hgq.
  - cbn [Z.of_nat] in Hp. lia.
  - rewrite Nat2Z.inj_succ in Hp, Hq. cbn [wsum]. cbv beta.
    assert (Hnn : 0 <= wsum (fun i => ind (g i)) (lo + 1) k).
    { apply wsum_nonneg. intros i _. destruct (g i); cbn [ind]; lia. }
    destruct (Z.eq_dec p lo) as [->|Hpl].
    + rewrite Hgp. cbn [ind].
      pose proof (zho_ind_member_ge1 g (lo + 1) k q ltac:(lia) Hgq). lia.
    + destruct (Z.eq_dec q lo) as [->|Hql].
      * rewrite Hgq. cbn [ind].
        pose proof (zho_ind_member_ge1 g (lo + 1) k p ltac:(lia) Hgp). lia.
      * pose proof (IH (lo + 1) p q ltac:(lia) ltac:(lia) Hne Hgp Hgq).
        destruct (g lo); cbn [ind]; lia.
Qed.

(** an indicator sum of at least 2 yields two distinct true positions *)
Lemma zho_ind_two_inv : forall (g : Z -> bool) lo n,
  2 <= wsum (fun i => ind (g i)) lo n ->
  exists p q, lo <= p < lo + Z.of_nat n /\ lo <= q < lo + Z.of_nat n
              /\ p <> q /\ g p = true /\ g q = true.
Proof.
  intros g lo n; revert lo; induction n as [|k IH]; intros lo H2.
  - cbn [wsum] in H2. lia.
  - cbn [wsum] in H2. cbv beta in H2.
    rewrite Nat2Z.inj_succ.
    destruct (g lo) eqn:Eg.
    + cbn [ind] in H2.
      destruct (Z.le_gt_cases 2 (wsum (fun i => ind (g i)) (lo + 1) k))
        as [Hge2|Hlt2].
      * destruct (IH (lo + 1) Hge2) as (p & q & Hp & Hq & Hne & Hgp & Hgq).
        exists p, q. repeat split; try lia; assumption.
      * (* the tail holds at least one *)
        assert (H1 : 1 <= wsum (fun i => ind (g i)) (lo + 1) k) by lia.
        assert (Hex : exists p, lo + 1 <= p < lo + 1 + Z.of_nat k
                                /\ g p = true).
        { clear -H1. revert H1. generalize (lo + 1). clear lo.
          induction k as [|k IHk]; intros lo H1.
          - cbn [wsum] in H1. lia.
          - cbn [wsum] in H1. cbv beta in H1.
            rewrite Nat2Z.inj_succ.
            destruct (g lo) eqn:Eg.
            + exists lo. split; [lia | exact Eg].
            + cbn [ind] in H1.
              destruct (IHk (lo + 1) ltac:(lia)) as (p & Hp & Hgp).
              exists p. split; [lia | exact Hgp]. }
        destruct Hex as (p & Hp & Hgp).
        exists lo, p. repeat split; try lia; assumption.
    + cbn [ind] in H2.
      destruct (IH (lo + 1) ltac:(lia)) as (p & q & Hp & Hq & Hne & Hgp & Hgq).
      exists p, q. repeat split; try lia; assumption.
Qed.

(** a masked sum ignores a [t_setlen] at a dead or out-of-window index *)
Lemma zho_wsum_setlen_dead : forall (fr : Z -> Z) (t : Tree) (g v : Z) lo n,
  (lo <= g < lo + Z.of_nat n -> fr g = 0) ->
  wsum (fun i => fr i * t_len (t_setlen t g v) i) lo n
  = wsum (fun i => fr i * t_len t i) lo n.
Proof.
  intros fr t g v lo n Hdead.
  apply wsum_ext. intros i Hi.
  destruct (Z.eq_dec i g) as [->|Hne].
  - rewrite (Hdead Hi). ring.
  - unfold t_len, t_setlen. cbn [tr_dl].
    rewrite zset_other by exact Hne. reflexivity.
Qed.

(** span: literal count plus base-weighted match counts is at most the
    token extent *)
Lemma zho_span : forall toks, cEnc toks ->
  wsum (fun c => count_L c toks) 0 256
  + wsum (fun c => count_L c toks * zho_base (c - 257)) 257 29
  <= toks_ext toks.
Proof.
  intros toks He.
  induction toks as [|t r IH].
  - cbn [toks_ext].
    rewrite (g6_wsum_zero (fun c => count_L c []) 0 256)
      by (intros; reflexivity).
    rewrite (g6_wsum_zero (fun c => count_L c [] * zho_base (c - 257))
               257 29) by (intros; reflexivity).
    lia.
  - inversion He as [|? ? Ht Hr]; subst.
    specialize (IH Hr).
    destruct t as [b | len dist]; cbn [toks_ext tok_ext].
    + (* literal *)
      destruct Ht as [Hb0 Hb1].
      rewrite (wsum_ext (fun c => count_L c (TLit b :: r))
                 (fun c => (if Z.eqb b c then 1 else 0) * 1 + count_L c r)
                 0 256)
        by (intros p _; cbn [count_L]; ring).
      rewrite (wsum_ext (fun c => count_L c (TLit b :: r)
                                  * zho_base (c - 257))
                 (fun c => count_L c r * zho_base (c - 257))
                 257 29)
        by (intros p Hp; cbn [count_L];
            replace (Z.eqb b p) with false
              by (symmetry; apply Z.eqb_neq; lia);
            ring).
      rewrite wsum_plus.
      rewrite (wsum_delta (fun _ => 1) b 0 256)
        by (change (Z.of_nat 256) with 256; lia).
      lia.
    + (* match *)
      destruct Ht as [Hlen Hdist].
      set (c0 := length_code (len - 3) + LITERALS + 1) in *.
      assert (Hc0 : 257 <= c0 < 286).
      { unfold c0, LITERALS.
        pose proof (zho_lc_range len ltac:(unfold MIN_MATCH, MAX_MATCH in Hlen; lia)).
        lia. }
      rewrite (wsum_ext (fun c => count_L c (TMatch len dist :: r))
                 (fun c => count_L c r) 0 256)
        by (intros p Hp; cbn [count_L]; fold c0;
            replace (Z.eqb c0 p) with false
              by (symmetry; apply Z.eqb_neq;
                  change (Z.of_nat 256) with 256 in Hp; lia);
            ring).
      rewrite (wsum_ext (fun c => count_L c (TMatch len dist :: r)
                                  * zho_base (c - 257))
                 (fun c => (if Z.eqb c0 c then 1 else 0)
                             * zho_base (c - 257)
                           + count_L c r * zho_base (c - 257))
                 257 29)
        by (intros p _; cbn [count_L]; fold c0; ring).
      rewrite wsum_plus.
      rewrite (wsum_delta (fun c => zho_base (c - 257)) c0 257 29)
        by (change (Z.of_nat 29) with 29; lia).
      assert (Hb3 : zho_base (c0 - 257) <= len).
      { unfold c0, LITERALS.
        replace (length_code (len - 3) + 256 + 1 - 257)
          with (length_code (len - 3)) by ring.
        apply zho_base_le_len.
        unfold MIN_MATCH, MAX_MATCH in Hlen. lia. }
      lia.
Qed.

(** literal + match counts equal the token count *)
Lemma zho_lm_tot : forall toks, cEnc toks ->
  wsum (fun c => count_L c toks) 0 256
  + wsum (fun c => count_L c toks) 257 29
  = Z.of_nat (length toks).
Proof.
  intros toks He.
  induction toks as [|t r IH].
  - rewrite (g6_wsum_zero (fun c => count_L c []) 0 256)
      by (intros; reflexivity).
    rewrite (g6_wsum_zero (fun c => count_L c []) 257 29)
      by (intros; reflexivity).
    reflexivity.
  - inversion He as [|? ? Ht Hr]; subst.
    specialize (IH Hr).
    cbn [length]. rewrite Nat2Z.inj_succ.
    destruct t as [b | len dist].
    + destruct Ht as [Hb0 Hb1].
      rewrite (wsum_ext (fun c => count_L c (TLit b :: r))
                 (fun c => (if Z.eqb b c then 1 else 0) * 1 + count_L c r)
                 0 256)
        by (intros p _; cbn [count_L]; ring).
      rewrite (wsum_ext (fun c => count_L c (TLit b :: r))
                 (fun c => count_L c r) 257 29)
        by (intros p Hp; cbn [count_L];
            replace (Z.eqb b p) with false
              by (symmetry; apply Z.eqb_neq; lia);
            ring).
      rewrite wsum_plus.
      rewrite (wsum_delta (fun _ => 1) b 0 256)
        by (change (Z.of_nat 256) with 256; lia).
      lia.
    + destruct Ht as [Hlen Hdist].
      set (c0 := length_code (len - 3) + LITERALS + 1) in *.
      assert (Hc0 : 257 <= c0 < 286).
      { unfold c0, LITERALS.
        pose proof (zho_lc_range len ltac:(unfold MIN_MATCH, MAX_MATCH in Hlen; lia)).
        lia. }
      rewrite (wsum_ext (fun c => count_L c (TMatch len dist :: r))
                 (fun c => count_L c r) 0 256)
        by (intros p Hp; cbn [count_L]; fold c0;
            replace (Z.eqb c0 p) with false
              by (symmetry; apply Z.eqb_neq;
                  change (Z.of_nat 256) with 256 in Hp; lia);
            ring).
      rewrite (wsum_ext (fun c => count_L c (TMatch len dist :: r))
                 (fun c => (if Z.eqb c0 c then 1 else 0) * 1 + count_L c r)
                 257 29)
        by (intros p _; cbn [count_L]; fold c0; ring).
      rewrite wsum_plus.
      rewrite (wsum_delta (fun _ => 1) c0 257 29)
        by (change (Z.of_nat 29) with 29; lia).
      lia.
Qed.

(** the distance-count total is at most the match count *)
Lemma zho_countD_le : forall toks, cEnc toks ->
  wsum (fun d => count_D d toks) 0 30
  <= wsum (fun c => count_L c toks) 257 29.
Proof.
  intros toks He.
  induction toks as [|t r IH].
  - rewrite (g6_wsum_zero (fun d => count_D d []) 0 30)
      by (intros; reflexivity).
    rewrite (g6_wsum_zero (fun c => count_L c []) 257 29)
      by (intros; reflexivity).
    lia.
  - inversion He as [|? ? Ht Hr]; subst.
    specialize (IH Hr).
    destruct t as [b | len dist].
    + rewrite (wsum_ext (fun d => count_D d (TLit b :: r))
                 (fun d => count_D d r) 0 30)
        by (intros p _; reflexivity).
      rewrite (wsum_ext (fun c => count_L c (TLit b :: r))
                 (fun c => count_L c r) 257 29)
        by (intros p Hp; cbn [count_L];
            destruct Ht as [Hb0 Hb1];
            replace (Z.eqb b p) with false
              by (symmetry; apply Z.eqb_neq; lia);
            ring).
      lia.
    + destruct Ht as [Hlen Hdist].
      set (c0 := length_code (len - 3) + LITERALS + 1) in *.
      assert (Hc0 : 257 <= c0 < 286).
      { unfold c0, LITERALS.
        pose proof (zho_lc_range len ltac:(unfold MIN_MATCH, MAX_MATCH in Hlen; lia)).
        lia. }
      rewrite (wsum_ext (fun d => count_D d (TMatch len dist :: r))
                 (fun d => ind (Z.eqb (d_code (dist - 1)) d) + count_D d r)
                 0 30)
        by (intros p _; cbn [count_D];
            destruct (Z.eqb (d_code (dist - 1)) p); cbn [ind]; ring).
      rewrite (wsum_ext (fun c => count_L c (TMatch len dist :: r))
                 (fun c => (if Z.eqb c0 c then 1 else 0) * 1 + count_L c r)
                 257 29)
        by (intros p _; cbn [count_L]; fold c0; ring).
      rewrite !wsum_plus.
      rewrite (wsum_delta (fun _ => 1) c0 257 29)
        by (change (Z.of_nat 29) with 29; lia).
      assert (Hle1 : wsum (fun d => ind (Z.eqb (d_code (dist - 1)) d)) 0 30
                     <= 1).
      { apply zho_ind_sum_le1.
        intros i j _ _ Hne.
        destruct (Z.eqb_spec (d_code (dist - 1)) i) as [->|Hzi]; [right|left].
        - destruct (Z.eqb_spec i j); [congruence | reflexivity].
        - destruct (Z.eqb_spec (d_code (dist - 1)) i);
            [congruence | reflexivity]. }
      lia.
Qed.

(** The coarse-1 certificate; no proof uses it.  The coarse family's
    binding case is at the {3,4} dominance-boundary
    kink (margin only +1,086); the certificate used is the coarse2 form
    below (dom->2, sec->3, EOB->4, K_L=12288). *)
Lemma zho_cert_coarse1 : forall toks slen (dom : Z),
  cEnc toks ->
  Z.of_nat (length toks) <= 16383 ->
  toks_ext toks = slen ->
  32506 < slen ->
  257 <= dom <= 285 ->
  (forall c, 257 <= c <= 285 -> count_L c toks <= count_L dom toks) ->
  9 * wsum (fun c => count_L c toks) 0 256
  + 3
  + wsum (fun c => count_L c toks
                   * ((if Z.eqb c dom then 2 else 10) + extra_lbits (c - 257)))
         257 29
  + wsum (fun d => count_D d toks * (5 + extra_dbits d)) 0 30
  + 4551 + 6 + 8192 + 2048
  <= 8 * slen + 21.
Proof.
  intros toks slen dom Henc Hlen Hext Hslen Hdom Hdomax.
  set (L := wsum (fun c => count_L c toks) 0 256) in *.
  set (M := wsum (fun c => count_L c toks) 257 29) in *.
  set (XB := wsum (fun c => count_L c toks * extra_lbits (c - 257)) 257 29)
    in *.
  set (BB := wsum (fun c => count_L c toks * zho_base (c - 257)) 257 29)
    in *.
  assert (HLnn : 0 <= L)
    by (apply wsum_nonneg; intros; apply count_L_nonneg).
  assert (HMnn : 0 <= M)
    by (apply wsum_nonneg; intros; apply count_L_nonneg).
  (* R1: the family cost as an equation *)
  assert (R1 : wsum (fun c => count_L c toks
                              * ((if Z.eqb c dom then 2 else 10)
                                 + extra_lbits (c - 257))) 257 29
               = 10 * M + XB - 8 * count_L dom toks).
  { rewrite (wsum_ext
               (fun c => count_L c toks
                         * ((if Z.eqb c dom then 2 else 10)
                            + extra_lbits (c - 257)))
               (fun c => (10 * count_L c toks
                          + count_L c toks * extra_lbits (c - 257))
                         + (if Z.eqb dom c then 1 else 0)
                           * (- 8 * count_L c toks))
               257 29).
    2:{ intros p _.
        destruct (Z.eqb_spec p dom) as [E1|Hne];
          destruct (Z.eqb_spec dom p) as [E2|Hne2].
        - subst dom. ring.
        - exfalso; apply Hne2; symmetry; exact E1.
        - exfalso; apply Hne; symmetry; exact E2.
        - ring. }
    rewrite wsum_plus.
    rewrite (wsum_delta (fun c => - 8 * count_L c toks) dom 257 29)
      by (change (Z.of_nat 29) with 29; lia).
    rewrite wsum_plus.
    rewrite (zho_wsum_scale 10 (fun c => count_L c toks) 257 29).
    fold M XB. lia. }
  (* R2: the summed certificate rows *)
  assert (R2 : wsum (fun c => count_L c toks * (28 + extra_lbits (c - 257)))
                 257 29
               <= 6 * BB + 3 * M + 7 * count_L 257 toks + count_L 258 toks).
  { eapply Z.le_trans.
    { apply (zho_wsum_le_pt
               (fun c => count_L c toks * (28 + extra_lbits (c - 257)))
               (fun c => count_L c toks * (6 * zho_base (c - 257) + 3)
                         + (if Z.eqb 257 c then 1 else 0)
                           * (7 * count_L c toks)
                         + (if Z.eqb 258 c then 1 else 0)
                           * (1 * count_L c toks))
               257 29).
      intros c Hc. change (Z.of_nat 29) with 29 in Hc.
      pose proof (zho_row (c - 257) ltac:(lia)) as HR.
      pose proof (count_L_nonneg c toks) as Hn.
      destruct (Z.eqb_spec 257 c) as [<-|Hne1].
      - replace (257 - 257 =? 0) with true in HR
          by (symmetry; apply Z.eqb_eq; lia).
        replace (257 - 257 =? 1) with false in HR
          by (symmetry; apply Z.eqb_neq; lia).
        destruct (Z.eqb_spec 258 257) as [E|_]; [lia|]. nia.
      - destruct (Z.eqb_spec 258 c) as [<-|Hne2].
        + replace (258 - 257 =? 0) with false in HR
            by (symmetry; apply Z.eqb_neq; lia).
          replace (258 - 257 =? 1) with true in HR
            by (symmetry; apply Z.eqb_eq; lia).
          nia.
        + replace (c - 257 =? 0) with false in HR
            by (symmetry; apply Z.eqb_neq; lia).
          replace (c - 257 =? 1) with false in HR
            by (symmetry; apply Z.eqb_neq; lia).
          nia. }
    rewrite !wsum_plus.
    rewrite (wsum_delta (fun c => 7 * count_L c toks) 257 257 29)
      by (change (Z.of_nat 29) with 29; lia).
    rewrite (wsum_delta (fun c => 1 * count_L c toks) 258 257 29)
      by (change (Z.of_nat 29) with 29; lia).
    rewrite (wsum_ext (fun c => count_L c toks * (6 * zho_base (c - 257) + 3))
               (fun c => 6 * (count_L c toks * zho_base (c - 257))
                         + 3 * count_L c toks)
               257 29) by (intros; ring).
    rewrite wsum_plus.
    rewrite (zho_wsum_scale 6
               (fun c => count_L c toks * zho_base (c - 257)) 257 29).
    rewrite (zho_wsum_scale 3 (fun c => count_L c toks) 257 29).
    fold BB M. lia. }
  (* the distance side *)
  assert (Hdist : wsum (fun d => count_D d toks * (5 + extra_dbits d)) 0 30
                  <= 18 * M).
  { eapply Z.le_trans.
    { apply (zho_wsum_le_pt
               (fun d => count_D d toks * (5 + extra_dbits d))
               (fun d => 18 * count_D d toks) 0 30).
      intros d Hd. change (Z.of_nat 30) with 30 in Hd.
      pose proof (count_D_nonneg d toks).
      pose proof (zho_extra_dbits_le13 d ltac:(lia)).
      pose proof (extra_dbits_range d ltac:(lia)).
      nia. }
    rewrite (zho_wsum_scale 18 (fun d => count_D d toks) 0 30).
    pose proof (zho_countD_le toks Henc) as HDL.
    fold M in HDL. lia. }
  (* span, token totals, dominance *)
  pose proof (zho_span toks Henc) as Hspan.
  fold L BB in Hspan. rewrite Hext in Hspan.
  pose proof (zho_lm_tot toks Henc) as Hlm.
  fold L M in Hlm.
  assert (HLM : L + M <= 16383) by lia.
  pose proof (Hdomax 257 ltac:(lia)) as Hd257.
  pose proof (Hdomax 258 ltac:(lia)) as Hd258.
  (* assemble *)
  rewrite R1.
  assert (HXB : 28 * M + XB
                <= 6 * BB + 3 * M + 7 * count_L 257 toks + count_L 258 toks).
  { eapply Z.le_trans; [|exact R2].
    apply Z.eq_le_incl. symmetry.
    rewrite (wsum_ext (fun c => count_L c toks * (28 + extra_lbits (c - 257)))
               (fun c => 28 * count_L c toks
                         + count_L c toks * extra_lbits (c - 257))
               257 29) by (intros; ring).
    rewrite wsum_plus.
    rewrite (zho_wsum_scale 28 (fun c => count_L c toks) 257 29).
    fold M XB. reflexivity. }
  pose proof (count_L_nonneg 257 toks).
  pose proof (count_L_nonneg 258 toks).
  pose proof (count_L_nonneg dom toks).
  lia.
Qed.

(** ** The LIVE certificate (coarse2): dom -> 2, sec -> 3, EOB -> 4,
    lits 9, rest 10; integer Kraft 8192+4096+2048+16384+864 = 31584
    <= 2^15; constants DESC 4551 + slop 6 + K_L 12288 + K_D 2048.
    Certificate: lambda1=11/2, lambda2=5/2, tau=7/2, nu257=4, sigma257=4,
    sigma258=5/2 (x2-scaled below); const slack 5051; kink-swept LP min
    margin +5157 (CERT-NOTES coarse2 section). *)
Lemma zho_cert : forall toks slen (dom sec : Z),
  cEnc toks ->
  Z.of_nat (length toks) <= 16383 ->
  toks_ext toks = slen ->
  32506 < slen ->
  257 <= dom <= 285 ->
  257 <= sec <= 285 ->
  sec <> dom ->
  (forall c, 257 <= c <= 285 -> count_L c toks <= count_L dom toks) ->
  (forall c, 257 <= c <= 285 -> c <> dom ->
     count_L c toks <= count_L sec toks) ->
  9 * wsum (fun c => count_L c toks) 0 256
  + 4
  + wsum (fun c => count_L c toks
                   * ((if Z.eqb c dom then 2
                       else if Z.eqb c sec then 3 else 10)
                      + extra_lbits (c - 257)))
         257 29
  + wsum (fun d => count_D d toks * (5 + extra_dbits d)) 0 30
  + 4551 + 6 + 12288 + 2048
  <= 8 * slen + 21.
Proof.
  intros toks slen dom sec Henc Hlen Hext Hslen Hdom Hsec Hnds Hdomax Hsecmax.
  set (L := wsum (fun c => count_L c toks) 0 256) in *.
  set (M := wsum (fun c => count_L c toks) 257 29) in *.
  set (XB := wsum (fun c => count_L c toks * extra_lbits (c - 257)) 257 29)
    in *.
  set (BB := wsum (fun c => count_L c toks * zho_base (c - 257)) 257 29)
    in *.
  assert (HLnn : 0 <= L)
    by (apply wsum_nonneg; intros; apply count_L_nonneg).
  assert (HMnn : 0 <= M)
    by (apply wsum_nonneg; intros; apply count_L_nonneg).
  (* R1: the coarse2 family cost as an equation *)
  assert (R1 : wsum (fun c => count_L c toks
                              * ((if Z.eqb c dom then 2
                                  else if Z.eqb c sec then 3 else 10)
                                 + extra_lbits (c - 257))) 257 29
               = 10 * M + XB - 8 * count_L dom toks
                 - 7 * count_L sec toks).
  { rewrite (wsum_ext
               (fun c => count_L c toks
                         * ((if Z.eqb c dom then 2
                             else if Z.eqb c sec then 3 else 10)
                            + extra_lbits (c - 257)))
               (fun c => (10 * count_L c toks
                          + count_L c toks * extra_lbits (c - 257))
                         + ((if Z.eqb dom c then 1 else 0)
                              * (- 8 * count_L c toks)
                            + (if Z.eqb sec c then 1 else 0)
                              * (- 7 * count_L c toks)))
               257 29).
    2:{ intros p _.
        destruct (Z.eqb_spec p dom) as [E1|Hne1];
          destruct (Z.eqb_spec dom p) as [E2|Hne2];
          try (exfalso; congruence);
          destruct (Z.eqb_spec p sec) as [E3|Hne3];
          destruct (Z.eqb_spec sec p) as [E4|Hne4];
          try (exfalso; congruence).
        - ring.
        - ring.
        - ring. }
    rewrite (wsum_plus
               (fun c => 10 * count_L c toks
                         + count_L c toks * extra_lbits (c - 257))
               (fun c => (if Z.eqb dom c then 1 else 0)
                           * (- 8 * count_L c toks)
                         + (if Z.eqb sec c then 1 else 0)
                           * (- 7 * count_L c toks))
               257 29).
    rewrite (wsum_plus
               (fun c => (if Z.eqb dom c then 1 else 0)
                         * (- 8 * count_L c toks))
               (fun c => (if Z.eqb sec c then 1 else 0)
                         * (- 7 * count_L c toks))
               257 29).
    rewrite (wsum_delta (fun c => - 8 * count_L c toks) dom 257 29)
      by (change (Z.of_nat 29) with 29; lia).
    rewrite (wsum_delta (fun c => - 7 * count_L c toks) sec 257 29)
      by (change (Z.of_nat 29) with 29; lia).
    rewrite (wsum_plus (fun c => 10 * count_L c toks)
               (fun c => count_L c toks * extra_lbits (c - 257)) 257 29).
    rewrite (zho_wsum_scale 10 (fun c => count_L c toks) 257 29).
    fold M XB. lia. }
  (* the x2-scaled row-sum expansion *)
  assert (Hrow2L : wsum (fun c => count_L c toks
                                  * (56 + 2 * extra_lbits (c - 257))) 257 29
                   = 56 * M + 2 * XB).
  { rewrite (wsum_ext
               (fun c => count_L c toks * (56 + 2 * extra_lbits (c - 257)))
               (fun c => 56 * count_L c toks
                         + 2 * (count_L c toks * extra_lbits (c - 257)))
               257 29) by (intros; ring).
    rewrite (wsum_plus (fun c => 56 * count_L c toks)
               (fun c => 2 * (count_L c toks * extra_lbits (c - 257)))
               257 29).
    rewrite (zho_wsum_scale 56 (fun c => count_L c toks) 257 29).
    rewrite (zho_wsum_scale 2
               (fun c => count_L c toks * extra_lbits (c - 257)) 257 29).
    fold M XB. reflexivity. }
  (* R2: the x2-scaled summed certificate rows *)
  assert (R2 : wsum (fun c => count_L c toks
                              * (56 + 2 * extra_lbits (c - 257))) 257 29
               <= 11 * BB + 7 * M
                  + 16 * count_L 257 toks + 5 * count_L 258 toks).
  { eapply Z.le_trans.
    { apply (zho_wsum_le_pt
               (fun c => count_L c toks * (56 + 2 * extra_lbits (c - 257)))
               (fun c => count_L c toks * (11 * zho_base (c - 257) + 7)
                         + (if Z.eqb 257 c then 1 else 0)
                           * (16 * count_L c toks)
                         + (if Z.eqb 258 c then 1 else 0)
                           * (5 * count_L c toks))
               257 29).
      intros c Hc. change (Z.of_nat 29) with 29 in Hc.
      pose proof (zho_row2 (c - 257) ltac:(lia)) as HR.
      pose proof (count_L_nonneg c toks) as Hn.
      destruct (Z.eqb_spec 257 c) as [<-|Hne1].
      - replace (257 - 257 =? 0) with true in HR
          by (symmetry; apply Z.eqb_eq; lia).
        replace (257 - 257 =? 1) with false in HR
          by (symmetry; apply Z.eqb_neq; lia).
        destruct (Z.eqb_spec 258 257) as [E|_]; [lia|]. nia.
      - destruct (Z.eqb_spec 258 c) as [<-|Hne2].
        + replace (258 - 257 =? 0) with false in HR
            by (symmetry; apply Z.eqb_neq; lia).
          replace (258 - 257 =? 1) with true in HR
            by (symmetry; apply Z.eqb_eq; lia).
          nia.
        + replace (c - 257 =? 0) with false in HR
            by (symmetry; apply Z.eqb_neq; lia).
          replace (c - 257 =? 1) with false in HR
            by (symmetry; apply Z.eqb_neq; lia).
          nia. }
    rewrite !wsum_plus.
    rewrite (wsum_delta (fun c => 16 * count_L c toks) 257 257 29)
      by (change (Z.of_nat 29) with 29; lia).
    rewrite (wsum_delta (fun c => 5 * count_L c toks) 258 257 29)
      by (change (Z.of_nat 29) with 29; lia).
    rewrite (wsum_ext
               (fun c => count_L c toks * (11 * zho_base (c - 257) + 7))
               (fun c => 11 * (count_L c toks * zho_base (c - 257))
                         + 7 * count_L c toks)
               257 29) by (intros; ring).
    rewrite (wsum_plus
               (fun c => 11 * (count_L c toks * zho_base (c - 257)))
               (fun c => 7 * count_L c toks) 257 29).
    rewrite (zho_wsum_scale 11
               (fun c => count_L c toks * zho_base (c - 257)) 257 29).
    rewrite (zho_wsum_scale 7 (fun c => count_L c toks) 257 29).
    fold BB M. lia. }
  (* the scaled dominance payoff: 16 c257 + 5 c258 <= 16 cdom + 14 csec *)
  assert (Hdom2 : 16 * count_L 257 toks + 5 * count_L 258 toks
                  <= 16 * count_L dom toks + 14 * count_L sec toks).
  { pose proof (Hdomax 257 ltac:(lia)) as Hd257.
    pose proof (Hdomax 258 ltac:(lia)) as Hd258.
    pose proof (Hdomax sec Hsec) as Hdsec.
    pose proof (count_L_nonneg 257 toks).
    pose proof (count_L_nonneg 258 toks).
    pose proof (count_L_nonneg sec toks).
    pose proof (count_L_nonneg dom toks).
    destruct (Z.eqb_spec dom 257) as [->|Hnd257].
    - pose proof (Hsecmax 258 ltac:(lia) ltac:(lia)) as Hs258. lia.
    - destruct (Z.eqb_spec dom 258) as [->|Hnd258].
      + pose proof (Hsecmax 257 ltac:(lia) ltac:(lia)) as Hs257. lia.
      + pose proof (Hsecmax 257 ltac:(lia) ltac:(lia)) as Hs257.
        pose proof (Hsecmax 258 ltac:(lia) ltac:(lia)) as Hs258.
        lia. }
  (* the distance side *)
  assert (Hdist : wsum (fun d => count_D d toks * (5 + extra_dbits d)) 0 30
                  <= 18 * M).
  { eapply Z.le_trans.
    { apply (zho_wsum_le_pt
               (fun d => count_D d toks * (5 + extra_dbits d))
               (fun d => 18 * count_D d toks) 0 30).
      intros d Hd. change (Z.of_nat 30) with 30 in Hd.
      pose proof (count_D_nonneg d toks).
      pose proof (zho_extra_dbits_le13 d ltac:(lia)).
      pose proof (extra_dbits_range d ltac:(lia)).
      nia. }
    rewrite (zho_wsum_scale 18 (fun d => count_D d toks) 0 30).
    pose proof (zho_countD_le toks Henc) as HDL.
    fold M in HDL. lia. }
  (* span and token totals *)
  pose proof (zho_span toks Henc) as Hspan.
  fold L BB in Hspan. rewrite Hext in Hspan.
  pose proof (zho_lm_tot toks Henc) as Hlm.
  fold L M in Hlm.
  assert (HLM : L + M <= 16383) by lia.
  (* assemble *)
  rewrite R1.
  pose proof (count_L_nonneg 257 toks).
  pose proof (count_L_nonneg 258 toks).
  pose proof (count_L_nonneg dom toks).
  pose proof (count_L_nonneg sec toks).
  lia.
Qed.

(** ** Assembly support: pipeline frames, guard shapes, kraft bounds *)

Lemma zho_tr_settree_other : forall k t s j, j <> k ->
  ts_trees (set_tree k t s) j = ts_trees s j.
Proof.
  intros k t s j Hne. unfold set_tree, set_trees. cbn [ts_trees].
  destruct (Z.eqb_spec j k) as [E|_]; [congruence | reflexivity].
Qed.

Lemma zho_tr_settree_same : forall k t s, ts_trees (set_tree k t s) k = t.
Proof.
  intros k t s. unfold set_tree, set_trees. cbn [ts_trees].
  rewrite Z.eqb_refl. reflexivity.
Qed.

(** the S2P L tree is the scan-guarded built L tree *)
Lemma zho_s2p_ltree : forall ts,
  ts_trees (S2P ts) TK_L
  = t_setlen (ts_trees (build_tree TK_L ts) TK_L)
             (ts_maxcode (build_tree TK_L ts) TK_L + 1) 65535.
Proof.
  intro ts.
  unfold S2P, build_bl_tree. cbv zeta. cbn [snd].
  rewrite g6_tr_setoptlen.
  rewrite (build_tree_tree_other TK_BL _ TK_L)
    by (intro E; discriminate E).
  rewrite (zho_tr_settree_other TK_BL _ _ TK_L)
    by (intro E; discriminate E).
  rewrite (zho_tr_settree_other TK_D _ _ TK_L)
    by (intro E; discriminate E).
  rewrite (zho_tr_settree_other TK_BL _ _ TK_L)
    by (intro E; discriminate E).
  rewrite zho_tr_settree_same.
  unfold scan_tree. cbn [fst].
  rewrite (build_tree_tree_other TK_D _ TK_L)
    by (intro E; discriminate E).
  rewrite (build_tree_maxcode_other TK_D _ TK_L)
    by (intro E; discriminate E).
  reflexivity.
Qed.

(** the S2P D tree is the scan-guarded built D tree *)
Lemma zho_s2p_dtree : forall ts,
  ts_trees (S2P ts) TK_D
  = t_setlen (ts_trees (build_tree TK_D (build_tree TK_L ts)) TK_D)
             (ts_maxcode (build_tree TK_D (build_tree TK_L ts)) TK_D + 1)
             65535.
Proof.
  intro ts.
  unfold S2P, build_bl_tree. cbv zeta. cbn [snd].
  rewrite g6_tr_setoptlen.
  rewrite (build_tree_tree_other TK_BL _ TK_D)
    by (intro E; discriminate E).
  rewrite (zho_tr_settree_other TK_BL _ _ TK_D)
    by (intro E; discriminate E).
  rewrite zho_tr_settree_same.
  unfold scan_tree. cbn [fst].
  rewrite (zho_tr_settree_other TK_BL _ _ TK_D)
    by (intro E; discriminate E).
  rewrite (zho_tr_settree_other TK_L _ _ TK_D)
    by (intro E; discriminate E).
  rewrite !g6_mc_settree.
  reflexivity.
Qed.

(** clean three-way split of the L-symbol range *)
Lemma zho_wsum_split3 : forall (f : Z -> Z),
  wsum f 0 286 = wsum f 0 256 + f 256 + wsum f 257 29.
Proof.
  ltac2:(KReplay.run1 (kr_t_ZHOCaseB ()) [] "p%1p%2p%3p%4p%5p%6p'2p'3p'4p'5g0000S10Q10pB1000g000NS11Q10g000lS12g001IS13f0g002hS14g003FS15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15g003eS16O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S17O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S18O3S19Q13f0Q12Q14g004DS1:Q18O1O2S1;g004dS1<Q15Q16O1Q17O2S1=O3S1>O2Q10g005;S1?Q10f0Q12Q12Q13f1Q14Q18O3S1@f1g005US1Ag0063S1BQ1BQ1BQ1BQ1BQ1BQ1BQ1Bg006XS1CO1O1S1DO1S1EO1S1FO1S1GO1S1HO1S1IO1S1JO1S1KO1S1LO2Q13f1Q1Ag007=S1MQ1IO1S1NO1S1OQ17O3O2S1PO3i201zpB0120Q11Q10Q12Q13f0Q1;Q15Q16O1O3Q13f0Q12Q1;Q1:Q15Q16O1O1O2Q17O3O2Q10Q1?Q10Q12Q1@f0O2Q1PO3pB0120Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10g007bg008BS1QO1g008nQ1QO1g009NS1RQ10Q1RQ10Q1RQ10Q1RQ10Q1RQ10Q1RQ10Q1RQ10Q1RQ10g009lS1SQ10p+041O2p+021g00:JS1TQ10O1O4fpQ1SQ10p+031O2O4fPQ1RQ10Q1SQ10p+02QO2p+01QQ1SQ10p+03QO2O4O4f@Q1RQ10Q1RQ10Q1RQ10Q1SQ10p+04AO2p+02AQ1TQ10O1O4p+01AQ1SQ10p+03AO2O4f`Q1RQ10Q1SQ10p+02aO2p+01aQ1SQ10p+03aO2O4O4O4f8Q1RQ10Q1RQ10Q1RQ10Q1RQ10Q1SQ10p+049O2p+029Q1TQ10O1O4fxQ1SQ10p+039O2O4fXQ1RQ10Q1SQ10p+02YO2p+01YQ1SQ10p+03YO2O4O4fHQ1RQ10Q1RQ10Q1RQ10Q1SQ10p+04IO2p+02IQ1TQ10O1O4p+01IQ1SQ10p+03IO2O4fhQ1RQ10Q1SQ10p+02iO2p+01iQ1SQ10p+03iO2O4O4O4O4f4Q1RQ10Q1RQ10Q1RQ10Q1RQ10Q1RQ10Q1SQ10p+045O2p+025Q1TQ10O1O4ftQ1SQ10p+035O2O4fTQ1RQ10Q1SQ10p+02UO2p+01UQ1SQ10p+03UO2O4O4fDQ1RQ10Q1RQ10Q1RQ10Q1SQ10p+04EO2p+02EQ1TQ10O1O4p+01EQ1SQ10p+03EO2O4fdQ1RQ10Q1SQ10p+02eO2p+01eQ1SQ10p+03eO2O4O4O4f<Q1RQ10Q1RQ10Q1RQ10Q1RQ10Q1SQ10p+04=O2p+02=Q1TQ10O1O4f|Q1SQ10p+03=O2O4f\Q1RQ10Q1SQ10p+02]O2p+01]Q1SQ10p+03]O2O4O4fLQ1RQ10Q1RQ10Q1RQ10Q1SQ10p+04MO2p+02MQ1TQ10O1O4p+01MQ1SQ10p+03MO2O4flQ1RQ10Q1SQ10p+02mO2p+01mQ1SQ10p+03mO2O4O4O4O4O4f2Q1RQ10Q1RQ10Q1RQ10Q1RQ10Q1RQ10Q1RQ10Q1SQ10p+043O2p+023Q1TQ10O1O4frQ1SQ10p+033O2O4fRQ1RQ10Q1SQ10p+02SO2p+01SQ1SQ10p+03SO2O4O4fBQ1RQ10Q1RQ10Q1RQ10Q1SQ10p+04CO2p+02CQ1TQ10O1O4p+01CQ1SQ10p+03CO2O4fbQ1RQ10Q1SQ10p+02cO2p+01cQ1SQ10p+03cO2O4O4O4f:Q1RQ10Q1RQ10Q1RQ10Q1RQ10Q1SQ10p+04;O2p+02;Q1TQ10O1O4fzQ1SQ10p+03;O2O4fZQ1RQ10Q1SQ10p+02[O2p+01[Q1SQ10p+03[O2O4O4fJQ1RQ10Q1RQ10Q1RQ10Q1SQ10p+04KO2p+02KQ1TQ10O1O4p+01KQ1SQ10p+03KO2O4fjQ1RQ10Q1SQ10p+02kO2p+01kQ1SQ10p+03kO2O4O4O4O4f6Q1RQ10Q1RQ10Q1RQ10Q1RQ10Q1RQ10Q1SQ10p+047O2p+027Q1TQ10O1O4fvQ1SQ10p+037O2O4fVQ1RQ10Q1SQ10p+02WO2p+01WQ1SQ10p+03WO2O4O4fFQ1RQ10Q1RQ10Q1RQ10Q1SQ10p+04GO2p+02GQ1TQ10O1O4p+01GQ1SQ10p+03GO2O4ffQ1RQ10Q1SQ10p+02gO2p+01gQ1SQ10p+03gO2O4O4O4f>Q1RQ10Q1RQ10Q1RQ10Q1RQ10Q1SQ10p+04?O2p+02?Q1TQ10O1O4f~Q1SQ10p+03?O2O4f^Q1RQ10Q1SQ10p+02_O2p+01_Q1SQ10p+03_O2O4O4fNQ1RQ10Q1RQ10Q1RQ10Q1SQ10p+04OO2p+02OQ1TQ10O1O4p+01OQ1SQ10p+03OO2O4fnQ1RQ10Q1SQ10p+02oO2p+01oQ1SQ10p+03oO2O4O4O4O4O4O4f1Q1RQ10Q1RQ10Q1RQ10Q1RQ10Q1RQ10Q1RQ10Q1RQ10Q1SQ10p+042O2p+022Q1TQ10O1O4fqQ1SQ10p+032O2O4fQQ1RQ10Q1SQ10p+02RO2p+01RQ1SQ10p+03RO2O4O4fAQ1RQ10Q1RQ10Q1RQ10Q1SQ10p+04BO2p+02BQ1TQ10O1O4p+01BQ1SQ10p+03BO2O4faQ1RQ10Q1SQ10p+02bO2p+01bQ1SQ10p+03bO2O4O4O4f9Q1RQ10Q1RQ10Q1RQ10Q1RQ10Q1SQ10p+04:O2p+02:Q1TQ10O1O4fyQ1SQ10p+03:O2O4fYQ1RQ10Q1SQ10p+02ZO2p+01ZQ1SQ10p+03ZO2O4O4fIQ1RQ10Q1RQ10Q1RQ10Q1SQ10p+04JO2p+02JQ1TQ10O1O4p+01JQ1SQ10p+03JO2O4fiQ1RQ10Q1SQ10p+02jO2p+01jQ1SQ10p+03jO2O4O4O4O4f5Q1RQ10Q1RQ10Q1RQ10Q1RQ10Q1RQ10Q1SQ10p+046O2p+026Q1TQ10O1O4fuQ1SQ10p+036O2O4fUQ1RQ10Q1SQ10p+02VO2p+01VQ1SQ10p+03VO2O4O4fEQ1RQ10Q1RQ10Q1RQ10Q1SQ10p+04FO2p+02FQ1TQ10O1O4p+01FQ1SQ10p+03FO2O4feQ1RQ10Q1SQ10p+02fO2p+01fQ1SQ10p+03fO2O4O4O4f=Q1RQ10Q1RQ10Q1RQ10Q1RQ10Q1SQ10p+04>O2p+02>Q1TQ10O1O4f}Q1SQ10p+03>O2O4f]Q1RQ10Q1SQ10p+02^O2p+01^Q1SQ10p+03^O2O4O4fMQ1RQ10Q1RQ10Q1RQ10Q1SQ10p+04NO2p+02NQ1TQ10O1O4p+01NQ1SQ10p+03NO2O4fmQ1RQ10Q1SQ10p+02nO2p+01nQ1SQ10p+03nO2O4O4O4O4O4f3Q1RQ10Q1RQ10Q1RQ10Q1RQ10Q1RQ10Q1RQ10Q1SQ10p+044O2p+024Q1TQ10O1O4fsQ1SQ10p+034O2O4fSQ1RQ10Q1SQ10p+02TO2p+01TQ1SQ10p+03TO2O4O4fCQ1RQ10Q1RQ10Q1RQ10Q1SQ10p+04DO2p+02DQ1TQ10O1O4p+01DQ1SQ10p+03DO2O4fcQ1RQ10Q1SQ10p+02dO2p+01dQ1SQ10p+03dO2O4O4O4f;Q1RQ10Q1RQ10Q1RQ10Q1RQ10Q1SQ10p+04<O2p+02<Q1TQ10O1O4f{Q1SQ10p+03<O2O4f[Q1RQ10Q1SQ10p+02\O2p+01\Q1SQ10p+03\O2O4O4fKQ1RQ10Q1RQ10Q1RQ10Q1SQ10p+04LO2p+02LQ1TQ10O1O4p+01LQ1SQ10p+03LO2O4fkQ1RQ10Q1SQ10p+02lO2p+01lQ1SQ10p+03lO2O4O4O4O4f7Q1RQ10Q1RQ10Q1RQ10Q1RQ10Q1RQ10Q1SQ10p+048O2p+028Q1TQ10O1O4fwQ1SQ10p+038O2O4fWQ1RQ10Q1SQ10p+02XO2p+01XQ1SQ10p+03XO2O4O4fGQ1RQ10Q1RQ10Q1RQ10Q1SQ10p+04HO2p+02HQ1TQ10O1O4p+01HQ1SQ10p+03HO2O4fgQ1RQ10Q1SQ10p+02hO2p+01hQ1SQ10p+03hO2O4O4O4f?Q1RQ10Q1RQ10Q1RQ10Q1RQ10Q1SQ10p+04@O2p+02@Q1TQ10O1O4p+01@Q1SQ10p+03@O2O4f_Q1RQ10Q1SQ10p+02`O2p+01`Q1SQ10p+03`O2O4O4fOQ1RQ10Q1RQ10Q1SQ10p+02PO2p+01PQ1SQ10p+03PO2O4foQ1RQ10Q1SQ10p+030O2p+020Q1SQ10p+040O2O4O4O4O4O4O4O4g00:hQ10O1g00;Fg00;jS1UQ10O1g00<Ug00=4S1VQ1Vg00=TS1Wg00>4Q10g00>_S1XQ10Q1XQ10g00?BS1YQ10Q1CO2Q1XQ10Q1YQ10Q1BQ1CO1O2Q1XQ10Q1YQ10Q1MQ1CO1O2Q1XQ10Q1YQ10Q1DO2Q1XQ10Q1YQ10Q1MQ1BQ1CO1O1S1ZO2Q1XQ10Q1YQ10Q1BQ1MQ1CO1O1S1[O2Q1XQ10Q1YQ10Q1MQ1MQ1CO1O1S1\O2Q1XQ10Q1YQ10Q1EO2Q1XQ10Q1YQ10Q1MQ1DO1S1]O2Q1XQ10Q1YQ10Q1BQ1ZO1S1^O2Q1XQ10Q1YQ10Q1MQ1ZO1S1_O2Q1XQ10Q1YQ10Q1BQ1[O1S1`O2Q1XQ10Q1YQ10Q1MQ1[O1S1aO2Q1XQ10Q1YQ10Q1BQ1\O1S1bO2Q1XQ10Q1YQ10Q1MQ1\O1S1cO2Q1XQ10Q1YQ10Q1FO2Q1XQ10Q1YQ10Q1MQ1EO1S1dO2Q1XQ10Q1YQ10Q1BQ1]O1S1eO2Q1XQ10Q1YQ10Q1MQ1]O1S1fO2Q1XQ10Q1YQ10Q1BQ1^O1S1gO2Q1XQ10Q1YQ10Q1MQ1^O1S1hO2Q1XQ10Q1YQ10Q1BQ1_O1S1iO2Q1XQ10Q1YQ10Q1MQ1_O1S1jO2Q1XQ10Q1YQ10Q1BQ1`O1S1kO2Q1XQ10Q1YQ10Q1MQ1`O1S1lO2Q1XQ10Q1YQ10Q1BQ1aO1S1mO2Q1XQ10Q1YQ10Q1MQ1aO1S1nO2Q1XQ10Q1YQ10Q1BQ1bO1S1oO2Q1XQ10Q1YQ10Q1MQ1bO1S1pO2Q1XQ10Q1YQ10Q1BQ1cO1S1qO2Q1XQ10Q1YQ10Q1MQ1cO1S1rO2Q1XQ10Q1YQ10Q1GO2Q1XQ10Q1YQ10Q1MQ1FO1S1sO2Q1XQ10Q1YQ10Q1BQ1dO1S1tO2Q1XQ10Q1YQ10Q1MQ1dO1S1uO2Q1XQ10Q1YQ10Q1BQ1eO1S1vO2Q1XQ10Q1YQ10Q1MQ1eO1S1wO2Q1XQ10Q1YQ10Q1BQ1fO1S1xO2Q1XQ10Q1YQ10Q1MQ1fO1S1yO2Q1XQ10Q1YQ10Q1BQ1gO1S1zO2Q1XQ10Q1YQ10Q1MQ1gO1S1{O2Q1XQ10Q1YQ10Q1BQ1hO1S1|O2Q1XQ10Q1YQ10Q1MQ1hO1S1}O2Q1XQ10Q1YQ10Q1BQ1iO1S1~O2Q1XQ10Q1YQ10Q1MQ1iO1S20O2Q1XQ10Q1YQ10Q1BQ1jO1S21O2Q1XQ10Q1YQ10Q1MQ1jO1S22O2Q1XQ10Q1YQ10Q1BQ1kO1S23O2Q1XQ10Q1YQ10Q1MQ1kO1S24O2Q1XQ10Q1YQ10Q1BQ1lO1S25O2Q1XQ10Q1YQ10Q1MQ1lO1S26O2Q1XQ10Q1YQ10Q1BQ1mO1S27O2Q1XQ10Q1YQ10Q1MQ1mO1S28O2Q1XQ10Q1YQ10Q1BQ1nO1S29O2Q1XQ10Q1YQ10Q1MQ1nO1S2:O2Q1XQ10Q1YQ10Q1BQ1oO1S2;O2Q1XQ10Q1YQ10Q1MQ1oO1S2<O2Q1XQ10Q1YQ10Q1BQ1pO1S2=O2Q1XQ10Q1YQ10Q1MQ1pO1S2>O2Q1XQ10Q1YQ10Q1BQ1qO1S2?O2Q1XQ10Q1YQ10Q1MQ1qO1S2@O2Q1XQ10Q1YQ10Q1BQ1rO1S2AO2Q1XQ10Q1YQ10Q1MQ1rO1S2BO2Q1XQ10Q1YQ10Q1HO2Q1XQ10Q1YQ10Q1MQ1GO1S2CO2Q1XQ10Q1YQ10Q1BQ1sO1S2DO2Q1XQ10Q1YQ10Q1MQ1sO1S2EO2Q1XQ10Q1YQ10Q1BQ1tO1S2FO2Q1XQ10Q1YQ10Q1MQ1tO1S2GO2Q1XQ10Q1YQ10Q1BQ1uO1S2HO2Q1XQ10Q1YQ10Q1MQ1uO1S2IO2Q1XQ10Q1YQ10Q1BQ1vO1S2JO2Q1XQ10Q1YQ10Q1MQ1vO1S2KO2Q1XQ10Q1YQ10Q1BQ1wO1S2LO2Q1XQ10Q1YQ10Q1MQ1wO1S2MO2Q1XQ10Q1YQ10Q1BQ1xO1S2NO2Q1XQ10Q1YQ10Q1MQ1xO1S2OO2Q1XQ10Q1YQ10Q1BQ1yO1S2PO2Q1XQ10Q1YQ10Q1MQ1yO1S2QO2Q1XQ10Q1YQ10Q1BQ1zO1S2RO2Q1XQ10Q1YQ10Q1MQ1zO1S2SO2Q1XQ10Q1YQ10Q1BQ1{O1S2TO2Q1XQ10Q1YQ10Q1MQ1{O1S2UO2Q1XQ10Q1YQ10Q1BQ1|O1S2VO2Q1XQ10Q1YQ10Q1MQ1|O1S2WO2Q1XQ10Q1YQ10Q1BQ1}O1S2XO2Q1XQ10Q1YQ10Q1MQ1}O1S2YO2Q1XQ10Q1YQ10Q1BQ1~O1S2ZO2Q1XQ10Q1YQ10Q1MQ1~O1S2[O2Q1XQ10Q1YQ10Q1BQ20O1S2\O2Q1XQ10Q1YQ10Q1MQ20O1S2]O2Q1XQ10Q1YQ10Q1BQ21O1S2^O2Q1XQ10Q1YQ10Q1MQ21O1S2_O2Q1XQ10Q1YQ10Q1BQ22O1S2`O2Q1XQ10Q1YQ10Q1MQ22O1S2aO2Q1XQ10Q1YQ10Q1BQ23O1S2bO2Q1XQ10Q1YQ10Q1MQ23O1S2cO2Q1XQ10Q1YQ10Q1BQ24O1S2dO2Q1XQ10Q1YQ10Q1MQ24O1S2eO2Q1XQ10Q1YQ10Q1BQ25O1S2fO2Q1XQ10Q1YQ10Q1MQ25O1S2gO2Q1XQ10Q1YQ10Q1BQ26O1S2hO2Q1XQ10Q1YQ10Q1MQ26O1S2iO2Q1XQ10Q1YQ10Q1BQ27O1S2jO2Q1XQ10Q1YQ10Q1MQ27O1S2kO2Q1XQ10Q1YQ10Q1BQ28O1S2lO2Q1XQ10Q1YQ10Q1MQ28O1S2mO2Q1XQ10Q1YQ10Q1BQ29O1S2nO2Q1XQ10Q1YQ10Q1MQ29O1S2oO2Q1XQ10Q1YQ10Q1BQ2:O1S2pO2Q1XQ10Q1YQ10Q1MQ2:O1S2qO2Q1XQ10Q1YQ10Q1BQ2;O1S2rO2Q1XQ10Q1YQ10Q1MQ2;O1S2sO2Q1XQ10Q1YQ10Q1BQ2<O1S2tO2Q1XQ10Q1YQ10Q1MQ2<O1S2uO2Q1XQ10Q1YQ10Q1BQ2=O1S2vO2Q1XQ10Q1YQ10Q1MQ2=O1S2wO2Q1XQ10Q1YQ10Q1BQ2>O1S2xO2Q1XQ10Q1YQ10Q1MQ2>O1S2yO2Q1XQ10Q1YQ10Q1BQ2?O1S2zO2Q1XQ10Q1YQ10Q1MQ2?O1S2{O2Q1XQ10Q1YQ10Q1BQ2@O1S2|O2Q1XQ10Q1YQ10Q1MQ2@O1S2}O2Q1XQ10Q1YQ10Q1BQ2AO1S2~O2Q1XQ10Q1YQ10Q1MQ2AO1S30O2Q1XQ10Q1YQ10Q1BQ2BO1S31O2Q1XQ10Q1YQ10Q1MQ2BO1S32O2Q1XQ10Q1YQ10Q1IO2Q1XQ10Q1YQ10Q1MQ1HO1S33O2Q1XQ10Q1YQ10Q1BQ2CO1S34O2Q1XQ10Q1YQ10Q1MQ2CO1S35O2Q1XQ10Q1YQ10Q1BQ2DO1S36O2Q1XQ10Q1YQ10Q1MQ2DO1S37O2Q1XQ10Q1YQ10Q1BQ2EO1S38O2Q1XQ10Q1YQ10Q1MQ2EO1S39O2Q1XQ10Q1YQ10Q1BQ2FO1S3:O2Q1XQ10Q1YQ10Q1MQ2FO1S3;O2Q1XQ10Q1YQ10Q1BQ2GO1S3<O2Q1XQ10Q1YQ10Q1MQ2GO1S3=O2Q1XQ10Q1YQ10Q1BQ2HO1S3>O2Q1XQ10Q1YQ10Q1MQ2HO1S3?O2Q1XQ10Q1YQ10Q1BQ2IO1S3@O2Q1XQ10Q1YQ10Q1MQ2IO1S3AO2Q1XQ10Q1YQ10Q1BQ2JO1O2Q1XQ10Q1YQ10Q1MQ2JO1O2Q1XQ10Q1YQ10Q1BQ2KO1O2Q1XQ10Q1YQ10Q1MQ2KO1O2Q1XQ10Q1YQ10Q1BQ2LO1O2Q1XQ10Q1YQ10Q1MQ2LO1O2Q1XQ10Q1YQ10Q1BQ2MO1O2Q1XQ10Q1YQ10Q1MQ2MO1O2Q1XQ10Q1YQ10Q1BQ2NO1O2Q1XQ10Q1YQ10Q1MQ2NO1O2Q1XQ10Q1YQ10Q1BQ2OO1O2Q1XQ10Q1YQ10Q1MQ2OO1O2Q1XQ10Q1YQ10Q1BQ2PO1O2Q1XQ10Q1YQ10Q1MQ2PO1O2Q1XQ10Q1YQ10Q1BQ2QO1O2Q1XQ10Q1YQ10Q1MQ2QO1O2Q1XQ10Q1YQ10Q1BQ2RO1O2Q1XQ10Q1YQ10Q1MQ2RO1O2Q1XQ10Q1YQ10Q1BQ2SO1O2Q1XQ10Q1YQ10Q1MQ2SO1O2Q1XQ10Q1YQ10Q1BQ2TO1O2Q1XQ10Q1YQ10Q1MQ2TO1O2Q1XQ10Q1YQ10Q1BQ2UO1O2Q1XQ10Q1YQ10Q1MQ2UO1O2Q1XQ10Q1YQ10Q1BQ2VO1O2Q1XQ10Q1YQ10Q1MQ2VO1O2Q1XQ10Q1YQ10Q1BQ2WO1O2Q1XQ10Q1YQ10Q1MQ2WO1O2Q1XQ10Q1YQ10Q1BQ2XO1O2Q1XQ10Q1YQ10Q1MQ2XO1O2Q1XQ10Q1YQ10Q1BQ2YO1O2Q1XQ10Q1YQ10Q1MQ2YO1O2Q1XQ10Q1YQ10Q1BQ2ZO1O2Q1XQ10Q1YQ10Q1MQ2ZO1O2Q1XQ10Q1YQ10Q1BQ2[O1O2Q1XQ10Q1YQ10Q1MQ2[O1O2Q1XQ10Q1YQ10Q1BQ2\O1O2Q1XQ10Q1YQ10Q1MQ2\O1O2Q1XQ10Q1YQ10Q1BQ2]O1O2Q1XQ10Q1YQ10Q1MQ2]O1O2Q1XQ10Q1YQ10Q1BQ2^O1O2Q1XQ10Q1YQ10Q1MQ2^O1O2Q1XQ10Q1YQ10Q1BQ2_O1O2Q1XQ10Q1YQ10Q1MQ2_O1O2Q1XQ10Q1YQ10Q1BQ2`O1O2Q1XQ10Q1YQ10Q1MQ2`O1O2Q1XQ10Q1YQ10Q1BQ2aO1O2Q1XQ10Q1YQ10Q1MQ2aO1O2Q1XQ10Q1YQ10Q1BQ2bO1O2Q1XQ10Q1YQ10Q1MQ2bO1O2Q1XQ10Q1YQ10Q1BQ2cO1O2Q1XQ10Q1YQ10Q1MQ2cO1O2Q1XQ10Q1YQ10Q1BQ2dO1O2Q1XQ10Q1YQ10Q1MQ2dO1O2Q1XQ10Q1YQ10Q1BQ2eO1O2Q1XQ10Q1YQ10Q1MQ2eO1O2Q1XQ10Q1YQ10Q1BQ2fO1O2Q1XQ10Q1YQ10Q1MQ2fO1O2Q1XQ10Q1YQ10Q1BQ2gO1O2Q1XQ10Q1YQ10Q1MQ2gO1O2Q1XQ10Q1YQ10Q1BQ2hO1O2Q1XQ10Q1YQ10Q1MQ2hO1O2Q1XQ10Q1YQ10Q1BQ2iO1O2Q1XQ10Q1YQ10Q1MQ2iO1O2Q1XQ10Q1YQ10Q1BQ2jO1O2Q1XQ10Q1YQ10Q1MQ2jO1O2Q1XQ10Q1YQ10Q1BQ2kO1O2Q1XQ10Q1YQ10Q1MQ2kO1O2Q1XQ10Q1YQ10Q1BQ2lO1O2Q1XQ10Q1YQ10Q1MQ2lO1O2Q1XQ10Q1YQ10Q1BQ2mO1O2Q1XQ10Q1YQ10Q1MQ2mO1O2Q1XQ10Q1YQ10Q1BQ2nO1O2Q1XQ10Q1YQ10Q1MQ2nO1O2Q1XQ10Q1YQ10Q1BQ2oO1O2Q1XQ10Q1YQ10Q1MQ2oO1O2Q1XQ10Q1YQ10Q1BQ2pO1O2Q1XQ10Q1YQ10Q1MQ2pO1O2Q1XQ10Q1YQ10Q1BQ2qO1O2Q1XQ10Q1YQ10Q1MQ2qO1O2Q1XQ10Q1YQ10Q1BQ2rO1O2Q1XQ10Q1YQ10Q1MQ2rO1O2Q1XQ10Q1YQ10Q1BQ2sO1O2Q1XQ10Q1YQ10Q1MQ2sO1O2Q1XQ10Q1YQ10Q1BQ2tO1O2Q1XQ10Q1YQ10Q1MQ2tO1O2Q1XQ10Q1YQ10Q1BQ2uO1O2Q1XQ10Q1YQ10Q1MQ2uO1O2Q1XQ10Q1YQ10Q1BQ2vO1O2Q1XQ10Q1YQ10Q1MQ2vO1O2Q1XQ10Q1YQ10Q1BQ2wO1O2Q1XQ10Q1YQ10Q1MQ2wO1O2Q1XQ10Q1YQ10Q1BQ2xO1O2Q1XQ10Q1YQ10Q1MQ2xO1O2Q1XQ10Q1YQ10Q1BQ2yO1O2Q1XQ10Q1YQ10Q1MQ2yO1O2Q1XQ10Q1YQ10Q1BQ2zO1O2Q1XQ10Q1YQ10Q1MQ2zO1O2Q1XQ10Q1YQ10Q1BQ2{O1O2Q1XQ10Q1YQ10Q1MQ2{O1O2Q1XQ10Q1YQ10Q1BQ2|O1O2Q1XQ10Q1YQ10Q1MQ2|O1O2Q1XQ10Q1YQ10Q1BQ2}O1O2Q1XQ10Q1YQ10Q1MQ2}O1O2Q1XQ10Q1YQ10Q1BQ2~O1O2Q1XQ10Q1YQ10Q1MQ2~O1O2Q1XQ10Q1YQ10Q1BQ30O1O2Q1XQ10Q1YQ10Q1MQ30O1O2Q1XQ10Q1YQ10Q1BQ31O1O2Q1XQ10Q1YQ10Q1MQ31O1O2Q1XQ10Q1YQ10Q1BQ32O1O2Q1XQ10Q1YQ10Q1MQ32O1O2Q1XQ10Q1YQ10Q1JO2g00?eQ10Q14O2S3BO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3S3CQ1XQ10Q1XQ10Q1YQ10Q1NO2S3DQ3BO3Q1XQ10Q1YQ10Q1BQ33O1O2Q1XQ10Q1YQ10Q1MQ33O1O2Q1XQ10Q1YQ10Q1BQ34O1O2Q1XQ10Q1YQ10Q1MQ34O1O2Q1XQ10Q1YQ10Q1BQ35O1O2Q1XQ10Q1YQ10Q1MQ35O1O2Q1XQ10Q1YQ10Q1BQ36O1O2Q1XQ10Q1YQ10Q1MQ36O1O2Q1XQ10Q1YQ10Q1BQ37O1O2Q1XQ10Q1YQ10Q1MQ37O1O2Q1XQ10Q1YQ10Q1BQ38O1O2Q1XQ10Q1YQ10Q1MQ38O1O2Q1XQ10Q1YQ10Q1BQ39O1O2Q1XQ10Q1YQ10Q1MQ39O1O2Q1XQ10Q1YQ10Q1BQ3:O1O2Q1XQ10Q1YQ10Q1MQ3:O1O2Q1XQ10Q1YQ10Q1BQ3;O1O2Q1XQ10Q1YQ10Q1MQ3;O1O2Q1XQ10Q1YQ10Q1BQ3<O1O2Q1XQ10Q1YQ10Q1MQ3<O1O2Q1XQ10Q1YQ10Q1BQ3=O1O2Q1XQ10Q1YQ10Q1MQ3=O1O2Q1XQ10Q1YQ10Q1BQ3>O1O2Q1XQ10Q1YQ10Q1MQ3>O1O2Q1XQ10Q1YQ10Q1BQ3?O1O2Q1XQ10Q1YQ10Q1MQ3?O1O2Q1XQ10Q1YQ10Q1BQ3@O1O2Q1XQ10Q1YQ10Q1MQ3@O1O2Q1XQ10Q1YQ10Q1BQ3AO1O2Q3BO3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3S3EO3O3g00@HQ1XQ10Q1XQ10Q3CQ3DO3Q3EO3O4g00@oO7g00AOQ1UQ10O1Q1WO2g00B1f0f2g00Bcg00C=S3Fg00C]S3GO2Q1?Q3Fg00D=f0f2O2Q3GO3dg00DiQ10Q14f1O3O4i214__ffpB2121i228__varmappB2122i235__witpB2123i244__x1pB0124i254__x2pB0125i264__x3pB0126i274__x4pB0127i284__x5pB0128i294__x6pB0129i2:4__x7pB012:i2;4__x8pB012;i2<4__x9pB012<i2=5__x10pB012=i2>5__x11pB012>i2?5__x12pB012?i2@5__x13pB012@i2A5__x14pB012Ai2B5__x15pB012Bi2C5__x16pB012Ci2D5__x17pB012Di2E5__x18pB012Ei2F5__x19pB012Fi2G5__x20pB012Gi2H5__x21pB012Hi2I5__x22pB012Ii2J5__x23pB012Ji2K5__x24pB012Ki2L5__x25pB012Li2M5__x26pB012Mi2N5__x27pB012Ni2O5__x28pB012Oi2P5__x29pB012Pi2Q5__x30pB012Qi2R5__x31pB012Ri2S5__x32pB012Si2T5__x33pB012Ti2U5__x34pB012Ui2V5__x35pB012Vi2W5__x36pB012Wi2X5__x37pB012Xi2Y5__x38pB012Yi2Z5__x39pB012Zi2[5__x40pB012[i2\5__x41pB012\i2]5__x42pB012]i2^5__x43pB012^i2_5__x44pB012_i2`5__x45pB012`i2a5__x46pB012ai2b5__x47pB012bi2c5__x48pB012ci2d5__x49pB012di2e5__x50pB012ei2f5__x51pB012fi2g5__x52pB012gi2h5__x53pB012hi2i5__x54pB012ii2j5__x55pB012ji2k5__x56pB012ki2l5__x57pB012li2m5__x58pB012mi2n5__x59pB012ni2o5__x60pB012oi2p5__x61pB012pi2q5__x62pB012qi2r5__x63pB012ri2s5__x64pB012si2t5__x65pB012ti2u5__x66pB012ui2v5__x67pB012vi2w5__x68pB012wi2x5__x69pB012xi2y5__x70pB012yi2z5__x71pB012zi2{5__x72pB012{i2|5__x73pB012|i2}5__x74pB012}i2~5__x75pB012~i305__x76pB0130i315__x77pB0131i325__x78pB0132i335__x79pB0133i345__x80pB0134i355__x81pB0135i365__x82pB0136i375__x83pB0137i385__x84pB0138i395__x85pB0139i3:5__x86pB013:i3;5__x87pB013;i3<5__x88pB013<i3=5__x89pB013=i3>5__x90pB013>i3?5__x91pB013?i3@5__x92pB013@i3A5__x93pB013Ai3B5__x94pB013Bi3C5__x95pB013Ci3D5__x96pB013Di3E5__x97pB013Ei3F5__x98pB013Fi3G5__x99pB013Gi3H6__x100pB013Hi3I6__x101pB013Ii3J6__x102pB013Ji3K6__x103pB013Ki3L6__x104pB013Li3M6__x105pB013Mi3N6__x106pB013Ni3O6__x107pB013Oi3P6__x108pB013Pi3Q6__x109pB013Qi3R6__x110pB013Ri3S6__x111pB013Si3T6__x112pB013Ti3U6__x113pB013Ui3V6__x114pB013Vi3W6__x115pB013Wi3X6__x116pB013Xi3Y6__x117pB013Yi3Z6__x118pB013Zi3[6__x119pB013[i3\6__x120pB013\i3]6__x121pB013]i3^6__x122pB013^i3_6__x123pB013_i3`6__x124pB013`i3a6__x125pB013ai3b6__x126pB013bi3c6__x127pB013ci3d6__x128pB013di3e6__x129pB013ei3f6__x130pB013fi3g6__x131pB013gi3h6__x132pB013hi3i6__x133pB013ii3j6__x134pB013ji3k6__x135pB013ki3l6__x136pB013li3m6__x137pB013mi3n6__x138pB013ni3o6__x139pB013oi3p6__x140pB013pi3q6__x141pB013qi3r6__x142pB013ri3s6__x143pB013si3t6__x144pB013ti3u6__x145pB013ui3v6__x146pB013vi3w6__x147pB013wi3x6__x148pB013xi3y6__x149pB013yi3z6__x150pB013zi3{6__x151pB013{i3|6__x152pB013|i3}6__x153pB013}i3~6__x154pB013~i406__x155pB0140i416__x156pB0141i426__x157pB0142i436__x158pB0143i446__x159pB0144i456__x160pB0145i466__x161pB0146i476__x162pB0147i486__x163pB0148i496__x164pB0149i4:6__x165pB014:i4;6__x166pB014;i4<6__x167pB014<i4=6__x168pB014=i4>6__x169pB014>i4?6__x170pB014?i4@6__x171pB014@i4A6__x172pB014Ai4B6__x173pB014Bi4C6__x174pB014Ci4D6__x175pB014Di4E6__x176pB014Ei4F6__x177pB014Fi4G6__x178pB014Gi4H6__x179pB014Hi4I6__x180pB014Ii4J6__x181pB014Ji4K6__x182pB014Ki4L6__x183pB014Li4M6__x184pB014Mi4N6__x185pB014Ni4O6__x186pB014Oi4P6__x187pB014Pi4Q6__x188pB014Qi4R6__x189pB014Ri4S6__x190pB014Si4T6__x191pB014Ti4U6__x192pB014Ui4V6__x193pB014Vi4W6__x194pB014Wi4X6__x195pB014Xi4Y6__x196pB014Yi4Z6__x197pB014Zi4[6__x198pB014[i4\6__x199pB014\i4]6__x200pB014]i4^6__x201pB014^i4_6__x202pB014_i4`6__x203pB014`i4a6__x204pB014ai4b6__x205pB014bi4c6__x206pB014ci4d6__x207pB014di4e6__x208pB014ei4f6__x209pB014fi4g6__x210pB014gi4h6__x211pB014hi4i6__x212pB014ii4j6__x213pB014ji4k6__x214pB014ki4l6__x215pB014li4m6__x216pB014mi4n6__x217pB014ni4o6__x218pB014oi4p6__x219pB014pi4q6__x220pB014qi4r6__x221pB014ri4s6__x222pB014si4t6__x223pB014ti4u6__x224pB014ui4v6__x225pB014vi4w6__x226pB014wi4x6__x227pB014xi4y6__x228pB014yi4z6__x229pB014zi4{6__x230pB014{i4|6__x231pB014|i4}6__x232pB014}i4~6__x233pB014~i506__x234pB0150i516__x235pB0151i526__x236pB0152i536__x237pB0153i546__x238pB0154i556__x239pB0155i566__x240pB0156i576__x241pB0157i586__x242pB0158i596__x243pB0159i5:6__x244pB015:i5;6__x245pB015;i5<6__x246pB015<i5=6__x247pB015=i5>6__x248pB015>i5?6__x249pB015?i5@6__x250pB015@i5A6__x251pB015Ai5B6__x252pB015Bi5C6__x253pB015Ci5D6__x254pB015Di5E6__x255pB015Ei5F6__x256pB015Fi5G6__x257pB015Gi5H6__x258pB015Hi5I6__x259pB015Ii5J6__x260pB015Ji5K6__x261pB015Ki5L6__x262pB015Li5M6__x263pB015Mi5N6__x264pB015Ni5O6__x265pB015Oi5P6__x266pB015Pi5Q6__x267pB015Qi5R6__x268pB015Ri5S6__x269pB015Si5T6__x270pB015Ti5U6__x271pB015Ui5V6__x272pB015Vi5W6__x273pB015Wi5X6__x274pB015Xi5Y6__x275pB015Yi5Z6__x276pB015Zi5[6__x277pB015[i5\6__x278pB015\i5]6__x279pB015]i5^6__x280pB015^i5_6__x281pB015_i5`6__x282pB015`i5a6__x283pB015ai5b6__x284pB015bi5c6__x285pB015ci5d6__x286pB015dQ10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q1?Q10Q12Q12f0Q12f1Q12f2Q12f3Q12f4Q12f5Q12f6Q12f7Q12f8Q12f9Q12f:Q12f;Q12f<Q12f=Q12f>Q12f?Q12f@Q12fAQ12fBQ12fCQ12fDQ12fEQ12fFQ12fGQ12fHQ12fIQ12fJQ12fKQ12fLQ12fMQ12fNQ12fOQ12fPQ12fQQ12fRQ12fSQ12fTQ12fUQ12fVQ12fWQ12fXQ12fYQ12fZQ12f[Q12f\Q12f]Q12f^Q12f_Q12f`Q12faQ12fbQ12fcQ12fdQ12feQ12ffQ12fgQ12fhQ12fiQ12fjQ12fkQ12flQ12fmQ12fnQ12foQ12fpQ12fqQ12frQ12fsQ12ftQ12fuQ12fvQ12fwQ12fxQ12fyQ12fzQ12f{Q12f|Q12f}Q12f~Q12p+01@Q12p+01AQ12p+01BQ12p+01CQ12p+01DQ12p+01EQ12p+01FQ12p+01GQ12p+01HQ12p+01IQ12p+01JQ12p+01KQ12p+01LQ12p+01MQ12p+01NQ12p+01OQ12p+01PQ12p+01QQ12p+01RQ12p+01SQ12p+01TQ12p+01UQ12p+01VQ12p+01WQ12p+01XQ12p+01YQ12p+01ZQ12p+01[Q12p+01\Q12p+01]Q12p+01^Q12p+01_Q12p+01`Q12p+01aQ12p+01bQ12p+01cQ12p+01dQ12p+01eQ12p+01fQ12p+01gQ12p+01hQ12p+01iQ12p+01jQ12p+01kQ12p+01lQ12p+01mQ12p+01nQ12p+01oQ12p+020Q12p+021Q12p+022Q12p+023Q12p+024Q12p+025Q12p+026Q12p+027Q12p+028Q12p+029Q12p+02:Q12p+02;Q12p+02<Q12p+02=Q12p+02>Q12p+02?Q12p+02@Q12p+02AQ12p+02BQ12p+02CQ12p+02DQ12p+02EQ12p+02FQ12p+02GQ12p+02HQ12p+02IQ12p+02JQ12p+02KQ12p+02LQ12p+02MQ12p+02NQ12p+02OQ12p+02PQ12p+02QQ12p+02RQ12p+02SQ12p+02TQ12p+02UQ12p+02VQ12p+02WQ12p+02XQ12p+02YQ12p+02ZQ12p+02[Q12p+02\Q12p+02]Q12p+02^Q12p+02_Q12p+02`Q12p+02aQ12p+02bQ12p+02cQ12p+02dQ12p+02eQ12p+02fQ12p+02gQ12p+02hQ12p+02iQ12p+02jQ12p+02kQ12p+02lQ12p+02mQ12p+02nQ12p+02oQ12p+030Q12p+031Q12p+032Q12p+033Q12p+034Q12p+035Q12p+036Q12p+037Q12p+038Q12p+039Q12p+03:Q12p+03;Q12p+03<Q12p+03=Q12p+03>Q12p+03?Q12p+03@Q12p+03AQ12p+03BQ12p+03CQ12p+03DQ12p+03EQ12p+03FQ12p+03GQ12p+03HQ12p+03IQ12p+03JQ12p+03KQ12p+03LQ12p+03MQ12p+03NQ12p+03OQ12p+03PQ12p+03QQ12p+03RQ12p+03SQ12p+03TQ12p+03UQ12p+03VQ12p+03WQ12p+03XQ12p+03YQ12p+03ZQ12p+03[Q12p+03\Q12p+03]Q12p+03^Q12p+03_Q12p+03`Q12p+03aQ12p+03bQ12p+03cQ12p+03dQ12p+03eQ12p+03fQ12p+03gQ12p+03hQ12p+03iQ12p+03jQ12p+03kQ12p+03lQ12p+03mQ12p+03nQ12p+03oQ12p+040Q14O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2S3HQ12Q12p+041Q14O2Q12p+042Q12p+043Q12p+044Q12p+045Q12p+046Q12p+047Q12p+048Q12p+049Q12p+04:Q12p+04;Q12p+04<Q12p+04=Q12p+04>Q12p+04?Q12p+04@Q12p+04AQ12p+04BQ12p+04CQ12p+04DQ12p+04EQ12p+04FQ12p+04GQ12p+04HQ12p+04IQ12p+04JQ12p+04KQ12p+04LQ12p+04MQ12p+04NQ14O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2S3IO2O2Q12Q12Q3Hp+041O2Q3IO2O3pB1124pB1125pB1126pB1127pB1128pB1129pB112:pB112;pB112<pB112=pB112>pB112?pB112@pB112ApB112BpB112CpB112DpB112EpB112FpB112GpB112HpB112IpB112JpB112KpB112LpB112MpB112NpB112OpB112PpB112QpB112RpB112SpB112TpB112UpB112VpB112WpB112XpB112YpB112ZpB112[pB112\pB112]pB112^pB112_pB112`pB112apB112bpB112cpB112dpB112epB112fpB112gpB112hpB112ipB112jpB112kpB112lpB112mpB112npB112opB112ppB112qpB112rpB112spB112tpB112upB112vpB112wpB112xpB112ypB112zpB112{pB112|pB112}pB112~pB1130pB1131pB1132pB1133pB1134pB1135pB1136pB1137pB1138pB1139pB113:pB113;pB113<pB113=pB113>pB113?pB113@pB113ApB113BpB113CpB113DpB113EpB113FpB113GpB113HpB113IpB113JpB113KpB113LpB113MpB113NpB113OpB113PpB113QpB113RpB113SpB113TpB113UpB113VpB113WpB113XpB113YpB113ZpB113[pB113\pB113]pB113^pB113_pB113`pB113apB113bpB113cpB113dpB113epB113fpB113gpB113hpB113ipB113jpB113kpB113lpB113mpB113npB113opB113ppB113qpB113rpB113spB113tpB113upB113vpB113wpB113xpB113ypB113zpB113{pB113|pB113}pB113~pB1140pB1141pB1142pB1143pB1144pB1145pB1146pB1147pB1148pB1149pB114:pB114;pB114<pB114=pB114>pB114?pB114@pB114ApB114BpB114CpB114DpB114EpB114FpB114GpB114HpB114IpB114JpB114KpB114LpB114MpB114NpB114OpB114PpB114QpB114RpB114SpB114TpB114UpB114VpB114WpB114XpB114YpB114ZpB114[pB114\pB114]pB114^pB114_pB114`pB114apB114bpB114cpB114dpB114epB114fpB114gpB114hpB114ipB114jpB114kpB114lpB114mpB114npB114opB114ppB114qpB114rpB114spB114tpB114upB114vpB114wpB114xpB114ypB114zpB114{pB114|pB114}pB114~pB1150pB1151pB1152pB1153pB1154pB1155pB1156pB1157pB1158pB1159pB115:pB115;pB115<pB115=pB115>pB115?pB115@pB115ApB115BpB115CpB115DpB115EpB115FpB115GpB115HpB115IpB115JpB115KpB115LpB115MpB115NpB115OpB115PpB115QpB115RpB115SpB115TpB115UpB115VpB115WpB115XpB115YpB115ZpB115[pB115\pB115]pB115^pB115_pB115`pB115apB115bpB115cpB115df0f1Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q1OQ1AQ1CO1O2S3JQ1AQ1CO1O2S3KQ1AQ1CO1O2S3LQ1AQ1CO1O2S3MQ1AQ1CO1O2S3NQ1AQ1CO1O2S3OQ1AQ1CO1O2S3PQ1AQ1CO1O2S3QQ1AQ1CO1O2S3RQ1AQ1CO1O2S3SQ1AQ1CO1O2S3TQ1AQ1CO1O2S3UQ1AQ1CO1O2S3VQ1AQ1CO1O2S3WQ1AQ1CO1O2S3XQ1AQ1CO1O2S3YQ1AQ1CO1O2S3ZQ1AQ1CO1O2S3[Q1AQ1CO1O2S3\Q1AQ1CO1O2S3]Q1AQ1CO1O2S3^Q1AQ1CO1O2S3_Q1AQ1CO1O2S3`Q1AQ1CO1O2S3aQ1AQ1CO1O2S3bQ1AQ1CO1O2S3cQ1AQ1CO1O2S3dQ1AQ1CO1O2S3eO1f1Q3dO1f1Q3cO1f1Q3bO1f1Q3aO1f1Q3`O1f1Q3_O1f1Q3^O1f1Q3]O1f1Q3\O1f1Q3[O1f1Q3ZO1f1Q3YO1f1Q3XO1f1Q3WO1f1Q3VO1f1Q3UO1f1Q3TO1f1Q3SO1f1Q3RO1f1Q3QO1f1Q3PO1f1Q3OO1f1Q3NO1f1Q3MO1f1Q3LO1f1Q3KO1f1Q3JO1f1Q1OO1Q1Lf1Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q14Q1AQ1CO1O2S3fQ1AQ1CO1O2S3gQ1AQ1CO1O2S3hQ1AQ1CO1O2S3iQ1AQ1CO1O2S3jQ1AQ1CO1O2S3kQ1AQ1CO1O2S3lQ1AQ1CO1O2S3mQ1AQ1CO1O2S3nQ1AQ1CO1O2S3oQ1AQ1CO1O2S3pQ1AQ1CO1O2S3qQ1AQ1CO1O2S3rQ1AQ1CO1O2S3sQ1AQ1CO1O2S3tQ1AQ1CO1O2S3uQ1AQ1CO1O2S3vQ1AQ1CO1O2S3wQ1AQ1CO1O2S3xQ1AQ1CO1O2S3yQ1AQ1CO1O2S3zQ1AQ1CO1O2S3{Q1AQ1CO1O2S3|Q1AQ1CO1O2S3}Q1AQ1CO1O2S3~Q1AQ1CO1O2S40Q1AQ1CO1O2S41Q1AQ1CO1O2S42Q1AQ1CO1O2S43Q1AQ1CO1O2S44Q1AQ1CO1O2S45Q1AQ1CO1O2S46Q1AQ1CO1O2S47Q1AQ1CO1O2S48Q1AQ1CO1O2S49Q1AQ1CO1O2S4:Q1AQ1CO1O2S4;Q1AQ1CO1O2S4<Q1AQ1CO1O2S4=Q1AQ1CO1O2S4>Q1AQ1CO1O2S4?Q1AQ1CO1O2S4@Q1AQ1CO1O2S4AQ1AQ1CO1O2S4BQ1AQ1CO1O2S4CQ1AQ1CO1O2S4DQ1AQ1CO1O2S4EQ1AQ1CO1O2S4FQ1AQ1CO1O2S4GQ1AQ1CO1O2S4HQ1AQ1CO1O2S4IQ1AQ1CO1O2S4JQ1AQ1CO1O2S4KQ1AQ1CO1O2S4LQ1AQ1CO1O2S4MQ1AQ1CO1O2S4NQ1AQ1CO1O2S4OQ1AQ1CO1O2S4PQ1AQ1CO1O2S4QQ1AQ1CO1O2S4RQ1AQ1CO1O2S4SQ1AQ1CO1O2S4TQ1AQ1CO1O2S4UQ1AQ1CO1O2S4VQ1AQ1CO1O2S4WQ1AQ1CO1O2S4XQ1AQ1CO1O2S4YQ1AQ1CO1O2S4ZQ1AQ1CO1O2S4[Q1AQ1CO1O2S4\Q1AQ1CO1O2S4]Q1AQ1CO1O2S4^Q1AQ1CO1O2S4_Q1AQ1CO1O2S4`Q1AQ1CO1O2S4aQ1AQ1CO1O2S4bQ1AQ1CO1O2S4cQ1AQ1CO1O2S4dQ1AQ1CO1O2S4eQ1AQ1CO1O2S4fQ1AQ1CO1O2S4gQ1AQ1CO1O2S4hQ1AQ1CO1O2S4iQ1AQ1CO1O2S4jQ1AQ1CO1O2S4kQ1AQ1CO1O2S4lQ1AQ1CO1O2S4mQ1AQ1CO1O2S4nQ1AQ1CO1O2S4oQ1AQ1CO1O2S4pQ1AQ1CO1O2S4qQ1AQ1CO1O2S4rQ1AQ1CO1O2S4sQ1AQ1CO1O2S4tQ1AQ1CO1O2S4uQ1AQ1CO1O2S4vQ1AQ1CO1O2S4wQ1AQ1CO1O2S4xQ1AQ1CO1O2S4yQ1AQ1CO1O2S4zQ1AQ1CO1O2S4{Q1AQ1CO1O2S4|Q1AQ1CO1O2S4}Q1AQ1CO1O2S4~Q1AQ1CO1O2S50Q1AQ1CO1O2S51Q1AQ1CO1O2S52Q1AQ1CO1O2S53Q1AQ1CO1O2S54Q1AQ1CO1O2S55Q1AQ1CO1O2S56Q1AQ1CO1O2S57Q1AQ1CO1O2S58Q1AQ1CO1O2S59Q1AQ1CO1O2S5:Q1AQ1CO1O2S5;Q1AQ1CO1O2S5<Q1AQ1CO1O2S5=Q1AQ1CO1O2S5>Q1AQ1CO1O2S5?Q1AQ1CO1O2S5@Q1AQ1CO1O2S5AQ1AQ1CO1O2S5BQ1AQ1CO1O2S5CQ1AQ1CO1O2S5DQ1AQ1CO1O2S5EQ1AQ1CO1O2S5FQ1AQ1CO1O2S5GQ1AQ1CO1O2S5HQ1AQ1CO1O2S5IQ1AQ1CO1O2S5JQ1AQ1CO1O2S5KQ1AQ1CO1O2S5LQ1AQ1CO1O2S5MQ1AQ1CO1O2S5NQ1AQ1CO1O2S5OQ1AQ1CO1O2S5PQ1AQ1CO1O2S5QQ1AQ1CO1O2S5RQ1AQ1CO1O2S5SQ1AQ1CO1O2S5TQ1AQ1CO1O2S5UQ1AQ1CO1O2S5VQ1AQ1CO1O2S5WQ1AQ1CO1O2S5XQ1AQ1CO1O2S5YQ1AQ1CO1O2S5ZQ1AQ1CO1O2S5[Q1AQ1CO1O2S5\Q1AQ1CO1O2S5]Q1AQ1CO1O2S5^Q1AQ1CO1O2S5_Q1AQ1CO1O2S5`Q1AQ1CO1O2S5aQ1AQ1CO1O2S5bQ1AQ1CO1O2S5cQ1AQ1CO1O2S5dQ1AQ1CO1O2S5eQ1AQ1CO1O2S5fQ1AQ1CO1O2S5gQ1AQ1CO1O2S5hQ1AQ1CO1O2S5iQ1AQ1CO1O2S5jQ1AQ1CO1O2S5kQ1AQ1CO1O2S5lQ1AQ1CO1O2S5mQ1AQ1CO1O2S5nQ1AQ1CO1O2S5oQ1AQ1CO1O2S5pQ1AQ1CO1O2S5qQ1AQ1CO1O2S5rQ1AQ1CO1O2S5sQ1AQ1CO1O2S5tQ1AQ1CO1O2S5uQ1AQ1CO1O2S5vQ1AQ1CO1O2S5wQ1AQ1CO1O2S5xQ1AQ1CO1O2S5yQ1AQ1CO1O2S5zQ1AQ1CO1O2S5{Q1AQ1CO1O2S5|Q1AQ1CO1O2S5}Q1AQ1CO1O2S5~Q1AQ1CO1O2S60Q1AQ1CO1O2S61Q1AQ1CO1O2S62Q1AQ1CO1O2S63Q1AQ1CO1O2S64Q1AQ1CO1O2S65Q1AQ1CO1O2S66Q1AQ1CO1O2S67Q1AQ1CO1O2S68Q1AQ1CO1O2S69Q1AQ1CO1O2S6:Q1AQ1CO1O2S6;Q1AQ1CO1O2S6<Q1AQ1CO1O2S6=Q1AQ1CO1O2S6>Q1AQ1CO1O2S6?Q1AQ1CO1O2S6@Q1AQ1CO1O2S6AQ1AQ1CO1O2S6BQ1AQ1CO1O2S6CQ1AQ1CO1O2S6DQ1AQ1CO1O2S6EQ1AQ1CO1O2S6FQ1AQ1CO1O2S6GQ1AQ1CO1O2S6HQ1AQ1CO1O2S6IQ1AQ1CO1O2S6JQ1AQ1CO1O2S6KQ1AQ1CO1O2S6LQ1AQ1CO1O2S6MQ1AQ1CO1O2S6NQ1AQ1CO1O2S6OQ1AQ1CO1O2S6PQ1AQ1CO1O2S6QQ1AQ1CO1O2S6RQ1AQ1CO1O2S6SQ1AQ1CO1O2S6TQ1AQ1CO1O2S6UQ1AQ1CO1O2S6VQ1AQ1CO1O2S6WQ1AQ1CO1O2S6XQ1AQ1CO1O2S6YQ1AQ1CO1O2S6ZQ1AQ1CO1O2S6[Q1AQ1CO1O2S6\Q1AQ1CO1O2S6]Q1AQ1CO1O2S6^Q1AQ1CO1O2S6_Q1AQ1CO1O2S6`Q1AQ1CO1O2S6aQ1AQ1CO1O2S6bQ1AQ1CO1O2S6cQ1AQ1CO1O2S6dQ1AQ1CO1O2S6eQ1AQ1CO1O2S6fQ1AQ1CO1O2S6gQ1AQ1CO1O2S6hQ1AQ1CO1O2S6iQ1AQ1CO1O2S6jQ1AQ1CO1O2S6kQ1AQ1CO1O2S6lQ1AQ1CO1O2S6mQ1AQ1CO1O2S6nQ1AQ1CO1O2S6oQ1AQ1CO1O2S6pQ1AQ1CO1O2S6qQ1AQ1CO1O2S6rQ1AQ1CO1O2S6sQ1AQ1CO1O2S6tQ1AQ1CO1O2S6uQ1AQ1CO1O2S6vQ1AQ1CO1O2S6wO1f1Q6vO1f1Q6uO1f1Q6tO1f1Q6sO1f1Q6rO1f1Q6qO1f1Q6pO1f1Q6oO1f1Q6nO1f1Q6mO1f1Q6lO1f1Q6kO1f1Q6jO1f1Q6iO1f1Q6hO1f1Q6gO1f1Q6fO1f1Q6eO1f1Q6dO1f1Q6cO1f1Q6bO1f1Q6aO1f1Q6`O1f1Q6_O1f1Q6^O1f1Q6]O1f1Q6\O1f1Q6[O1f1Q6ZO1f1Q6YO1f1Q6XO1f1Q6WO1f1Q6VO1f1Q6UO1f1Q6TO1f1Q6SO1f1Q6RO1f1Q6QO1f1Q6PO1f1Q6OO1f1Q6NO1f1Q6MO1f1Q6LO1f1Q6KO1f1Q6JO1f1Q6IO1f1Q6HO1f1Q6GO1f1Q6FO1f1Q6EO1f1Q6DO1f1Q6CO1f1Q6BO1f1Q6AO1f1Q6@O1f1Q6?O1f1Q6>O1f1Q6=O1f1Q6<O1f1Q6;O1f1Q6:O1f1Q69O1f1Q68O1f1Q67O1f1Q66O1f1Q65O1f1Q64O1f1Q63O1f1Q62O1f1Q61O1f1Q60O1f1Q5~O1f1Q5}O1f1Q5|O1f1Q5{O1f1Q5zO1f1Q5yO1f1Q5xO1f1Q5wO1f1Q5vO1f1Q5uO1f1Q5tO1f1Q5sO1f1Q5rO1f1Q5qO1f1Q5pO1f1Q5oO1f1Q5nO1f1Q5mO1f1Q5lO1f1Q5kO1f1Q5jO1f1Q5iO1f1Q5hO1f1Q5gO1f1Q5fO1f1Q5eO1f1Q5dO1f1Q5cO1f1Q5bO1f1Q5aO1f1Q5`O1f1Q5_O1f1Q5^O1f1Q5]O1f1Q5\O1f1Q5[O1f1Q5ZO1f1Q5YO1f1Q5XO1f1Q5WO1f1Q5VO1f1Q5UO1f1Q5TO1f1Q5SO1f1Q5RO1f1Q5QO1f1Q5PO1f1Q5OO1f1Q5NO1f1Q5MO1f1Q5LO1f1Q5KO1f1Q5JO1f1Q5IO1f1Q5HO1f1Q5GO1f1Q5FO1f1Q5EO1f1Q5DO1f1Q5CO1f1Q5BO1f1Q5AO1f1Q5@O1f1Q5?O1f1Q5>O1f1Q5=O1f1Q5<O1f1Q5;O1f1Q5:O1f1Q59O1f1Q58O1f1Q57O1f1Q56O1f1Q55O1f1Q54O1f1Q53O1f1Q52O1f1Q51O1f1Q50O1f1Q4~O1f1Q4}O1f1Q4|O1f1Q4{O1f1Q4zO1f1Q4yO1f1Q4xO1f1Q4wO1f1Q4vO1f1Q4uO1f1Q4tO1f1Q4sO1f1Q4rO1f1Q4qO1f1Q4pO1f1Q4oO1f1Q4nO1f1Q4mO1f1Q4lO1f1Q4kO1f1Q4jO1f1Q4iO1f1Q4hO1f1Q4gO1f1Q4fO1f1Q4eO1f1Q4dO1f1Q4cO1f1Q4bO1f1Q4aO1f1Q4`O1f1Q4_O1f1Q4^O1f1Q4]O1f1Q4\O1f1Q4[O1f1Q4ZO1f1Q4YO1f1Q4XO1f1Q4WO1f1Q4VO1f1Q4UO1f1Q4TO1f1Q4SO1f1Q4RO1f1Q4QO1f1Q4PO1f1Q4OO1f1Q4NO1f1Q4MO1f1Q4LO1f1Q4KO1f1Q4JO1f1Q4IO1f1Q4HO1f1Q4GO1f1Q4FO1f1Q4EO1f1Q4DO1f1Q4CO1f1Q4BO1f1Q4AO1f1Q4@O1f1Q4?O1f1Q4>O1f1Q4=O1f1Q4<O1f1Q4;O1f1Q4:O1f1Q49O1f1Q48O1f1Q47O1f1Q46O1f1Q45O1f1Q44O1f1Q43O1f1Q42O1f1Q41O1f1Q40O1f1Q3~O1f1Q3}O1f1Q3|O1f1Q3{O1f1Q3zO1f1Q3yO1f1Q3xO1f1Q3wO1f1Q3vO1f1Q3uO1f1Q3tO1f1Q3sO1f1Q3rO1f1Q3qO1f1Q3pO1f1Q3oO1f1Q3nO1f1Q3mO1f1Q3lO1f1Q3kO1f1Q3jO1f1Q3iO1f1Q3hO1f1Q3gO1f1Q3fO1f1Q14O1p$4Ni5e7__arithpB215eQ1?Q10Q12Q12f0Q14O1Q12f0Q3fO1Q12f0Q3gO1Q12f0Q3hO1Q12f0Q3iO1Q12f0Q3jO1Q12f0Q3kO1Q12f0Q3lO1Q12f0Q3mO1Q12f0Q3nO1Q12f0Q3oO1Q12f0Q3pO1Q12f0Q3qO1Q12f0Q3rO1Q12f0Q3sO1Q12f0Q3tO1Q12f0Q3uO1Q12f0Q3vO1Q12f0Q3wO1Q12f0Q3xO1Q12f0Q3yO1Q12f0Q3zO1Q12f0Q3{O1Q12f0Q3|O1Q12f0Q3}O1Q12f0Q3~O1Q12f0Q40O1Q12f0Q41O1Q12f0Q42O1Q12f0Q43O1Q12f0Q44O1Q12f0Q45O1Q12f0Q46O1Q12f0Q47O1Q12f0Q48O1Q12f0Q49O1Q12f0Q4:O1Q12f0Q4;O1Q12f0Q4<O1Q12f0Q4=O1Q12f0Q4>O1Q12f0Q4?O1Q12f0Q4@O1Q12f0Q4AO1Q12f0Q4BO1Q12f0Q4CO1Q12f0Q4DO1Q12f0Q4EO1Q12f0Q4FO1Q12f0Q4GO1Q12f0Q4HO1Q12f0Q4IO1Q12f0Q4JO1Q12f0Q4KO1Q12f0Q4LO1Q12f0Q4MO1Q12f0Q4NO1Q12f0Q4OO1Q12f0Q4PO1Q12f0Q4QO1Q12f0Q4RO1Q12f0Q4SO1Q12f0Q4TO1Q12f0Q4UO1Q12f0Q4VO1Q12f0Q4WO1Q12f0Q4XO1Q12f0Q4YO1Q12f0Q4ZO1Q12f0Q4[O1Q12f0Q4\O1Q12f0Q4]O1Q12f0Q4^O1Q12f0Q4_O1Q12f0Q4`O1Q12f0Q4aO1Q12f0Q4bO1Q12f0Q4cO1Q12f0Q4dO1Q12f0Q4eO1Q12f0Q4fO1Q12f0Q4gO1Q12f0Q4hO1Q12f0Q4iO1Q12f0Q4jO1Q12f0Q4kO1Q12f0Q4lO1Q12f0Q4mO1Q12f0Q4nO1Q12f0Q4oO1Q12f0Q4pO1Q12f0Q4qO1Q12f0Q4rO1Q12f0Q4sO1Q12f0Q4tO1Q12f0Q4uO1Q12f0Q4vO1Q12f0Q4wO1Q12f0Q4xO1Q12f0Q4yO1Q12f0Q4zO1Q12f0Q4{O1Q12f0Q4|O1Q12f0Q4}O1Q12f0Q4~O1Q12f0Q50O1Q12f0Q51O1Q12f0Q52O1Q12f0Q53O1Q12f0Q54O1Q12f0Q55O1Q12f0Q56O1Q12f0Q57O1Q12f0Q58O1Q12f0Q59O1Q12f0Q5:O1Q12f0Q5;O1Q12f0Q5<O1Q12f0Q5=O1Q12f0Q5>O1Q12f0Q5?O1Q12f0Q5@O1Q12f0Q5AO1Q12f0Q5BO1Q12f0Q5CO1Q12f0Q5DO1Q12f0Q5EO1Q12f0Q5FO1Q12f0Q5GO1Q12f0Q5HO1Q12f0Q5IO1Q12f0Q5JO1Q12f0Q5KO1Q12f0Q5LO1Q12f0Q5MO1Q12f0Q5NO1Q12f0Q5OO1Q12f0Q5PO1Q12f0Q5QO1Q12f0Q5RO1Q12f0Q5SO1Q12f0Q5TO1Q12f0Q5UO1Q12f0Q5VO1Q12f0Q5WO1Q12f0Q5XO1Q12f0Q5YO1Q12f0Q5ZO1Q12f0Q5[O1Q12f0Q5\O1Q12f0Q5]O1Q12f0Q5^O1Q12f0Q5_O1Q12f0Q5`O1Q12f0Q5aO1Q12f0Q5bO1Q12f0Q5cO1Q12f0Q5dO1Q12f0Q5eO1Q12f0Q5fO1Q12f0Q5gO1Q12f0Q5hO1Q12f0Q5iO1Q12f0Q5jO1Q12f0Q5kO1Q12f0Q5lO1Q12f0Q5mO1Q12f0Q5nO1Q12f0Q5oO1Q12f0Q5pO1Q12f0Q5qO1Q12f0Q5rO1Q12f0Q5sO1Q12f0Q5tO1Q12f0Q5uO1Q12f0Q5vO1Q12f0Q5wO1Q12f0Q5xO1Q12f0Q5yO1Q12f0Q5zO1Q12f0Q5{O1Q12f0Q5|O1Q12f0Q5}O1Q12f0Q5~O1Q12f0Q60O1Q12f0Q61O1Q12f0Q62O1Q12f0Q63O1Q12f0Q64O1Q12f0Q65O1Q12f0Q66O1Q12f0Q67O1Q12f0Q68O1Q12f0Q69O1Q12f0Q6:O1Q12f0Q6;O1Q12f0Q6<O1Q12f0Q6=O1Q12f0Q6>O1Q12f0Q6?O1Q12f0Q6@O1Q12f0Q6AO1Q12f0Q6BO1Q12f0Q6CO1Q12f0Q6DO1Q12f0Q6EO1Q12f0Q6FO1Q12f0Q6GO1Q12f0Q6HO1Q12f0Q6IO1Q12f0Q6JO1Q12f0Q6KO1Q12f0Q6LO1Q12f0Q6MO1Q12f0Q6NO1Q12f0Q6OO1Q12f0Q6PO1Q12f0Q6QO1Q12f0Q6RO1Q12f0Q6SO1Q12f0Q6TO1Q12f0Q6UO1Q12f0Q6VO1Q12f0Q6WO1Q12f0Q6XO1Q12f0Q6YO1Q12f0Q6ZO1Q12f0Q6[O1Q12f0Q6\O1Q12f0Q6]O1Q12f0Q6^O1Q12f0Q6_O1Q12f0Q6`O1Q12f0Q6aO1Q12f0Q6bO1Q12f0Q6cO1Q12f0Q6dO1Q12f0Q6eO1Q12f0Q6fO1Q12f0Q6gO1Q12f0Q6hO1Q12f0Q6iO1Q12f0Q6jO1Q12f0Q6kO1Q12f0Q6lO1Q12f0Q6mO1Q12f0Q6nO1Q12f0Q6oO1Q12f0Q6pO1Q12f0Q6qO1Q12f0Q6rO1Q12f0Q6sO1Q12f0Q6tO1Q12f0Q6uO1Q12f0Q6vO1Q12f0Q6wO1Q14O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2S6xQ12Q12f0Q1KO1S6yQ14O2Q12f0Q1OO1Q12f0Q3JO1Q12f0Q3KO1Q12f0Q3LO1Q12f0Q3MO1Q12f0Q3NO1Q12f0Q3OO1Q12f0Q3PO1Q12f0Q3QO1Q12f0Q3RO1Q12f0Q3SO1Q12f0Q3TO1Q12f0Q3UO1Q12f0Q3VO1Q12f0Q3WO1Q12f0Q3XO1Q12f0Q3YO1Q12f0Q3ZO1Q12f0Q3[O1Q12f0Q3\O1Q12f0Q3]O1Q12f0Q3^O1Q12f0Q3_O1Q12f0Q3`O1Q12f0Q3aO1Q12f0Q3bO1Q12f0Q3cO1Q12f0Q3dO1Q12f0Q3eO1Q14O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2S6zO2O2Q12Q12Q6xQ6yO2Q6zO2O3eQ1?Q10Q12Q19Q12Q13f0Q1KQ15Q16O1O3Q13f0Q1OQ17O3S6{O2O2Q12Q12Q19Q6yO2Q6{O2O3eQ1>g00EHS6|f0Q1;Q15Q16O1Q17O4O6Q13f0Q14Q1<Q18Q1=O2O3Q6|f0Q14Q18Q1=O4O6i5f1fpB015fo").
Qed.

(** the family kraft bounds (unmasked totals; liveness only shrinks) *)
Lemma zho_kraft_CL2_bound : forall s,
  zho_kraft s TK_L (zho_CL2 (ts_trees s TK_L)) <= 2 ^ 15.
Proof.
  intro s. unfold zho_kraft.
  change (Z.to_nat (sd_elems TK_L)) with 286%nat.
  pose proof (zho_dom_range (ts_trees s TK_L)) as Hdr.
  pose proof (zho_sec_range (ts_trees s TK_L)) as Hsr.
  pose proof (zho_sec_ne_dom (ts_trees s TK_L)) as Hnd.
  eapply Z.le_trans.
  { apply (zho_wsum_le_pt
             (fun n => (if zho_live s TK_L n then 1 else 0)
                       * 2 ^ (15 - zho_CL2 (ts_trees s TK_L) n))
             (fun n => 2 ^ (15 - zho_CL2 (ts_trees s TK_L) n)) 0 286).
    intros n _.
    pose proof (Z.pow_nonneg 2 (15 - zho_CL2 (ts_trees s TK_L) n)
                  ltac:(lia)).
    destruct (zho_live s TK_L n); lia. }
  rewrite (zho_wsum_split3
             (fun n => 2 ^ (15 - zho_CL2 (ts_trees s TK_L) n))).
  (* literals: 9 bits -> 64 each *)
  rewrite (wsum_ext (fun n => 2 ^ (15 - zho_CL2 (ts_trees s TK_L) n))
             (fun _ => 64) 0 256).
  2:{ intros p Hp. change (Z.of_nat 256) with 256 in Hp.
      unfold zho_CL2.
      replace (Z.eqb p (zho_dom (ts_trees s TK_L))) with false
        by (symmetry; apply Z.eqb_neq; lia).
      replace (Z.eqb p (zho_sec (ts_trees s TK_L))) with false
        by (symmetry; apply Z.eqb_neq; lia).
      replace (Z.eqb p 256) with false
        by (symmetry; apply Z.eqb_neq; lia).
      replace (Z.ltb p 256) with true
        by (symmetry; apply Z.ltb_lt; lia).
      reflexivity. }
  rewrite (wsum_ext (fun _ : Z => 64) (fun _ : Z => 64 * 1) 0 256)
    by (intros; ring).
  rewrite (zho_wsum_scale 64 (fun _ => 1) 0 256).
  rewrite wsum_const1.
  (* EOB: 4 bits -> 2048 *)
  unfold zho_CL2 at 1.
  replace (Z.eqb 256 (zho_dom (ts_trees s TK_L))) with false
    by (symmetry; apply Z.eqb_neq; lia).
  replace (Z.eqb 256 (zho_sec (ts_trees s TK_L))) with false
    by (symmetry; apply Z.eqb_neq; lia).
  rewrite Z.eqb_refl.
  (* match codes: 32 + dom bonus 8160 + sec bonus 4064 *)
  rewrite (wsum_ext (fun n => 2 ^ (15 - zho_CL2 (ts_trees s TK_L) n))
             (fun n => 32
                       + ((if Z.eqb (zho_dom (ts_trees s TK_L)) n
                           then 1 else 0) * 8160
                          + (if Z.eqb (zho_sec (ts_trees s TK_L)) n
                             then 1 else 0) * 4064))
             257 29).
  2:{ intros p Hp.
      change (Z.of_nat 29) with 29 in Hp.
      unfold zho_CL2.
      destruct (Z.eqb_spec p (zho_dom (ts_trees s TK_L))) as [E1|Hne1];
        destruct (Z.eqb_spec (zho_dom (ts_trees s TK_L)) p) as [E2|Hne2];
        try (exfalso; congruence).
      - (* p = dom *)
        replace (Z.eqb p (zho_sec (ts_trees s TK_L))) with false
          by (symmetry; apply Z.eqb_neq; lia).
        destruct (Z.eqb_spec (zho_sec (ts_trees s TK_L)) p) as [E3|Hne3];
          [exfalso; lia | reflexivity].
      - destruct (Z.eqb_spec p (zho_sec (ts_trees s TK_L))) as [E3|Hne3];
          destruct (Z.eqb_spec (zho_sec (ts_trees s TK_L)) p) as [E4|Hne4];
          try (exfalso; congruence).
        + (* p = sec *) reflexivity.
        + replace (Z.eqb p 256) with false
            by (symmetry; apply Z.eqb_neq; lia).
          replace (Z.ltb p 256) with false
            by (symmetry; apply Z.ltb_ge; lia).
          reflexivity. }
  rewrite (wsum_plus (fun _ : Z => 32)
             (fun n => (if Z.eqb (zho_dom (ts_trees s TK_L)) n
                        then 1 else 0) * 8160
                       + (if Z.eqb (zho_sec (ts_trees s TK_L)) n
                          then 1 else 0) * 4064) 257 29).
  rewrite (wsum_plus
             (fun n => (if Z.eqb (zho_dom (ts_trees s TK_L)) n
                        then 1 else 0) * 8160)
             (fun n => (if Z.eqb (zho_sec (ts_trees s TK_L)) n
                        then 1 else 0) * 4064) 257 29).
  rewrite (wsum_delta (fun _ => 8160) (zho_dom (ts_trees s TK_L)) 257 29)
    by (change (Z.of_nat 29) with 29; lia).
  rewrite (wsum_delta (fun _ => 4064) (zho_sec (ts_trees s TK_L)) 257 29)
    by (change (Z.of_nat 29) with 29; lia).
  rewrite (wsum_ext (fun _ : Z => 32) (fun _ : Z => 32 * 1) 257 29)
    by (intros; ring).
  rewrite (zho_wsum_scale 32 (fun _ => 1) 257 29).
  rewrite wsum_const1.
  change (Z.of_nat 29) with 29. change (Z.of_nat 256) with 256. lia.
Qed.

Lemma zho_kraft_CD2_bound : forall s',
  zho_kraft s' TK_D zho_CD2 <= 2 ^ 15.
Proof.
  intro s'. unfold zho_kraft.
  change (Z.to_nat (sd_elems TK_D)) with 30%nat.
  eapply Z.le_trans.
  { apply (zho_wsum_le_pt
             (fun n => (if zho_live s' TK_D n then 1 else 0)
                       * 2 ^ (15 - zho_CD2 n))
             (fun _ => 1024) 0 30).
    intros n _. unfold zho_CD2.
    destruct (zho_live s' TK_D n); cbn; lia. }
  rewrite (wsum_ext (fun _ : Z => 1024) (fun _ : Z => 1024 * 1) 0 30)
    by (intros; ring).
  rewrite (zho_wsum_scale 1024 (fun _ => 1) 0 30).
  rewrite wsum_const1. cbn. lia.
Qed.

(** ** THE RESULT: the dynamic counter fits the budget. *)

Lemma zq_dead : forall ts toks,
  cEnc toks ->
  (forall b, b < 0 \/ 15 < b -> ts_blcount ts b = 0) ->
  FreqInv toks ts ->
  256 <= ts_maxcode (build_tree TK_L ts) TK_L
  /\ (0 <= ts_maxcode (build_tree TK_L ts) TK_L + 1 < 0 + Z.of_nat 286 ->
      count_L (ts_maxcode (build_tree TK_L ts) TK_L + 1) toks = 0)
  /\ (0 <= ts_maxcode (build_tree TK_D (build_tree TK_L ts)) TK_D + 1
        < 0 + Z.of_nat 30 ->
      count_D (ts_maxcode (build_tree TK_D (build_tree TK_L ts)) TK_D + 1)
        toks = 0).
Proof.
  intros ts toks Henc Hbl HFI.
  assert (HFL := proj1 HFI). assert (HFD := proj2 HFI).
  unfold END_BLOCK in HFL.
  (* --- entry frequency facts --- *)
  assert (Hc256 : count_L 256 toks = 0) by (apply zho_count256; exact Henc).
  assert (HfL256 : t_freq (ts_trees ts TK_L) 256 = 1).
  { rewrite (HFL 256) by (unfold L_CODES; lia).
    rewrite Z.eqb_refl, Hc256. reflexivity. }
  assert (HfLc : forall i, 0 <= i < 286 -> i <> 256 ->
                 t_freq (ts_trees ts TK_L) i = count_L i toks).
  { intros i Hi Hne. rewrite (HFL i) by (unfold L_CODES; lia).
    replace (Z.eqb i 256) with false
      by (symmetry; apply Z.eqb_neq; exact Hne). lia. }
  assert (HfDc : forall i, 0 <= i < 30 ->
                 t_freq (ts_trees ts TK_D) i = count_D i toks).
  { intros i Hi. apply HFD. unfold D_CODES. lia. }
  (* --- built-tree shapes and frames --- *)
  assert (HelL : 3 <= sd_elems TK_L <= 286)
    by (change (sd_elems TK_L) with 286; lia).
  assert (HML : 1 <= sd_max_length TK_L <= 15)
    by (change (sd_max_length TK_L) with 15; lia).
  assert (HKL : 4 * (sd_elems TK_L - 1) < 2 ^ sd_max_length TK_L)
    by (change (sd_elems TK_L) with 286;
        change (sd_max_length TK_L) with 15; lia).
  destruct (build_tree_shape TK_L ts HelL HML HKL Hbl)
    as (HmcL & HlenL15 & HblBL & HmaxL).
  change (sd_elems TK_L) with 286 in HmcL, HlenL15, HmaxL.
  change (sd_max_length TK_L) with 15 in HlenL15.
  assert (HelD : 3 <= sd_elems TK_D <= 286)
    by (change (sd_elems TK_D) with 30; lia).
  assert (HMD : 1 <= sd_max_length TK_D <= 15)
    by (change (sd_max_length TK_D) with 15; lia).
  assert (HKD : 4 * (sd_elems TK_D - 1) < 2 ^ sd_max_length TK_D)
    by (change (sd_elems TK_D) with 30;
        change (sd_max_length TK_D) with 15; lia).
  destruct (build_tree_shape TK_D (build_tree TK_L ts) HelD HMD HKD HblBL)
    as (HmcD & _ & HblBD & HmaxD).
  change (sd_elems TK_D) with 30 in HmcD, HmaxD.
  assert (NEQ_D_L : TK_D <> TK_L) by (intro E; discriminate E).
  assert (EtD : ts_trees (build_tree TK_L ts) TK_D = ts_trees ts TK_D)
    by (apply build_tree_tree_other; exact NEQ_D_L).
  rewrite EtD in HmaxD.
  (* --- guard indices are dead --- *)
  assert (H256mc : 256 <= ts_maxcode (build_tree TK_L ts) TK_L).
  { apply HmaxL; [lia|]. rewrite HfL256. lia. }
  assert (HdeadL : forall fr : Z -> Z,
            (forall i, 0 <= i < 286 -> i <> 256 ->
               fr i = count_L i toks) ->
            0 <= ts_maxcode (build_tree TK_L ts) TK_L + 1 < 0 + Z.of_nat 286 ->
            fr (ts_maxcode (build_tree TK_L ts) TK_L + 1) = 0).
  { intros fr Hfr Hg. change (Z.of_nat 286) with 286 in Hg.
    rewrite (Hfr (ts_maxcode (build_tree TK_L ts) TK_L + 1)
               ltac:(lia) ltac:(lia)).
    destruct (Z.eqb_spec (count_L (ts_maxcode (build_tree TK_L ts) TK_L + 1)
                            toks) 0) as [E|Hne]; [exact E|].
    exfalso.
    assert (Hle : ts_maxcode (build_tree TK_L ts) TK_L + 1
                  <= ts_maxcode (build_tree TK_L ts) TK_L).
    { apply HmaxL; [lia|].
      rewrite (HfLc (ts_maxcode (build_tree TK_L ts) TK_L + 1)
                 ltac:(lia) ltac:(lia)). exact Hne. }
    lia. }
  assert (HdeadD : 0 <= ts_maxcode (build_tree TK_D (build_tree TK_L ts)) TK_D
                        + 1 < 0 + Z.of_nat 30 ->
            count_D (ts_maxcode (build_tree TK_D (build_tree TK_L ts)) TK_D
                     + 1) toks = 0).
  { intros Hg. change (Z.of_nat 30) with 30 in Hg.
    destruct (Z.eqb_spec (count_D (ts_maxcode
                (build_tree TK_D (build_tree TK_L ts)) TK_D + 1) toks) 0)
      as [E|Hne]; [exact E|].
    exfalso.
    assert (Hle : ts_maxcode (build_tree TK_D (build_tree TK_L ts)) TK_D + 1
                  <= ts_maxcode (build_tree TK_D (build_tree TK_L ts)) TK_D).
    { apply HmaxD; [lia|].
      rewrite (HfDc (ts_maxcode (build_tree TK_D (build_tree TK_L ts)) TK_D
                       + 1) ltac:(lia)). exact Hne. }
    lia. }
  refine (conj H256mc (conj _ HdeadD)).
  intros Hg.
  exact (HdeadL (fun i => count_L i toks) (fun i Hi Hne => eq_refl) Hg).
Qed.

Lemma zq_mainL : forall ts toks slen,
  cEnc toks ->
  Z.of_nat (length toks) <= 16383 ->
  toks_ext toks = slen ->
  32506 < slen ->
  (forall b, b < 0 \/ 15 < b -> ts_blcount ts b = 0) ->
  FreqInv toks ts ->
  wsum (fun n => t_freq (ts_trees ts TK_L) n
        * t_len (ts_trees (build_tree TK_L ts) TK_L) n) 0 286
  <= wsum (fun n => t_freq (ts_trees ts TK_L) n
           * zho_CL2 (ts_trees ts TK_L) n) 0 286 + 12288.
Proof.
  intros ts toks slen Henc Hlen Hext Hslen Hbl HFI.
  assert (HFL := proj1 HFI). assert (HFD := proj2 HFI).
  unfold END_BLOCK in HFL.
  (* --- entry frequency facts --- *)
  assert (Hc256 : count_L 256 toks = 0) by (apply zho_count256; exact Henc).
  assert (HfL256 : t_freq (ts_trees ts TK_L) 256 = 1).
  { rewrite (HFL 256) by (unfold L_CODES; lia).
    rewrite Z.eqb_refl, Hc256. reflexivity. }
  assert (HfLc : forall i, 0 <= i < 286 -> i <> 256 ->
                 t_freq (ts_trees ts TK_L) i = count_L i toks).
  { intros i Hi Hne. rewrite (HFL i) by (unfold L_CODES; lia).
    replace (Z.eqb i 256) with false
      by (symmetry; apply Z.eqb_neq; exact Hne). lia. }
  assert (HfDc : forall i, 0 <= i < 30 ->
                 t_freq (ts_trees ts TK_D) i = count_D i toks).
  { intros i Hi. apply HFD. unfold D_CODES. lia. }
  (* --- built-tree shapes and frames --- *)
  assert (HelL : 3 <= sd_elems TK_L <= 286)
    by (change (sd_elems TK_L) with 286; lia).
  assert (HML : 1 <= sd_max_length TK_L <= 15)
    by (change (sd_max_length TK_L) with 15; lia).
  assert (HKL : 4 * (sd_elems TK_L - 1) < 2 ^ sd_max_length TK_L)
    by (change (sd_elems TK_L) with 286;
        change (sd_max_length TK_L) with 15; lia).
  destruct (build_tree_shape TK_L ts HelL HML HKL Hbl)
    as (HmcL & HlenL15 & HblBL & HmaxL).
  change (sd_elems TK_L) with 286 in HmcL, HlenL15, HmaxL.
  change (sd_max_length TK_L) with 15 in HlenL15.
  assert (HelD : 3 <= sd_elems TK_D <= 286)
    by (change (sd_elems TK_D) with 30; lia).
  assert (HMD : 1 <= sd_max_length TK_D <= 15)
    by (change (sd_max_length TK_D) with 15; lia).
  assert (HKD : 4 * (sd_elems TK_D - 1) < 2 ^ sd_max_length TK_D)
    by (change (sd_elems TK_D) with 30;
        change (sd_max_length TK_D) with 15; lia).
  destruct (build_tree_shape TK_D (build_tree TK_L ts) HelD HMD HKD HblBL)
    as (HmcD & _ & HblBD & HmaxD).
  change (sd_elems TK_D) with 30 in HmcD, HmaxD.
  assert (NEQ_D_L : TK_D <> TK_L) by (intro E; discriminate E).
  assert (EtD : ts_trees (build_tree TK_L ts) TK_D = ts_trees ts TK_D)
    by (apply build_tree_tree_other; exact NEQ_D_L).
  rewrite EtD in HmaxD.
  (* ================= L side: the main theorem at TK_L ============== *)
  destruct (bt_init (Z.to_nat L_CODES + 2) 0 (sd_elems TK_L)
              (ts_trees ts TK_L) (ts_heap ts) (ts_depth ts) 0 (-1))
    as [[[[t0L hp0L] dep0L] hlen0L] maxc0L] eqn:E0L.
  assert (HfuelL : sd_elems TK_L <= Z.of_nat (Z.to_nat L_CODES + 2)).
  { change (sd_elems TK_L) with 286.
    change (Z.to_nat L_CODES + 2)%nat with 288%nat.
    change (Z.of_nat 288) with 288. lia. }
  assert (HposL : 0 < sd_elems TK_L)
    by (change (sd_elems TK_L) with 286; lia).
  destruct (bt_init_census_call _ _ _ _ _ _ _ _ _ _ E0L HfuelL HposL)
    as [HoutL HfrL].
  assert (Hh0L : 2 <= hlen0L).
  { rewrite (io_total _ _ _ _ _ HoutL). unfold live_total.
    change (Z.to_nat (sd_elems TK_L)) with 286%nat.
    destruct (zho_toks_head toks Henc ltac:(rewrite Hext; lia))
      as (s0 & Hs0ne & Hs0r & Hs0c).
    assert (Hfs0 : t_freq (ts_trees ts TK_L) s0 <> 0)
      by (rewrite (HfLc s0 Hs0r Hs0ne); lia).
    assert (Hmc256 : 256 <= maxc0L).
    { destruct (Z.lt_ge_cases maxc0L 256) as [Hlt|]; [|assumption].
      exfalso.
      pose proof (io_gapz _ _ _ _ _ HoutL 256
                    ltac:(change (sd_elems TK_L) with 286; lia)) as Hg.
      rewrite HfrL, HfL256 in Hg. lia. }
    assert (Hmcs0 : s0 <= maxc0L).
    { destruct (Z.lt_ge_cases maxc0L s0) as [Hlt|]; [|lia].
      exfalso.
      pose proof (io_gapz _ _ _ _ _ HoutL s0
                    ltac:(change (sd_elems TK_L) with 286; lia)) as Hg.
      rewrite HfrL in Hg. exact (Hfs0 Hg). }
    apply (zho_ind_two_ge2 (live_b t0L maxc0L) 0 286 256 s0);
      [ change (Z.of_nat 286) with 286; lia
      | change (Z.of_nat 286) with 286; lia
      | lia
      | apply live_b_true; [lia|rewrite HfrL, HfL256; lia]
      | apply live_b_true; [lia|rewrite HfrL; exact Hfs0] ]. }
  assert (HhubL : hlen0L <= 286).
  { rewrite (io_total _ _ _ _ _ HoutL). unfold live_total.
    change (Z.to_nat (sd_elems TK_L)) with 286%nat.
    eapply Z.le_trans.
    - apply (wsum_le (fun s => ind (live_b t0L maxc0L s)) (fun _ => 1)).
      intros i _. pose proof (ind_0_1 (live_b t0L maxc0L i)). lia.
    - rewrite wsum_const1. change (Z.of_nat 286) with 286. lia. }
  destruct (bt_force2 3%nat (sd_stree TK_L) t0L hp0L dep0L hlen0L maxc0L
              (ts_optlen ts) (ts_statlen ts))
    as [[[[[[t1L hp1L] dep1L] hlen1L] maxc1L] ol1L] sl1L] eqn:E2L.
  assert (Ehl1L : hlen0L = hlen1L).
  { pose proof E2L as E2'.
    cbn [bt_force2] in E2'.
    rewrite (proj2 (Z.leb_le 2 hlen0L) Hh0L) in E2'.
    injection E2' as _ _ _ E _ _ _. exact E. }
  destruct (bt_loop (Z.to_nat HEAP_SIZE)
              {| b_tree := t1L;
                 b_heap := bt_heapify (Z.to_nat HEAP_SIZE) t1L dep1L hp1L
                             hlen1L (hlen1L / 2);
                 b_dep := dep1L; b_hlen := hlen1L; b_hmax := HEAP_SIZE;
                 b_node := sd_elems TK_L |}) as [stfL|] eqn:EloopL.
  2:{ exfalso. revert EloopL. apply bt_loop_terminates; cbn [b_hlen].
      - lia.
      - change (Z.of_nat (Z.to_nat HEAP_SIZE)) with 573. lia. }
  assert (HfnnL : forall n, 0 <= n < sd_elems TK_L ->
                  0 <= t_freq (ts_trees ts TK_L) n).
  { intros n Hn. change (sd_elems TK_L) with 286 in Hn.
    rewrite (HFL n) by (unfold L_CODES; lia).
    pose proof (count_L_nonneg n toks).
    destruct (Z.eqb n 256); lia. }
  assert (HtotL : wsum (fun n => t_freq (ts_trees ts TK_L) n) 0
                    (Z.to_nat (sd_elems TK_L)) <= 16384).
  { change (Z.to_nat (sd_elems TK_L)) with 286%nat.
    rewrite (zho_wsum_split3 (fun n => t_freq (ts_trees ts TK_L) n)).
    rewrite (wsum_ext (fun n => t_freq (ts_trees ts TK_L) n)
               (fun c => count_L c toks) 0 256)
      by (intros p Hp; change (Z.of_nat 256) with 256 in Hp;
          apply (HfLc p ltac:(lia) ltac:(lia))).
    rewrite (wsum_ext (fun n => t_freq (ts_trees ts TK_L) n)
               (fun c => count_L c toks) 257 29)
      by (intros p Hp; change (Z.of_nat 29) with 29 in Hp;
          apply (HfLc p ltac:(lia) ltac:(lia))).
    rewrite HfL256.
    pose proof (zho_lm_tot toks Henc). lia. }
  assert (HrngL : forall n, 0 <= n < sd_elems TK_L ->
                  zho_live ts TK_L n = true ->
                  1 <= zho_CL2 (ts_trees ts TK_L) n <= 15).
  { intros n _ _. unfold zho_CL2.
    destruct (Z.eqb n (zho_dom (ts_trees ts TK_L))); [lia|].
    destruct (Z.eqb n (zho_sec (ts_trees ts TK_L))); [lia|].
    destruct (Z.eqb n 256); [lia|].
    destruct (Z.ltb n 256); lia. }
  pose proof (build_tree_cost_opt_main TK_L ts t0L hp0L dep0L hlen0L maxc0L
                t1L hp1L dep1L hlen1L maxc1L ol1L sl1L stfL
                (zho_CL2 (ts_trees ts TK_L))
                HelL ltac:(reflexivity) Hbl HfnnL HtotL E0L Hh0L E2L EloopL
                HrngL (zho_kraft_CL2_bound ts)) as HmainL.
  unfold zho_cost in HmainL.
  change (Z.to_nat (sd_elems TK_L)) with 286%nat in HmainL.
  change (ZHO_K TK_L) with 12288 in HmainL.
  cbv beta in HmainL.
  exact HmainL.
Qed.

Lemma zq_mainD : forall ts toks,
  cEnc toks ->
  Z.of_nat (length toks) <= 16383 ->
  (forall b, b < 0 \/ 15 < b -> ts_blcount ts b = 0) ->
  FreqInv toks ts ->
  (forall i, 0 <= t_len (ts_trees ts TK_D) i) ->
  wsum (fun i => t_freq (ts_trees ts TK_D) i
        * t_len (ts_trees (build_tree TK_D (build_tree TK_L ts)) TK_D) i)
       0 30
  <= 5 * wsum (fun d => count_D d toks) 0 30 + 2048.
Proof.
  ltac2:(KReplay.run1 (kr_t_ZHOCaseB ()) [] "p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3p'4g00Fmg008nS10g00HMS11O1g00Imf0O1g00KLS12g004DS13g00KhS14Q11f1O2O1g005US15g007=S16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16g006XS17O1O1S18O1S19O1O1O1O1O1O1O1O1O1O1O1S1:O2g0000S1;g00LHS1<g00LbS1=f0g002hS1>O2Q1=Q15Q19O1S1?f0O2O2S1@g005;S1AQ1;g00M>S1Bf5f1O2Q1>O3pB1000i201bpB1120g00Ncf3f4O2Q1;Q12Q1>g00P9S1Cg00QYS1Df6g00S<S1EO2f0O2O2i211ipB1121g00T[S1FQ1;g00U6S1GQ12Q1>f0O2S1HQ1=f0g00UQS1IO2O2S1JQ1AQ1;g00W3S1KQ1Df8g00XTS1LO2f1O2g000lS1Mg00Z3S1Nf1f7O2g00C=S1OQ1;g00[IS1Pf1g00[fO2Q15Q17O1Q1>n0100000020000S1QO2O3pB1000pB1121S1RQ1;Q1GQ1HQ1=f0g00]JS1SO2O2S1TQ1AQ1;Q1KQ1Df8Q1EO2f1O2g00^lS1Uf1f7O2O3pB1000pB1121f1O3Q1Rg00`BS1VQ1;Q1JQ1AQ1;Q1KQ1Df9Q1LO2S1Wf1O2Q1MQ1Nf1f8O2Q1QO2O3pB1000pB1121Q1;Q1TQ1AQ1;Q1KQ1Df9Q1EO2f1O2Q1Uf1f8O2O3pB1000pB1121S1Xf2O3Q1Xg00`]f7f6O2Q1AQ1;Q1NQ15g0063S1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ17O1O1S1ZO1S1[O1O1O1O1S1\O1S1]O1S1^f7O2Q1>O3g000NS1_Q1;Q1MQ1NQ1^f8O2S1`Q1OQ1;Q1PQ1^Q1^O2S1aQ15Q17O1Q1>n0100000020000O2Q1;Q1AQ1;f0Q15Q17O1O3i221zpB0122Q1_Q1Og00C]S1bQ1OQ1AQ1;Q1MQ1NQ1^f9O2Q1OQ1;f0Q15Q17O1Q1>n0100000020000S1cO2Q15Q17O1O3pB0120Q1_Q1;Q1>Q1;Q1AQ1;Q1Mf0Q15Q17O1O2Q15Q17O1O3pB0122g00BcS1dQ1;Q15Q17O1O2Q1`f0O6Q1ag00b=Q1^O1O6Q1KQ1WQ1^O2S1ef2Q1^g00b_S1fQ14Q11f8O2S1gO1Q12Q1>Q13Q1gO1O2g007bS1hg008BS1iO1Q10Q1iO1g00:JS1jQ1;O1g00:hS1kQ1;O1g00cDS1lg00;jS1mQ1;O1g00<US1ng00=4S1oQ1og00=TS1pg00;FS1qQ1mQ1;O1Q1nQ1oQ1oQ1pg00>4S1rQ1;g00?eS1sQ1;Q1>O2S1tg00chS1uQ1sQ1;Q1^O2S1vO4g00@oS1wO7Q1qQ1mQ1;O1Q1nQ1oQ1oQ1pQ1rQ1;Q1vg00dOS1xQ1sQ1;Q15Q1YQ16Q16Q16Q16Q1[O1O1O1O1O1S1yO1S1zO2S1{O4Q1wO7O7g00AOQ1mQ1;O1Q1pO2S1|g00B1S1}f0f2Q1dQ1OQ1bO2S1~Q1AQ1Og00D=f0f2O2Q1bO3dg00DiQ1;Q1>f1O3S20O4S21i234__ffpB2123i248__varmappB2124i255__witpB2125Q1GQ12Q1>Q1^O2S22Q1=Q1^Q1zO2O2f0i267__arithpB2126i274cstrpB2127Q1GQ22Q1=Q1^Q1IO2O2eO2O6Q1AQ1;Q1eQ15Q17O1O3Q1;Q1GQ1HQ1=f0Q1zO2S23O2S24g00e6S25Q1AQ1;f1Q1^O3O1S26Q1_Q1;Q1MQ1Nf2f<O2S27Q1OQ1;Q1Pf2Q1^O2S28Q15Q17O1Q1>n0100000020000O2Q1;Q1AQ1;f0Q1Nf3f=O2O3pB0122g00eOQ1OQ28g00ekS29Q1;Q1;Q1GQ1AQ1OQ1Pf1f0O2Q29O3Q25Q1AQ1;f2f1O3O1S2:pB1000Q25Q1AQ1;f1f0O3O1S2;Q1AQ1OQ1Pf2f1O2Q29O3pB1000S2<Q2:Q1AQ1OQ1Pf3f2O2Q29O3pB1000g00fKS2=f1f0O2f0n2001000000120000000i281ypB0128i291xpB0129Q1;Q1;Q2<pB1128pB1129f0f3Q1^f1O3i2:1HpB212:O4Q1AQ1OQ29Q28O3g00flS2>Q1OQ29Q1OQ1AQ1;Q1MQ1Nf4f>O2S2?Q1cO2Q2?O3pB0120Q1fQ14Q11f=O2S2@O1S2AQ12Q1>Q13Q2@O1O2S2BQ1GQ12Q1>f4O2S2CQ1=f4Q1zO2S2DQ1AQ1;Q1MQ1Nf5f?O2S2EQ1>O2Q2EO3f3Q12Q1>f6O2S2FQ1=f7Q1zO2Q1;Q1hQ1iO1Q10Q1iO1g009lS2GQ1;f1O2S2HQ1kQ1;O1Q1qQ1mQ1;O1Q1nQ1oQ1oQ1pQ1rQ1;g00>_S2IQ1;g00?BS2JQ1;Q17O2S2KQ1tO3g00@HS2LQ2KO4Q1wO7Q1|Q21pB2123pB2124pB2125i2;4__x1pB012;Q1;Q1AQ1;Q1Mf0Q1>O2f0O3pB112;f0Q1Nf9fCO2O1pB2126i2<2H0pB012<pB012:f1f0O2n2001000000121000000pB2127Q1Pf3Q1^O2f0O6pB212:Q1KQ1Df=Q1LO2f2O2S2Mf6f2Q1fQ14Q11f<O2S2NO1S2OQ12Q1>Q13Q2NO1O2S2PQ1GQ12Q1>f3O2S2QQ1=f3Q1zO2Q1GQ2CQ2DO2f2Q12Q1>f5O2S2RQ1=f6Q1zO2Q1;Q1hQ1iO1Q10Q1iO1Q2HQ1kQ1;O1g00gHS2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ1qQ1mQ1;O1Q1nQ1oQ1oQ1pQ1rQ1;Q2KQ1xQ1{O4Q1wO7S2Tg00glS2UQ1oO1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ1qQ1mQ1;O1Q1nQ1oQ1oQ1pQ1rQ1;Q1tQ1uQ2KO4Q1wO7S2VQ2UQ1oO1Q1lQ1mQ1;O1Q1nQ1oQ1oQ1pQ2VQ2TO7O8O8Q1|Q21pB2123pB2124pB2125pB012;Q1;Q23Q12Q1>f1O2S2WQ1GQ12Q1>f2O2S2XQ1=f2Q1zO2O2pB1000pB1000pB112;f0f8f1f2O3pB2126pB012<pB012:f1f0O2n2001000000121000000pB2127Q1GQ2XQ1=f2Q1IO2O2eO2O6i2=3HnepB012=i2>2HipB012>pB0121Q1;Q24Q26Q1AQ1;Q2MQ27O3pB1000pB1000pB1121Q1;Q1GQ1HQ1=f0Q15Q1YQ19O1O1S2YO2S2ZO2S2[f5f1Q2OQ2PQ1GQ2XQ1=f2Q2YO2S2\Q1GQ2QQ1=f3Q2YO2O2f1Q2CQ1=f5Q2YO2Q1;Q1hQ1iO1Q10Q1iO1Q2HQ1kQ1;O1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ1qQ1mQ1;O1Q1nQ1oQ1oQ1pQ1rQ1;Q2KQ1xQ1sQ1;Q2YO2S2]O4Q1wO7S2^Q2UQ1oO1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ2VQ2UQ1oO1Q1lQ1mQ1;O1Q1nQ1oQ1oQ1pQ2VQ2^O7S2_O8S2`O8Q1|Q21pB2123pB2124pB2125pB012;Q1;Q2ZQ2WQ1GQ2XQ2\O2pB1000S2apB1000pB112;f0f7f1f2O3pB2126pB012<pB012:f1f0O2n2001000000121000000pB2127Q1GQ2WQ1=f1Q1SO2O2eO2pB012>pB0121Q1;Q2[Q1AQ1;Q1KQ1Df=Q1EO2f1O2Q1Uf1f<O2O3pB1000pB1121Q1fQ14Q11f;O2S2bO1Q12Q1>Q13Q2bO1O2Q1hQ1iO1Q10Q1iO1Q1jQ1;O1Q1kQ1;O1Q1lQ1mQ1;O1Q1nQ1oQ1oQ1pQ1qQ1mQ1;O1Q1nQ1oQ1oQ1pQ1rQ1;Q1sQ1;Q15Q16Q17O1O1S2cO2S2dQ1uQ1{O4Q1wO7Q1qQ1mQ1;O1Q1nQ1oQ1oQ1pQ1rQ1;Q1{Q1uQ1{O4Q1wO7O7Q1|Q21pB2123pB2124pB2125Q1GQ12Q2cQ1zO2Q12Q1zQ1zO2O2f0pB2126pB2127Q1GQ12Q2cg00hNS2eQ1LO1O2Q12Q2eQ1LO1Q1zO2O2Q2OQ2PQ1hQ1iO1Q10Q1iO1Q1jQ1;O1Q1kQ1;O1Q1lQ1mQ1;O1Q1nQ1oQ1oQ1pQ1qQ1mQ1;O1Q1nQ1oQ1oQ1pQ1rQ1;Q1sQ1;Q15Q17O1O2S2fQ1uQ1sQ1;Q1?O2S2gO4Q1wO7Q1qQ1mQ1;O1Q1nQ1oQ1oQ1pQ1rQ1;Q2gQ1uQ2gO4Q1wO7O7Q1|Q21pB2123pB2124pB2125Q1GQ12Q15Q17O1Q1?O2Q12Q1?Q1?O2O2S2hf0pB2126S2ipB2127Q1GQ12Q15Q17O1g00j1S2jQ1LO1O2Q12Q2jQ1LO1Q1?O2S2kO2Q2AQ2Bg00kYS2lQ15Q1YQ17O1O1S2mQ1?O2S2nQ1=Q1>Q2mO2S2oQ12Q1>Q1?O2Q1=Q1>g00lAS2pQ2mQ1?O2S2qO2pB1000S2rpB1000S2sQ12Q1>Q2mO2S2tg00l^S2ug00m:S2vQ2mQ1?f1O3pB0000i2?2HapB012?S2wQ2tQ2uQ12Q1>Q2qO2pB1000pB112?S2xQ1hQ1iO1Q10Q1iO1Q1jQ1;O1Q1kQ1;O1Q1qQ1mQ1;O1Q1nQ1oQ1oQ1pQ1rQ1;g00m^S2yQ1;Q1sQ1;Q15Q1ZO1S2zO2S2{g00nAS2|Q1;Q1{Q2fO3O3Q1xg00ndQ1;Q1sQ1;Q2mO2S2}g00oGQ19O1O3S2~O4Q1wO7Q1|Q21pB2123pB2124pB2125Q1=g00oeS30Q2zg010BS31Q1zQ15Q17O1O2O2Q2qO2f0pB2126i2@8__sat257pB212@i2A8__sat258pB212ApB2127Q1=Q30Q2zQ31Q2eQ1LO1Q15Q17O1O2O2Q2pQ2mQ2jQ1LO1O2S32O2g010_S33Q1Lf?f2f1f0f;O6Q1GQ1GQ12Q1>g012@S34g013eS35Q1Lf?O2Q1LO2S36O2Q1=Q36Q2eQ1LO1O2O2Q1GQ1;Q1GQ1HQ1=f0Q2eQ1LO1O2O2S37Q1GQ12Q1>Q1CQ1DQ35Q1LfAO2S38Q1LO2f1O2S39O2Q12Q39Q2jQ1LO1O2O2pB1000pB1129Q1GQ1;Q1@Q1AQ1;Q1BQ38f1O2Q1>O3pB1000pB1120Q1;Q37Q25Q1AQ1;Q1KQ1DfAQ1LO2f1O2Q1>O3O1Q12f2Q34Q35Q1LfBO2S3:Q1LO2S3;O2pB1000pB1000i2B1vpB112BO2O2O2Q1GQ1GQ12Q1>Q34Q35Q1Lf@O2Q1LO2S3<O2Q1=Q3<Q2eQ1LO1O2O2Q1GQ1;Q37Q1GQ12Q1>Q1CQ1DQ3:Q1LO2f1O2S3=O2Q12Q3=Q2jQ1LO1O2O2pB1000pB1129Q1GQ1;Q1@Q1AQ1;Q1BQ3:f1O2Q1>O3pB1000pB1120Q1;Q37Q25Q1AQ1;Q1KQ1DfBQ1LO2f1O2Q1>O3O1Q12f2Q34Q35Q1LfCO2Q1LO2O2pB1000pB1000pB112BO2O2Q12g001IS3>Q1;Q30Q1KQ1DfBQ1EO2f0O2Q1CQ1DQ35Q1EQ3:O2Q1EO2f0O2O2pB0121Q1>g003FS3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?g003eS3@O1O1S3AO1S3BO1O1S3CO1O1S3DO1S3EO1S3FO1S3GO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S3HO1S3IO3Q1MQ30Q15Q16Q1YQ17O1O1S3JO1S3KQ3>Q1;Q1Uf0fAO2i2C1dpB012CQ1>Q3IO3O2Q15Q1YQ1YQ1YQ1]O1O1O1S3LO1S3MO2O2f0Q1GQ12Q1>Q3;O2Q1=Q3;Q2eQ1LO1O2O2Q1GQ1;Q37Q1GQ12Q1>Q1CQ1DQ35Q1LfEO2S3NQ1LO2f1O2S3OO2Q12Q3OQ2jQ1LO1O2O2pB1000pB1129Q1GQ1;Q1@Q1AQ1;Q1BQ3Nf1O2Q1>O3pB1000pB1120Q1;Q37Q25Q1AQ1;Q1KQ1DfEQ1LO2f1O2Q1>O3O1Q12f2Q34Q35Q1LfFO2S3PQ1LO2O2pB1000pB1000pB112BO2O2Q1GQ1;Q37Q1GQ12Q1>Q1CQ1DQ3PQ1LO2f1O2S3QO2Q12Q3QQ2jQ1LO1O2O2pB1000pB1129Q1GQ1;Q1@Q1AQ1;Q1BQ3Pf1O2Q1>O3pB1000pB1120Q1;Q37Q25Q1AQ1;Q1KQ1DfFQ1LO2f1O2Q1>O3O1Q12f2Q34Q35Q1LfGO2Q1LO2O2pB1000pB1000pB112BO2Q12Q3>Q1;Q30Q1KQ1DfFQ1EO2f0O2Q1CQ1DQ35Q1EQ3PO2Q1EO2f0O2O2pB0121Q1>Q3IO3Q1MQ30Q3KQ3>Q1;Q1Uf0fEO2pB012CQ1>Q3IO3O2Q3MO2O2f0Q1;Q37Q1GQ12Q1>Q1CQ1DQ35Q1LfHO2Q1LO2f1O2S3RO2Q12Q3RQ2jQ1LO1O2O2pB1000pB1129Q1GQ1;Q1@Q1AQ1;Q1BQ35Q1LfIO2f1O2Q1>O3pB1000pB1120Q1;Q37Q25Q1AQ1;Q1KQ1DfIQ1LO2f1O2Q1>O3O1Q12f2Q34Q35Q1LfJO2S3SQ1LO2O2pB1000pB1000pB112BO2Q1GQ1;Q1@Q1AQ1;Q1BQ3Sf1O2Q1>O3pB1000pB1120Q1;Q37Q25Q1AQ1;Q1KQ1DfJQ1LO2f1O2Q1>O3O1Q12f2Q34Q35Q1LfKO2Q1LO2O2pB1000pB1000pB112BQ12Q3>Q1;Q30Q1KQ1DfJQ1EO2f0O2Q1CQ1DQ35Q1EQ3SO2Q1EO2f0O2O2pB0121Q1>Q3IO3Q1MQ30Q3KQ3>Q1;Q1Uf0fIO2pB012CQ1>Q3IO3O2Q3MO2O2f0Q1;Q1@Q1AQ1;Q1BQ35Q1LfLO2f1O2Q1>O3pB1000pB1120Q1;Q37Q25Q1AQ1;Q1KQ1DfMQ1LO2f1O2Q1>O3O1Q12f2Q34Q35Q1LfNO2Q1LO2O2pB1000pB1000pB112BQ1fQ14Q11fKO2S3TO1Q12Q1>Q13Q3TO1O2Q2lQ2mQ2jQ1LO1O2S3UQ2oQ12Q1>Q2jQ1LO1O2Q1=Q1>Q32O2pB1000S3VpB1000S3WQ2tQ2uQ2vQ2mQ2jQ1LO1f1O3pB0000pB012?S3XQ2tQ2uQ12Q1>Q32O2pB1000pB112?S3YQ1GQ12Q1>Q34Q35Q1LfOO2S3ZQ1LO2S3[O2Q1=Q3[Q1zO2Q1GQ12Q2cQ2YO2Q12Q2YQ1zO2O2S3\f<Q12Q1>Q34Q35Q1LfQO2S3]Q1LO2O2Q1=Q34Q35Q1LfRO2S3^Q1LO2S3_Q1zO2f5fDO1Q3VQ1hQ1iO1Q10Q1iO1Q1jQ1;O1Q1kQ1;O1Q1lQ1mQ1;O1Q1nQ1oQ1oQ1pQ1qQ1mQ1;O1Q1nQ1oQ1oQ1pQ1rQ1;Q2dQ1uQ2]O4Q1wO7Q1qQ1mQ1;O1Q1nQ1oQ1oQ1pQ1rQ1;Q2]Q1uQ1{O4Q1wO7O7Q1|Q21pB2123pB2124pB2125Q3\f0pB2126pB212ApB012<pB012:f1f0O2n2001000000121000000pB212@pB212ApB2127Q1GQ12Q2cQ2eQ1EO1O2Q12Q2eQ1EO1Q1zO2O2Q1fQ14Q11fLO2S3`O1Q12Q1>Q13Q3`O1O2Q3UQ3WQ3XQ3YQ1GQ12Q1>Q34Q35Q1LfPO2S3aQ1LO2S3bO2Q1=Q3bQ1zO2Q2hf=Q12Q1>Q3_O2Q1=Q34Q35Q1LfSO2S3cQ1LO2S3dQ1zO2S3ef5fEO1Q3VQ2ipB212ApB012<pB012:f1f0O2n2001000000121000000pB212@pB212ApB2127Q1GQ12Q15Q17O1Q2jQ1EO1O2Q12Q2jQ1EO1Q1?O2S3fO2Q1fQ14Q11fMO2S3gO1Q12Q1>Q13Q3gO1O2Q2nQ2sQ2wQ2xQ3UQ3WQ3XQ3YQ1GQ12Q1>Q3dO2Q3eQ1=Q30Q2zQ31Q2YQ15Q17O1O2O2Q2qO2S3hf@Q12Q1>Q34Q35Q1LfUO2S3iQ1LO2O2Q1=Q34Q35Q1LfVO2S3jQ1LO2Q1zO2f5fHO1Q3Vf8fIO1Q2rQ1hQ1iO1Q10Q1iO1Q1jQ1;O1Q1kQ1;O1Q1qQ1mQ1;O1Q1nQ1oQ1oQ1pQ1rQ1;Q2yQ1;Q2{Q2|Q1;Q2]Q2fO3O3Q1xQ2~O4Q1wO7Q1|Q21pB2123pB2124pB2125Q3hf0pB2126i2D8__sat260pB212DpB212ApB012<pB012:f1f0O2n2001000000121000000pB212@pB212Ai2E8__sat259pB212EpB212DpB2127Q1=Q30Q2zQ31Q2eQ1EO1Q15Q17O1O2O2Q2pQ2mQ2jQ1EO1O2S3kO2Q33Q1EQ3Zf2f1f0f4O6Q1GQ1GQ12Q1>Q34Q35Q1EQ3ZO2Q1EO2S3lO2Q1=Q3lQ2eQ1EO1O2O2Q1GQ1;Q1GQ1HQ1=f0Q2eQ1EO1O2O2S3mQ1GQ12Q1>Q1CQ1DQ35Q1EQ3]O2S3nQ1EO2f1O2S3oO2Q12Q3oQ2jQ1EO1O2O2pB1000pB1129Q1GQ1;Q1@Q1AQ1;Q1BQ3nf1O2Q1>O3pB1000pB1120Q1;Q3mQ25Q1AQ1;Q1KQ1DQ3]Q1EO2f1O2Q1>O3O1Q12f2Q34Q35Q1EQ3^O2S3pQ1EO2S3qO2pB1000pB1000pB112BO2O2O2Q1GQ1GQ12Q1>Q34Q35Q1EQ3aO2Q1EO2S3rO2Q1=Q3rQ2eQ1EO1O2O2Q1GQ1;Q3mQ1GQ12Q1>Q1CQ1DQ3pQ1EO2S3sf1O2S3tO2Q12Q3tQ2jQ1EO1O2O2pB1000pB1129Q1GQ1;Q1@Q1AQ1;Q1BQ3pf1O2Q1>O3pB1000pB1120Q1;Q3mQ25Q1AQ1;Q1KQ1DQ3^Q1EO2f1O2Q1>O3O1Q12f2Q34Q35Q1EQ3cO2Q1EO2O2pB1000pB1000pB112BO2O2Q12Q3>Q1;Q30Q1KQ1DfRQ1EO2f0O2Q1CQ3sf0O2O2pB0121Q1>Q3IO3Q1MQ30Q3KQ3>Q1;Q1Uf0fQO2pB012CQ1>Q3IO3O2Q3MO2O2f0Q1GQ12Q1>Q3qO2Q1=Q3qQ2eQ1EO1O2O2Q1GQ1;Q3mQ1GQ12Q1>Q1CQ1DQ35Q1EQ3iO2S3uQ1EO2f1O2S3vO2Q12Q3vQ2jQ1EO1O2O2pB1000pB1129Q1GQ1;Q1@Q1AQ1;Q1BQ3uf1O2Q1>O3pB1000pB1120Q1;Q3mQ25Q1AQ1;Q1KQ1DQ3iQ1EO2f1O2Q1>O3O1Q12f2Q34Q35Q1EQ3jO2S3wQ1EO2O2pB1000pB1000pB112BO2O2Q1GQ1;Q3mQ1GQ12Q1>Q1CQ1DQ3wQ1EO2S3xf1O2S3yO2Q12Q3yQ2jQ1EO1O2O2pB1000pB1129Q1GQ1;Q1@Q1AQ1;Q1BQ3wf1O2Q1>O3pB1000pB1120Q1;Q3mQ25Q1AQ1;Q1KQ1DQ3jQ1EO2f1O2Q1>O3O1Q12f2Q34Q35Q1EQ35Q1LfWO2O2Q1EO2O2pB1000pB1000pB112BO2Q12Q3>Q1;Q30Q1KQ1DfVQ1EO2f0O2Q1CQ3xf0O2O2pB0121Q1>Q3IO3Q1MQ30Q3KQ3>Q1;Q1Uf0fUO2pB012CQ1>Q3IO3O2Q3MO2O2f0Q1;Q3mQ1GQ12Q1>Q1CQ1DQ35Q1EQ35Q1LfXO2O2Q1EO2f1O2S3zO2Q12Q3zQ2jQ1EO1O2O2pB1000pB1129Q1GQ1;Q1@Q1AQ1;Q1BQ35Q1EQ35Q1LfYO2S3{O2f1O2Q1>O3pB1000pB1120Q1;Q3mQ25Q1AQ1;Q1KQ1DQ3{Q1EO2f1O2Q1>O3O1Q12f2Q34Q35Q1EQ35Q1LfZO2S3|O2S3}Q1EO2O2pB1000pB1000pB112BO2Q1GQ1;Q1@Q1AQ1;Q1BQ3}f1O2Q1>O3pB1000pB1120Q1;Q3mQ25Q1AQ1;Q1KQ1DQ3|Q1EO2f1O2Q1>O3O1Q12f2Q34Q35Q1EQ35Q1Lf[O2O2Q1EO2O2pB1000pB1000pB112BQ12Q3>Q1;Q30Q1KQ1DfZQ1EO2f0O2Q1CQ1DQ3}Q1EO2f0O2O2pB0121Q1>Q3IO3Q1MQ30Q3KQ3>Q1;Q1Uf0fYO2pB012CQ1>Q3IO3O2Q3MO2O2f0Q1;Q1@Q1AQ1;Q1BQ35Q1EQ35Q1Lf\O2O2f1O2Q1>O3pB1000pB1120Q1;Q3mQ25Q1AQ1;Q1KQ1DQ35Q1Lf]O2Q1EO2S3~f1O2Q1>O3O1Q12f2Q34Q35Q1EQ35Q1Lf^O2S40O2Q1EO2O2pB1000pB1000pB112BQ1AQ1;Q1EQ1LO3S41Q2>Q1;Q1EQ1;Q1;p-0f0g015JS42Q2uQ42n011220003001000010000i2F1epB012Fg015gS43Q1Lf0O6Q42g016CS44Q42f0O2pB212:i2G1EpB012GQ25Q41O1S45eQ45g016bQ1Lf]Q1Ef0O4Q1Ag018US46Q3~Q1Df]Q1EO2O3Q2>Q46Q1DQ40Q1EO2Q46Q1;Q2[Q25Q1AQ1;Q1Kf2f1O2Q1>O3O1Q12f2Q34Q35Q1EQ35Q1LfbO2O2Q1EO2O2pB1000pB1000pB112Bi2H1tpB012Hf2Q1Df^Q1EO2f0O6Q1;Q2[Q25Q1AQ1;Q1KQ1Df`Q1EO2S47f1O2Q1>O3O1Q12f2Q34Q35Q1EQ35Q1LfaO2O2Q1EO2O2pB1000pB1000pB112Bg01:6S48Q2mQ3>Q1;g01:SS49g01<1S4:Q1PQ1KQ47f0O2S4;Q1>O2O1O1pB0121Q1>Q3IO3O2Q1OQ1dQ1Of0O2Q1AQ1OQ48Q2mQ3>Q1;Q49Q4:Q1PQ1KQ1DfaQ1EO2f0O2Q1>O2O1O1pB0121Q1>Q3IO3O2f0O3Q1OQ1AQ1OQ48Q2mQ3>Q1;Q49Q4:Q1PQ1KQ1DfcQ1EO2f0O2Q1>O2O1O1pB0121Q1>Q3IO3O2f0O3Q12Q3>Q1;Q30Q1KQ1DfdQ1EO2f0O2S4<Q1CQ1DQ35Q1EQ35Q1LfdO2O2Q1EO2f0O2O2pB0121Q1>Q3IO3Q1MQ30Q3KQ3>Q1;Q1Uf0fcO2pB012CQ1>Q3IO3O2Q3MO2O2i2I3ELCpB112If1Q1AQ1OQ48Q2mQ3>Q1;Q49Q4:Q1PQ1KQ1DfbQ1EO2f0O2Q1>O2O1O1pB0121Q1>Q3IO3O2S4=Q1bO3Q1;Q1;Q1GQ1AQ1OQ48f1f0O2S4>Q1bO3Q12f2f1O2pB1000S4?Q12f1f0O2S4@Q1AQ1OQ48f2f1O2S4AQ1bO3S4BpB1000Q4BQ12f3f2O2pB1000g01<OS4Cf1f0O2f1n2001000000120000000i2J1mpB012Ji2K1npB012KQ1;Q1;Q4?pB112JpB112Kf0Q2mQ3>Q1;Q49Q4:Q1PQ4<Q1>O2O1O1pB0121Q1>Q3IO3S4Df1O3S4EQ12Q2mQ4DO2g01<oQ1;Q4:Q1PQ1KQ1DfeQ1EO2f0O2Q1>O2O1pB0121Q1>Q3If0O4g01>RS4FQ1;Q1;Q4FQ1;Q1;Q1GQ1GQ2WQ1=f1Q1MQ1>Q13Q3IO1S4GO2S4HO2O2S4IQ1GQ1GQ1HQ1=f0Q4HO2O2S4JQ1GQ2;Q1GQ1AQ1OQ1;Q4:Q1PQ1KQ1DfgQ1EO2S4Kf0O2S4LQ1>O2O1S4MpB0121S4Nf1O1Q1bO3Q1AQ1OQ4Nf0O1Q1bO3O2O2O2O2i2L1qpB012LO2i2M1ppB012MO2Q4FQ1;Q1;Q4FQ1;Q1;Q1GQ4IQ1GQ4JQ1GQ2;Q1GQ1AQ1OQ4:Q1PQ1KQ4Kf1O2Q1>O2O1Q1bO3Q1AQ1OQ4MQ1bO3O2O2O2O2pB012LO2pB012MQ12Q3>Q1;Q30Q4LQ1CQ1DQ35Q1EQ35Q1LfgO2O2Q1EO2f0O2O2pB0121Q1>Q3IO3Q1MQ30Q3KQ3>Q1;Q1Uf0ffO2pB012CS4OQ1>Q3IO3S4PO2Q3MO2O2f0Q1;Q4FQ1;Q1;Q1GQ4IQ1GQ4JQ1GQ2;Q1GQ1AQ1OQ4:Q1PQ1KQ1DfiQ1EO2S4Qf1O2Q1>O2O1Q1bO3Q1AQ1OQ4:Q1PQ1KQ4Qf0O2S4RQ1>O2O1Q1bO3O2O2O2O2pB012LO2Q4FQ1;Q1;Q1GQ1GQ2XQ1=f2Q4HO2O2Q1GQ4JQ1GQ25Q1AQ1;f2f0O3O1Q1GQ1AQ1OQ4:Q1PQ1KQ1DfjQ1EO2S4Sf2O2Q1>O2O1Q1bO3Q1AQ1OQ4:Q1PQ1KQ4Sf0O2S4TQ1>O2O1Q1bO3O2O2O2O2pB012LQ12Q3>Q1;Q30Q1KQ1DfkQ1EO2S4Uf0O2Q1CQ1DQ35Q1EQ35Q1LfkO2O2Q1EO2f0O2O2pB0121Q1>Q3IO3Q1MQ30Q3KQ3>Q1;Q1Uf0fjO2pB012CQ1>Q3IO3O2Q3MO2O2f0Q1;Q1GQ1GQ2CQ1=f4Q4HO2O2S4VQ1GQ4JQ1GQ25Q1AQ1;f4f0O3O1Q1GQ1AQ1OQ4:Q1PQ1KQ1DflQ1EO2S4Wf4O2Q1>O2O1Q1bO3Q1AQ1OQ4:Q1PQ1KQ4Wf0O2Q1>O2O1Q1bO3O2O2O2O2Q1GQ1GQ2RQ1=f5Q4HO2O2S4XQ1GQ4IQ1GQ25Q1AQ1;f5f1O3O1Q1GQ1AQ1OQ4:Q1PQ1KQ1DfmQ1EO2S4Yf5O2Q1>O2O1Q1bO3Q1AQ1OQ4:Q1PQ1KQ4Yf1O2Q1>O2O1Q1bO3O2O2O2Q12Q3>Q1;Q30Q1KQ1DfoQ1EO2S4Zf0O2Q1CQ1DQ35Q1EQ35Q1LfoO2O2Q1EO2f0O2O2pB0121Q1>Q3IO3Q1MQ30Q3KQ3>Q1;Q1Uf0fnO2pB012CQ1>Q3IO3O2Q3MO2O2f0Q1GQ12Q1>f7O2S4[Q1=f7Q4HO2O2S4\Q1GQ4VQ1GQ25Q1AQ1;f8f4O3O1Q1GQ1AQ1OQ4:Q1PQ1KQ1DfpQ1EO2S4]f8O2Q1>O2O1Q1bO3Q1AQ1OQ4:Q1PQ1KQ4]f4O2Q1>O2O1Q1bO3O2O2O2Q1GQ4XQ1GQ25Q1AQ1;f9f5O3O1Q1GQ1AQ1OQ4:Q1PQ1KQ1DfqQ1EO2S4^f9O2Q1>O2O1Q1bO3Q1AQ1OQ4:Q1PQ1KQ4^f5O2Q1>O2O1Q1bO3O2O2Q12Q3>Q1;Q30Q1KQ1DfsQ1EO2f0O2Q1CQ1DQ35Q1EQ35Q1LfsO2O2Q1EO2f0O2O2pB0121Q1>Q3IO3Q1MQ30Q3KQ3>Q1;Q1Uf0frO2pB012CQ1>Q3IO3O2Q3MO2O2f0Q4\Q1GQ25Q1AQ1;f<f8O3O1Q1GQ1AQ1OQ4:Q1PQ1KQ1DftQ1EO2S4_f<O2Q1>O2O1Q1bO3Q1AQ1OQ4:Q1PQ1KQ4_f8O2Q1>O2O1Q1bO3O2O2Q1GQ25Q1AQ1;f=f9O3O1Q1GQ1AQ1OQ4:Q1PQ1KQ1DfuQ1EO2S4`f=O2Q1>O2O1Q1bO3Q1AQ1OQ4:Q1PQ1KQ4`f9O2Q1>O2O1Q1bO3O2Q12Q3>Q1;Q30Q1KQ1DfwQ1EO2f0O2Q1CQ1DQ35Q1EQ35Q1LfwO2O2Q1EO2f0O2O2pB0121Q1>Q3IO3Q1MQ30Q3KQ3>Q1;Q1Uf0fvO2pB012CQ1>Q3IO3O2Q3MO2O2f0Q25Q1AQ1;f?f;O3O1Q1GQ1AQ1OQ4:Q1PQ1KQ1DfxQ1EO2S4af@O2Q1>O2O1Q1bO3Q1AQ1OQ4:Q1PQ1KQ4af<O2Q1>O2O1Q1bO3O2Q1GQ1AQ1OQ4:Q1PQ1KQ1DfyQ1EO2S4bfAO2Q1>O2O1Q1bO3Q1AQ1OQ4:Q1PQ1KQ4bf=O2Q1>O2O1Q1bO3Q12Q3>Q1;Q30Q1KQ1Df{Q1EO2S4cf0O2Q1CQ1DQ35Q1EQ35Q1Lf{O2O2Q1EO2f0O2O2pB0121Q1>Q3IO3Q1MQ30Q3KQ3>Q1;Q1Uf0fzO2pB012CQ1>Q3IO3O2Q3MO2O2f0Q1AQ1OQ4:Q1PQ1KQ4cfCO2Q1>O2O1Q1bO3Q1AQ1OQ4:Q1PQ1KQ1Df|Q1EO2f@O2Q1>O2O1Q1bO3Q1FQ1AQ1OQ1PQ1KQ1Df}Q1EO2fEO2S4dQ1>O2Q29O3Q25Q1AQ1;Q1KQ1Df~Q1EO2S4efFO2S4fQ1>O3O1pB1000Q25Q1AQ1;Q4dQ1>O3O1S4gQ1AQ1OQ1PQ4fQ1>O2S4hQ29O3pB1000Q2=Q4dQ1>O2Q1OQ1GQ1AQ1OQ4:f0O1Q1bO3S4iQ1AQ1Of1Q29O3pB1000S4jQ1AQ1Of0Q29O3Q1AQ1OQ4:f1O1Q1bO3S4kpB1000Q4kQ1AQ1Of2Q29O3pB1000g01>lf0O1f1n2001000000120000000pB0120S4lQ1OQ4jpB1120S4mf0Q4hf2O2pB212:O4Q4gQ1FQ1AQ1OQ1PQ1KQ4efBO2S4nQ1>O2Q29O3Q25Q1AQ1;Q1KQ1Dp+01@Q1EO2fCO2S4oQ1>O3O1pB1000Q25Q1AQ1;Q4nQ1>O3O1S4pQ1AQ1OQ1PQ4oQ1>O2S4qQ29O3pB1000Q2=Q4nQ1>O2Q4lQ4mf0Q4qf2O2pB212:O4Q4pg01?MS4rg004dg01@oS4sQ1IO1Q3AO2S4tQ1>Q2eQ1EO1Q1DQ35Q1Lp+01@O2S4uQ1EO2g01AOS4vQ4uO1g01C1S4wQ4uO1Q1>g01DTS4xQ17O1O8g01E2S4yQ4yQ4yQ4yQ46g01ERS4zO2S4{Q4zO2S4|Q1;O2S4}Q1;O2S4~Q1dQ4~f0O2Q1AQ4~Q4rQ4tQ1>Q2eQ1EO1Q1DQ35Q1Lp+01AO2S50Q1EO2Q4vQ50O1Q4wQ50O1Q1>Q4xQ17O1O8f0O3Q4yQ4}Q1;Q1AQ4~Q4rQ4tQ1>Q2eQ1EO1Q1DQ35Q1Lp+01CO2S51Q1EO2Q4vQ51O1Q4wQ51O1Q1>Q4xQ17O1O8f0O3Q12Q3>Q1;Q30Q1KQ1Dp+01EQ1EO2f0O2Q1CQ1DQ35Q1EQ35Q1Lp+01EO2S52O2Q1EO2f0O2O2pB0121Q1>Q3IO3Q1MQ30Q3KQ3>Q1;Q1Uf0p+01DO2pB012CQ1>Q3IO3O2Q3MO2O2i2N3E0DpB112Nf1Q4}Q4yQ4|Q1;Q1;Q1AQ4~Q4rQ4tQ1>Q2eQ1EO1Q1DQ35Q1Lp+01GO2S53Q1EO2Q4vQ53O1Q4wQ53O1Q1>Q4xQ17O1O8g01G0S54Q4}Q1;f1f0O4O3Q12Q3>Q1;Q30Q1KQ1Dp+01IQ1EO2f0O2Q1CQ1DQ35Q1EQ35Q1Lp+01IO2O2Q1EO2f0O2O2pB0121Q1>Q3IO3Q1MQ30Q3KQ3>Q1;Q1Uf0p+01HO2pB012CQ1>Q3IO3O2Q3MO2O2pB112NpB1122f0Q4|Q4yQ4{Q4zQ1;Q1;Q1AQ4~Q4rQ4tQ1>Q2eQ1EO1Q1DQ35Q1Lp+01KO2S55Q1EO2Q4vQ55O1Q4wQ55O1Q1>Q4xQ17O1O8Q54Q4}Q1;Q54Q4|Q1;f2f1O4f0O4O3Q12Q3>Q1;Q30Q1KQ1Dp+01MQ1EO2f0O2Q1CQ1DQ35Q1EQ35Q1Lp+01MO2O2Q1EO2f0O2O2pB0121Q1>Q3IO3Q1MQ30Q3KQ3>Q1;Q1Uf0p+01LO2pB012CQ1>Q3IO3O2Q3MO2O2pB112NpB1122pB1122f0Q4{Q4yQ46Q4zQ4zQ1;Q1;Q1AQ4~Q4rQ4tQ1>Q2eQ1EO1Q1DQ35Q1Lp+01OO2S56Q1EO2Q4vQ56O1Q4wQ56O1Q1>Q4xQ17O1O8Q54Q4}Q1;Q54Q4|Q1;Q54Q4{Q4zf3f2O4f1O4f0O4O3Q12Q3>Q1;Q30Q1KQ1Dp+01QQ1EO2f0O2Q1CQ1DQ35Q1EQ35Q1Lp+01QO2O2Q1EO2f0O2O2pB0121Q1>Q3IO3Q1MQ30Q3KQ3>Q1;Q1Uf0p+01PO2pB012CQ1>Q3IO3O2Q3MO2O2pB112NpB1122pB1122pB1122f0Q46Q4zQ4zQ1;Q1;Q1AQ4~Q4rQ4tQ1>Q2eQ1EO1Q1DQ35Q1Lp+01RO2S57Q1EO2Q4vQ57O1Q4wQ57O1Q1>Q4xQ17O1O8Q54Q4}Q1;Q54Q4|Q1;Q54Q4{Q4zQ54Q46Q4zf4f3O4f2O4f1O4f0O4O3Q1fQ14Q11p+01RO2S58O1Q12Q1>Q13Q58O1O2Q2lQ2mQ2jQ1EO1O2S59Q2oQ12Q1>Q2jQ1EO1O2Q1=Q1>Q3kO2pB1000S5:pB1000S5;Q2tQ2uQ2vQ2mQ2jQ1EO1f1O3pB0000pB012?S5<Q2tQ2uQ12Q1>Q3kO2pB1000pB112?S5=Q3UQ3WQ3XQ3YQ1GQ12Q1>f[O2Q1=f[Q1MQ1>Q2YO2S5>O2Q12Q2YQ15Q1YQ1YQ1YQ1YQ1YQ16Q1ZO1S5?O1S5@O1O1O1O1O1S5AO2S5BfSQ12Q1>f]O2Q1=f^Q5>O2Q1GQ12Q1>fcO2Q1=fcQ5>O2Q5Bf[Q12Q1>feO2Q1=ffQ5>O2Q1GQ12Q1>Q34Q35Q1EQ35Q1Lp+01`O2S5CO2Q1EO2S5DO2Q1=Q5DQ2YO2Q5Bf|Q12Q1>Q34Q35Q1EQ35Q1Lp+01bO2S5EO2Q1EO2O2Q1=Q34Q35Q1EQ35Q1Lp+01cO2O2Q1EO2Q2YO2Q1GQ12Q1>Q34Q35Q1Lp+01dO2S5FQ1LO2S5GO2Q1=Q5GQ1zO2Q5Bp+01QQ12Q1>Q34Q35Q1Lp+01fO2S5HQ1LO2O2Q1=Q34Q35Q1Lp+01gO2S5IQ1LO2Q1zO2fAp+01IO1Q3VfDp+01JO1Q5:Q1hQ1iO1Q10Q1iO1Q1jQ1;O1Q1kQ1;O1Q1qQ1mQ1;O1Q1nQ1oQ1oQ1pQ1rQ1;Q2]Q1uQ1sQ1;Q5AO2O4Q1wO7Q1|Q21pB2123pB2124pB2125Q5Bf0pB2126pB212DpB212Ai2O2H6pB012Oi2P2H5pB012Pf1f0O2n2001000000121000000i2Q2H4pB012Qi2R2H3pB012Rf1f0O2n2001000000121000000i2S2H2pB012Si2T2H1pB012Tf1f0O2n2001000000121000000pB012<pB012:f1f0O2n2001000000121000000pB212@pB212ApB212EpB212DpB2127Q12Q2eQ1EO1Q13Q4tO1S5JO2S5Kg01GPS5LQ5KQ12Q2eQ1EO1Q1Mg01H7S5MQ1>Q1IO2S5NQ2mO2S5OO2S5Pg01HTS5QQ1;Q1;Q12Q1;f0pB0129Q12Q1;Q1;g01I9Q4@O1pB0128pB0129S5RQ2eQ1EO1Q2eQ1EO1Q1dQ1;Q2eQ1EO1O2S5SQ5JQ1;f0pB0129Q1MQ1;Q5MQ1>f0O2pB0129S5TQ1IO1S5UQ2mO2S5VO1g01IWS5Wg01J<S5XQ1;Q1;Q1;Q13Q13Q1;f0pB0129Q1;f0pB0129Q5XQ1dQ1;Q13f0O1O2pB0129S5YQ4tQ5Vg01J[S5ZQ5XQ5XQ5XQ1;Q1;Q1;g01KAS5[Q13Q13Q13Q1Mg01KaS5\Q4sQ1IO1Q5UQ5WQ1;Q5XQ1;Q1;Q4sQ1;f0pB0129Q13Q5Tg01LDQ1IQ1IQ1dQ1;Q1IO2O<S5]Q3AQ2mQ1dQ1;Q2mO2S5^OBO<O<S5_f0O4Q5PQ1fQ14Q11p+01TO2S5`O1Q12Q1>Q13Q5`O1O2g01M1Q1>Q1IO2S5aQ1<Q1GQ1=Q1>Q1IO2Q1AQ1;Q5NQ1IO3O2Q1GQ12Q1IQ1>O2Q1AQ1;Q5NQ1>O3O2O2S5bQ5NQ1;Q59Q5;Q5<Q5=Q3UQ3WQ3XQ3YQ1GQ12Q1>f_O2Q1=f_Q5>O2Q1=Q1>Q2YO2S5cfWQ12Q1>faO2Q1=fbQ5>O2Q1GQ12Q1>fgO2Q1=fgQ5>O2Q5cf_Q12Q1>fiO2S5dQ1=fjQ5>O2S5eQ1GQ12Q1>Q34Q35Q1EQ5FO2S5fQ1EO2S5gO2Q1=Q5gQ2YO2Q5cp+01AQ12Q1>Q34Q35Q1EQ5HO2Q1EO2O2Q1=Q34Q35Q1EQ5IO2Q1EO2Q2YO2Q1GQ12Q1>Q34Q35Q1Lp+01hO2S5hQ1LO2S5iO2Q1=Q5iQ1zO2Q5cp+01UQ12Q1>Q34Q35Q1Lp+01jO2S5jQ1LO2O2Q1=Q34Q35Q1Lp+01kO2Q1LO2Q1zO2fAp+01MO1Q3VfDp+01NO1Q5:Q1hQ1iO1Q10Q1iO1Q1jQ1;O1Q1kQ1;O1Q1qQ1mQ1;O1Q1nQ1oQ1oQ1pQ1rQ1;Q1tQ1xQ2]O4Q1wO7Q1|Q21pB2123pB2124pB2125Q5cf0pB2126i2U8__sat261pB212UpB212EpB012OpB012Pf1f0O2n2001000000121000000pB012QpB012Rf1f0O2n2001000000121000000pB012SpB012Tf1f0O2n2001000000121000000pB012<pB012:f1f0O2n2001000000121000000pB212ApB212EpB212DpB212Ui2V4z257pB212Vi2W4H257pB212WpB2127i2X7HfuelD0pB212XQ1=Q1>Q2eQ1EO1O2g01MSQ4tQ2eQ1EO1Q1DQ35Q1Lp+01UO2S5kQ1EO2Q4vQ5kO1Q4wQ5kO1f7f6f5f4f3f2f1f0O=Q1Gg01OES5lQ2eQ1EO1f7f6f4f3O5Q1;Q1AQ1;Q1Kf8f0O2Q1KQ1DQ35Q1Lp+01VO2Q1EO2f0O2O3pB1121O2Q1GQ5lQ2eQ1EO1f8f7f5f4O5Q1;Q1AQ1;Q1Kf9f0O2Q1KQ1DQ35Q1Lp+01WO2Q1EO2f0O2O3pB1121Q12Q3>Q1;Q30Q1KQ1Dp+01XQ1EO2f0O2Q1CQ1DQ35Q1EQ35Q1Lp+01XO2O2Q1EO2f0O2O2pB0121Q1>Q3IO3Q1MQ30Q3KQ3>Q1;Q1Uf0p+01WO2pB012CQ1>Q3IO3O2Q3MO2O2f0Q5lQ2eQ1EO1f:f9f7f6O5Q1;Q1AQ1;Q1Kf<f0O2Q1KQ1DQ35Q1Lp+01ZO2Q1EO2f0O2O3pB1121Q1;Q1_Q1;Q1KQ1DQ35Q1Lp+01[O2Q1EO2S5mf0O2Q1;Q1AQ1;f0Q1KQ1Dp+01\Q1EO2f1O2S5nO3pB0122Q1_Q46Q1Dp+01[Q1EO2S5oQ46Q1AQ1;Q1Kf0f1O2Q5nO3pB012HQ1dQ1;Q1KQ5of0O2S5pO2Q5mflO6Q1Kf=f0O2S5qf1f0O1O6pB0121Q1;Q1AQ1;Q5qQ5pO3pB1121g01PmS5rf9fbO2Q1<Q1=f9fbO2Q12fbf9O2S5sO2Q1<Q1=f:fcO2Q12fcf:O2Q12fdf;O2S5tf0Q1=f;fdO2Q44Q12fef<O2g01QRS5uQ2eQ1EO1f@f?f=f<f5feQ5LQ5KQ5PQ5_f:O4S5vQ5PQ1fQ14Q11p+01^O2S5wO1S5xQ12Q1>Q13Q5wO1O2S5yQ5aQ5bQ5NQ1;Q59Q5;Q5<Q5=Q3UQ3WQ3XQ3YQ1GQ5dQ1=fiQ5>O2S5zQ1GQ1=fEfnO2Q1=fnQ2YO2O2faQ12Q1>fkO2S5{Q1=flQ5>O2S5|Q1GQ12Q1>fqO2S5}Q1=fqQ5>O2S5~Q1GQ1=fIfrO2Q1=frQ2YO2O2fiQ12Q1>fsO2S60Q1=ftQ5>O2S61Q1GQ12Q1>Q34Q35Q1EQ35Q1Lp+01nO2S62O2Q1EO2S63O2S64Q1=Q63Q2YO2S65Q1GQ1=fMfvO2Q1=fvQ2YO2O2p+01KQ12Q1>Q34Q35Q1EQ35Q1Lp+020O2O2S66Q1EO2S67O2S68Q1=Q34Q35Q1EQ35Q1Lp+021O2S69O2Q1EO2S6:Q2YO2S6;Q1GQ12Q1>Q34Q35Q1Lp+022O2S6<Q1LO2S6=O2S6>Q1=Q6=Q1zO2S6?Q1GQ1=fQfzO2Q1=fzQ2YO2O2p+01_Q12Q1>Q34Q35Q1Lp+024O2S6@Q1LO2S6AO2S6BQ1=Q34Q35Q1Lp+025O2Q1LO2S6CQ1zO2S6DfAfQO1Q3VfDfRO1Q5:Q1;Q1;Q1;Q1;Q1hQ1iO1Q10Q1iO1g009NS6EQ1;Q6EQ1;Q1jQ1;O1f2Q6EQ1;Q6EQ1;Q2GQ1;f3O2S6Ff4Q1jQ1;O1O4f4Q1jQ1;O1O4O4f1Q6EQ1;Q1jQ1;O1f4Q6EQ1;Q6EQ1;Q2GQ1;f4O2S6Gf4Q1jQ1;O1O4f4Q1jQ1;O1O4O4O4S6HQ1kQ1;O1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ1qQ1mQ1;O1Q1nQ1oQ1oQ1pQ1rQ1;Q2KQ1xQ2JQ1;Q1YQ17O1O2S6IO4Q1wO7S6JQ2UQ1oO1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pg01S8S6KQ1mQ1;O1Q1nQ1oQ1oQ1pQ1qQ1mQ1;O1Q1nQ1oQ1oQ1pQ1rQ1;Q2JQ1;Q16Q5?O1O2Q2LQ1tO4S6LQ1wO7O6S6MQ2UQ1oO1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ6KQ1mQ1;O1Q1nQ1oQ1oQ1pQ1qQ1mQ1;O1Q1nQ1oQ1oQ1pQ1rQ1;Q2JQ1;Q5@O2Q2LQ1tO4S6NQ1wO7O6S6OQ2UQ1oO1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pg01S\S6PQ1mQ1;O1Q1nQ1oQ1oQ6KQ1mQ1;O1Q1nQ1oQ1og01T@S6QQ1qQ1mQ1;O1Q1nQ1oQ1oQ6QQ6LQ1wO7O6g01T`Q1mQ1;O1Q1nQ1oQ1oQ6QO5S6RO6S6SQ2UQ1oO1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ6PQ1mQ1;O1Q1nQ1oQ1oQ6KQ1mQ1;O1Q1nQ1oQ1oQ6QQ1qQ1mQ1;O1Q1nQ1oQ1oQ6QQ6NQ1wO7O6Q6RO6S6TQ2UQ1oO1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ1qQ1mQ1;O1Q1nQ1oQ1oQ1pQ1rQ1;Q6IQ1xQ2IQ1;Q1tQ2]O3S6UO4Q1wO7Q2UQ1oO1Q1lQ1mQ1;O1Q1nQ1oQ1oQ1pQ6JQ1qQ1mQ1;O1Q1nQ1oQ1oQ1pQ1rQ1;Q6IQ1xQ2]O4Q1wO7O7O8O8O8O8O8O8Q1|Q21pB2123pB2124pB2125pB012;i2Y4__x2pB012Yi2Z4__x3pB012Zi2[4__x4pB012[S6VQ1;Q1;Q1;Q1;Q1=f0f1O2S6WQ1AQ1;f4Q1>O3Q42pB1000S6XQ6XQ1AQ1OQ4:Q1Pf6Q1>O2O1Q1bO3S6YQ6YQ1=f6Q5>O2S6ZQ1GQ1=f6f7O2Q1=f7Q2YO2S6[O2pB1000pB1000pB1000pB1000pB1000pB1000pB112;pB112YpB112ZpB112[S6\f0Q1KQ1Dp+029Q1EO2S6]f|O2S6^Q1KQ6]p+01AO2S6_p+01AfWfKfifjfkflf;O:pB2126pB212UpB212EpB012OpB012Pf1f0O2n2001000000121000000pB012QpB012Rf1f0O2n2001000000121000000pB012SpB012Tf1f0O2n2001000000121000000pB012<pB012:f1f0O2n2001000000121000000pB212ApB212EpB212DpB212UpB212VpB212WpB2127pB212XO8Q1AQ1;Q1Kf@feO2Q1>O3Q2>Q1;Q1KfAffO2Q1;Q1AQ1;f0Q1>O3S6`pB0122S6af0Q1KQ1Dp+01_Q1EO2ffO2S6bf4ffO1O6Q1AQ1;Q6bQ1>O3fQf0O1i2\2HgpB212\pB212\O2i2]3HltpB012]f0O1Q5tQ5vQ5PQ5xQ5yQ5aQ5bQ5NQ1;Q59Q5;Q5<Q5=Q3UQ3WQ3XQ3YQ1GQ5dQ5zQ12fnfEO2faQ5{Q5|Q1GQ5}Q5~Q12frfIO2fiQ60Q61Q1GQ64Q65Q12fvfMO2p+01KQ68Q6;Q1GQ6>Q6?Q12fzfQO2p+01_Q6BQ6DfAfQO1Q3VfDfRO1Q5:Q1;Q1;Q1;Q1;Q1hQ1iO1Q10Q1iO1Q6HQ1kQ1;O1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ1qQ1mQ1;O1Q1nQ1oQ1oQ1pQ1rQ1;Q2KQ1uQ6IO4Q1wO7S6cQ2UQ1oO1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ6MQ2UQ1oO1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ6OQ2UQ1oO1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ6SQ2UQ1oO1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ6TQ2UQ1oO1Q6cO8O8O8O8O8Q1|Q21pB2123pB2124pB2125pB012;pB012YpB012ZpB012[S6dQ1;Q1;Q1;Q1;Q12f0f1O2S6eQ6XQ6XQ6YQ6YQ12f5f6O2pB1000pB1000pB1000pB1000pB1000pB112;pB112YpB112ZpB112[S6ff0Q6^Q6_fWp+01AfKfifjfkflO9pB2126pB212UpB212Ei2^2H7pB012^pB012Of1f0O2n2001000000121000000pB012PpB012Qf1f0O2n2001000000121000000pB012RpB012Sf1f0O2n2001000000121000000pB012TpB012<f1f0O2n2001000000121000000pB212ApB212EpB212DpB212UpB212VpB212WpB2127pB212XpB012:f0O1n200100000021100011000i2_1opB212_Q5sQ5rf:f_O2Q1<Q1=f:f_O2Q12f_f:O2S6gO2Q1<Q1=f;f`O2Q12f`f;O2Q12faf<O2S6hf0Q1=f<faO2Q44Q12fbf=O2Q5uQ2eQ1EO1fAf@f>f=f6fbQ5LQ5KQ5PQ5_f;O4S6iQ5PQ1fQ14Q11p+01_O2S6jO1S6kQ12Q1>Q13Q6jO1O2S6lQ5aQ5bQ5NQ1;Q59Q5;Q5<Q5=Q3UQ3WQ3XQ3YQ1GQ12Q1>fjO2S6mQ5eQ1GQ1=fFfkO2Q1=fkQ2YO2O2fbQ12Q1>flO2S6nQ1=fmQ5>O2S6oQ1GQ12Q1>frO2S6pQ1=frQ5>O2S6qQ1GQ1=fJfoO2Q1=foQ2YO2O2fjQ12Q1>ftO2S6rQ1=fuQ5>O2S6sQ1GQ12Q1>Q34Q35Q1EQ35Q1Lp+01oO2O2Q1EO2S6tO2S6uQ1=Q6tQ2YO2S6vQ1GQ1=fNfsO2Q1=fsQ2YO2O2p+01LQ12Q1>Q6:O2S6wQ1=Q34Q35Q1EQ6<O2Q1EO2Q2YO2S6xQ1GQ12Q1>Q34Q35Q1Lp+023O2S6yQ1LO2S6zO2S6{Q1=Q6zQ1zO2S6|Q1GQ1=fRfwO2Q1=fwQ2YO2O2p+01`Q12Q1>Q6CO2S6}Q1=Q34Q35Q1Lp+026O2S6~Q1LO2Q1zO2S70fAfRO1Q3VfDfSO1Q5:Q6VQ6\f0Q1KQ1Dp+02:Q1EO2S71f}O2S72Q1KQ71p+01BO2S73f}fXfKfjfkflfmf?O:pB2126pB212UpB212EpB012OpB012Pf1f0O2n2001000000121000000pB012QpB012Rf1f0O2n2001000000121000000pB012SpB012Tf1f0O2n2001000000121000000pB012<pB012:f1f0O2n2001000000121000000pB212ApB212EpB212DpB212UpB212VpB212WpB2127pB212XO8Q1AQ1;Q1KfAfbO2Q1>O3Q2>Q1;Q1KfBfcO2Q6af0Q1KQ1Dp+01`Q1EO2fcO2S74f5fcO1O6Q1AQ1;Q74Q1>O3fQf0O1pB212\pB212\O2pB012]f0O1Q6hQ6iQ5PQ6kQ6lQ5aQ5bQ5NQ1;Q59Q5;Q5<Q5=Q3UQ3WQ3XQ3YQ1GQ6mQ5eQ12fkfFO2fbQ6nQ6oQ1GQ6pQ6qQ12fofJO2fjQ6rQ6sQ1GQ6uQ6vQ12fsfNO2p+01LQ6wQ6xQ1GQ6{Q6|Q12fwfRO2p+01`Q6}Q70fAfRO1Q3VfDfSO1Q5:Q6dQ6ff0Q72Q73fXf}fKfjfkflfmO9pB2126pB212UpB212EpB012^pB012Of1f0O2n2001000000121000000pB012PpB012Qf1f0O2n2001000000121000000pB012RpB012Sf1f0O2n2001000000121000000pB012TpB012<f1f0O2n2001000000121000000pB212ApB212EpB212DpB212UpB212VpB212WpB2127pB212XpB012:f0O1n200100000021100011000pB212_Q6gQ1_Q1;g01UDS75f?f;Q2eQ1EO1O3S76Q1;Q12Q2mf0O2S77i2`6hlen0DpB012`g01VmS78g01XPS79f?f;O2Q1>Q3Ifdf`Q5LQ5KQ5PQ5_f9O4S7:Q5PQ1fQ14Q11p+01]O2S7;O1S7<Q12Q1>Q13Q7;O1O2S7=Q5aQ5bQ5NQ1;Q59Q5;Q5<Q5=Q3UQ3WQ3XQ3YQ1GQ12Q1>fhO2S7>Q1=fhQ5>O2S7?Q1GQ12Q1>fmO2S7@Q6oO2S7Af`Q6mQ1=fkQ5>O2S7BQ1GQ12Q1>fpO2S7CQ1=fpQ5>O2S7DQ1GQ5}Q5~O2S7EfhQ6pQ1=fsQ5>O2S7FQ1GQ12Q1>Q34Q35Q1EQ35Q1Lp+01mO2O2Q1EO2S7GO2S7HQ1=Q7GQ2YO2S7IQ1GQ12Q1>fuO2S7JQ6sO2S7Kp+01JQ6uQ1=Q67Q2YO2S7LQ1GQ12Q1>Q34Q69Q1LO2S7MO2S7NQ1=Q7MQ1zO2S7OQ1GQ12Q1>fyO2S7PQ1=fyQ5>O2O2p+01^Q6{Q1=Q6AQ1zO2S7QfAfPO1Q3VfDfQO1Q5:Q1;Q1hQ1iO1Q10Q1iO1Q2HQ1kQ1;O1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ1qQ1mQ1;O1Q1nQ1oQ1oQ1pQ1rQ1;Q2KQ1xQ6UO4Q1wO7S7RQ2UQ1oO1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ2VQ2UQ1oO1Q1lQ1mQ1;O1Q1nQ1oQ1oQ1pQ2VQ7RO7O8S7SO8Q1|Q21pB2123pB2124pB2125pB012;S7TQ1;Q1=f0Q5>O2S7UQ2WQ1GQ2XQ1=f2Q5>O2O2pB1000S7VpB1000pB112;S7Wf0p+01@f;f<O3pB2126pB212UpB212EpB012OpB012Pf1f0O2n2001000000121000000pB012QpB012Rf1f0O2n2001000000121000000pB012SpB012Tf1f0O2n2001000000121000000pB012<pB012:f1f0O2n2001000000121000000pB212ApB212EpB212DpB212UpB212VpB212WpB2127pB212XQ7:Q5PQ7<Q7=Q5aQ5bQ5NQ1;Q59Q5;Q5<Q5=Q3UQ3WQ3XQ3YQ1GQ7>Q7?Q1GQ5dQ5zO2f`Q6mQ7BQ1GQ7CQ7DQ7AfhQ6pQ7FQ1GQ7HQ7IQ7Ep+01JQ6uQ7LQ1GQ7NQ7OQ7Kp+01^Q6{Q7QfAfPO1Q3VfDfQO1Q5:Q7TQ7Wf0f{f?f@O3pB2126pB212UpB212EpB012OpB012Pf1f0O2n2001000000121000000pB012QpB012Rf1f0O2n2001000000121000000pB012SpB012Tf1f0O2n2001000000121000000pB012<pB012:f1f0O2n2001000000121000000pB212ApB212EpB212DpB212UpB212VpB212WpB2127pB212XfTg01Z5S7Xf?f;fdQ7:Q5PQ7<Q7=Q5aQ5bQ5NQ1;Q59Q5;Q5<Q5=Q3UQ3WQ3XQ3YQ1GQ7>Q7?Q1GQ7@Q12fmfDO2O2f`Q6mQ7BQ1GQ7CQ7DQ1GQ5}Q12fqfHO2O2fhQ6pQ7FQ1GQ7HQ7IQ1GQ7JQ12fufLO2O2p+01JQ6uQ7LQ1GQ7NQ7OQ1GQ7PQ12fyfPO2O2p+01^Q6{Q7QfAfPO1Q3VfDfQO1Q5:Q1;Q1;Q1;Q1;Q1hQ1iO1Q10Q1iO1Q6HQ1kQ1;O1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ6cQ2UQ1oO1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ6MQ2UQ1oO1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ6OQ2UQ1oO1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ6SQ2UQ1oO1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ6TQ2UQ1oO1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ2VQ2UQ1oO1Q1lQ1mQ1;O1Q1nQ1oQ1oQ1pQ2VQ6cO7O8O8O8O8O8O8Q1|Q21pB2123pB2124pB2125pB012;pB012YpB012ZpB012[S7YQ1;Q1;Q1;Q1;Q6eQ6XQ6XQ6YQ6YQ2RQ1GQ2FQ12f6f7O2O2pB1000pB1000pB1000pB1000pB1000pB1000pB112;pB112YpB112ZpB112[S7Zf0Q1KQ1Dp+028Q1EO2S7[f{O2S7\Q1KQ7[p+01@O2S7]fVp+01@fLfhfifjfkf<O:pB2126pB212UpB212EpB012OpB012Pf1f0O2n2001000000121000000pB012QpB012Rf1f0O2n2001000000121000000pB012SpB012Tf1f0O2n2001000000121000000pB012<pB012:f1f0O2n2001000000121000000pB212ApB212EpB212DpB212UpB212VpB212WpB2127pB212XQ1_Q1;Q1KQ1Dp+01]Q1EO2S7^fdO2Q1;Q25Q6`O1pB0122S7_fNQ1Kf?fdO2f2fdO1O6O5Q7Xf?f;f`Q7:Q5PQ7<Q7=Q5aQ5bQ5NQ1;Q59Q5;Q5<Q5=Q3UQ3WQ3XQ3YQ1GQ7>Q7?Q1GQ5dQ12fifDO2O2f`Q6mQ7BQ1GQ7CQ7DQ1GQ7@Q12fmfHO2O2fhQ6pQ7FQ1GQ7HQ7IQ1GQ5}Q12fqfLO2O2p+01JQ6uQ7LQ1GQ7NQ7OQ1GQ7JQ12fufPO2O2p+01^Q6{Q7QfAfPO1Q3VfDfQO1Q5:Q7YQ7Zf0Q7\Q7]fVf{fKfhfifjfkf@O:pB2126pB212UpB212EpB012OpB012Pf1f0O2n2001000000121000000pB012QpB012Rf1f0O2n2001000000121000000pB012SpB012Tf1f0O2n2001000000121000000pB012<pB012:f1f0O2n2001000000121000000pB212ApB212EpB212DpB212UpB212VpB212WpB2127pB212XQ1_Q1;Q1KQ7^f`O2Q7_fMQ1Kf?f`O2f2f`O1O6O5O:Q12Q2mQ76O2ef<g01[_S7`Q2eQ1EO1f?f>f<f;f4O6O6Q12Q2mf<O2Q1_Q1;Q75f@f<Q2eQ1EO1O3S7aQ1;Q12f0Q2YO2S7bpB012`g01]FQ3>Q1;Q49Q79fAf=f0O3O1i2a1spB012aS7cQ1>Q3IO3Q3>Q1;Q15Q17O1pB0129S7dQ1>Q3IO3Q2Yg01]hQ7cQ7dQ1>Q3IQ1;Q4Jg01_JQ79fBf>f1O3S7eO1Q1GQ12Q1>Q49Q7eO1S7fO2Q12Q7fQ15Q17O1O2O2Q5LQ5KQ5PQ5_f=O4Q5PQ1fQ14Q11p+01aO2S7gO1Q12Q1>Q13Q7gO1O2Q5aQ5bQ5NQ1;Q59Q5;Q5<Q5=Q3UQ3WQ3XQ3YQ1GQ6nQ5|Q12Q49Q79fLfHf;O3O1Q15Q17O1O2fdQ12Q1>fnO2Q1=foQ5>O2Q1GQ6rQ61Q12Q49Q79fPfLf?O3O1Q15Q17O1O2flQ12Q1>fvO2Q1=fwQ5>O2Q1GQ6wQ6;Q12Q49Q79fTfPfCO3O1Q15Q17O1O2p+01NQ12Q1>Q34Q35Q1EQ6yO2Q1EO2O2Q1=Q34Q35Q1EQ6@O2S7hQ1EO2Q2YO2Q1GQ6}Q6DQ12Q49Q79fXfTfGO3O1Q15Q17O1O2p+01bQ12Q1>Q34Q35Q1Lp+027O2Q1LO2O2Q1=Q34Q35Q1Lp+028O2S7iQ1LO2Q1zO2fAfTO1Q3VfDfUO1Q5:p-0Q1;Q1;Q1;Q1hQ1iO1Q10Q1iO1Q6EQ1;Q6EQ1;Q1jQ1;O1f3Q6EQ1;Q6EQ1;Q2GQ1;f2O2S7jf3Q1jQ1;O1O4f3Q1jQ1;O1O4O4f1Q6EQ1;Q1jQ1;O1f3Q6EQ1;Q6EQ1;Q6Ff3Q1jQ1;O1O4f3Q1jQ1;O1O4O4O4S7kQ1kQ1;O1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ1lQ1mQ1;O1Q1nQ1oQ1oQ1pg01`lS7lQ1mQ1;O1Q1nQ1oQ1oQ1pf5O6Q1qQ1mQ1;O1Q1nQ1oQ1oQ1pQ1rQ1;Q2KQ1uQ2fO4Q1wO7S7mO7Q2UQ1oO1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ6MQ2UQ1oO1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ6OQ2UQ1oO1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ6SQ2UQ1oO1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ6TQ2UQ1oO1Q7mO8O8O8O8O8Q1|Q21pB2123pB2124pB2125pB012;pB012YpB012Zi2b4__p1pB012bp-0Q1;Q1;Q1;Q1Gf3Q12f0Q15Q17O1O2O2Q1AQ1;f3Q1>O3Q42pB1000S7nQ7nQ1AQ1OQ4:Q1Pf5Q1>O2O1Q1bO3S7oQ7oQ12f5Q15Q17O1O2pB1000pB1000pB1000pB1000pB1000pB112;pB112YpB112ZpB112bf0Q12Q1>Q49Q79f^fZfMO3O1S7pO2Q1KQ1Dp+02<Q1EO2S7qp+01@O2Q1KQ7qp+01DO2Q7pfKflfmfnfoO9pB2126pB212UpB212EpB012^pB012Of1f0O2n2001000000121000000pB012PpB012Qf1f0O2n2001000000121000000pB012RpB012Sf1f0O2n2001000000121000000pB012TpB012<f1f0O2n2001000000121000000pB212ApB212EpB212DpB212UpB212VpB212WpB2127pB212XpB212:i2c2_HpB012cpB0121O5Q1_Q1;Q4GQ1;Q7bpB0122Q5vQ5PQ5xQ5yQ5aQ5bQ5NQ1;Q59Q5;Q5<Q5=Q3UQ3WQ3XQ3YQ1GQ5dQ5zQ12Q2YQ2YO2S7rfaQ5{Q5|Q1GQ5}Q5~Q7rfiQ60Q61Q1GQ64Q65Q7rp+01KQ68Q6;Q1GQ6>Q6?Q7rp+01_Q6BQ6DfAfQO1Q3VfDfRO1Q5:Q1hQ1iO1Q10Q1iO1Q1jQ1;O1Q1kQ1;O1Q1qQ1mQ1;O1Q1nQ1oQ1oQ1pQ1rQ1;Q2]Q1uQ2]O4Q1wO7Q1|Q21pB2123pB2124pB2125Q7rf0pB2126pB212UpB212EpB012OpB012Pf1f0O2n2001000000121000000pB012QpB012Rf1f0O2n2001000000121000000pB012SpB012Tf1f0O2n2001000000121000000pB012<pB012:f1f0O2n2001000000121000000pB212ApB212EpB212DpB212UpB212VpB212WpB2127pB212XQ3>Q1;Q15Q17O1pB0000Q1>Q3IO3g01aPQ1>Q3IO2O6O5Q12Q7aQ2YO2ef=Q7`Q2eQ1EO1f@f?f=f<f5O6O6Q12f=Q2YO2g01c8S7sQ3Bg01d\S7tQ1EO1fAf@f?f>f=g01f?S7uQ35Q1Lp+01_O2S7vO1g01gcS7wQ7vO1O9Q4yQ4yQ4~Q1;O2S7xQ1;O2S7yQ1dQ7yf0O2Q1AQ7yQ7sQ3BQ7tQ1EO1fBfAf@f?f>Q7uQ5CO1Q7wQ5CO1O9f0O3Q4yQ7xQ1;Q1AQ7yQ7sQ3BQ7tQ1EO1fDfCfBfAf@Q7uQ5EO1Q7wQ5EO1O9f0O3Q12Q3>Q1;Q30Q1KQ1Dp+01dQ1EO2f0O2Q1CQ1DQ5fQ1EO2f0O2O2pB0121Q1>Q3IO3Q1MQ30Q3KQ3>Q1;Q1Uf0p+01cO2pB012CQ1>Q3IO3O2Q3MO2O2i2d3E2DpB112df1Q7xQ4yQ4~Q1;Q1;Q1AQ7yQ7sQ3BQ7tQ1EO1fHfGfFfEfDQ7uQ5HO1Q7wQ5HO1O9Q54Q7xQ1;f1f0O4O3Q12Q3>Q1;Q30Q1KQ1Dp+01hQ1EO2f0O2Q1CQ1DQ35Q1EQ5hO2Q1EO2f0O2O2pB0121Q1>Q3IO3Q1MQ30Q3KQ3>Q1;Q1Uf0p+01gO2pB012CQ1>Q3IO3O2Q3MO2O2pB112dpB1122f0Q4~Q4yQ4}Q1;Q1;Q1;Q1AQ7yQ7sQ3BQ7tQ1EO1fLfKfJfIfHQ7uQ5jO1Q7wQ5jO1O9Q54Q7xQ1;Q54Q4~Q1;f2f1O4f0O4O3Q12Q3>Q1;Q30Q1KQ1Dp+01lQ1EO2f0O2Q1CQ1DQ35Q1EQ35Q1Lp+01lO2O2Q1EO2f0O2O2pB0121Q1>Q3IO3Q1MQ30Q3KQ3>Q1;Q1Uf0p+01kO2pB012CQ1>Q3IO3O2Q3MO2O2pB112dpB1122pB1122f0Q4}Q4yQ4|Q1;Q1;Q1;Q1;Q1AQ7yQ7sQ3BQ7tQ1EO1fPfOfNfMfLQ7uQ62O1Q7wQ62O1O9Q54Q7xQ1;Q54Q4~Q1;Q54Q4}Q1;f3f2O4f1O4f0O4O3Q12Q3>Q1;Q30Q1KQ1Dp+020Q1EO2f0O2Q1CQ1DQ66Q1EO2f0O2O2pB0121Q1>Q3IO3Q1MQ30Q3KQ3>Q1;Q1Uf0p+01oO2pB012CQ1>Q3IO3O2Q3MO2O2pB112dpB1122pB1122pB1122f0Q4|Q4yQ4{Q4zQ1;Q1;Q1;Q1;Q1AQ7yQ7sQ3BQ7tQ1EO1fTfSfRfQfPQ7uQ6<O1Q7wQ6<O1O9Q54Q7xQ1;Q54Q4~Q1;Q54Q4}Q1;Q54Q4|Q1;f4f3O4f2O4f1O4f0O4O3Q12Q3>Q1;Q30Q1KQ1Dp+024Q1EO2f0O2Q1CQ1DQ7hQ1EO2f0O2O2pB0121Q1>Q3IO3Q1MQ30Q3KQ3>Q1;Q1Uf0p+023O2pB012CQ1>Q3IO3O2Q3MO2O2pB112dpB1122pB1122pB1122pB1122f0Q4{Q4yQ46Q4zQ4zQ1;Q1;Q1;Q1;Q1AQ7yQ7sQ3BQ7tQ1EO1fXfWfVfUfTQ7uQ6~O1Q7wQ6~O1O9Q54Q7xQ1;Q54Q4~Q1;Q54Q4}Q1;Q54Q4|Q1;Q54Q4{Q4zf5f4O4f3O4f2O4f1O4f0O4O3Q12Q3>Q1;Q30Q1KQ7[f0O2Q1CQ1DQ35Q1EQ7iO2Q1EO2f0O2O2pB0121Q1>Q3IO3Q1MQ30Q3KQ3>Q1;Q1Uf0p+027O2pB012CQ1>Q3IO3O2Q3MO2O2pB112dpB1122pB1122pB1122pB1122pB1122f0Q46Q4zQ4zQ1;Q1;Q1;Q1;Q1AQ7yQ7sQ3BQ7tQ1EO1f[fZfYfXfWQ7uQ35Q1Lp+029O2S7zO1Q7wQ7zO1O9Q54Q7xQ1;Q54Q4~Q1;Q54Q4}Q1;Q54Q4|Q1;Q54Q4{Q4zQ54Q46Q4zf6f5O4f4O4f3O4f2O4f1O4f0O4O3f0Q1AQ7yQ7sQ3BQ7tQ1EO1f\f[fZfYfXQ7uQ35Q1Lp+02:O2S7{O1Q7wQ7{O1O9Q54Q7xQ1;Q54Q4~Q1;Q54Q4}Q1;Q54Q4|Q1;Q54Q4{Q4zQ54Q46Q4zf7f6O4f5O4f4O4f3O4f2O4f1O4O3Q2>Q1OQ48Q2mfZO2S7|Q1OQ1AQ7yQ1OQ7yf0Q54Q7xQ1;Q54Q4~Q1;Q54Q4}Q1;Q54Q4|Q1;Q54Q4{Q4zQ54Q46Q4zf^f]O4f\O4f[O4fZO4Q7uQ35Q1Lp+02<O2S7}O1S7~O4Q7wQ7}O1S80O4S81Q1OQ7yQ48Q2mQ1Mf[Q15Q17O1O2S82O2Q54Q7xQ1;Q54Q4~Q1;Q54Q4}Q1;Q54Q4|Q1;Q54Q4{Q4zQ54Q46Q4zg01iHS83f^Q1OQ1;g01jlS84fZQ2mO2S85Q1MfZQ15Q17O1O2S86Q1>n0100000020000S87Q15Q17O1O3S88g01kIS89f]Q82Q87O3S8:O4Q89f\Q87Q1>O3S8;O4Q82O4Q1OQ1;Q85Q86fZn0100000020000S8<O4g01lgS8=Q31Q7~Q15Q17O1O2O1S8>O4g01nES8?Q46Q1;Q7tQ1EO1Q8=Q31Q7wQ35Q1Lp+02=O2S8@O1S8AQ1Cf0Q1OQ1;Q84f[Q2mO2S8BQ82Q1>n0100000020000O2O2O1Q80i2e5streei2f2stn10112e00021012f00S8CO4Q1OQ7yQ48Q2mQ1MQ82Q15Q17O1O2S8DO2Q54Q7xQ1;Q54Q4~Q1;Q54Q4}Q1;Q54Q4|Q1;Q54Q4{Q4zQ54Q46Q4zQ83Q88Q1OQ1;Q84Q8<Q2mO2S8EQ1MQ8<Q15Q17O1O2S8FQ1>n0100000020000S8GQ15Q17O1O3S8HQ89Q8:Q8DQ8GO3S8IO4Q89Q8;Q8GQ1>O3S8JO4Q8DO4Q1OQ1;Q8EQ8FQ8<n0100000020000S8KO4Q8=Q31Q8>Q15Q17O1O2O1S8LO4Q8?Q46Q1;Q7tQ1EO1Q8=Q31Q8?Q46Q1;Q7tQ1EO1Q8=Q31Q7wQ35Q1Lp+02>O2S8MO1S8NQ1Cf0Q1OQ1;Q84f\Q2mO2S8OQ1Mf\Q15Q17O1O2S8PQ1>n0100000020000O2O2O1Q8An10112e00021012f00S8QQ1Cf0Q1OQ1;Q84Q1OQ1;Q8BQ82f[n0100000020000S8RQ2mO2S8SQ1MQ8RQ15Q17O1O2S8TQ1>n0100000020000O2O2O1Q8Cn10112e00021112f00S8UO4Q54Q7xQ1;Q54Q4~Q1;Q54Q4}Q1;Q54Q4|Q1;Q54Q4{Q4zQ54Q46Q4zQ83Q8HQ1OQ1;Q84Q8KQ2mO2S8VQ1MQ8KQ15Q17O1O2S8WQ1>n0100000020100S8XQ15Q17O1O3Q89Q8IQ1MQ8DQ15Q17O1O2S8YQ8XO3O4Q89Q8JQ8XQ1>O3O4Q8YO4Q1OQ1;Q8VQ8WQ8Kn0100000020101O4Q8=Q31Q8LQ15Q17O1O2O1O4Q8?Q46Q1;Q7tQ1EO1Q8=Q31Q8?Q46Q1;Q7tQ1EO1Q8=Q31Q8?Q46Q1;Q7tQ1EO1Q8=Q31Q7wQ35Q1Lp+02?O2S8ZO1S8[Q1Cf0Q1OQ1;Q84f]Q2mO2Q1Mf]Q15Q17O1O2Q1>n0100000020000O2O2O1Q8Nn10112e00021012f00Q1Cf0Q1OQ1;Q84Q1OQ1;Q8OQ8Pf\n0100000020000S8\Q2mO2Q1MQ8\Q15Q17O1O2Q1>n0100000020000O2O2O1Q8Qn10112e00021112f00Q1Cf0Q1OQ1;Q84Q1OQ1;Q8SQ8TQ8Rn0100000020000S8]Q2mO2Q1MQ8]Q15Q17O1O2Q1>n0100000020100O2O2O1Q8Un10112e00021112f01O4n0100000020101n0100000020101n0100000020101Q54Q7xQ1;Q54Q4~Q1;Q54Q4}Q1;Q54Q4|Q1;Q54Q4{Q4zQ54Q46Q4zf9f8O4f7O4f6O4f5O4f4O4f3O4S8^O3pB0120f0Q1bQ1VQ1AQ1OQ7|Q1bO3Q12Q2mf[O2pB1000Q12Q2mfZO2Q1AQ1OQ48Q2mf[O2Q1bO3pB1000Q4CQ2mfZO2fMO4O6Q1AQ7yQ54Q7xQ1;Q54Q4~Q1;Q54Q4}Q1;Q54Q4|Q1;Q54Q4{Q4zQ54Q46Q4zf]f\O4f[O4fZO4fYO4Q7uQ35Q1Lp+02;O2S8_O1O4Q7wQ8_O1O4Q54Q7xQ1;Q54Q4~Q1;Q54Q4}Q1;Q54Q4|Q1;Q54Q4{Q4zQ54Q46Q4zf8f7O4f6O4f5O4f4O4f3O4f2O4O3g01ngS8`Q7yQ1;Q7yQ4yQ7xQ1;Q1;f0f0n200112M00012012M122pB012FQ81Q8^f0O6Q1AQ1;Q80f3O3Q8`Q7yQ1;Q7yQ4yQ7xQ1;Q1;f0Q4yQ4~Q1;Q1;f1f0n200112M00012012M122n200112M00012012M122pB012FQ54Q7xQ1;Q54Q4~Q1;Q54Q4}Q1;Q54Q4|Q1;Q54Q4{Q4zQ54Q46Q4zf_f^O4f]O4f\O4f[O4Q7uQ8@O1S8aO4Q8AO4Q54Q7xQ1;Q54Q4~Q1;Q54Q4}Q1;Q54Q4|Q1;Q54Q4{Q4zQ54Q46Q4zf:f9O4f8O4f7O4f6O4f5O4f4O4f1O6Q1AQ1;Q8af5O3Q8`Q7yQ1;Q7yQ4yQ7xQ1;Q1;f0Q4yQ4~Q1;Q1;f1Q4yQ4}Q1;Q1;f1f0n200112M00012012M122n200112M00012012M122n200112M00012012M122pB012FQ54Q7xQ1;Q54Q4~Q1;Q54Q4}Q1;Q54Q4|Q1;Q54Q4{Q4zQ54Q46Q4zf`f_O4f^O4f]O4f\O4Q7uQ8MO1O4Q8NO4Q54Q7xQ1;Q54Q4~Q1;Q54Q4}Q1;Q54Q4|Q1;Q54Q4{Q4zQ54Q46Q4zf;f:O4f9O4f8O4f7O4f6O4f5O4f2O6Q1AQ1;f\f7O3Q8`Q7yQ1;Q7yQ4yQ7xQ1;Q1;f0Q4yQ4~Q1;Q1;f1Q4yQ4}Q1;Q1;f1Q4yQ4|Q1;Q1;f1f0n200112M00012012M122n200112M00012012M122n200112M00012012M122n200112M00012012M122pB012FQ54Q7xQ1;Q54Q4~Q1;Q54Q4}Q1;Q54Q4|Q1;Q54Q4{Q4zQ54Q46Q4zfaf`O4f_O4f^O4f]O4Q7uQ8ZO1O4Q8[O4Q54Q7xQ1;Q54Q4~Q1;Q54Q4}Q1;Q54Q4|Q1;Q54Q4{Q4zQ54Q46Q4zf<f;O4f:O4f9O4f8O4f7O4f6O4f3O6Q1AQ1;f^f9O3Q8`Q7yQ4zQ7yQ4yQ7xQ1;Q4zf0Q4yQ4~Q1;Q4zf1Q4yQ4}Q1;Q4zf1Q4yQ4|Q1;Q4zf1Q4yQ4{Q4zQ4zf1f0n200112M00012012M122n200112M00012012M122n200112M00012012M122n200112M00012012M122n200112M00012012M122pB012FQ54Q7xQ1;Q54Q4~Q1;Q54Q4}Q1;Q54Q4|Q1;Q54Q4{Q4zQ54Q46Q4zfbfaO4f`O4f_O4f^O4Q7uQ35Q1Lp+02@O2S8bO1O4Q7wQ8bO1O4Q54Q7xQ1;Q54Q4~Q1;Q54Q4}Q1;Q54Q4|Q1;Q54Q4{Q4zQ54Q46Q4zf=f<O4f;O4f:O4f9O4f8O4f7O4f4O6Q1AQ4zf`f;O3Q8`Q7yQ4zQ7yQ4yQ7xQ1;Q4zf0Q4yQ4~Q1;Q4zf1Q4yQ4}Q1;Q4zf1Q4yQ4|Q1;Q4zf1Q4yQ4{Q4zQ4zf1Q4yQ46Q4zQ4zf1f0n200112M00012012H122n200112M00012012M122n200112M00012012M122n200112M00012012M122n200112M00012012M122n200112M00012012M122pB012FQ54Q7xQ1;Q54Q4~Q1;Q54Q4}Q1;Q54Q4|Q1;Q54Q4{Q4zQ54Q46Q4zfcfbO4faO4f`O4f_O4Q7uQ35Q1Lp+02AO2S8cO1O4Q7wQ8cO1O4Q54Q7xQ1;Q54Q4~Q1;Q54Q4}Q1;Q54Q4|Q1;Q54Q4{Q4zQ54Q46Q4zf>f=O4f<O4f;O4f:O4f9O4f8O4f5O6Q1AQ4zfbf=O3Q8`Q7yQ46Q7yQ4yQ7xQ1;Q46f0Q4yQ4~Q1;Q46f1Q4yQ4}Q1;Q46f1Q4yQ4|Q1;Q46f1Q4yQ4{Q4zQ46f1Q4yQ46Q4zQ46f1f1n200112M00012012H122n200112M00012012M122n200112M00012012M122n200112M00012012M122n200112M00012012M122n200112M00012012M122pB012FQ54Q7xQ1;Q54Q4~Q1;Q54Q4}Q1;Q54Q4|Q1;Q54Q4{Q4zQ54Q46Q4zfdfcO4fbO4faO4f`O4Q7uQ35Q1Lp+02BO2S8dO1O4Q7wQ8dO1O4Q54Q7xQ1;Q54Q4~Q1;Q54Q4}Q1;Q54Q4|Q1;Q54Q4{Q4zQ54Q46Q4zf?f>O4f=O4f<O4f;O4f:O4f9O4f6O6Q1AQ46fdf?O3Q1AQ46fef@O3Q1AQ4zfef@O3S8eQ8eQ1AQ1;fef@O3S8fQ8fQ1AQ1;Q7uQ35Q1Lp+02HO2O1f@O3Q1AQ1;Q7wQ35Q1Lp+02IO2O1f@O3f3i2g3_H4pB012gi2h3_H3pB012hi2i3_H2pB012ipB012Gi2j3_H1pB012ji2k3_H0pB012kpB012cf0O1pB212:f0O1pB212:f0O1pB212:f0O1pB212:f0O1pB212:f0O1pB212:f0O1pB212:i2l3E2'pB212lpB212lQ1AQ1;fYf4O3g01oDS8gQ4sg020fS8hO1g022JS8if8g023kS8jQ4sQ8hO1f8f6f7f5g025PS8kf5Q2mO2O6f6f5Q8hQ2eQ1EO1O6O2Q8?g025mS8lO1Q1dQ8?Q8lO1f0O2Q1AQ8?Q8lO1Q8gQ4sQ8hO1Q8if9Q8jQ4sQ8hO1f9f7f8f6Q8kf6Q2mO2O6f7f6Q8hQ2eQ1EO1O6O2f0O3Q8?Q8lQ1AQ8?Q8lO1Q8gQ4sQ8hO1Q8if;Q8jQ4sQ8hO1f;f9f:f8Q8kf8Q2mO2O6f9f8Q8hQ2eQ1EO1O6S8mO2f0O3Q12Q3>Q1;Q30Q1KQ1Dp+02@Q1EO2f0O2Q1CQ1DQ35Q1EQ8bO2Q1EO2f0O2O2pB0121Q1>Q3IO3Q1MQ30Q3KQ3>Q1;Q1Uf0p+02?O2pB012CQ1>Q3IO3O2Q3MO2O2i2m6EloopDpB112mf1Q8lQ1AQ8?Q8lO1Q8gQ4sQ8hO1Q8if<Q8jQ4sQ8hO1f<f:f;f9Q8kf9Q2mO2O6f:f9Q8hQ2eQ1EO1O6O2g027NQ8lf0O2O3Q1;Q3mQ1_Q46Q1Dp+02BQ1EO2S8nQ46Q12Q1>Q1Kf0f2O2S8oO2pB012HQ1_Q1;Q1Uf1p+02AO2Q1;Q1HpB0122g0280S8pf1p+02AO2Q1KQ8nf1O2p+026f1f0O2O6Q1DQ8dQ1EO2S8qp+01TO6i2n2HnpB012npB012KQ1;Q3mQ12Q1>Q1KQ8qf1O2O2pB1000pB112KQ1_Q1;Q3>Q1;Q1Uf0p+02AO2pB012CS8rQ1>Q3IO3S8sQ1;Q12f0Q15Q1YQ1YQ1YQ3LO1O1O1O1S8tO2pB0122g029Mp+02@p+02?O2Q12Q8sQ3>Q1;Q1Nf0p+02AO2i2o1cpB012oQ15Q16Q1\O1O1S8uQ3HO3O2g02:np+02Ap+02@O2Q1AQ1;Q1MQ3>Q1;Q1Nf0p+02BO2pB012oS8vQ1>Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3?Q3IO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S8wO3Q3>Q8vQ8uQ3HO3O2Q13Q14Q11p+02AO2O1O3g02<LS8xQ1;Q1Nf0p+02CO2pB012oS8yQ1>Q8wQ1;Q1GQ1HQ1=f0Q1MQ1>Q13Q8wO1O2O2O2g02>2f1p+02DO2pB0000pB0121O4Q12Q1>Q3>Q8yQ1>Q8wO3O2Q5LQ5KQ5PQ5_f`O4Q5PQ1fQ14Q11p+02DO2S8zO1Q12Q1>Q13Q8zO1O2Q5aQ5bQ5NQ1;Q59Q5;Q5<Q5=Q3UQ3WQ3XQ3Yg02?OS8{fFQ2mO2Q12Q1>fFO2S8|Q2tQ12Q1>Q8kfHQ2mO2S8}O2pB1000pB1000g02@@S8~fGQ2mO2Q25Q1AQ1;Q2mQ1>O3S90O1S91Q1AQ1;fHQ1MQ30Q2mQ8}O2g02@aS92fHQ2mO2S93O2O3pB1000g02AAS94fHQ2mO2Q2oQ1GQ12Q1>Q92fIQ2mO2S95O2Q1=Q95Q2mO2O2pB1000g02AhS96fIQ2mO2Q1=Q2mQ1>O2S97Q1GQ1=Q2mQ92fJQ2mO2S98O2Q12Q98Q1>O2O2pB1000g02BOS99fJQ2mO2Q90Q1AQ1;Q8kfKQ2mO2S9:Q1>O3pB1000g02C5S9;fKQ2mO2Q90Q1AQ1;Q92fLQ2mO2S9<fLO3pB1000Q8kfLQ2mO2S9=Q1;Q92fMQ2mO2S9>Q1;Q1GQ12Q1>p+01XO2Q1=p+01XQ5>O2Q12Q3>Q1;Q1Uf0p+02UO2pB012CQ1>Q3IO3Q8tO2p+01PQ12Q1>p+01ZO2S9?Q1=p+01[Q5>O2S9@Q1GQ12Q1>p+01`O2Q1=p+01`Q5>O2Q12Q3>Q1;Q1Uf0p+02YO2pB012CQ1>Q3IO3Q8tO2p+01XQ12Q1>p+01bO2S9AQ1=p+01cQ5>O2S9BQ1GQ12Q1>Q34Q35Q1EQ35Q1Lp+02\O2O2S9CQ1EO2S9DO2Q1=Q9DQ2YO2Q12Q3>Q1;Q1Uf0p+02]O2pB012CQ1>Q3IO3Q8tO2p+029Q12Q1>Q34Q35Q1EQ35Q1Lp+02^O2O2Q1EO2S9EO2S9FQ1=Q34Q35Q1EQ35Q1Lp+02_O2S9GO2Q1EO2S9HQ2YO2S9IQ1GQ12Q1>Q34Q35Q1Lp+02`O2S9JQ1LO2S9KO2Q1=Q9KQ1zO2Q12Q3>Q1;Q1Uf0p+02aO2pB012CQ1>Q3IO3Q8tO2p+02MQ12Q1>Q34Q35Q1Lp+02bO2S9LQ1LO2S9MO2S9NQ1=Q34Q35Q1Lp+02cO2Q1LO2S9OQ1zO2S9PfEp+01@O1Q1GQ12Q1>f@O2S9QQ1=f@Q2mO2O2S9RfJp+01AO1Q3VfMp+01BO1Q5:Q1GQ12Q1>fCO2S9SQ1=fCQ2mO2S9TQ12Q3>Q1;Q1Uf0p+02hO2pB012CQ1>Q3IO3Q8tO2f2Q12Q1>fEO2S9UQ1=fFQ2mO2S9Vp-0p-0Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;g02C[S9WQ1ig02D;S9Xg02DgS9YQ1;g02EPS9ZQ1;Q3GO2S9[Q9YQ1;Q9ZQ1;Q3FO2S9\Q9YQ1;Q9ZQ1;Q3EO2S9]Q9YQ1;Q9ZQ1;Q3?Q3@O1O2S9^Q9ZQ1;Q3@O2S9_O3O3O3O3g02F9S9`O2S9aQ9WQ1iQ9aQ9WQ1iQ9aQ9WQ1iQ9aQ1hQ1iO1O3O3O3O3Q10Q1iO1Q6EQ1;Q6EQ1;Q6EQ1;Q6EQ1;Q1jQ1;O1f8Q2GQ1;f8O2S9bO4f8Q1jQ1;O1O4f2Q6EQ1;Q6EQ1;Q2GQ1;f5O2S9cf4Q1jQ1;O1O4S9df3Q1jQ1;O1O4O4f1Q6EQ1;Q1jQ1;O1f8Q6EQ1;Q6EQ1;Q2GQ1;f6O2S9ef8Q1jQ1;O1O4f8Q6EQ1;Q2GQ1;f7O2S9ff8Q1jQ1;O1O4O4O4O4Q1kQ1;O1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ1qQ1mQ1;O1Q1nQ1oQ1oQ1pQ1rQ1;Q1tQ1uQ2JQ1;Q1YQ1YQ1YQ16Q17O1O1S9gO1S9hO1O2S9iO4Q1wO7Q2UQ1oO1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ1qQ1mQ1;O1Q1nQ1oQ1oQ1pQ1rQ1;Q2IQ1;Q9iQ2JQ1;Q16Q16Q3JO1S9jO1O2S9kO3Q2LQ6IO4Q1wO7Q2UQ1oO1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ1qQ1mQ1;O1Q1nQ1oQ1oQ1pQ1rQ1;Q2KQ1uQ9kO4Q1wO7Q2UQ1oO1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ6MQ2UQ1oO1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ6OQ2UQ1oO1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ6SQ2UQ1oO1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ6TQ2UQ1oO1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ1lQ1mQ1;O1Q1nQ1oQ1oQ1pQ1qQ1mQ1;O1Q1nQ1oQ1oQ1pQ1rQ1;Q2fQ1uQ2JQ1;Q1YQ3JO1S9lO2O4Q1wO7S9mQ7lQ1mQ1;O1Q1nQ1oQ1oQ1pf:O6O7Q2UQ1oO1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ1lQ1mQ1;O1Q1nQ1oQ1oQ1pQ1qQ1mQ1;O1Q1nQ1oQ1oQ1pQ1rQ1;Q2fQ1uQ2JQ1;Q9gO2O4Q1wO7S9nQ7lQ1mQ1;O1Q1nQ1oQ1oQ1pf;O6S9oO7Q2UQ1oO1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ1qQ1mQ1;O1Q1nQ1oQ1oQ1pQ1rQ1;Q6IQ1uQ1sQ1;Q1:O2O4Q1wO7Q2UQ1oO1Q1qQ1mQ1;O1Q1nQ1oQ1oQ1pQ1rQ1;Q2KQ1uQ1sQ1;Q8tO2O4Q1wO7O8O8O8O8O8O8O8O8O8O8Q1|Q21pB2123pB2124pB2125pB012;pB012YpB012ZpB012[i2p4__x5pB012pi2q4__x6pB012qi2r4__x7pB012ri2s4__x8pB012spB012bi2t4__p2pB012tp-0p-0Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q4[Q1AQ1;Q1Mf8f7O2f2O3Q12f2f8O2Q1AQ1;f8Q1>O3Q42pB1000S9pQ9pQ1AQ1OQ4:Q1Pf:Q1>O2O1Q1bO3S9qQ9qQ1GQ12Q15Q17O1f:O2S9rf?O2Q1GQ9rfAO2Q12f:Q1:O2Q12f:Q8tO2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB112;pB112YpB112ZpB112[pB112ppB112qpB112rpB112spB112bpB112tf0Q2kQ3fQ3>Q1;Q1Nf0p+02lO2pB012oS9sQ1>Q8wO3Q3>Q9sQ8uQ3HO3Q1KQ1Dp+02lQ1EO2S9tp+020O2Q1KQ9tp+024O2Q2jQ1EO1Q2jQ1LO1Q13Q14Q11p+02kO2O1Q3>Q1;Q1Uf0p+02lO2pB012CQ1>Q3IO3fXfYfZp+01]p+01^p+01_p+01`p+02Np+02^p+02iODpB2126i2u3H15pB012upB012Rf1f0O2n2001000010121000000i2v8__sat262pB212vpB212DpB212Ri2w3H14pB012wi2x3H13pB012xf1f0O2n2001000010121000000i2y3H12pB012yi2z3H11pB012zf1f0O2n2001000010121000000i2{3H10pB012{i2|2H9pB012|f1f0O2n2001000010121000000i2}2H8pB012}pB012^f1f0O2n2001000010121000000i2~1rpB212~i302q0pB2130pB212OpB212PpB212QpB212RpB212SpB212ApB212EpB212DpB212UpB212vpB212VpB212WpB2127pB212XpB212TpB212<pB212:Q3>Q1;Q1KQ8qf0O2pB012KS9uQ1>Q3IO3g02FeS9vQ9uQ8rQ1>Q3IQ1;Q4JQ1_Q46Q1Dp+02CQ1EO2Q46Q1AQ1;Q8oQ1Uf2p+02CO2O3pB012Hp+027f1Q5LQ5KQ5PQ5_f_O4Q5PQ1fQ14Q11p+02CO2S9wO1Q12Q1>Q13Q9wO1O2Q5aQ5bQ5NQ1;Q59Q5;Q5<Q5=Q3UQ3WQ3XQ3YQ8{fEQ2mO2Q9UQ2tQ12Q1>Q8kfGQ2mO2S9xO2pB1000pB1000Q8~fFQ2mO2Q91Q1AQ1;fGQ1MQ30Q2mQ9xO2Q92fGQ2mO2O2O3pB1000Q94fGQ2mO2Q2oQ1GQ12Q1>Q93O2Q1=Q93Q2mO2O2pB1000Q96fHQ2mO2Q97Q1GQ1=Q2mQ95O2Q12Q95Q1>O2O2pB1000Q99fIQ2mO2Q90Q1AQ1;Q8kfJQ2mO2S9yQ1>O3pB1000Q9;fJQ2mO2Q90Q1AQ1;Q92fKQ2mO2S9zfKO3pB1000Q9:Q1;Q9<Q1;Q1GQ12Q1>fAO2S9{Q1=fAQ5>O2S9|Q1GQ12Q1>fBO2S9}Q1=fBQ2YO2O2S9~f@Q9SQ1=fDQ5>O2Q1GQ12Q1>p+01[O2S:0Q9@Q1GQ8|Q1=fFQ2YO2S:1O2S:2p+01SQ12Q1>p+01]O2S:3Q1=p+01^Q5>O2Q1GQ12Q1>p+01cO2S:4Q9BQ1GQ12Q1>fJO2S:5Q1=fJQ2YO2O2S:6p+01[Q12Q1>p+01eO2Q1=p+01fQ5>O2Q1GQ12Q1>Q9HO2S:7Q9IQ1GQ12Q1>fNO2S:8Q1=fNQ2YO2O2p+02<Q12Q1>Q34Q35Q1EQ35Q1Lp+02aO2S:9O2Q1EO2S::O2Q1=Q34Q35Q1EQ9LO2Q1EO2Q2YO2Q1GQ12Q1>Q9OO2S:;Q9PQ1GQ12Q1>fRO2Q1=fRQ2YO2O2p+02PQ12Q1>Q34Q35Q1Lp+02eO2Q1LO2S:<O2Q1=Q34Q35Q1Lp+02fO2Q1LO2Q1zO2fIp+01CO1Q1GQ12Q1>fDO2S:=Q1=fDQ2mO2O2fNp+01DO1Q3VfQp+01EO1Q5:Q1GQ12Q1>fGO2S:>Q1=fGQ2mO2Q1GQ12Q1>fYO2Q1=fYQ2YO2O2f2Q12Q1>fIO2S:?Q1=fJQ2mO2Q1;Q1;Q1;Q1hQ1iO1Q10Q1iO1Q7kQ1kQ1;O1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ7RQ2UQ1oO1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ2VQ2UQ1oO1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ6MQ2UQ1oO1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ6OQ2UQ1oO1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ6SQ2UQ1oO1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ6TQ2UQ1oO1Q2_O8O8O8O8O8O8S:@Q1|Q21pB2123pB2124pB2125pB012;pB012YpB012ZQ1;Q1;Q1;Q7UQ2WQ6XQ6XQ6YQ6YQ1GQ2FQ1=f6Q2YO2O2pB1000pB1000pB1000pB1000pB1000pB1000pB112;pB112YpB112ZS:Af0Q1KQ1Dp+02oQ1EO2S:Bp+023O2Q1KQ:Bp+027O2f]fHfIp+01`p+01ap+01bp+01cO9pB2126pB012wpB012<f1f0O2n2001000000121000000pB212vpB212DpB212<pB012xpB012yf1f0O2n2001000000121000000pB012zpB012{f1f0O2n2001000000121000000pB012|pB012}f1f0O2n2001000000121000000pB012^pB012Of1f0O2n2001000000121000000pB012PpB012Qf1f0O2n2001000000121000000pB212~pB2130pB212RpB212SpB212TpB212<pB212:pB212ApB212EpB212DpB212UpB212vpB212VpB212WpB2127pB212XO2Q1DQ35Q1Lp+02CO2S:CQ1EO2p+01UO6i313Hp'pB0131i322p'pB0132O5O6Q12Q3>Q9uQ1>Q4sQ2eQ1EO1O1S:DO3Q8tO2Q1;Q3mQ1AQ1Og02HHQ35Q1Lp+02DO2S:EQ1Ef1O3Q1bO3S:FQ5LQ5KQ5PQ5_faO4Q5PQ1fQ14Q11p+02EO2S:GO1Q12Q1>Q13Q:GO1O2Q5aQ5bQ5NQ1;Q59Q5;Q5<Q5=Q3UQ3WQ3XQ3YQ8{fGQ2mO2Q:>Q2tQ12Q1>Q8kfIQ2mO2S:HO2pB1000pB1000Q8~fHQ2mO2Q91Q1AQ1;fIQ1MQ30Q2mQ:HO2Q95O2O3pB1000Q94fIQ2mO2Q2oQ1GQ12Q1>Q98O2Q1=Q98Q2mO2O2pB1000Q96fJQ2mO2Q97Q1GQ1=Q2mQ9zO2Q12Q9zQ1>O2O2pB1000Q99fKQ2mO2Q90Q1AQ1;Q9=Q1>O3pB1000Q9;fLQ2mO2Q90Q1AQ1;Q9>fMO3pB1000Q8kfMQ2mO2S:IQ1;Q92fNQ2mO2S:JQ1;Q1GQ12Q1>p+01YO2Q1=p+01YQ5>O2Q1GQ12Q15Q17O1Q3KO2Q12Q3KQ1?O2O2S:Kp+01QQ:0Q1=p+01\Q5>O2Q1GQ12Q1>p+01aO2Q1=p+01aQ5>O2Q:Kp+01YQ:4Q1=p+01dQ5>O2Q1GQ12Q1>Q34Q35Q1EQ35Q1Lp+02]O2O2Q1EO2S:LO2S:MQ1=Q:LQ2YO2S:NQ:Kp+02:Q:7Q1=Q34Q35Q1EQ9JO2S:OQ1EO2S:PQ2YO2Q1GQ12Q1>Q34Q:9Q1LO2S:QO2Q1=Q:QQ1zO2Q:Kp+02NQ:;Q1=Q34Q35Q1Lp+02dO2S:RQ1LO2S:SQ1zO2fEp+01AO1Q9RfJp+01BO1Q3VfMp+01CO1Q5:Q1GQ9SQ9TQ:Kf2Q9UQ9VQ1hQ1iO1Q10Q1iO1Q1jQ1;O1Q1kQ1;O1Q1lQ1mQ1;O1Q1nQ1oQ1oQ1pQ1qQ1mQ1;O1Q1nQ1oQ1oQ1pQ1rQ1;Q2fQ1uQ1sQ1;Q3KO2S:TO4Q1wO7Q1qQ1mQ1;O1Q1nQ1oQ1oQ1pQ1rQ1;Q:TQ1uQ2gO4Q1wO7O7Q1|Q21pB2123pB2124pB2125Q:Kf0pB2126pB012ypB012<f1f0O2n2001000000121000000pB212vpB212DpB212<pB012zpB012{f1f0O2n2001000000121000000pB012|pB012}f1f0O2n2001000000121000000pB012^pB012Of1f0O2n2001000000121000000pB012PpB012Qf1f0O2n2001000000121000000pB212~pB2130pB212RpB212SpB212TpB212<pB212:pB212ApB212EpB212DpB212UpB212vpB212VpB212WpB2127pB212XQ1GQ12Q15Q17O1g02IcS:Uf2O1O2Q12Q:Uf2O1Q1?O2O2S:VepB012kpB012cpB012KQ1;Q3mQ:FQ:VpB1000pB1000pB112Kg02K>Q1EQ:Cfefdfcfbfaf@f?f>f=f<f;f:f4Q:Up+01fQ1dQ1;Q1?O2p+01hf2f1f`fUf9f3f0g02LiQ:CO1OKQ12g02NPS:WQ:CQ1EQ1;Q1CQ1DQ35Q1EQ:EO2Q1EO2f0O2pB012KO3Q1MQ:WQ:CQ1EQ:UO3g02OkQ1EO1O2O2Q2>Q46Q1DQ:EQ1EO2Q46Q12Q3>Q1;Q30Q1Kf1f0O2S:XQ1CQ1DQ35Q1EQ35Q1Lp+02FO2O2Q1EO2f0O2O2pB012KQ1>Q3IO3Q1MQ3>Q1;Q30Q:XQ3KO2pB012KQ1>Q3IO3Q3MO2O2pB012Hf0Q1Dp+02DQ1EO2p+01VO6Q12Q3>Q1;Q30Q1KQ1Dp+02EQ1EO2f0O2S:YQ1CQ1DQ35Q1EQ35Q1Lp+02EO2O2Q1EO2f0O2O2pB012KQ1>Q3IO3Q1MQ3>Q1;Q30Q:YQ3KO2pB012KQ1>Q3IO3Q3MO2O2Q1_Q1;Q3>Q1;Q30Q3KQ1Uf0p+02EO2S:ZO2pB012CS:[Q1>Q3IO3Q1;Q1AQ1;f0Q30Q3KQ3>Q1;Q1Uf0p+02FO2pB012CQ1>Q3IO3O2O3pB0122g02QCQ3KQ1;Q:ZpB012CS:\Q1>Q3IO4Q3>Q1;Q30Q1KQ1Dp+02FQ1EO2f0O2Q3KO2pB012KS:]Q1>Q3IO3S:^Q9vQ:]Q:[Q1>Q3IQ1;Q4JQ1_Q1;Q1Uf1p+02FO2S:_Q1;Q1AQ1;Q30f0Q3KO2Q30Q3KQ1Uf2p+02GO2S:`O2O3pB0122Q1hQ4yg02ReS:aQ1;O1Q:aQ1;O1O2S:bO1Q10Q:bO1Q9WQ1;Q:`Q1hQ1;O1O3Q10Q1;O1g02SOg02T>S:cf0f1g02TmS:dQ1;g02UWQ1;Q17O2S:eg02VAQ1;Q3KO2S:fO3S:gQ:dQ1;Q:fQ:eO3S:hQ43Q1~Q1AQ1Og02VkQ1;Q1>Q15Q17O1Q1MQ30Q31g02W\S:iQ1Pg02X9S:jf1O:Q10Q4yQ4yQ1;g02XZO2g02YBQ1;O1O2O1g02YjQ1;Q1Pg02ZPS:kQ1;Q1>Q15Q17O1Q1MQ30Q31Q:iQ1PQ:jQ:cf0Q:gO<Q:kQ1;Q1>Q15Q17O1Q1MQ30Q31Q:iQ1PQ:jQ:cf0Q:hO<O4i333lmppB2133Q1bO3dO7i347fv_listpB2134i358hyp_listpB2135Q1AQ1;Q30Q:_Q3KO2Q30Q3KQ:_O2O3eQ1KQ1Dp+02GQ1EO2f1O2p+02;f1Q5LQ5KQ5PQ5QQ1;Q1;Q12Q1;f0pB0129Q12Q5RQ2eQ1EO1Q2eQ1EO1Q5SQ5JQ5OQ5WQ5XQ1;Q1;Q1;Q13Q13Q1;f0pB0129Q1;f0pB0129Q5YQ4tQ5OQ5ZQ5XQ5XQ5XQ1;Q1;Q1;Q5[Q13Q13Q13Q1MQ5\Q4sQ1IO1Q5NQ5]Q3AQ2mQ5^OBO<O<fcO4Q5PQ1fQ14Q11p+02GO2S:lO1Q12Q1>Q13Q:lO1O2Q5aQ5bQ5NQ1;Q59Q5;Q5<Q5=Q3UQ3WQ3XQ3YQ8{fIQ2mO2Q:?Q2tQ12Q1>Q9:O2pB1000pB1000Q8~fJQ2mO2Q91Q1AQ1;fKQ1MQ30Q2mQ9:O2Q9zO2O3pB1000Q94fKQ2mO2Q2oQ1GQ12Q1>Q9<O2Q1=Q9<Q2mO2O2pB1000Q96fLQ2mO2Q97Q1GQ1=Q2mQ9>O2Q12Q9>Q1>O2O2pB1000Q99fMQ2mO2Q90Q1AQ1;Q8kfNQ2mO2S:mQ1>O3pB1000Q9;fNQ2mO2Q90Q1AQ1;Q92fOQ2mO2S:nfOO3pB1000Q8kfOQ2mO2Q1;Q92fPQ2mO2Q1;Q1GQ9{Q9|Q9~f@Q1GQ:3Q1=p+01]Q5>O2S:oQ1GQ:=Q1=fDQ2YO2S:pO2p+01UQ1GQ:4Q9BQ:2p+01[Q1GQ:MQ:NQ1GQ12Q1>fHO2S:qQ1=fHQ2YO2S:rO2p+02:Q1GQ12Q1>Q34Q9GQ1LO2S:sO2Q1=Q:sQ1zO2Q:6p+02Lf?f|O1Q1GQ12Q1>f:O2Q1=f:Q2mO2O2fDf}O1Q3VfGf~O1Q5:Q1GQ12Q1>f=O2Q1=f=Q2mO2Q1GQ12Q1>fOO2Q1=fOQ2YO2O2f2Q1;Q1;Q1;Q1hQ1iO1Q10Q1iO1Q7kQ1kQ1;O1Q:@Q1|Q1}f0f2Q1~Q20O4pB2123pB2124pB2125pB012;pB012YpB012ZQ:Af0Q1KQ1Dp+02gQ1EO2S:tp+01kO2Q1KQ:tp+01oO2fQf>f?p+01Xp+01Yp+01Zp+01[O9pB2126n2001000000121000000pB212vpB212DpB212<n2001000000121000000n2001000000121000000n2001000000121000000n2001000000121000000n2001000000121000000pB212~pB2130pB212RpB212SpB212TpB212<pB212:pB212ApB212EpB212DpB212UpB212vpB212VpB212WpB2127pB212XO2O6pB0131pB0132O5O6Q1AQ1;Q:^Q30Q3KQ3>Q:\Q1>Q3IO3O2O3Q5LQ5KQ5PQ5_fbO4Q5PQ1fQ14Q11p+02FO2S:uO1Q12Q1>Q13Q:uO1O2Q5aQ5bQ5NQ1;Q59Q5;Q5<Q5=Q3UQ3WQ3XQ3YQ8{fHQ2mO2Q:qQ2tQ12Q1>Q9yO2pB1000pB1000Q8~fIQ2mO2Q91Q1AQ1;fJQ1MQ30Q2mQ9yO2Q98O2O3pB1000Q94fJQ2mO2Q2oQ1GQ12Q1>Q9zO2Q1=Q9zQ2mO2O2pB1000Q96fKQ2mO2Q97Q1GQ1=Q2mQ9<O2Q12Q9<Q1>O2O2pB1000Q99fLQ2mO2Q90Q1AQ1;Q:IQ1>O3pB1000Q9;fMQ2mO2Q90Q1AQ1;Q:JfNO3pB1000Q:mQ1;Q:nQ1;Q1GQ9?Q1=p+01ZQ5>O2Q12Q3>Q1;Q30Q1KQ1Dp+02XQ1EO2f0O2Q1CQ1DQ35Q1EQ35Q1Lp+02XO2O2Q1EO2f0O2O2pB0121Q1>Q3IO3Q1MQ30Q3KQ3>Q1;Q1Uf0p+02WO2pB012CQ1>Q3IO3O2Q3MO2O2p+01RQ12Q1>p+01\O2Q:oQ1GQ9AQ1=p+01bQ5>O2Q12Q3>Q1;Q30Q1KQ1Dp+02\Q1EO2f0O2Q1CQ1DQ9CQ1EO2f0O2O2pB0121Q1>Q3IO3Q1MQ30Q3KQ3>Q1;Q1Uf0p+02[O2pB012CQ1>Q3IO3O2Q3MO2O2p+01ZQ12Q1>p+01dO2Q1=p+01eQ5>O2Q1GQ9FQ1=Q9EQ2YO2Q12Q3>Q1;Q30Q1KQ1Dp+02`Q1EO2f0O2Q1CQ1DQ:OQ1EO2f0O2O2pB0121Q1>Q3IO3Q1MQ30Q3KQ3>Q1;Q1Uf0p+02_O2pB012CQ1>Q3IO3O2Q3MO2O2p+02;Q12Q1>Q:PO2Q1=Q::Q2YO2Q1GQ9NQ1=Q9MQ1zO2Q12Q3>Q1;Q30Q1KQ1Dp+02dQ1EO2f0O2Q1CQ1DQ35Q1EQ:RO2Q1EO2f0O2O2pB0121Q1>Q3IO3Q1MQ30Q3KQ3>Q1;Q1Uf0p+02cO2pB012CQ1>Q3IO3O2Q3MO2O2p+02OQ12Q1>Q:SO2Q1=Q:<Q1zO2fEp+01BO1Q9RfJp+01CO1Q3VfMp+01DO1Q5:Q1GQ9SQ9TQ12Q3>Q1;Q30Q1KQ1Dp+02kQ1EO2f0O2Q1CQ1DQ35Q1EQ35Q1Lp+02kO2O2Q1EO2f0O2O2pB0121Q1>Q3IO3Q1MQ30Q3KQ3>Q1;Q1Uf0p+02jO2pB012CQ1>Q3IO3O2Q3MO2O2f2Q9UQ9Vp-0p-0Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q9WQ1iQ9XQ9YQ1;Q9[Q9YQ1;Q9\Q9_O3O3Q9`O2S:vQ9WQ1iQ:vQ9WQ1iQ:vQ9WQ1iQ:vQ1hQ1iO1O3O3O3O3Q10Q1iO1Q6EQ1;Q6EQ1;Q6EQ1;Q1jQ1;O1f9Q6EQ1;Q9ef9Q1jQ1;O1O4O4f2Q6EQ1;Q1jQ1;O1f9Q6EQ1;Q9ff9Q1jQ1;O1O4O4O4f1Q6EQ1;Q6EQ1;Q6EQ1;Q1jQ1;O1f9Q2GQ1;f9O2O4f9Q1jQ1;O1O4f9Q6EQ1;Q9df3Q6EQ1;Q9bf9Q1jQ1;O1O4O4O4O4Q1kQ1;O1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ1qQ1mQ1;O1Q1nQ1oQ1oQ1pQ1rQ1;Q2JQ1;Q16Q9hO1O2S:wQ2LQ2yQ1;Q:TQ6IO3S:xO4Q1wO7Q2UQ1oO1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ1qQ1mQ1;O1Q1nQ1oQ1oQ1pQ1rQ1;Q2KQ1uQ2IQ1;Q:wQ1sQ1;Q3MO2S:yO3O4Q1wO7Q2UQ1oO1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ1qQ1mQ1;O1Q1nQ1oQ1oQ1pQ1rQ1;Q2JQ1;Q1YQ9jO1O2S:zQ2LQ9kO4Q1wO7Q2UQ1oO1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ1qQ1mQ1;O1Q1nQ1oQ1oQ1pQ1rQ1;Q2}Q1uQ:zO4Q1wO7Q2UQ1oO1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ6KQ1mQ1;O1Q1nQ1oQ1oQ1pQ1qQ1mQ1;O1Q1nQ1oQ1oQ1pQ1rQ1;Q2JQ1;Q1YQ9lO1O2Q2LQ1tO4S:{Q1wO7O6Q2UQ1oO1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ6MQ2UQ1oO1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ6PQ1mQ1;O1Q1nQ1oQ1oQ6KQ1mQ1;O1Q1nQ1oQ1oQ6QQ1qQ1mQ1;O1Q1nQ1oQ1oQ6QQ:{Q1wO7O6Q6RO6Q2UQ1oO1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ6SQ2UQ1oO1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ1lQ1mQ1;O1Q1nQ1oQ1oQ1pQ1qQ1mQ1;O1Q1nQ1oQ1oQ1pQ1rQ1;Q2fQ1uQ2JQ1;Q9jO2O4Q1wO7S:|Q9oO7Q2UQ1oO1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ1lQ1mQ1;O1Q1nQ1oQ1oQ1pQ1qQ1mQ1;O1Q1nQ1oQ1oQ1pQ1rQ1;Q2fQ1uQ2JQ1;Q18O2O4Q1wO7S:}Q7lQ1mQ1;O1Q1nQ1oQ1oQ1pf<O6O7Q2UQ1oO1Q1qQ1mQ1;O1Q1nQ1oQ1oQ1pQ1rQ1;Q2KQ1uQ2IQ1;Q:xQ:yO3O4Q1wO7S:~O8O8O8O8O8O8O8O8O8O8Q1|Q21pB2123pB2124pB2125pB012;pB012YpB012ZpB012[pB012ppB012qpB012rpB012si364__x9pB0136pB012bpB012tp-0p-0Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1AQ1;f8Q30Q3Kf1O2O3Q12f1Q1Mf9Q3MO2O2Q1AQ1;f8f9O3Q12Q2mf9O2Q1AQ1;f9Q1>O3Q42pB1000S;0Q;0Q1AQ1OQ4:Q1Pf;Q1>O2O1Q1bO3S;1Q;1Q1GQ12Q15Q17O1f;O2S;2fAO2Q1GQ;2fCO2Q12f:Q1MQ30Q3Kf;O2Q3MO2O2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB112;pB112YpB112ZpB112[pB112ppB112qpB112rpB112spB1136pB112bpB112tf0Q2kQ3fQ3>Q1;Q30Q1KQ:Bf0O2S;3Q3KO2pB012KQ1>Q3IO3fhp+01NQ1KQ1Dp+02nQ1EO2S;4p+022O2Q1KQ;4p+026O2Q2jQ1EO1Q2jQ1LO1Q3>Q1;Q1Uf0p+02nO2pB012CQ1>Q3IO3Q3>Q1;Q30Q;3Q1CQ1DQ35Q1EQ35Q1Lp+02oO2O2Q1EO2f0O2O2pB0121Q1>Q3IO3fXfYfcp+01Ap+01_p+01`p+01ap+01bp+02Pp+02`OEpB2126pB012ypB012<f1f0O2n2001000010121000000pB212vpB212DpB212<pB012zpB012{f1f0O2n2001000010121000000pB012|pB012}f1f0O2n2001000010121000000pB012^pB012Of1f0O2n2001000010121000000pB012PpB012Qf1f0O2n2001000010121000000pB212~pB2130pB212RpB212SpB212TpB212<pB212:pB212ApB212EpB212DpB212UpB212vpB212VpB212WpB2127pB212Xi372E5pB2137i386HmainDpB2138pB2138i395HrngDpB2139i3:5HtotDpB213:i3;5HfnnDpB213;pB012mi3<4stfDpB013<f0O1Q1AQ8?Q8lO1Q8gQ4sQ8hO1Q8if:Q8jQ4sQ8hO1f:f8f9f7Q8kf7Q2mO2O6f8f7Q8hQ2eQ1EO1O6O2Q2UQ8lO1O3Q44Q12Q3>Q1;Q30Q1KQ1Dp+02?Q1EO2f0O2Q1CQ1DQ35Q1EQ8ZO2Q1EO2f0O2O2pB0121Q1>Q3IO3Q1MQ30Q3KQ3>Q1;Q1Uf0p+02>O2pB012CQ1>Q3IO3O2Q3MO2O2g02[=Q4sQ8hO1Q8mQ5LQ5KQ5PQ5_fZO4S;5Q5PQ1fQ14Q11p+02>O2S;6O1S;7Q12Q1>Q13Q;6O1O2S;8Q5aQ5bQ5NQ1;Q59Q5;Q5<Q5=Q3UQ3WQ3XQ3YQ1GQ12Q1>p+01JO2S;9Q1=p+01JQ5>O2S;:Q12Q2mfAO2p+01BQ12Q1>p+01LO2S;;Q1=p+01MQ5>O2S;<Q1GQ12Q1>p+01RO2S;=Q1=p+01RQ5>O2S;>Q12Q2mfEO2p+01JQ12Q1>p+01TO2S;?Q1=p+01UQ5>O2S;@Q1GQ12Q1>Q34Q35Q1EQ35Q1Lp+02NO2O2Q1EO2S;AO2S;BQ1=Q;AQ2YO2S;CQ12Q2mfIO2p+01kQ12Q1>Q34Q35Q1EQ35Q1Lp+02PO2O2Q1EO2O2S;DQ1=Q34Q35Q1EQ35Q1Lp+02QO2O2Q1EO2Q2YO2S;EQ1GQ12Q1>Q34Q35Q1Lp+02RO2Q1LO2S;FO2S;GQ1=Q;FQ1zO2S;HQ12Q2mfMO2p+02?Q12Q1>Q34Q35Q1Lp+02TO2Q1LO2O2S;IQ1=Q34Q35Q1Lp+02UO2Q1LO2Q1zO2S;JfAfqO1Q3VfDfrO1Q5:p-0p-0Q1;Q1;Q1;Q1;Q1;Q1;Q9WQ1iQ9XQ9YQ1;Q9]Q9YQ1;Q9ZQ1;Q3DO2Q9_O3S;KO3Q9`O2S;LQ9WQ1iQ;LQ9WQ1iQ;LQ9WQ1iQ;LQ1hQ1iO1O3O3O3O3Q10Q1iO1Q6EQ1;Q6EQ1;Q1jQ1;O1f6Q6EQ1;Q6EQ1;Q6Gf3Q1jQ1;O1O4S;Mf2Q1jQ1;O1O4O4f1Q6EQ1;Q6EQ1;Q1jQ1;O1f6Q6EQ1;Q9ef6Q1jQ1;O1O4O4f6Q6EQ1;Q6EQ1;Q9cf6Q1jQ1;O1O4f6Q1jQ1;O1O4O4O4S;NQ1kQ1;O1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ1qQ1mQ1;O1Q1nQ1oQ1oQ1pQ1rQ1;Q2JQ1;Q16Q9lO1O2S;OQ2LQ2KO4Q1wO7S;PQ2UQ1oO1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ1qQ1mQ1;O1Q1nQ1oQ1oQ1pQ1rQ1;Q2}Q1uQ;OO4Q1wO7Q2UQ1oO1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ6MQ2UQ1oO1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ6OQ2UQ1oO1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ6SQ2UQ1oO1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ6TQ2UQ1oO1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ1lQ1mQ1;O1Q1nQ1oQ1oQ1pQ9mQ7lQ1mQ1;O1Q1nQ1oQ1oQ1pf8O6O7S;QQ2UQ1oO1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ1lQ1mQ1;O1Q1nQ1oQ1oQ1pQ9nQ7lQ1mQ1;O1Q1nQ1oQ1oQ1pf9O6O7S;RQ2UQ1oO1Q1qQ1mQ1;O1Q1nQ1oQ1oQ1pQ1rQ1;Q2}Q1uQ2KO4Q1wO7O8O8O8O8O8O8O8O8Q1|Q21pB2123pB2124pB2125pB012;pB012YpB012ZpB012[pB012ppB012qpB012bpB012tp-0p-0Q1;Q1;Q1;Q1;Q1;Q1;Q1AQ1;f5f0O3S;SQ12Q2mf6O2Q1AQ1;f6Q1>O3Q42pB1000S;TQ;TQ1AQ1OQ4:Q1Pf8Q1>O2O1Q1bO3S;UQ;UQ1GQ12Q15Q17O1f8O2S;Vf<O2S;WQ1GQ;Vf>O2S;XQ12Q2mf8O2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB112;pB112YpB112ZpB112[pB112ppB112qpB112bpB112tf0Q2kQ3ffxQ1KQ1Dp+02YQ1EO2S;Yp+01]O2S;ZQ1KQ;Yp+01aO2S;[Q2jQ1EO1Q2jQ1LO1fSfNfkp+01Jp+01Kp+01Lp+01Mp+02;p+02KO@pB2126pB212UpB212EpB012OpB012Pf1f0O2n2001000000121000000pB012QpB012Rf1f0O2n2001000000121000000pB012SpB012Tf1f0O2n2001000000121000000pB012<pB012:f1f0O2n2001000000121000000pB212ApB212EpB212DpB212UpB212VpB212WpB2127pB212XQ12Q2mg02\kQ8mO1S;\O2eQ;5Q5PQ;7Q;8Q5aQ5bQ5NQ1;Q59Q5;Q5<Q5=Q3UQ3WQ3XQ3YQ1GQ;9Q;:Q12Q31fAQ15Q17O1O2Q15Q16Q1yO1O1S;]O2p+01BQ;;Q;<Q1GQ;=Q;>Q12Q31fEQ15Q17O1O2Q;]O2p+01JQ;?Q;@Q1GQ;BQ;CQ12Q31fIQ15Q17O1O2Q;]O2p+01kQ;DQ;EQ1GQ;GQ;HQ12Q31fMQ15Q17O1O2Q;]O2p+02?Q;IQ;JfAfqO1Q3VfDfrO1Q5:p-0p-0Q1;Q1;Q1;Q1;Q1;Q1;Q9WQ1iQ9XQ9YQ1;g02^LQ1;g02_5Q1;Q4xQ17O1O2Q9]O3Q;KO3Q9`O2S;^Q9WQ1iQ;^Q9WQ1iQ;^Q9WQ1iQ;^Q1hQ1iO1O3O3O3O3Q10Q1iO1Q;NQ1kQ1;O1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ;PQ2UQ1oO1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ1qQ1mQ1;O1Q1nQ1oQ1oQ1pQ1rQ1;Q;OQ1uQ2]O4Q1wO7Q2UQ1oO1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ6MQ2UQ1oO1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ6OQ2UQ1oO1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ6SQ2UQ1oO1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ6TQ2UQ1oO1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ;QQ2UQ1oO1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ;RQ2UQ1oO1Q1qQ1mQ1;O1Q1nQ1oQ1oQ1pQ1rQ1;Q2|Q1;Q2KQ2fO3Q1uQ1sQ1;Q;]O2O4Q1wO7O8O8O8O8O8O8O8O8Q1|Q21pB2123pB2124pB2125pB012;pB012YpB012ZpB012[pB012ppB012qpB012bpB012tp-0p-0Q1;Q1;Q1;Q1;Q1;Q1;Q;SQ12f6Q2YO2Q;TQ;TQ;UQ;UQ;WQ;XQ12Q31f8Q15Q17O1O2Q;]O2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB112;pB112YpB112ZpB112[pB112ppB112qpB112bpB112tf0Q2kQ3ffxQ;ZQ;[Q2jQ1EO1Q2jQ1LO1fSfNfjp+01Jp+01Kp+01Lp+01Mp+02;p+02KO@pB2126pB212UpB212EpB012OpB012Pf1f0O2n2001000000121000000pB012QpB012Rf1f0O2n2001000000121000000pB012SpB012Tf1f0O2n2001000000121000000pB012<pB012:f1f0O2n2001000000121000000pB212ApB212EpB212DpB212UpB212VpB212WpB2127pB212XQ12Q31Q;\Q15Q17O1O2Q13Q4sQ8hO1O1O2ef0O5O2pB012mn10112_01021112001f0O1pB212mpB212_i3=5Ehl1DpB213=pB012di3>4sl1DpB013>i3?4ol1DpB013?i3@6maxc1DpB013@i3A6hlen1DpB013Ai3B5dep1DpB013Bi3C4hp1DpB013Ci3D3t1DpB013Df1f0O2n200112M01012112H122i3E2p0pB013Ef1f0O2n200112M01012112M122pB013Ef1f0O2n200112M01012112M122pB013Ef1f0O2n200112M01012112M122pB013Ef1f0O2n200112M01012112M122pB013Ef1f0O2n200112M01012112M122f0O1pB212dpB213Ei3F5HhubDpB213Fi3G4Hh0DpB213Gi3H4HmcqpB213Hi3I4HmcppB213Ii3J5HfrD'pB213Ji3K4HfrDpB013Ki3L5HoutDpB013Lf1f0O2n2001000010121000000i3M1apB213Mi3N5HposDpB213Ni3O6HfuelDpB213OpB012Ni3P6maxc0DpB013PpB012`i3Q5dep0DpB013Qi3R4hp0DpB013Ri3S3t0DpB013Sf1f0O2n200112M01012112H122pB013Ef1f0O2n200112M01012112M122pB013Ef1f0O2n200112M01012112M122pB013Ef1f0O2n200112M01012112M122f0O1pB212NpB213Ei3T3HfqpB213Ti3U3HfppB213Ui3V3HgqpB013Vi3W3HgppB013Wf1f0O2n2001000010121000000pB012:i3X3HpqpB013Xf1f0O2n2001000010121000000pB012:i3Y2HqpB013Yf1f0O2n2101000010121000000pB012:i3Z2HppB013Zf1f0O2n2111000010121000000pB012:pB012Lf1f0O2n2011000010121129000pB012:pB012Mf1f0O2n2011000010121129000pB212FpB212IpB212:pB012IQ1AQ1OQ4=Q29O3Q1;Q1;Q1GQ1AQ1OQ4>Q29O3Q1=f1f2O2pB1000S;_Q6WQ1AQ1OQ4AQ29O3S;`pB1000Q;`Q1=f2f3O2pB1000g02_Vf1f0O2f1n2001000000120000000pB0128pB0129Q1;Q1;Q;_pB1128pB1129Q4EQ1=Q4DQ2mO2Q1;Q1;Q1GQ2WQ1=f1Q2YO2O2S;aQ;aQ25Q1AQ1;f3f2O3O1S;bg02`6S;cQ1KQ4Qf4O2S;dQ1>O2g02`XS;eQ1AQ1;Q;dQ1>O3S;fQ1PQ;dQ1>O2O2Q1PQ1KQ4Sf5O2Q1>O2Q1OQ;eQ1AQ1;Q1KQ4Uf6O2Q1>O3Q1<Q1AQ1;Q1KQ4Yf8O2Q1>O3S;gQ1AQ1;Q1KQ4Yf7O2S;hQ1>O3S;iO2f1Q1AQ1;Q1KQ4Wf7O2Q1>O3S;jg02a;Q;gQ;if0O3i3[2EipB013[f0O1Q25Q;jO1Q;cQ;hQ1>O2Q;eQ;iQ1PQ;hQ1>O2O2Q1PQ1KQ1DfnQ1EO2f8O2Q1>O2Q1OQ;eQ1AQ1;Q1KQ4Zf9O2Q1>O3Q1<Q1AQ1;Q1KQ4^f<O2S;kQ1>O3S;lQ1AQ1;Q1KQ4^f;O2S;mQ1>O3S;nO2S;of1Q1AQ1;Q1KQ4]f:O2Q1>O3S;pg02aUQ;lQ;nf0O3i3\2EjpB013\f0O1Q25Q;pO1Q44Q;oQ78Q1;Q4:Q1PQ1KQ1DfrQ1EO2S;qf0O2Q1>O2O1S;rpB0121Q1>Q3If<f;Q1fQ14Q11fpO2S;sO1S;tQ12Q1>Q13Q;sO1O2S;uQ59Q5;Q5<Q5=Q3UQ3WQ3XQ3YQ1GQ9QQ1=f@Q2YO2S;vQ1GQ9}Q1=fBQ5>O2O2f>Q9}Q1=fCQ2YO2S;wQ1GQ9UQ1=fEQ2YO2S;xQ1GQ8|Q1=fFQ5>O2O2fCQ:>Q:rQ1GQ12Q1>Q34Q35Q1EQ35Q1Lf~O2O2Q1EO2S;yO2S;zQ1=Q;yQ2YO2S;{Q1GQ:5Q1=fJQ5>O2O2f[Q12Q1>Q34Q35Q1EQ50O2Q1EO2O2S;|Q1=Q34Q35Q1EQ35Q1Lp+01BO2O2Q1EO2S;}Q2YO2S;~Q1GQ12Q1>Q34Q51Q1LO2S<0O2S<1Q1=Q<0Q1zO2S<2Q1GQ:8Q1=fNQ5>O2O2foQ12Q1>Q34Q52Q1LO2O2S<3Q1=Q34Q35Q1Lp+01FO2Q1LO2S<4Q1zO2S<5fAfgO1Q3VfDfhO1Q5:Q1;Q1hQ1iO1Q10Q1iO1Q2HQ1kQ1;O1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ2^Q2UQ1oO1Q7SO8Q1|Q21pB2123pB2124pB2125pB012;S<6Q1;Q2ZQ7VpB1000pB112;S<7f0fTf;f<O3pB2126pB212DpB212ApB012OpB012Pf1f0O2n2001000000121000000pB012QpB012Rf1f0O2n2001000000121000000pB012SpB012Tf1f0O2n2001000000121000000pB012<pB012:f1f0O2n2001000000121000000pB212@pB212ApB212EpB212DpB2127Q;tQ;uQ59Q5;Q5<Q5=Q3UQ3WQ3XQ3YQ1GQ9QQ;vQ1GQ9{Q9|O2f>Q9}Q;wQ1GQ9UQ;xQ1GQ9UQ1=fEQ5>O2O2fCQ:>Q:rQ1GQ;zQ;{Q1GQ:?Q1=fIQ5>O2O2f[Q;|Q;~Q1GQ<1Q<2Q1GQ12Q1>fMO2Q1=fMQ5>O2O2foQ<3Q<5fAfgO1Q3VfDfhO1Q5:Q<6Q<7f0fSf?f@O3pB2126pB212DpB212ApB012OpB012Pf1f0O2n2001000000121000000pB012QpB012Rf1f0O2n2001000000121000000pB012SpB012Tf1f0O2n2001000000121000000pB012<pB012:f1f0O2n2001000000121000000pB212@pB212ApB212EpB212DpB2127f8Q1_Q1OQ29Q1OQ4ipB0120S<8Q1~Q1PQ;kQ1>O2S<9Q1VQ1AQ1OQ<9Q29O3Q25Q1AQ1;Q1KQ;qf=O2S<:Q1>O3O1pB1000Q25Q;lO1Q1AQ1OQ1PQ<:Q1>O2Q29O3pB1000Q2=Q;kQ1>O2f4O4O6Q1_Q1OQ29Q<8Q1~Q1PQ;mQ1>O2S<;Q1VQ1AQ1OQ<;Q29O3Q25Q1AQ1;Q1KQ;qf<O2S<<Q1>O3O1pB1000Q25Q;nO1Q1AQ1OQ1PQ<<Q1>O2Q29O3pB1000Q2=Q;mQ1>O2f0O4O6O:Q12Q2mQ3>Q1;Q49Q;rO1pB0129Q1>Q3IO3O2Q1fQ14Q11fqO2S<=O1Q12Q1>Q13Q<=O1O2Q59Q5;Q5<Q5=Q3UQ3WQ3XQ3YQ1GQ9{Q1=fAQ2YO2Q42f?Q9SQ:pQ1GQ8|Q:1Q42fDQ:qQ1=fIQ2YO2Q1GQ12Q1>Q34Q35Q1EQ4uO2Q1EO2S<>O2Q1=Q<>Q2YO2Q42f\Q12Q1>Q;}O2Q1=Q34Q35Q1EQ51O2Q1EO2Q2YO2Q1GQ12Q1>Q34Q35Q1Lp+01DO2Q1LO2S<?O2Q1=Q<?Q1zO2Q42fpQ12Q1>Q<4O2Q1=Q34Q53Q1LO2Q1zO2fAfhO1Q3VfDfiO1Q5:p-0Q1;Q1hQ1iO1Q10Q1iO1Q6EQ1;Q6EQ1;Q1jQ1;O1f1Q6EQ1;Q1jQ1;O1f1Q2HO4O4f1Q1jQ1;O1O4Q1kQ1;O1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ1qQ1mQ1;O1Q1nQ1oQ1oQ1pQ1rQ1;Q2}Q1uQ2JQ1;Q1YQ18O1O2S<@O4Q1wO7Q2UQ1oO1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ1qQ1mQ1;O1Q1nQ1oQ1oQ1pQ1rQ1;Q<@Q1xQ2}O4Q1wO7Q2UQ1oO1Q7lQ1mQ1;O1Q1nQ1oQ1oQ1pf3O6O8O8Q1|Q21pB2123pB2124pB2125pB012;pB012bp-0Q1;Q77Q1=f1Q2mO2f3pB1000pB1000pB112;pB112bf0Q42Q3>Q1;Q49Q4:Q1PQ1KQ1Dp+01LQ1EO2f0O2Q1>O2O1O1pB0121Q1>Q3IO3fHfVO4pB2126pB212DpB212ApB012^pB012Of1f0O2n2001000000121000000pB012PpB012Qf1f0O2n2001000000121000000pB012RpB012Tf1f0O2n2001000000121000000pB012<pB012:f1f0O2n2001000000121000000pB212@pB212ApB212EpB212DpB2127pB212SO2pB013\f0O1n10212012~00021012F1112KpB2120pB212~pB013[f0O1n10212012~00021012F1112KpB2120pB212~i3]3HijpB013]i3^2HjpB013^pB012>i3_1jpB013_pB0121Q1;Q1;Q;aQ;aQ;bQ1<Q;fQ1AQ1;Q1KQ4Qf3O2Q1>O3O2pB1000pB1000pB1000pB113_pB1121g02aofefdf`fcfaf_f0Q1DQ35Q1EQ35Q1LfeO2O2Q1EO2S<AQ1dQ46Q<AO2O9Q12Q3>Q1;Q30Q1KQ1DffQ1EO2f0O2S<BQ1CQ1DQ35Q1EQ35Q1LffO2O2Q1EO2f0O2O2pB012KQ1>Q:DO3Q3>Q1;Q<BpB012KQ1>Q:DO3O2Q8xQ4OQ1>Q3IQ1;Q4JQ8pf1fgO2pB0000pB0121O4Q12Q1>Q4PO2Q9vQ1;Q1KQ1DfhQ1EO2f0O2pB012KS<CQ1;Q1Uf0fgO2pB012CS<DQ1>Q3IQ1;Q4Jf]f1Q1fQ14Q11fhO2S<EO1S<FQ12Q1>Q13Q<EO1O2S<GQ59Q5;Q5<Q5=Q3UQ3WQ3XQ3YQ1GQ2FQ6ZQ1GQ4[Q6[O2f5Q12Q1>f8O2Q1=f9Q5>O2Q1GQ12Q1>Q34Q35Q1EQ35Q1LfrO2S<HO2Q1EO2S<IO2Q1=Q<IQ2YO2Q1GQ12Q1>f;O2Q1=f;Q2YO2O2fOQ12Q1>Q34Q35Q1EQ35Q1LftO2S<JO2S<KQ1EO2O2Q1=Q34Q35Q1EQ35Q1LfuO2S<LO2Q1EO2Q2YO2Q1GQ12Q1>Q34Q35Q1LfvO2Q1LO2S<MO2Q1=Q<MQ1zO2Q1GQ12Q1>f?O2Q1=f?Q2YO2O2fcQ12Q1>Q34Q35Q1LfxO2Q1LO2O2Q1=Q34Q35Q1LfyO2Q1LO2Q1zO2f=f[O1Q3Vf@f\O1Q5:Q1;Q1hQ1iO1Q10Q1iO1Q2HQ1kQ1;O1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ7RQ2UQ1oO1Q2`O8Q1|Q21pB2123pB2124pB2125pB012;Q1;Q7UQ2apB1000pB112;f0fEf;f<O3pB2126pB212DpB212ApB012QpB012Rf1f0O2n2001000000121000000pB012SpB012Tf1f0O2n2001000000121000000pB012<pB012:f1f0O2n2001000000121000000pB212@pB212ApB212EpB212DpB2127O2pB013ZpB012MO5Q1AQ1;Q3>Q<CQ1>Q3IO3Q3>Q<DQ1>Q3IO3O3Q2>Q1;Q3>Q1;Q4RpB012KQ1>Q3IO3Q1;Q12Q3>Q1;Q30Q4TQ1CQ1DQ35Q1EQ35Q1LfjO2O2Q1EO2f0O2O2pB012KQ1>Q3IO3f0O2pB0122f2Q3>Q1;Q1Uf0fhO2pB012CQ1>Q3IO3S<Nf0O6Q12Q3>Q1;Q30Q4RQ1CQ1DQ35Q1EQ35Q1LfiO2O2Q1EO2f0O2O2pB012KQ1>Q3IO3Q<NO2Q<FQ<GQ59Q5;Q5<Q5=Q3UQ3WQ3XQ3YQ1GQ12Q1>Q34Q35Q1EQ35Q1LfnO2O2Q1EO2S<OO2Q1=Q<OQ2YO2Q12Q3>Q1;Q30Q1KQ4]f0O2Q1CQ1DQ35Q1EQ35Q1LfpO2O2S<PQ1EO2f0O2O2pB0121Q1>Q3IO3Q1MQ30Q3KQ3>Q1;Q1Uf0foO2pB012CQ1>Q3IO3O2Q3MO2O2fKQ12Q1>Q34Q<PQ1EO2O2Q1=Q34Q35Q1EQ35Q1LfqO2O2Q1EO2Q2YO2Q1GQ12Q1>Q34Q<HQ1LO2S<QO2Q1=Q<QQ1zO2Q12Q3>Q1;Q30Q1KQ4_f0O2Q1CQ1DQ<KQ1EO2f0O2O2pB0121Q1>Q3IO3Q1MQ30Q3KQ3>Q1;Q1Uf0fsO2pB012CQ1>Q3IO3O2Q3MO2O2f_Q12Q1>Q34Q<JQ1LO2O2Q1=Q34Q<LQ1LO2Q1zO2f9fWO1Q3Vf<fXO1Q5:p-0p-0Q1;Q1;Q1;Q1;Q9WQ1ig02cPQ9YQ1;g02d<S<RQ1;g02deQ1;Q3KO2S<SQ9ZQ1;Q3BO2O3Q9_O3Q9XQ9YQ1;Q9_Q9YQ1;Q<RQ1;Q<SQ9ZQ1;Q3CO2O3Q9^O3O3Q9`O2O2Q1hQ1iO1O3Q10Q1iO1Q6EQ1;Q7jf1Q6EQ1;Q1jQ1;O1f4Q;MO4O4Q1kQ1;O1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ1qQ1mQ1;O1Q1nQ1oQ1oQ1pQ1rQ1;Q1tQ1uQ6IO4Q1wO7Q2UQ1oO1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ6cQ2UQ1oO1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ1lQ1mQ1;O1Q1nQ1oQ1oQ1pQ:|Q7lQ1mQ1;O1Q1nQ1oQ1oQ1pf6O6O7Q2UQ1oO1Q2SQ1mQ1;O1Q1nQ1oQ1oQ1pQ1lQ1mQ1;O1Q1nQ1oQ1oQ1pQ:}Q7lQ1mQ1;O1Q1nQ1oQ1oQ1pf7O6O7Q2UQ1oO1Q:~O8O8O8O8Q1|Q21pB2123pB2124pB2125pB012;pB012YpB012ZpB012[pB012bpB012tp-0p-0Q1;Q1;Q1;Q1;Q2WQ12f1f2O2Q1GQ12Q15Q17O1f5O2S<Tf6O2Q1GQ<Tf8O2Q12f4Q1MQ30Q3Kf5O2Q3MO2O2pB1000pB1000pB1000pB1000pB112;pB112YpB112ZpB112[pB112bpB112tf0Q2kQ3fQ2jQ1EO1Q2jQ1LO1Q3>Q1;Q1Uf0fyO2pB012CQ1>Q3IO3Q3>Q1;Q30Q1KQ1DfzQ1EO2f0O2Q1CQ1DQ35Q1EQ35Q1LfzO2O2Q1EO2f0O2O2pB0121Q1>Q3IO3fBf@f[fkO:pB2126pB212DpB212ApB012SpB012Tf1f0O2n2001000010121000000pB012<pB012:f1f0O2n2001000010121000000pB212@pB212ApB212EpB212DpB2127i3`4HcorpB213`i3a3ESDpB213ai3b5HSDnnpB213bpB213`i3c4HonepB213cpB212IpB212:pB012In0112001020101f0O1pB212IpB2120Q12Q3>Q1;Q30Q4;Q1CQ1DQ35Q1EQ35Q1Lf`O2O2Q1EO2f0O2O2pB0121Q1>Q3IO3Q1MQ30Q3KQ3>Q1;Q1Uf0f_O2pB012CQ1>Q3IO3O2Q3MO2O2f0i3d2HDpB213di3e5HmaxDpB213ei3f3EtDpB213fi3g7NEQ_D_LpB213gpB013ei3h5HblBDpB013hf1f0O2n2001000010121000000pB012:pB012cf1f0O2n2011000010121000000pB012:i3i4HmcDpB013if1f0O2n2011000010121000000pB213Mi3j3HKDpB213ji3k3HMDpB213ki3l4HelDpB213li3m5HmaxLpB013mi3n5HblBLpB013nf1f0O2n2001000010121000000pB012:i3o7HlenL15pB013of1f0O2n2011000010121000000pB012:i3p4HmcLpB013pf1f0O2n2011000010121000000pB213Mi3q3HKLpB213qi3r3HMLpB213ri3s4HelLpB213si3t4HfDcpB213ti3u4HfLcpB213ui3v6HfL256pB213vi3w5Hc256pB213wi3x3HFDpB213xi3y3HFLpB213yi3z4HnnDpB013zi3{3HFIpB013{i3|3HblpB013|i3}4HlenpB013}i3~4HencpB013~i404tokspB0140i412tspB0141o").
Qed.

Lemma zq_t8 : forall ts toks,
  cEnc toks ->
  Z.of_nat (length toks) <= 16383 ->
  ts_optlen ts = 0 ->
  ts_statlen ts = 0 ->
  (forall b, b < 0 \/ 15 < b -> ts_blcount ts b = 0) ->
  FreqInv toks ts ->
  (forall v, 0 <= v < 19 -> t_freq (ts_trees ts TK_BL) v = 0) ->
  (forall i, 0 <= t_len (ts_trees ts TK_L) i) ->
  (forall i, 0 <= t_len (ts_trees ts TK_D) i) ->
  256 <= ts_maxcode (build_tree TK_L ts) TK_L ->
  (0 <= ts_maxcode (build_tree TK_L ts) TK_L + 1 < 0 + Z.of_nat 286 ->
     count_L (ts_maxcode (build_tree TK_L ts) TK_L + 1) toks = 0) ->
  (0 <= ts_maxcode (build_tree TK_D (build_tree TK_L ts)) TK_D + 1
      < 0 + Z.of_nat 30 ->
     count_D (ts_maxcode (build_tree TK_D (build_tree TK_L ts)) TK_D + 1)
       toks = 0) ->
  ts_optlen (snd (build_bl_tree (build_tree TK_D (build_tree TK_L ts))))
  <= wsum (fun i => count_L i toks
            * t_len (ts_trees (build_tree TK_L ts) TK_L) i) 0 286
     + wsum (fun i => count_L i toks
              * (if Z.leb 257 i then extra_lbits (i - 257) else 0)) 0 286
     + wsum (fun i => t_freq (ts_trees ts TK_D) i
              * t_len (ts_trees (build_tree TK_D (build_tree TK_L ts))
                         TK_D) i) 0 30
     + wsum (fun i => count_D i toks * extra_dbits i) 0 30
     + t_len (ts_trees (build_tree TK_L ts) TK_L) 256
     + (14 + 3 * (S2M ts + 1))
     + zho_bldesc ts TK_L + zho_bldesc ts TK_D + 6.
Proof.
  intros ts toks Henc Hlen Hol Hsl Hbl HFI HblZ HnnL HnnD H256mc HdL HdD.
  assert (HFL := proj1 HFI). assert (HFD := proj2 HFI).
  unfold END_BLOCK in HFL.
  (* --- entry frequency facts --- *)
  assert (Hc256 : count_L 256 toks = 0) by (apply zho_count256; exact Henc).
  assert (HfL256 : t_freq (ts_trees ts TK_L) 256 = 1).
  { rewrite (HFL 256) by (unfold L_CODES; lia).
    rewrite Z.eqb_refl, Hc256. reflexivity. }
  assert (HfLc : forall i, 0 <= i < 286 -> i <> 256 ->
                 t_freq (ts_trees ts TK_L) i = count_L i toks).
  { intros i Hi Hne. rewrite (HFL i) by (unfold L_CODES; lia).
    replace (Z.eqb i 256) with false
      by (symmetry; apply Z.eqb_neq; exact Hne). lia. }
  assert (HfDc : forall i, 0 <= i < 30 ->
                 t_freq (ts_trees ts TK_D) i = count_D i toks).
  { intros i Hi. apply HFD. unfold D_CODES. lia. }
  pose proof (dispatch_ol_upper ts toks Hol Hsl Hbl HFI Henc Hlen HblZ
                HnnL HnnD) as Hup.
  pose proof (toks_cost_regroup (ts_trees (S2P ts) TK_L)
                (ts_trees (S2P ts) TK_D) toks Henc) as E1.
  assert (EL1 : wsum (fun c => count_L c toks
                   * cost_L (ts_trees (S2P ts) TK_L) c) 0 (Z.to_nat L_CODES)
              = wsum (fun c => count_L c toks
                   * t_len (ts_trees (S2P ts) TK_L) c) 0 286
                + wsum (fun c => count_L c toks
                   * (if Z.leb 257 c then extra_lbits (c - 257) else 0))
                    0 286).
  { change (Z.to_nat L_CODES) with 286%nat.
    etransitivity.
    - apply (wsum_ext
               (fun c => count_L c toks * cost_L (ts_trees (S2P ts) TK_L) c)
               (fun c => count_L c toks * t_len (ts_trees (S2P ts) TK_L) c
                  + count_L c toks
                    * (if Z.leb 257 c then extra_lbits (c - 257) else 0))
               0 286).
      intros p Hp. unfold cost_L. change (LITERALS + 1) with 257.
      apply Z.mul_add_distr_l.
    - apply (wsum_plus
               (fun c => count_L c toks * t_len (ts_trees (S2P ts) TK_L) c)
               (fun c => count_L c toks
                  * (if Z.leb 257 c then extra_lbits (c - 257) else 0))
               0 286). }
  assert (EL2 : wsum (fun c => count_L c toks
                   * t_len (ts_trees (S2P ts) TK_L) c) 0 286
              = wsum (fun i => count_L i toks
                   * t_len (ts_trees (build_tree TK_L ts) TK_L) i) 0 286).
  { etransitivity.
    - exact (f_equal
               (fun t : Tree => wsum (fun c => count_L c toks * t_len t c)
                                  0 286)
               (zho_s2p_ltree ts)).
    - exact (zho_wsum_setlen_dead (fun i => count_L i toks)
               (ts_trees (build_tree TK_L ts) TK_L)
               (ts_maxcode (build_tree TK_L ts) TK_L + 1) 65535 0 286 HdL). }
  assert (ED1 : wsum (fun c => count_D c toks
                   * cost_D (ts_trees (S2P ts) TK_D) c) 0 (Z.to_nat D_CODES)
              = wsum (fun c => count_D c toks
                   * t_len (ts_trees (S2P ts) TK_D) c) 0 30
                + wsum (fun i => count_D i toks * extra_dbits i) 0 30).
  { change (Z.to_nat D_CODES) with 30%nat.
    etransitivity.
    - apply (wsum_ext
               (fun c => count_D c toks * cost_D (ts_trees (S2P ts) TK_D) c)
               (fun c => count_D c toks * t_len (ts_trees (S2P ts) TK_D) c
                  + count_D c toks * extra_dbits c)
               0 30).
      intros p Hp. unfold cost_D.
      apply Z.mul_add_distr_l.
    - apply (wsum_plus
               (fun c => count_D c toks * t_len (ts_trees (S2P ts) TK_D) c)
               (fun c => count_D c toks * extra_dbits c) 0 30). }
  assert (ED2 : wsum (fun c => count_D c toks
                   * t_len (ts_trees (S2P ts) TK_D) c) 0 30
              = wsum (fun i => count_D i toks
                   * t_len (ts_trees (build_tree TK_D (build_tree TK_L ts))
                              TK_D) i) 0 30).
  { etransitivity.
    - exact (f_equal
               (fun t : Tree => wsum (fun c => count_D c toks * t_len t c)
                                  0 30)
               (zho_s2p_dtree ts)).
    - exact (zho_wsum_setlen_dead (fun i => count_D i toks)
               (ts_trees (build_tree TK_D (build_tree TK_L ts)) TK_D)
               (ts_maxcode (build_tree TK_D (build_tree TK_L ts)) TK_D + 1)
               65535 0 30 HdD). }
  assert (ED3 : wsum (fun i => count_D i toks
                   * t_len (ts_trees (build_tree TK_D (build_tree TK_L ts))
                              TK_D) i) 0 30
              = wsum (fun i => t_freq (ts_trees ts TK_D) i
                   * t_len (ts_trees (build_tree TK_D (build_tree TK_L ts))
                              TK_D) i) 0 30).
  { apply wsum_ext. intros p Hp.
    change (Z.of_nat 30) with 30 in Hp.
    rewrite (HfDc p Hp). reflexivity. }
  assert (Eeob : t_len (ts_trees (S2P ts) TK_L) END_BLOCK
               = t_len (ts_trees (build_tree TK_L ts) TK_L) 256).
  { unfold END_BLOCK.
    etransitivity.
    - exact (f_equal (fun t : Tree => t_len t 256) (zho_s2p_ltree ts)).
    - cbv beta. unfold t_len, t_setlen. cbn [tr_dl]. apply zset_other.
      lia. }
  assert (HLlen : wsum (fun i => count_L i toks
                          * t_len (ts_trees (build_tree TK_L ts) TK_L) i)
                    0 286
                  + t_len (ts_trees (build_tree TK_L ts) TK_L) 256
                  = wsum (fun i => t_freq (ts_trees ts TK_L) i
                          * t_len (ts_trees (build_tree TK_L ts) TK_L) i)
                      0 286).
  { rewrite (wsum_ext
               (fun i => t_freq (ts_trees ts TK_L) i
                         * t_len (ts_trees (build_tree TK_L ts) TK_L) i)
               (fun i => count_L i toks
                         * t_len (ts_trees (build_tree TK_L ts) TK_L) i
                         + (if Z.eqb 256 i then 1 else 0)
                           * t_len (ts_trees (build_tree TK_L ts) TK_L) i)
               0 286).
    2:{ intros p Hp. change (Z.of_nat 286) with 286 in Hp.
        destruct (Z.eqb_spec 256 p) as [<-|Hne].
        - rewrite HfL256, Hc256. ring.
        - rewrite (HfLc p Hp ltac:(lia)). ring. }
    rewrite (wsum_plus
               (fun i => count_L i toks
                         * t_len (ts_trees (build_tree TK_L ts) TK_L) i)
               (fun i => (if Z.eqb 256 i then 1 else 0)
                         * t_len (ts_trees (build_tree TK_L ts) TK_L) i)
               0 286).
    rewrite (wsum_delta
               (fun i => t_len (ts_trees (build_tree TK_L ts) TK_L) i)
               256 0 286) by (change (Z.of_nat 286) with 286; lia).
    lia. }
  eapply Z.le_trans; [exact Hup|].
  lia.
Qed.

Theorem zr_l1_dyn_fits : forall ts toks slen,
  cEnc toks ->
  Z.of_nat (length toks) <= 16383 ->
  toks_ext toks = slen ->
  32506 < slen ->
  ts_optlen ts = 0 ->
  ts_statlen ts = 0 ->
  (forall b, b < 0 \/ 15 < b -> ts_blcount ts b = 0) ->
  FreqInv toks ts ->
  (forall v, 0 <= v < 19 -> t_freq (ts_trees ts TK_BL) v = 0) ->
  (forall i, 0 <= t_len (ts_trees ts TK_L) i) ->
  (forall i, 0 <= t_len (ts_trees ts TK_D) i) ->
  ts_optlen (snd (build_bl_tree (build_tree TK_D (build_tree TK_L ts))))
  <= 8 * slen + 21.
Proof.
  ltac2:(KReplay.run1 (kr_t_ZHOCaseB ()) [] "p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2p'3g00FmS10g008nS11g00HMS12O1g0000S13g00Imf1O1g00KLS14g004DS15g00KhS16Q12f2O2O1g005US17g007=S18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18Q18g006XS19O1O1S1:O1S1;O1O1S1<O1O1O1O1O1O1O1O1O1O2g005;S1=Q13g02eNf3O1f2O3g00LbS1>Q17g0063S1?Q18Q1?Q18Q18Q18Q18Q18Q1?Q1<O1O1O1O1O1O1O1O1O1O1f3O2Q1=Q13g01f?S1@f6O1g002hS1AO3Q1=Q13g01gcf7O1Q1AO3Q13g00LHQ1>f0Q1AO2Q1>Q17Q1;O1f0O2O2Q1=Q13g00M>f:f1O2Q1AO3pB1000i201bpB1120g00Ncf8f9O2Q13g00U6S1BQ14Q1Af0O2S1CQ1>f0Q17Q18Q18Q1?Q1?Q19O1O1S1DO1S1EO1S1FO1O2O2Q1=Q13g00W3S1Gg00QYS1Hf<g02fgO2f1O2Q1AO3pB1000i211vpB1121Q13Q14Q1Ag00P9S1IQ1Hf<g00XTS1JO2f0O2O2i221ipB1122Q13Q14Q1AQ1IQ1Hf=g00S<S1KO2f0O2O2pB1122g00T[Q13Q1BQ1CQ1>f0g00UQS1LO2O2S1MQ1=Q13Q1GQ1Hf?Q1JO2f1O2g000lS1Ng00Z3S1Of1f>O2g00C=S1PQ13g00[IS1Qf1g00[fO2Q17Q19O1Q1An0100000020000S1RO2O3pB1000pB1122S1SQ13Q1BQ1CQ1>f0g00]JS1TO2O2S1UQ1=Q13Q1GQ1Hf?Q1KO2f1O2g00^lS1Vf1f>O2O3pB1000pB1122f3O3Q1Sg00`BQ13Q1MQ1=Q13Q1GQ1Hf@Q1JO2S1Wf1O2Q1NQ1Of1f?O2Q1RO2O3pB1000pB1122Q13Q1UQ1=Q13Q1GQ1Hf@Q1KO2f1O2Q1Vf1f?O2O3pB1000pB1122S1Xf4O3Q1Xg00`]f>f<O2Q1=Q13Q1OQ17Q1?Q1?Q1?Q1?Q1?Q1?Q1DO1S1YO1S1ZO1O1O1S1[O1S1\O1S1]f>O2Q1AO3g000NS1^Q13Q1NQ1OQ1]f?O2S1_Q1PQ13Q1QQ1]Q1]O2S1`Q17Q19O1Q1An0100000020000O2Q13Q1=Q13f0Q17Q19O1O3i231zpB0123Q1^Q1Pg00C]S1aQ1PQ1=Q13Q1NQ1OQ1]f@O2Q1PQ13f0Q17Q19O1Q1An0100000020000S1bO2Q17Q19O1O3pB0120Q1^Q13Q1AQ13Q1=Q13Q1Nf0Q17Q19O1O2Q17Q19O1O3pB0123g00BcS1cQ13Q17Q19O1O2Q1_f0O6Q1`g00b=Q1]O1S1dO6Q1GQ1WQ1]O2S1ef2Q1]g00b_S1fQ16Q12f?O2S1gO1Q14Q1AQ15Q1gO1O2g007bS1hg008BS1iO1Q11Q1iO1g00:JS1jQ13O1g00:hS1kQ13O1g00cDS1lg00;jS1mQ13O1g00<US1ng00=4S1oQ1og00=TS1pg00;FS1qQ1mQ13O1Q1nQ1oQ1oQ1pg00>4S1rQ13g00?eS1sQ13Q1AO2S1tg00chS1uQ1sQ13Q1]O2S1vO4g00@oS1wO7S1xQ1qQ1mQ13O1Q1nQ1oQ1oQ1pQ1rQ13Q1vg00dOS1yQ1sQ13Q17Q1?Q18Q18Q18Q18Q1YO1S1zO1O1S1{O1O1O1S1|O2S1}O4Q1wO7O7g00AOQ1mQ13O1Q1pO2S1~g00B1S20f0f2Q1cQ1PQ1aO2S21Q1=Q1Pg00D=f0f2O2Q1aO3dg00DiQ13Q1Af1O3S22O4S23i244__ffpB2124i258__varmappB2125i265__witpB2126Q1BQ14Q1AQ1]O2S24Q1>Q1]Q1|O2O2f0i277__arithpB2127i284cstrpB2128Q1BQ24Q1>Q1]Q1LO2O2eO2O6Q1=Q13Q1eQ17Q19O1O3Q13Q1BQ1CQ1>f0Q1|O2S25O2S26g00e6S27Q1=Q13f1Q1]O3S28O1S29Q1^Q13Q1NQ1Of2fCO2S2:Q1PQ13Q1Qf2Q1]O2S2;Q17Q19O1Q1An0100000020000O2Q13Q1=Q13f0Q1Of3fDO2O3pB0123g00eOS2<Q1PQ2;g00ekS2=Q13Q13Q1BQ1=Q1PQ1Qf1f0O2Q2=O3Q27Q1=Q13f2f1O3O1S2>pB1000Q27Q1=Q13f1f0O3O1Q1=Q1PQ1Qf2f1O2Q2=O3pB1000S2?Q2>Q1=Q1PQ1Qf3f2O2Q2=O3pB1000g00fKf1f0O2f0n2001000000120000000i291ypB0129i2:1xpB012:S2@Q13Q13Q2?pB1129pB112:S2Af0f3Q1]f1O3i2;1HpB212;O4Q1=Q1PQ2=Q2;O3g00flS2BQ1PQ2=Q1PQ1=Q13Q1NQ1Of4fEO2S2CQ1bO2Q2CO3pB0120Q1fQ16Q12fDO2S2DO1Q14Q1AQ15Q2DO1O2Q1BQ14Q1Af4O2S2EQ1>f4Q1|O2S2FQ1=Q13Q1NQ1Of5fFO2S2GQ1AO2Q2GO3f3Q14Q1Af6O2S2HQ1>f7Q1|O2Q13Q1hQ1iO1Q11Q1iO1g009lS2IQ13f1O2S2JQ1kQ13O1Q1qQ1mQ13O1Q1nQ1oQ1oQ1pQ1rQ13g00>_S2KQ13g00?BS2LQ13Q19O2S2MQ1tO3g00@HS2NQ2MO4Q1wO7Q1~Q23pB2124pB2125pB2126i2<4__x1pB012<Q13Q1=Q13Q1Nf0Q1AO2f0O3pB112<f0Q1Of9fJO2O1pB2127i2=2H0pB012=pB012;f1f0O2n2001000000121000000pB2128Q1Qf3Q1]O2S2Of0O6pB212;Q1GQ1HfDQ1JO2f2O2S2Pf6f2Q1fQ16Q12fCO2S2QO1S2RQ14Q1AQ15Q2QO1O2S2SQ1BQ14Q1Af3O2S2TQ1>f3Q1|O2Q1BQ2EQ2FO2f2Q14Q1Af5O2S2UQ1>f6Q1|O2Q13Q1hQ1iO1Q11Q1iO1Q2JQ1kQ13O1g00gHS2VQ1mQ13O1Q1nQ1oQ1oQ1pQ1qQ1mQ13O1Q1nQ1oQ1oQ1pQ1rQ13Q2MQ1yQ1}O4Q1wO7S2Wg00glS2XQ1oO1Q2VQ1mQ13O1Q1nQ1oQ1oQ1pQ1qQ1mQ13O1Q1nQ1oQ1oQ1pQ1rQ13Q1tQ1uQ2MO4Q1wO7S2YQ2XQ1oO1Q1lQ1mQ13O1Q1nQ1oQ1oQ1pQ2YQ2WO7S2ZO8S2[O8Q1~Q23pB2124pB2125pB2126pB012<Q13Q25Q14Q1Af1O2S2\Q1BQ14Q1Af2O2S2]Q1>f2Q1|O2O2pB1000S2^pB1000pB112<f0f8f1f2O3pB2127pB012=pB012;f1f0O2n2001000000121000000pB2128Q1BQ2]Q1>f2Q1LO2O2eO2O6i2>3HnepB012>i2?2HipB012?pB0122Q13Q26Q29Q1=Q13Q2PQ2:O3pB1000pB1000pB1122Q13Q1BQ1CQ1>f0Q17Q1?Q1;O1O1S2_O2S2`O2S2af5f1Q2RQ2SQ1BQ2]Q1>f2Q2_O2S2bQ1BQ2TQ1>f3Q2_O2O2f1Q2EQ1>f5Q2_O2Q13Q1hQ1iO1Q11Q1iO1Q2JQ1kQ13O1Q2VQ1mQ13O1Q1nQ1oQ1oQ1pQ1qQ1mQ13O1Q1nQ1oQ1oQ1pQ1rQ13Q2MQ1yQ1sQ13Q2_O2O4Q1wO7S2cQ2XQ1oO1Q2VQ1mQ13O1Q1nQ1oQ1oQ1pQ2YQ2XQ1oO1Q1lQ1mQ13O1Q1nQ1oQ1oQ1pQ2YQ2cO7O8O8Q1~Q23pB2124pB2125pB2126pB012<Q13Q2`Q2\Q1BQ2]Q2bO2pB1000pB1000pB112<f0f7f1f2O3pB2127pB012=pB012;f1f0O2n2001000000121000000pB2128Q1BQ2\Q1>f1Q1TO2O2eO2pB012?pB0122Q13Q2aQ1=Q13Q1GQ1HfDQ1KO2f1O2Q1Vf1fCO2O3pB1000pB1122g02hGfCfBf@f:f9O5Q1BQ14Q1]g012@S2dg013eS2eQ1JfCO2S2fQ1JO2S2gO2Q1BQ1BQ14Q1AQ1NQ2gQ17Q19O1O2S2hO2Q1>Q2hQ1NQ1AQ15g003FS2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2iQ2ig003eS2jO1O1S2kO1S2lO1S2mO1S2nO1S2oO1S2pO1S2qO1S2rO1S2sO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S2tO1S2uO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S2vO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S2wO1S2xO2S2yO2O2Q1=Q13Q1OQ1NQ2dQ2eQ1JfDO2S2zQ1JO2S2{Q17Q19O1O2S2|fCO2Q1AO3pB1000Q1BQ14Q1AQ1NQ2dQ2eQ1KQ2fO2Q1KO2Q17Q19O1O2S2}O2Q1>Q2}Q1NQ1AQ15Q2uO1S2~O2S30O2O2Q1=Q13Q1VQ1NQ2dQ2eQ1KQ2zO2Q1KO2Q17Q19O1O2S31fCO2Q1AO3pB1000O2O2Q1BQ14Q1]Q2{O2Q1BQ1BQ14Q1AQ2|O2Q1>Q2|Q2yO2O2Q1=Q13Q1OQ1NQ2dQ2eQ1JfEO2S32Q1JO2Q17Q19O1O2fDO2Q1AO3pB1000Q1BQ14Q1AQ31O2Q1>Q31Q30O2O2Q1=Q13Q1VQ1NQ2dQ2eQ1KQ32O2S33Q1KO2Q17Q19O1O2fDO2Q1AO3pB1000O2Q14Q1@g02ibS34Q13Q10g02j?S35Q33O1O3O1Q1Ng00oeS36Q17Q1YO1S37fCO2Q17Q18Q1?Q18Q1?Q19O1O1S38O1S39O1S3:O1S3;O2O2f0Q14Q1]Q2dQ2eQ1JfFO2Q1JO2O2Q1BQ1BQ14Q1AQ1NQ2dQ2eQ1JfGO2S3<Q1JO2Q17Q19O1O2S3=O2Q1>Q3=Q2yO2O2Q1=Q13Q1OQ1NQ2dQ2eQ1JfHO2S3>Q1JO2Q17Q19O1O2S3?fGO2Q1AO3pB1000Q1BQ14Q1AQ1NQ2dQ2eQ1KQ3<O2Q1KO2Q17Q19O1O2S3@O2Q1>Q3@Q30O2O2Q1=Q13Q1VQ1NQ2dQ2eQ1KQ3>O2Q1KO2Q17Q19O1O2S3AfGO2Q1AO3pB1000O2Q1BQ1BQ14Q1AQ3?O2Q1>Q3?Q2yO2O2Q1=Q13Q1OQ1NQ2dQ2eQ1JfIO2S3BQ1JO2Q17Q19O1O2fHO2Q1AO3pB1000Q1BQ14Q1AQ3AO2Q1>Q3AQ30O2O2Q1=Q13Q1VQ1NQ2dQ2eQ1KQ3BO2S3CQ1KO2Q17Q19O1O2fHO2Q1AO3pB1000Q14Q1@Q34Q13Q10Q35Q3CO1O3O1Q1NQ36Q37fGO2Q3;O2O2f0Q1BQ14Q1AQ1NQ2dQ2eQ1JfJO2Q1JO2Q17Q19O1O2S3DO2Q1>Q3DQ2yO2O2Q1=Q13Q1OQ1NQ2dQ2eQ1JfKO2S3EQ1JO2Q17Q19O1O2fJO2Q1AO3pB1000Q1BQ14Q1AQ1NQ2dQ2eQ1KQ3EO2Q1KO2Q17Q19O1O2S3FO2Q1>Q3FQ30O2O2Q1=Q13Q1VQ1NQ2dQ2eQ1KQ2eQ1JfLO2S3GO2S3HQ1KO2Q17Q19O1O2fKO2Q1AO3pB1000g01]FQ1@Q34Q13Q10Q35Q3HO1O3O1Q1NQ1NQ1NQ1NQ1NQ1NQ1NQ1Ng001IS3IQ13Q36Q1Of0fLO2S3JQ1IQ1HQ2eQ1JfMO2S3KQ1JO2f0O2S3LO2pB0122Q1AQ2wO3Q3IQ13Q36Q3JQ1PQ13g01:6S3MQ17Q18Q1[O1O1S3Nf0O2g02kgS3Og010BS3Pf0Q3NO2O1S3QQ1An0100000020000S3RO2pB0122Q1AQ2wO3O2Q3IQ13Q36Q1GQ1HfMQ1KO2f0O2Q1IQ1HQ2eQ1KQ3KO2Q1KO2f0O2O2pB0122Q1AQ2uO3O2Q3IQ13Q36Q1Vf0fLO2g02mMS3Sf0O1O2pB0122Q1AQ2uO3O2Q1IQ1HQ3GQ1JO2Q1]O2O2Q1NQ17Q1?Q1:O1S3TO1S3UQ36Q17Q18Q19O1O1S3VQ1Ng02o3S3WfLO1Q17Q19O1O2O2O2O2g030GS3XfLQ1JO2O2Q3XfLQ1KO2O2Q17Q1?Q18Q19O1O1S3YO1S3ZO2Q1NQ36Q37fJO2Q3;O2g031bfLfKfIfHfEfDfCfBfAf@f?f5f1f0O>g033;fLfKfJfIfHfGfFfCfBO9Q14Q3IQ13Q36Q1GQ1HfMQ1JO2S3[f0O2S3\Q3LO2i2@1npB012@Q1AQ2wO3Q1NQ3IQ13Q36Q3\g034WS3]Q3[f0O2O2pB012@Q1AQ2wO3Q17Q1?Q1?Q1?Q1?Q1?Q1?Q1?Q1?Q1?Q1?Q1?Q3YO1O1S3^O1O1O1O1O1O1O1O1O1O1S3_O2O2g0362fMfLfJfIfDfCf@O7Q14Q3IQ13Q36Q1GQ1HfNQ1KO2f0O2Q1IQ1HQ2eQ1KQ2eQ1JfNO2S3`O2S3aQ1KO2f0O2O2pB0122Q1AQ2uO3Q1NQ36Q17Q38O1S3bQ3IQ13Q1Vf0fMO2i2A1dpB012AQ1AQ2uO3O2Q17Q1?Q1?Q1?Q1\O1O1O1O1S3cO2O2Q1^Q13Q3IQ13Q1NQ36Q1Of0fNO2Q1IQ1HQ2eQ1JfOO2S3dQ1JO2S3ef0O2S3fO2S3gQ36Q1PQ13Q1QQ1]f0O2Q17Q19O1Q1An0100000020000Q3fO2S3hO2pB0122S3iQ1AQ2wO3S3jQ13Q1=Q13Q1NQ3IQ13Q36Q1Of0fOO2Q1IQ1HQ2eQ1JfPO2S3kQ1JO2f0O2O2pB0122Q1AQ2wO3S3lQ1IQ3eQ1]O2O2S3mf0O3pB0123S3nQ1^Q13Q1NQ3IQ13Q3gpB0122S3oQ1AQ2wO3S3pQ3IQ13Q3hpB0122S3qQ1AQ2wO3S3rO2Q3nQ1^Q13Q1IQ1HQ3`Q1JO2Q1]O2S3sQ13Q1=Q13Q3mQ1NQ3lf0O2O3pB0123g01GPS3tQ1BQ14Q1AQ1NQ2dQ3aQ1KO2Q17Q19O1O2S3uO2S3vQ1>Q3uQ30O2S3wO2S3xQ1=Q13Q1VQ1NQ2dQ2eQ1KQ3dO2Q1KO2Q17Q19O1O2fNO2Q1AO3S3ypB1000Q1BQ3vQ1>Q3uQ1NQ1AQ2_O2S3zO2O2Q3ypB1000S3{g037NS3|Q3xQ1=Q13Q1VQ3ufMO2Q1AO3S3}Q1BQ3vQ1>Q3uQ1NQ1AQ13f0pB012:Q2_O1S3~O2S40O2S41O2Q3}g0388S42Q3vQ3wQ3vQ41g038aS43Q3vQ3vQ1cp-0Q3vO2Q1=p-0Q3vQ3vO3eO3g01HTS44Q13Q13Q1>Q13f0pB012:Q1>Q13Q13g01I9Q1>f1f0O2S45O1pB0129pB012:S46Q3uQ3uQ1cQ13Q3uO2Q30Q40g01J[S47Q13Q13Q13Q13Q13Q13Q1NQ13f0pB012:Q13f0pB012:Q13f0pB012:Q1NQ13Q13Q1cQ13g039GQ13Q13g039jQ1Nf1f0O2O4O2i2B1mpB012BpB012@S48Q1AQ1AQ1cQ13Q1AO2S49Q2~Q3~g01IWS4:g01J<S4;Q13Q13Q13Q15Q15Q13f0pB012:Q13f0pB012:Q4;Q1cQ13Q15f0O1O2pB012:S4<Q2uQ2_Q1cQ13Q2_O2O<S4=OBS4>O<O6Q43Q3}Q3}Q1cp-0Q3}O2Q1=p-0Q3}Q3}O3eO3O6f2O4S4?Q3{Q3tQ1BQ14Q1AQ1NQ2dQ3dQ1JO2Q17Q19O1O2S4@O2S4AQ1>Q4@Q2yO2S4BO2S4CQ1=Q13Q1OQ1NQ2dQ3kQ1JO2Q17Q19O1O2fOO2Q1AO3S4DpB1000Q1BQ4AQ1>Q4@Q1NQ1AQ1|O2S4EO2O2Q4DpB1000S4FQ3|Q4CQ1=Q13Q1OQ4@fNO2Q1AO3S4GQ1BQ4AQ1>Q4@Q1NQ1AQ13f0pB012:Q1|O1S4HO2S4IO2S4JO2Q4GQ42Q4AQ4BQ4AQ4JQ43Q4AQ4AQ1cp-0Q4AO2Q1=p-0Q4AQ4AO3eO3Q44Q13Q13Q1>Q13f0pB012:Q1>Q46Q4@Q4@Q1cQ13Q4@O2Q2yQ4IQ47Q13Q13Q13Q13Q13Q13Q1NQ13f0pB012:Q13f0pB012:Q13f0pB012:Q1NQ48Q1AQ1AQ49Q2xQ4HQ4:Q4;Q13Q13Q13Q15Q15Q13f0pB012:Q13f0pB012:Q4<Q2wQ1|Q1cQ13Q1|O2O<S4KOBS4LO<O6Q43Q4GQ4GQ1cp-0Q4GO2Q1=p-0Q4GQ4GO3eO3O6f4O4S4MQ4FQ1fQ16Q12fOO2S4NO1S4OQ14Q1AQ15Q4NO1O2S4PQ13Q13Q1hQ1iO1Q11Q1iO1g009NS4QQ13Q2IQ13f2O2S4Rf1Q1jQ13O1O4S4SQ1kQ13O1Q1qQ1mQ13O1Q1nQ1oQ1oQ1pQ1rQ13Q2KQ13Q2MQ2LQ13Q1?Q19O1O2S4TO3S4UQ2NQ4UO4Q1wO7Q1~Q23pB2124pB2125pB2126pB012<i2C4__x2pB012CQ13Q13Q1=Q13Q1Nf0f1O2S4VQ4VO3pB112<pB112Cf0Q1IQ1HQ2eQ1JfRO2Q1JO2Q1]O2Q3IQ13Q36Q1Of0fRO2S4WQ1IQ1HQ2eQ1JfSO2Q1JO2f0O2O2pB0122Q1AQ2wO3O2pB2127pB2128i2D4HdL0pB212Di2E4HdD0pB212EQ3rg03:NQ13Q3fpB0122Q1]Q1AQ2wQ4?Q3{Q4MQ4FQ4OQ4PQ1hQ1iO1Q11Q1iO1Q1jQ13O1Q1kQ13O1Q1lQ1mQ13O1Q1nQ1oQ1oQ1pQ1xQ1qQ1mQ13O1Q1nQ1oQ1oQ1pQ1rQ13Q1vQ1yQ2KQ13Q1tQ1}O3O4Q1wO7O7Q1~Q23pB2124pB2125pB2126Q1BQ24Q1>Q1]Q4EO2O2S4Xf0pB2127pB2128pB212DpB212EO5O6Q3jg03;iS4YQ3oQ3qQ1AQ2wO4O6Q3IQ13Q36Q1GQ1HfOQ1JO2f0O2Q3fO2pB0122S4ZQ1AQ2wO3S4[g02FeS4\Q4ZQ3iQ1AQ2wQ13Q1BQ1CQ1>f0Q2yO2O2g02`6Q1]f1O2g02`XS4]Q1=Q13Q1]f1O3Q1QQ1]f1O2O2Q1QQ1]f2O2Q1PQ4]Q1=Q13Q1]f3O3Q1=Q13Q36Q1GQ1HfTQ1JO2S4^f5O2S4_Q1IQ1HQ2eQ1JfTO2S4`Q1JO2f5O2S4aO2Q1NQ36Q1Of5fSO2S4bQ4aO2S4cQ36Q1PQ13f1Q17Q19O1Q1An0100000020000Q4aO2O2O3f1Q1=Q13Q1]f4O3S4dQ2BQ13Q1]Q13Q1BQ1CQ1>f0Q4EO2O2Q1=Q13Q36Q1GQ1HfVQ1JO2S4ef1O2Q1IQ1HQ2eQ1JfVO2S4fQ1JO2S4gf1O2S4hO2Q1NQ36Q1Of1fUO2Q4hO2Q36Q17Q19O1Q4hO2O2O3i2F2HppB112Fi2G1ppB012GQ4XQ1^Q13Q17Q19O1Q13Q1=Q13Q36f0Q1IQ4gQ1]O2S4iO2S4jQ1NQ36Q1OQ1]fUO2Q4iO2Q36Q17Q19O1Q4iO2S4kO2O3pB0123Q1^Q13Q1AQ13Q1=Q13Q4kQ1NQ4jQ4kO2O3pB0123Q1hg01E2S4lg02ReS4mQ13O1Q4mQ13O1O2S4nO1S4oQ11Q4nO1S4pg02C[S4qQ13Q4iQ1hQ13O1O3Q11Q13O1g02SOS4rg02T>S4sf0f1g02TmS4tQ13g02VAS4uQ13Q17Q19O1O2g02UWS4vQ13Q19O2S4wO3S4xg03=CS4yQ13Q4tQ13Q4uQ13Q1AO2S4zQ4wO3Q4xO3S4{g015gS4|Q21Q1=Q1Pg02VkQ13Q1AQ17Q19O1Q1NQ36Q3Pg02W\S4}Q1Qg02X9S4~f1O:S50Q11Q4lQ4lQ13g02XZO2g02YBQ13O1O2O1S51g02YjS52Q13Q1Qg02ZPS53Q13Q1AQ17Q19O1Q1NQ36Q3PQ4}Q1QQ4~Q4sf0Q4xO<Q53Q13Q1AQ17Q19O1Q1NQ36Q3PQ4}Q1QQ4~Q4sf0Q4{O<O4i2H3lmppB212HQ1aO3dO7i2I7fv_listpB212Ii2J8hyp_listpB212JQ1=Q13Q36Q17Q19O1Q1IQ1HQ2eQ1JfUO2S54Q1JO2S55Q1]O2S56O2S57Q1NQ36Q1AQ56O2Q57O2O3eQ1OQ1]fTO2S58fEO6Q1GQ1HfUQ1JO2S59Q1]O2S5:fDO6pB012Ff5f0f4O7i2K1epB012Kf0O1Q27Q4dO1Q1^Q13Q4bQ13Q1=Q13Q36f0Q1IQ55f6O2S5;O2Q1NQ36Q1Of6fTO2S5<Q5;O2Q36Q1AQ5;O2O2O3pB0123Q4oQ4pQ4qQ13Q5<Q4qQ13Q5;Q1hQ13O1O3O3Q11Q13O1Q4rQ4sf0f1Q4tQ13Q4wQ4vQ13Q1?Q19O1O2S5=O3S5>Q4yQ13Q5>Q4tQ13Q4zQ5=O3O3S5?Q4|Q21Q1=Q1PQ50Q51Q52Q13Q1QQ53Q13Q1AQ17Q19O1Q1NQ36Q3PQ4}Q1QQ4~Q4sf0Q5>O<Q53Q13Q1AQ17Q19O1Q1NQ36Q3PQ4}Q1QQ4~Q4sf0Q5?O<O4pB212HQ1aO3dO7pB212IpB212JQ1=Q13Q4cQ1NQ4cQ36Q1AQ4aO2O2O3eQ4_fBf5f4Q3tQ1BQ14Q1AQ1NQ2dQ2eQ1KQ4`O2Q1KO2Q17Q19O1O2S5@O2S5AQ1>Q5@Q30O2S5BO2S5CQ1=Q13Q1VQ1NQ2dQ2eQ1KQ54O2Q1KO2Q17Q19O1O2S5DfTO2Q1AO3S5EpB1000S5FQ1BQ5AQ1>Q5@Q3zO2S5GO2S5HQ5EpB1000S5IQ3|Q5CQ1=Q13Q1VQ5@fSO2Q1AO3S5JQ5HQ5JQ42Q5AQ5BQ5AQ5GQ43Q5AQ5AQ1cp-0Q5AO2S5KO3Q44Q13Q13Q1>Q13f0pB012:Q1>Q46Q5@Q5@Q1cQ13Q5@O2S5LQ30Q3zQ47Q13Q13Q13Q13Q13Q13Q1NQ13f0pB012:Q13f0pB012:Q13f0pB012:Q1NQ48Q1AQ1AQ49Q2~Q2_Q4=OBS5MO<O6Q43Q5JQ5JQ1cp-0Q5JO2S5NO3O6f8O4S5OQ5IQ3tQ1BQ14Q1AQ1NQ2dQ54Q1JO2Q17Q19O1O2S5PO2S5QQ1>Q5PQ2yO2S5RO2S5SQ1=Q13Q1OQ1NQ2dQ4fQ1JO2Q17Q19O1O2S5TfUO2Q1AO3S5UpB1000S5VQ1BQ5QQ1>Q5PQ4EO2S5WO2S5XQ5UpB1000S5YQ3|Q5SQ1=Q13Q1OQ5PfTO2Q1AO3S5ZQ5XQ5ZQ42Q5QQ5RQ5QQ5WQ43Q5QQ5QQ1cp-0Q5QO2S5[O3Q44Q13Q13Q1>Q13f0pB012:Q1>Q46Q5PQ5PQ1cQ13Q5PO2S5\Q2yQ4EQ47Q13Q13Q13Q13Q13Q13Q1NQ13f0pB012:Q13f0pB012:Q13f0pB012:Q1NQ48Q1AQ1AQ49Q2xQ1|Q4KOBS5]O<O6Q43Q5ZQ5ZQ1cp-0Q5ZO2S5^O3O6f:O4S5_Q5YQ1fQ16Q12fUO2S5`O1S5aQ14Q1AQ15Q5`O1O2S5bQ1BQ14Q1Af8O2S5cQ1>f8Q4EO2Q27Q1=Q13f9Q1]O3O1S5df7Q13Q13Q4qQ1ig02D;S5eg02DgS5fQ13g02EPS5gQ13Q2kO2S5hg02^LS5iQ13g02_5Q13g01DTQ19O1O2S5jQ5gQ13Q2jO2S5kO3O3S5lg02F9S5mO2Q1hQ1iO1O3S5nQ11Q1iO1Q4QQ13Q1jQ13O1f1Q4QQ13Q4QQ13Q4Rf2Q1jQ13O1O4f2Q1jQ13O1O4O4S5oQ1kQ13O1Q2VQ1mQ13O1Q1nQ1oQ1oQ1pg01S8S5pQ1mQ13O1Q1nQ1oQ1oQ1pQ1qQ1mQ13O1Q1nQ1oQ1oQ1pQ1rQ13Q1vQ2NQ2MO4Q1wO7O6S5qQ2XQ1oO1Q2VQ1mQ13O1Q1nQ1oQ1oQ1pQ1qQ1mQ13O1Q1nQ1oQ1oQ1pQ1rQ13Q1vQ1uQ2LQ13Q1EO2S5rO4Q1wO7S5sQ2XQ1oO1Q5pQ1mQ13O1Q1nQ1oQ1oQ1pQ1qQ1mQ13O1Q1nQ1oQ1oQ1pQ1rQ13Q2MQ2NQ1vO4Q1wO7O6S5tO8S5uO8Q1~Q20f0f2Q21Q22O4S5vpB2124pB2125pB2126pB012<pB012CQ13Q13Q1=Q13Q1]f0O3g015JS5wpB1000Q14Q1]f2O2S5xQ1=Q13f2Q1]O3Q5wpB1000pB1000S5ypB1000pB112<pB112Cf0Q2dQ2eQ1JfZO2S5zQ1JO2S5{f;f6fCO4pB2127n2001000000121000000pB2128pB212DpB212EO3O6pB012>f0O1i2L1rn10212012L00021112K1112@pB2120pB212LpB012FpB012GO5O6Q1=Q13Q1NQ3pQ3sO2Q4[O3g03=mfOfNfHfGfFfEfLfKfDfCfBO;Q14Q1NQ1NQ1NQ3UQ36Q3VQ1NQ3WfOO1Q17Q19O1O2O2O2Q3XfOQ1JO2O2Q3XfOQ1KO2O2Q17Q18Q18Q18Q1?Q1?Q1?Q1{O1S5|O1O1O1O1O1O1S5}O2Q13Q1BQ14Q3Nf0O2S5~Q14f0Q17Q18Q5|O1O1S60O2O2S61g03?KQ1HfRQ1JO2S62f1f0O3Q14Q1GQ62f1O2Q1GQ62g03@jS63Q62O1S64O2O2g03BES65Q1HfSQ1JO2S66O1S67Q1BQ14Q3NQ63Q66O1S68O2Q14Q68Q60O2O2S69Q2BQ13Q1GQ4^f3O2Q13Q14f0Q1GQ59Q63Q59O1S6:O2S6;O2pB0123f1Q1Of3fSO2S6<fBf3Q5OQ5IQ5_Q5YQ5aQ5bQ13Q1hQ1iO1Q11Q1iO1Q2JQ1kQ13O1Q2VQ1mQ13O1Q1nQ1oQ1oQ1pQ1lQ1mQ13O1Q1nQ1oQ1oQ1pQ1qQ1mQ13O1Q1nQ1oQ1oQ1pQ1rQ13Q1sQ13Q3NO2S6=Q1uQ2MO4Q1wO7S6>Q1qQ1mQ13O1Q1nQ1oQ1oQ1pQ1rQ13Q2MQ1uQ1sQ13Q60O2O4Q1wO7O7Q2XQ1oO1Q2ZO8Q1~Q5vpB2124pB2125pB2126pB012<S6?Q13Q61Q1BQ2\Q1>f1Q1|O2O2S6@pB1000pB112<S6Af0f7f6O2pB2127pB2128pB212DpB212EQ5OQ5IQ5_Q5YQ5aQ5bp-0Q13Q1hQ1iO1Q11Q1iO1Q2JQ1kQ13O1Q2VQ1mQ13O1Q1nQ1oQ1oQ1pQ1lQ1mQ13O1Q1nQ1oQ1oQ1pQ6>g01`lS6BQ1mQ13O1Q1nQ1oQ1oQ1pf3O6O7S6CQ2XQ1oO1Q5tO8S6DQ1~Q5vpB2124pB2125pB2126pB012<i2M4__p1pB012MS6Ep-0Q13Q1BQ5~f1O2S6FQ28Q5wpB1000pB1000pB112<pB112MS6Gf0Q14f7Q60O2f7f6O3pB2127pB2128pB212DpB212EO3O6Q14Q6<Q1GQ4^Q63Q4^O1S6HO2O2Q2BQ13Q6;Q13Q14Q1Of5fUO2f0O2pB0123f0Q1OQ6:fTO2S6IfCQ6:Q3tQ1BQ14Q1AQ5DO2S6JQ1>Q5DQ30O2S6KO2S6LQ1=Q13Q1VQ1NQ2dQ2eQ1KQ4fO2Q1KO2Q17Q19O1O2S6MfUO2Q1AO3S6NpB1000Q1BQ6JQ1>Q5DQ3zO2S6OO2S6PQ6NpB1000S6QQ3|Q6LQ5EQ6PQ5EQ42Q6JQ6KQ6JQ6OQ43Q6JQ6JQ1cp-0Q6JO2O3Q44Q13Q13Q1>Q13f0pB012:Q1>Q46Q5DQ5DQ1cQ13Q5DO2Q30Q3zQ5MO<O6Q43Q5EQ5EQ1cp-0Q5EO2O3O6f9O4S6RQ6QQ3tQ1BQ14Q1AQ5TO2S6SQ1>Q5TQ2yO2S6TO2S6UQ1=Q13Q1OQ1NQ2dQ2eQ1JfWO2S6VQ1JO2Q17Q19O1O2S6WfVO2Q1AO3S6XpB1000Q1BQ6SQ1>Q5TQ4EO2S6YO2S6ZQ6XpB1000S6[Q3|Q6UQ5UQ6ZQ5UQ42Q6SQ6TQ6SQ6YQ43Q6SQ6SQ1cp-0Q6SO2O3Q44Q13Q13Q1>Q13f0pB012:Q1>Q46Q5TQ5TQ1cQ13Q5TO2Q2yQ4EQ5]O<O6Q43Q5UQ5UQ1cp-0Q5UO2O3O6f;O4S6\Q6[Q1fQ16Q12fVO2S6]O1S6^Q14Q1AQ15Q6]O1O2S6_Q6?Q6Af0Q63Q1HfYQ1JO2S6`O1S6af5O2pB2127pB2128pB212DpB212EQ6RQ6QQ6\Q6[Q6^Q6_Q6EQ6Gf0Q14Q6aQ60O2Q6af5O3pB2127pB2128pB212DpB212EO3O6Q14Q1Of4fTO2Q6IO2f0pB212;pB212;i2N3HdrpB212NpB212;i2O2HcpB012Oi2P1cpB012PQ13Q61Q14Q1Of1fQO2Q1OQ64fQO2O2pB1000pB112PQ13Q61Q27Q1=Q13f1Q68O3O1S6bg03CfQ4^f2f1f0O4Q14Q1GQ4^f2O2Q1GQ4^g03EES6cQ4^O1S6dO2O2g03F`S6eQ59O1Q1BQ14Q3NQ6cQ59O1S6fO2Q14Q6fQ60O2O2Q2BQ13Q1GQ4ef4O2Q13Q14f0Q1GQ1HfWQ1JO2S6gQ6cQ6gO1S6hO2S6iO2pB0123f1Q1Of4fUO2S6jfDf4Q3tQ1BQ14Q1AQ6MO2S6kQ1>Q6MQ30O2S6lO2S6mQ1=Q13Q1VQ1NQ2dQ2eQ1KQ6VO2Q1KO2Q17Q19O1O2S6nfVO2Q1AO3S6opB1000S6pQ1BQ6kQ1>Q6MQ3zO2S6qO2S6rQ6opB1000S6sQ3|Q6mQ6NQ6rQ6NQ42Q6kQ6lQ6kQ6qQ43Q6kQ6kQ1cp-0Q6kO2S6tO3Q44Q13Q13Q1>Q13f0pB012:Q1>Q46Q6MQ6MQ1cQ13Q6MO2S6uQ30Q3zQ5MO<O6Q43Q6NQ6NQ1cp-0Q6NO2S6vO3O6f:O4S6wQ6sQ3tQ1BQ14Q1AQ6WO2S6xQ1>Q6WQ2yO2S6yO2S6zQ1=Q13Q1OQ1NQ2dQ2eQ1JfXO2S6{Q1JO2Q17Q19O1O2S6|fWO2Q1AO3S6}pB1000S6~Q1BQ6xQ1>Q6WQ4EO2S70O2S71Q6}pB1000S72Q3|Q6zQ6XQ71Q6XQ42Q6xQ6yQ6xQ70Q43Q6xQ6xQ1cp-0Q6xO2S73O3Q44Q13Q13Q1>Q13f0pB012:Q1>Q46Q6WQ6WQ1cQ13Q6WO2S74Q2yQ4EQ5]O<O6Q43Q6XQ6XQ1cp-0Q6XO2S75O3O6f<O4S76Q72Q1fQ16Q12fWO2S77O1S78Q14Q1AQ15Q77O1O2S79Q6?Q6Af0f8f7O2pB2127pB2128pB212DpB212EQ6wQ6sQ76Q72Q78Q79Q6EQ6Gf0Q14f8Q60O2f8f7O3pB2127pB2128pB212DpB212EO3O6Q14Q6jQ1GQ4eQ6cQ4eO1S7:O2O2Q2BQ13Q6iQ13Q14Q1Of6fWO2f0O2pB0123f0Q1OQ6hfVO2S7;fEQ6hQ3tQ1BQ14Q1AQ6nO2S7<Q1>Q6nQ30O2S7=O2S7>Q1=Q13Q1VQ1NQ2dQ2eQ1KQ6{O2Q1KO2Q17Q19O1O2S7?fWO2Q1AO3S7@pB1000S7AQ1BQ7<Q1>Q6nQ3zO2S7BO2S7CQ7@pB1000S7DQ3|Q7>Q6oQ7CQ6oQ42Q7<Q7=Q7<Q7BQ43Q7<Q7<Q1cp-0Q7<O2S7EO3Q44Q13Q13Q1>Q13f0pB012:Q1>Q46Q6nQ6nQ1cQ13Q6nO2S7FQ30Q3zQ5MO<O6Q43Q6oQ6oQ1cp-0Q6oO2S7GO3O6f;O4S7HQ7DQ3tQ1BQ14Q1AQ6|O2S7IQ1>Q6|Q2yO2S7JO2S7KQ1=Q13Q1OQ1NQ2dQ2eQ1JfYO2S7LQ1JO2Q17Q19O1O2S7MfXO2Q1AO3S7NpB1000S7OQ1BQ7IQ1>Q6|Q4EO2S7PO2S7QQ7NpB1000S7RQ3|Q7KQ6}Q7QQ6}Q42Q7IQ7JQ7IQ7PQ43Q7IQ7IQ1cp-0Q7IO2S7SO3Q44Q13Q13Q1>Q13f0pB012:Q1>Q46Q6|Q6|Q1cQ13Q6|O2S7TQ2yQ4EQ5]O<O6Q43Q6}Q6}Q1cp-0Q6}O2S7UO3O6f=O4S7VQ7RQ1fQ16Q12fXO2S7WO1S7XQ14Q1AQ15Q7WO1O2S7YQ6?Q6Af0Q6cQ1Hf[Q1JO2S7ZO1S7[f5O2pB2127pB2128pB212DpB212EQ7HQ7DQ7VQ7RQ7XQ7YQ6EQ6Gf0Q14Q7[Q60O2S7\Q7[f5O3pB2127pB2128pB212DpB212EO3O6Q14Q1Of5fVO2Q7;O2f0pB212;pB212;i2Q3HsrpB212QpB212;i2R3HcdpB012RpB012OpB012PQ13Q61Q6bQ14Q1Of2fSO2Q1OQ6dfSO2O2pB1000pB1000pB112Pg03HAfQfPQ64Q6cQ62O1fOfNfMfLQ65Q62O1Q6eQ62O1g03I]Q62O1f1f0O=Q14Q1NQ1NQ1NQ1NQ1NQ1NQ1NQ36Q17Q1EO1S7]Q3IQ13Q4WpB012PQ1AQ2vO3O2Q17Q1DO1S7^O2Q3IQ13Q36Q4WQ1NQ1PQ13Q1Qf0Q68O2Q17Q1?Q19O1O1S7_Q1PQ13Q1Qf0Q6cQ66O1O2Q3VQ17Q39O1S7`n0100000020000n0100000020000Q3QO2O2pB012PQ3NQ2tO3O2Q3IQ13Q36Q1Vf0fRO2Q1NQ3bQ3Sf0O1O2S7aO2pB012AQ1AQ2uO3O2Q5}O2Q3ZO2Q3_O2Q3cO2Q1NQ36Q37fPO2Q3;O2O2Q1^Q13Q1NQ1NQ3IQ13Q36Q1GQ4^f0O2Q3]Q4^f0O2O2pB012@S7bQ1AQ2vO3Q36Q1GQ66Q1]O2Q3]Q66Q1]O2O2O2Q3IQ7bQ3NQ2tO3O2Q13Q1=Q13f0Q1NQ1NQ36Q7]Q3IQ13Q1Of0fTO2S7cpB012PQ1AQ2vO3O2Q7^O2Q3IQ13Q36Q7cQ1PQ13Q1Qf0Q6:O2Q7_Q1PQ13Q1Qf0Q6fO2Q3VQ7`n0100000020000n0100000020000O2pB012PQ3NQ2tO3O2O3pB0123Q67Q69Q6eQ4^O1Q1BQ14Q3NQ6dO2Q14Q6dQ60O2O2Q1^Q13Q3IQ13Q36Q7]Q1Of0fUO2S7dO2S7epB012PS7fQ1AQ2vO3Q13Q1=Q13Q1NQ1Nf0Q36Q1GQ4eQ1]O2Q3]Q4eQ1]O2O2S7gO2Q3IQ13Q36Q1GQ6gf0O2Q3]Q6gf0O2O2pB012@Q3NQ2tO3O2Q1NQ1NQ36Q7]Q3IQ13Q1Of0fVO2S7hpB012PQ1AQ2vO3O2S7iQ7^O2Q3IQ13Q36Q7hQ1PQ13Q1Qf0Q63Q6gO1S7jO2Q7_Q1PQ13Q1Qf0Q6hO2Q3VQ7`n0100000020000n0100000020000O2pB012PQ3NQ2tO3S7kO2S7lO3pB0123S7mQ1^Q13Q36Q7]Q3IQ13Q7dpB012PS7nQ1AQ2vO3O2S7oQ7mQ1^Q13Q3IQ13Q36Q7dQ1PQ13Q1Qf0Q63Q4eO1S7pO2Q7_Q1PQ13Q1Qf0Q7:O2Q3VQ7`n0100000020000n0100000020000S7qO2S7rpB012PS7sQ3NQ2tO3S7tQ13Q1=Q13Q1NQ1NQ7iQ7gO2f0O2Q7lO3pB0123Q2<Q1PQ1QQ1]Q6:O2S7uQ2=Q2@Q2Af0Q1]Q7pQ3tQ6pQ6sQ3|Q6mQ6NQ1BQ6kQ1>Q6MQ40O2S7vO2Q6NQ42Q6kQ6lQ6kQ7vQ43Q6kQ6kQ6tQ1=p-0Q6kQ6kO3eO3Q44Q13Q13Q1>Q13f0pB012:Q1>Q46Q6MQ6MQ6uQ30Q40Q4>O<O6Q43Q6NQ6NQ6vQ1=p-0Q6NQ6NO3eO3O6f:O4Q6sQ3tQ6~Q72Q3|Q6zQ6XQ1BQ6xQ1>Q6WQ4IO2S7wO2Q6XQ42Q6xQ6yQ6xQ7wQ43Q6xQ6xQ73Q1=p-0Q6xQ6xO3eO3Q44Q13Q13Q1>Q13f0pB012:Q1>Q46Q6WQ6WQ74Q2yQ4IQ4LO<O6Q43Q6XQ6XQ75Q1=p-0Q6XQ6XO3eO3O6f<O4Q72Q78Q79p-0Q13Q13Q5nQ11Q1iO1Q5oQ1kQ13O1Q2VQ1mQ13O1Q1nQ1oQ1oQ1pQ1lQ1mQ13O1Q1nQ1oQ1oQ1pQ6>Q6BQ1mQ13O1Q1nQ1oQ1oQ1pf4O6O7Q2XQ1oO1Q2VQ1mQ13O1Q1nQ1oQ1oQ1pQ5sQ2XQ1oO1Q5qO8O8Q1~Q23pB2124pB2125pB2126pB012<pB012CpB012MS7xp-0Q13Q13Q1BQ5~f2O2Q5xQ1=Q13Q1]f2O3Q5wpB1000pB1000pB1000pB112<pB112CpB112MS7yf0Q14Q63Q1HfZQ1JO2S7zO1S7{Q60O2Q5{Q7{f6fCO5pB2127pB2128pB212DpB212EO3pB212;O4Q1=Q1PQ2=Q7uO3Q2BQ1PQ2=Q1PQ1=Q13Q1NQ1NQ36Q7]Q3IQ13Q1Of0fWO2S7|pB012PQ1AQ2vO3O2S7}Q36Q1GQ6gQ1]O2S7~Q1PQ13f0Q7_Q1PQ13Q1QQ1]Q6hO2S80Q3VQ1PQ13Q1`Q7^Q1PQ13g01jlS81Q1]Q1]O2Q7]Q7`n0100000020000S82n0100000020000S83n0100000020001n0100000020001O2O2Q3IQ13Q36Q7|Q1PQ13Q1Qf0Q63Q1HfXQ1JO2S84O1S85O2Q7_Q1PQ13Q1Qf0Q6cQ84O1S86O2Q3VQ7`n0100000020000n0100000020000O2pB012PQ3NQ2tO3S87O2Q1NQ1NQ7}Q7^O2Q87O2O3pB0120Q2<Q1PQ1QQ1]Q7:O2S88Q2=Q2@Q2Af0Q1]Q6hQ3tQ7AQ7DQ3|Q7>Q6oQ1BQ7<Q1>Q6nQ40O2S89O2Q6oQ42Q7<Q7=Q7<Q89Q43Q7<Q7<Q7EQ1=p-0Q7<Q7<O3eO3Q44Q13Q13Q1>Q13f0pB012:Q1>Q46Q6nQ6nQ7FQ30Q40Q4>O<O6Q43Q6oQ6oQ7GQ1=p-0Q6oQ6oO3eO3O6f;O4S8:Q7DQ3tQ7OQ7RQ3|Q7KQ6}Q1BQ7IQ1>Q6|Q4IO2S8;O2Q6}Q42Q7IQ7JQ7IQ8;Q43Q7IQ7IQ7SQ1=p-0Q7IQ7IO3eO3Q44Q13Q13Q1>Q13f0pB012:Q1>Q46Q6|Q6|Q7TQ2yQ4IQ4LO<O6Q43Q6}Q6}Q7UQ1=p-0Q6}Q6}O3eO3O6f=O4S8<Q7RQ7XQ7YQ7xQ7yf0Q7\Q2dQ2eQ1Jf[O2S8=Q1JO2S8>Q7[f6fDO5pB2127pB2128pB212DpB212EO3pB212;O4Q1=Q1PQ2=Q88O3Q2BQ1PQ2=Q1PQ1=Q13Q1NQ1NQ36Q7]Q3IQ13Q1Of0fXO2S8?pB012PQ1AQ2vO3O2S8@Q36Q1GQ84Q1]O2S8AQ1PQ13f0Q3VQ83n0100000020001O2O2Q3IQ13Q36Q8?Q1PQ13Q1Qf0Q6aO2Q7_Q1PQ13Q1Qf0Q6cQ6`O1S8BO2Q3VQ7`n0100000020000n0100000020000O2pB012PQ3NQ2tO3S8CO2Q1NQ1NQ8@Q7^O2Q8CO2S8DO3pB0120Q1^Q1PQ1aQ1PQ1=Q13Q1NQ1NQ8@Q36Q8AQ1PQ13f0Q7^Q82n0100000020000O2O2Q8CO2Q8DO3pB0120Q1^Q13Q17Q19O1Q13Q1=Q13Q1NQ1NQ8@Q36f0Q7^O2O2Q8CO2Q8DO3pB0123Q8:Q7DQ8<Q7RQ7XQ7YQ13Q13Q1hQ1iO1Q11Q1iO1Q4SQ1kQ13O1Q1qQ1mQ13O1Q1nQ1oQ1oQ1pQ1rQ13Q2KQ13Q2KQ13g00m^S8EQ13Q1sQ13Q7]O2S8FQ2MO3S8GQ8EQ13Q1sQ13Q17Q19O1O2S8HQ1sQ13Q7^O2S8IO3O3Q4TO3Q2NQ2KQ13Q2KQ13Q8GQ8IO3Q4TO3O4Q1wO7Q1~Q23pB2124pB2125pB2126pB012<pB012CQ13Q13Q1=Q13Q1NQ1NQ36Q7]f0O2S8JQ36Q17Q19O1Q7^O2O2f1O2Q1NQ1NQ8JQ7^O2f1O2O3pB112<pB112Cf0Q3IQ13Q36Q1Of0f[O2S8KQ1PQ13Q1Qf0Q63Q1Hf\Q1JO2S8LO1S8MO2Q7_Q1PQ13Q1Qf0Q6cQ8LO1O2Q3VQ7`n0100000020000n0100000020000S8NO2pB012PQ3NQ2tO3S8OQ3IQ13Q8KpB012PQ1AQ2vO3S8PO2pB2127pB2128pB212DpB212EQ7~fFO6Q1`Q1dO6Q80f0O6pB212;Q1QQ1]Q7pO2f0O6pB212;Q1=Q13Q1NQ1NQ7oQ36Q5:Q3]Q59Q1]O2O2O2Q7tO2Q1NQ1NQ7oQ7^O2Q7tO2O3eQ3IQ13Q36Q1GQ4ef0O2Q3]Q4ef0O2O2pB012@S8QQ3NQ2tO3Q4\Q8QQ7sQ3NQ2tQ13Q1BQ5~Q1>f0Q1NQ3NQ15Q2tO1O2O2O2S8RQ1^Q13Q1Of1fVO2S8SQ13Q1=Q13Q36f0Q1PQ13Q1Qf2Q85O2S8TQ7_Q1PQ13Q1Qf2Q86O2S8UQ3VQ1PQ13Q2;Q7^Q1PQ13Q81f2Q1]O2Q7]Q7`n0100000020000n0100000020000n0100000020001n0100000020001O2Q36Q1Of2fWO2S8VQ1PQ13Q8TQ7_Q1PQ13Q8UQ3VQ7`n0100000020000n0100000020000S8WO2O3pB0123Q1Qf1Q7jO2S8XQ1PQ1PQ1=Q13Q36Q1Of3fXO2S8YQ1PQ13f0Q7_Q1PQ13Q1Qf3Q8BO2S8ZQ3VQ1PQ13Q2OQ7^Q1PQ13Q81f3Q1]O2Q7]Q7`n0100000020000n0100000020000n0100000020001n0100000020001S8[O2Q36Q8YQ1PQ13f0Q7_Q1PQ13Q8ZQ3VQ7`n0100000020000n0100000020000O2O3f0Q4oQ4pQ4qQ13Q8YQ1hQ13O1O3Q11Q13O1Q4rQ4sf0f1Q4tQ13Q4wQ4uQ13Q7_O2O3S8\Q8\Q4|Q21Q1=Q1PQ50Q51Q52Q13Q1QQ53Q13Q1AQ17Q19O1Q1NQ36Q3PQ4}Q1QQ4~Q4sf0Q8\O<S8]Q8]O4pB212HQ1aO3dO7pB212IpB212JQ1=Q13Q36Q8VQ7_O2S8^Q8^O3eQ8UQ1PQ1PQ1=Q13Q36Q1Of4fYO2S8_Q1PQ13f0Q3VQ1PQ13Q1Qf4Q1]O2S8`Q7^Q1PQ13Q81f4Q1]O2S8aQ7]Q7`n0100000020000n0100000020000n0100000020001S8bO2Q36Q8_Q1PQ13f0Q3VQ7`n0100000020000O2O3f0Q4oQ4pQ4qQ13Q8_Q1hQ13O1O3Q11Q13O1Q4rQ4sf0f1Q4tQ13Q4wQ4uQ13Q3VO2O3S8cQ8cQ4|Q21Q1=Q1PQ50Q51Q52Q13Q1QQ53Q13Q1AQ17Q19O1Q1NQ36Q3PQ4}Q1QQ4~Q4sf0Q8cO<S8dQ8dO4pB212HQ1aO3dO7pB212IpB212JQ1=Q13Q36Q8YQ3VO2S8eQ8eO3eQ2<Q1PQ2OQ2=Q2@Q2Af0f4Q1]Q3tQ1BQ14Q1AQ1NQ2dQ2eQ1KQ5zO2Q1KO2Q17Q19O1O2S8fO2S8gQ1>Q8fQ30O2S8hO2S8iQ1=Q13Q1VQ1NQ2dQ2eQ1KQ8=O2Q1KO2Q17Q19O1O2S8jfZO2Q1AO3S8kpB1000Q1BQ8gQ1>Q8fQ3zO2O2Q8kpB1000S8lQ3|Q8iQ1=Q13Q1VQ8ffYO2Q1AO3S8mQ1BQ8gQ1>Q8fQ40O2S8nO2Q8mQ42Q8gQ8hQ8gQ8nQ43Q8gQ8gQ1cp-0Q8gO2Q1=p-0Q8gQ8gO3eO3Q44Q13Q13Q1>Q13f0pB012:Q1>Q46Q8fQ8fQ1cQ13Q8fO2Q30Q40Q4>O<O6Q43Q8mQ8mQ1cp-0Q8mO2Q1=p-0Q8mQ8mO3eO3O6f>O4S8oQ8lQ3tQ1BQ14Q1AQ1NQ8>Q17Q19O1O2S8pO2S8qQ1>Q8pQ2yO2S8rO2S8sQ1=Q13Q1OQ1NQ2dQ2eQ1Jf\O2S8tQ1JO2Q17Q19O1O2S8uf[O2Q1AO3S8vpB1000Q1BQ8qQ1>Q8pQ4EO2O2Q8vpB1000S8wQ3|Q8sQ1=Q13Q1OQ8pfZO2Q1AO3S8xQ1BQ8qQ1>Q8pQ4IO2S8yO2Q8xQ42Q8qQ8rQ8qQ8yQ43Q8qQ8qQ1cp-0Q8qO2Q1=p-0Q8qQ8qO3eO3Q44Q13Q13Q1>Q13f0pB012:Q1>Q46Q8pQ8pQ1cQ13Q8pO2Q2yQ4IQ4LO<O6Q43Q8xQ8xQ1cp-0Q8xO2Q1=p-0Q8xQ8xO3eO3O6f@O4S8zQ8wQ1fQ16Q12f[O2S8{O1S8|Q14Q1AQ15Q8{O1O2S8}p-0Q13Q1hQ1iO1Q11Q1iO1Q2JQ1kQ13O1Q6DQ1~Q23pB2124pB2125pB2126pB012<pB012MQ6Gf0Q1>f8Q1NQ3NQ17Q18Q3TO1O1S8~O2S90O2f8f7O3pB2127pB2128pB212DpB212EO3pB212;O4Q1=Q1PQ2=Q2OO3S91Q2BQ1PQ2=Q1PQ1=Q13Q36Q1Of5fZO2S92Q1PQ13f0Q7^Q1PQ13Q81f5Q1]O2S93Q7]Q7`n0100000020000n0100000020000S94O2Q36Q92Q7`O2S95O3pB0120Q2<Q1PQ8aQ2=Q13Q13Q1BQ1=Q1PQ81f1f0O2S96Q2=O3Q14f1f2O2S97pB1000Q14f0f1O2Q1=Q1PQ81f2f1O2S98Q2=O3pB1000S99Q97Q1=Q1PQ81f3f2O2S9:Q2=O3pB1000g03K?f1f0O2f0n2001000000120000000pB0129pB012:Q13Q13Q99pB1129pB112:f0f5Q1]Q3tQ1BQ14Q1AQ8jO2S9;Q1>Q8jQ30O2S9<O2S9=Q1=Q13Q1VQ1NQ2dQ2eQ1KQ8tO2S9>Q1KO2Q17Q19O1O2f[O2Q1AO3S9?pB1000S9@Q1BQ9;Q1>Q8jQ3zO2S9AO2S9BQ9?pB1000S9CQ3|Q9=Q8kQ1BQ9;Q1>Q8jQ40O2S9DO2Q8kQ42Q9;Q9<Q9;Q9DQ43Q9;Q9;Q1cp-0Q9;O2S9EQ1=p-0Q9;Q9;O3eO3Q44Q13Q13Q1>Q13f0pB012:Q1>Q46Q8jQ8jQ1cQ13Q8jO2S9FQ30Q40Q4>O<O6Q43Q8kQ8kQ1cp-0Q8kO2S9GQ1=p-0Q8kQ8kO3eO3O6f?O4S9HQ9CQ3tQ1BQ14Q1AQ8uO2S9IQ1>Q8uQ2yO2S9JO2S9KQ1=Q13Q1OQ1NQ2dQ2eQ1Jf]O2Q1JO2Q17Q19O1O2f\O2Q1AO3S9LpB1000S9MQ1BQ9IQ1>Q8uQ4EO2S9NO2S9OQ9LpB1000S9PQ3|Q9KQ8vQ1BQ9IQ1>Q8uQ4IO2S9QO2Q8vQ42Q9IQ9JQ9IQ9QQ43Q9IQ9IQ1cp-0Q9IO2S9RQ1=p-0Q9IQ9IO3eO3Q44Q13Q13Q1>Q13f0pB012:Q1>Q46Q8uQ8uQ1cQ13Q8uO2S9SQ2yQ4IQ4LO<O6Q43Q8vQ8vQ1cp-0Q8vO2S9TQ1=p-0Q8vQ8vO3eO3O6fAO4S9UQ9PQ1fQ16Q12f\O2S9VO1S9WQ14Q1AQ15Q9VO1O2S9Xp-0Q13Q1hQ1iO1Q11Q1iO1Q2JQ1kQ13O1Q2VQ1mQ13O1Q1nQ1oQ1oQ1pQ6CQ2XQ1oO1Q1qQ1mQ13O1Q1nQ1oQ1oQ1pQ1rQ13Q1vQ1uQ2MO4Q1wO7O8Q1~Q23pB2124pB2125pB2126pB012<pB012Mp-0Q13Q6FQ14Q1]f1O2pB1000pB112<pB112Mf0Q1>f9Q90O2f9f8O3pB2127pB2128pB212DpB212EO3pB212;O4Q1=Q1PQ2=Q8aO3Q2BQ1PQ2=Q1PQ1=Q13Q36Q1Of6f[O2S9YQ1PQ13f0Q7]Q7`n0100000020000S9ZO2Q36Q9YQ7`O2O3pB0120Q4oQ4pQ4qQ13Q9YQ1hQ13O1O3S9[Q11Q13O1Q4rQ4sf0f1Q4tQ13Q4wQ4uQ13Q7`O2O3S9\Q9\Q4|Q21Q1=Q1PQ50Q51Q52Q13Q1QQ53Q13Q1AQ17Q19O1Q1NQ36Q3PQ4}Q1QQ4~Q4sf0Q9\O<S9]Q9]O4pB212HQ1aO3dO7pB212IpB212JQ1=Q13Q95Q95O3eQ93f0O6pB212;Q8`f0O6pB212;n0112001020101pB2120n0112001020101pB2120Q1GQ6gf1O2S9^fEf1Q7HQ7DQ7VQ7RQ7XQ7YQ13Q1hQ1iO1Q11Q1iO1Q2JQ1kQ13O1Q2VQ1mQ13O1Q1nQ1oQ1oQ1pQ1lQ1mQ13O1Q1nQ1oQ1oQ1pQ6>Q1qQ1mQ13O1Q1nQ1oQ1oQ1pQ1rQ13Q2MQ1yQ2KQ13Q6=Q1sQ13Q8~O2O3O4Q1wO7O7Q2XQ1oO1Q2ZO8Q1~Q5vpB2124pB2125pB2126pB012<Q13Q1BQ5~Q1>f0Q90O2O2Q6@pB1000pB112<f0f5f4O2pB2127pB2128pB212DpB212EQ7HQ7DQ7VQ7RQ7XQ7YQ6EQ6Gf0Q1>f5Q90O2f5f4O3pB2127pB2128pB212DpB212EO3O6Q1=Q13Q36Q9^Q3]Q6gf1O2O2S9_Q36Q8SQ1PQ13Q8XQ7_Q1PQ13Q1Qf1Q6hO2Q3VQ7`n0100000020000n0100000020000S9`O2S9aO3epB012FpB012GO5O6Q3IQ13Q7epB0122Q1AQ2vO3g02QCS9bQ7]Q7nQ1AQ2vO4O6Q3IQ8QQ1AQ2vO3Q4\Q8QQ7fQ1AQ2vQ13Q1BQ1CQ1>f0Q1NQ1AQ15Q2vO1O2O2O2S9cQ2<Q1PQ8XQ2=Q2@Q2Af0f2Q85Q3tQ1BQ14Q1AQ7?O2S9dQ1>Q7?Q30O2S9eO2S9fQ1=Q13Q1VQ1NQ2dQ2eQ1KQ7LO2Q1KO2Q17Q19O1O2S9gfXO2Q1AO3S9hpB1000Q1BQ9dQ1>Q7?Q3zO2O2Q9hpB1000S9iQ3|Q9fQ7@Q1BQ9dQ1>Q7?Q40O2S9jO2Q7@Q42Q9dQ9eQ9dQ9jQ43Q9dQ9dQ1cp-0Q9dO2Q1=p-0Q9dQ9dO3eO3Q44Q13Q13Q1>Q13f0pB012:Q1>Q46Q7?Q7?Q1cQ13Q7?O2Q30Q40Q4>O<O6Q43Q7@Q7@Q1cp-0Q7@O2Q1=p-0Q7@Q7@O3eO3O6f<O4Q9iQ3tQ1BQ14Q1AQ7MO2S9kQ1>Q7MQ2yO2S9lO2S9mQ1=Q13Q1OQ1NQ5{Q17Q19O1O2S9nfYO2Q1AO3S9opB1000Q1BQ9kQ1>Q7MQ4EO2O2Q9opB1000S9pQ3|Q9mQ7NQ1BQ9kQ1>Q7MQ4IO2S9qO2Q7NQ42Q9kQ9lQ9kQ9qQ43Q9kQ9kQ1cp-0Q9kO2Q1=p-0Q9kQ9kO3eO3Q44Q13Q13Q1>Q13f0pB012:Q1>Q46Q7MQ7MQ1cQ13Q7MO2Q2yQ4IQ4LO<O6Q43Q7NQ7NQ1cp-0Q7NO2Q1=p-0Q7NQ7NO3eO3O6f>O4Q9pQ1fQ16Q12fYO2S9rO1Q14Q1AQ15Q9rO1O2Q1BQ2UQ1>f5Q1NQ1AQ1]O2S9sO2S9tQ27Q1=Q13f6Q8MO3O1f4Q14Q1Af7O2S9uQ1>f8Q9sO2S9vp-0Q13Q13Q13Q4qQ1iQ5eQ5fQ13Q5gQ13Q2lO2S9wQ5lO3Q5mO2Q1hQ1iO1O3Q11Q1iO1Q4QQ13Q4QQ13Q1jQ13O1f2Q4QQ13Q2IQ13f3O2f3Q1jQ13O1O4O4f1Q1jQ13O1O4Q1kQ13O1Q2VQ1mQ13O1Q1nQ1oQ1oQ1pQ1qQ1mQ13O1Q1nQ1oQ1oQ1pQ1rQ13Q2MQ1yQ2KQ13Q1tQ1vO3O4Q1wO7S9xQ2XQ1oO1Q2VQ1mQ13O1Q1nQ1oQ1oQ1pQ1lQ1mQ13O1Q1nQ1oQ1oQ1pQ1qQ1mQ13O1Q1nQ1oQ1oQ1pQ1rQ13Q6=Q1uQ4TO4Q1wO7Q6BQ1mQ13O1Q1nQ1oQ1oQ1pf5O6O7Q2XQ1oO1Q2VQ1mQ13O1Q1nQ1oQ1oQ1pQ1qQ1mQ13O1Q1nQ1oQ1oQ1pQ1rQ13Q1vQ1uQ2LQ13Q39O2O4Q1wO7Q2XQ1oO1Q5pQ1mQ13O1Q1nQ1oQ1oQ1pQ1qQ1mQ13O1Q1nQ1oQ1oQ1pQ1rQ13Q2MQ2NQ4TO4Q1wO7O6O8O8O8Q1~Q23pB2124pB2125pB2126pB012<pB012Ci2S4__x3pB012SpB012MS9yp-0Q13Q13Q13Q1>f0Q9sO2S9zQ1BQ14Q3Nf2O2f4O2Q14Q1]f4O2Q1=Q13f3f4O3Q5wpB1000pB1000pB1000pB1000pB112<pB112CpB112SpB112MS9{f0Q14Q63Q1Hf`Q1JO2O1S9|Q60O2Q2dQ2eQ1Jf`O2Q1JO2Q9|f:f1f<fIO7pB2127pB012=pB012;f1f0O2n2001000000121000000pB2128pB212DpB212EO3pB212;O4Q1=Q1PQ2=Q8XO3Q2BQ1PQ2=Q1PQ1=Q13Q36Q1GQ6`f3O2Q8[O2Q36Q7]Q8YO2O3pB0120Q2<Q1PQ8UQ2=Q2@Q2Af0f3Q8BQ3tQ1BQ14Q1AQ9gO2S9}Q1>Q9gQ30O2S9~O2S:0Q8mpB1000Q1BQ9}Q1>Q9gQ3zO2O2Q8mpB1000S:1Q3|Q:0Q9hQ1BQ9}Q1>Q9gQ40O2S:2O2Q9hQ42Q9}Q9~Q9}Q:2Q43Q9}Q9}Q1cp-0Q9}O2Q1=p-0Q9}Q9}O3eO3Q44Q13Q13Q1>Q13f0pB012:Q1>Q46Q9gQ9gQ1cQ13Q9gO2Q30Q40Q4>O<O6Q43Q9hQ9hQ1cp-0Q9hO2Q1=p-0Q9hQ9hO3eO3O6f=O4Q:1Q3tQ1BQ14Q1AQ9nO2S:3Q1>Q9nQ2yO2S:4O2S:5Q8xpB1000Q1BQ:3Q1>Q9nQ4EO2O2Q8xpB1000S:6Q3|Q:5Q9oQ1BQ:3Q1>Q9nQ4IO2S:7O2Q9oQ42Q:3Q:4Q:3Q:7Q43Q:3Q:3Q1cp-0Q:3O2Q1=p-0Q:3Q:3O3eO3Q44Q13Q13Q1>Q13f0pB012:Q1>Q46Q9nQ9nQ1cQ13Q9nO2Q2yQ4IQ4LO<O6Q43Q9oQ9oQ1cp-0Q9oO2Q1=p-0Q9oQ9oO3eO3O6f?O4Q:6Q1fQ16Q12fZO2S:8O1Q14Q1AQ15Q:8O1O2Q1BQ2HQ1>f6Q9sO2Q27Q1=Q13f7Q6cQ1Hf]Q1JO2O1O3O1f5Q5cQ1>f9Q9sO2Q9yQ9{f0Q14Q6cQ1HfaQ1JO2O1S:9Q60O2Q2dQ2eQ1JfaO2Q1JO2S::Q:9f;f1f<fJO7pB2127pB012=pB012;f1f0O2n2001000000121000000pB2128pB212DpB212EO3pB212;O4Q1=Q1PQ2=Q8UO3Q2BQ1PQ2=Q1PQ1=Q13Q36Q1GQ7zf4O2Q8bO2Q36Q7]Q8_O2O3pB0120Q2<Q1PQ2OQ2=Q2@Q2Af0f4Q1]Q8oQ8lQ8zQ8wQ8|Q8}Q1BQ9uQ1>f7Q9sO2Q27Q1=Q13f8Q1]O3O1f6Q14Q1Af9O2S:;Q1>f:Q9sO2Q13Q13Q5nQ11Q1iO1Q5oQ1kQ13O1Q2VQ1mQ13O1Q1nQ1oQ1oQ1pQ9xQ2XQ1oO1Q5uO8S:<Q1~Q23pB2124pB2125pB2126pB012<pB012CQ13Q13Q9zQ5ypB1000pB112<pB112CS:=f0Q2dQ2eQ1JfbO2Q1JO2f<f1fKO4pB2127pB012=pB012;f1f0O2n2001000000121000000pB2128pB212DpB212EO3pB212;O4Q91Q2BQ1PQ2=Q1PQ1=Q13Q36Q1GQ7Zf5O2S:>Q94O2Q36Q7]Q92O2S:?O3pB0120Q2<Q1PQ8aQ1aQ13Q13Q1BQ1=Q1PQ96Q1aO3Q1>f2f1O2S:@pB1000Q45Q1=Q1PQ98Q1aO3pB1000S:AQ:@Q1=Q1PQ9:Q1aO3pB1000g03K_f1f0O2f0n2001000000120000000pB012BpB012@Q13Q13Q:ApB112BpB112@f0f5Q1]Q9HQ9CQ9UQ9PQ9WQ9XQ1BQ5cQ9vQ1>f9Q1]O2f7Q14Q1Af:O2Q1>f;Q9sO2Q13Q1hQ1iO1Q11Q1iO1Q2JQ1kQ13O1Q2VQ1mQ13O1Q1nQ1oQ1oQ1pQ9xQ2XQ1oO1Q1qQ1mQ13O1Q1nQ1oQ1oQ1pQ1rQ13Q2MQ1yQ1vO4Q1wO7O8Q1~Q23pB2124pB2125pB2126pB012<Q13Q9zQ1>f1Q1]O2pB1000pB112<f0f=f1O2pB2127pB012=pB012;f1f0O2n2001000000121000000pB2128pB212DpB212EO3pB212;O4Q1=Q1PQ1aQ8aO3Q2BQ1PQ1aQ1PQ1=Q13Q36Q1GQ8Lf6O2Q9ZO2Q36Q7]Q9YO2S:BO3pB0120Q1^Q13Q92Q13Q1=Q13Q36f0Q7]O2Q:BO3pB0123Q4oQ4pQ9[Q11Q13O1Q4rQ4sf0f1Q4tQ13Q4wQ4uQ13Q7]O2S:CO3S:DQ4tQ13Q:CQ4wO3S:EQ4|Q21Q1=Q1PQ50Q51Q52Q13Q1QQ53Q13Q1AQ17Q19O1Q1NQ36Q3PQ4}Q1QQ4~Q4sf0Q:DO<Q53Q13Q1AQ17Q19O1Q1NQ36Q3PQ4}Q1QQ4~Q4sf0Q:EO<O4pB212HQ1aO3dO7pB212IpB212JQ1=Q13Q36Q92Q7]O2Q:?O3eQ:>fIf5Q3tQ9@Q9CQ3|Q9=Q8kQ9BQ8kQ42Q9;Q9<Q9;Q9AQ43Q9;Q9;Q9EO3Q44Q13Q13Q1>Q13f0pB012:Q1>Q46Q8jQ8jQ9FQ30Q3zQ5MO<O6Q43Q8kQ8kQ9GO3O6f?O4S:FQ9CQ3tQ9MQ9PQ3|Q9KQ8vQ9OQ8vQ42Q9IQ9JQ9IQ9NQ43Q9IQ9IQ9RO3Q44Q13Q13Q1>Q13f0pB012:Q1>Q46Q8uQ8uQ9SQ2yQ4EQ5]O<O6Q43Q8vQ8vQ9TO3O6fAO4S:GQ9PQ9WQ9XQ1BQ5cQ9vQ1BQ:;Q1>f9Q1|O2O2f7Q13Q1hQ1iO1Q11Q1iO1Q2JQ1kQ13O1Q2VQ1mQ13O1Q1nQ1oQ1oQ1pQ9xQ2XQ1oO1Q2[O8Q1~Q5vpB2124pB2125pB2126pB012<Q13Q9zQ2^pB1000pB112<f0f;f1f2O3pB2127n2001000000121000000pB2128pB212DpB212EQ:FQ9CQ:GQ9PQ9WQ9XQ1BQ5cQ9vQ5df7Q13Q13Q5nQ11Q1iO1Q5oQ1kQ13O1Q:<Q1~Q5vpB2124pB2125pB2126pB012<pB012CQ:=f0Q::f;f1fJO4pB2127n2001000000121000000pB2128pB212DpB212EO3O6Q93f0O6pB212;Q8`f0O6pB212;Q8Zf0O6pB212;Q8Tf0O6pB212;Q1=Q13Q9_Q36Q7]Q8SO2O3epB012FpB012GO5O6pB212QpB212NQ3IQ7bQ1AQ2wO3S:Hg03L?S:IQ7bO1O6Q1=Q13Q:HQ1NQ1NQ36Q7]Q3IQ13Q1Of0fSO2S:JpB012PQ1AQ2vO3O2Q7^O2Q3IQ13Q36Q:JQ1PQ13Q1Qf0Q6HO2Q7_Q1PQ13Q1Qf0Q6dO2Q3VQ7`n0100000020000n0100000020000O2pB012PQ3NQ2tO3O2O3Q1^Q13Q1NQ1NQ3IQ13Q36Q7cQ3RO2pB0122S:KQ1AQ2vO3S:LQ36Q1OQ1]fSO2Q1PQ13Q3MQ3NQ1]O2Q3OQ3PQ1]Q3NO2O1Q1An0100000020000S:MO2O2Q3IQ:KQ3NQ2tO3S:NO2Q13Q1=Q13f0Q3IQ13Q36Q7dQ3QO2S:OpB012PS:PQ3NQ2tO3S:QO3pB0123Q1^Q13Q3IQ13Q1ApB012:Q1AQ2vO3S:RQ13Q1=Q13Q1NQ1Nf0Q36Q58Q:MO2S:SO2Q3IQ13Q36Q7dQ3RO2pB0122Q3NQ2tO3O2Q:QO3pB0123Q1^Q13Q3IQ13Q36Q7cQ3QO2pB012PS:TQ3NQ2tO3S:UQ13Q1=Q13Q1NQ1NQ:RQ:SO2f0O2Q:QO3pB0123Q1^Q13Q1AQ13Q1=Q13Q1NQ1Nf0Q36Q58Q1AO2O2Q:QO2Q:QO3pB0123Q3tQ5FQ5IQ3|Q5CQ5JQ1BQ5AQ1>Q5@Q40O2S:VO2Q5JQ42Q5AQ5BQ5AQ:VQ43Q5AQ5AQ5KQ1=p-0Q5AQ5AO3eO3Q44Q13Q13Q1>Q13f0pB012:Q1>Q46Q5@Q5@Q5LQ30Q40Q4>O<O6Q43Q5JQ5JQ5NQ1=p-0Q5JQ5JO3eO3O6f8O4Q5IQ3tQ5VQ5YQ3|Q5SQ5ZQ1BQ5QQ1>Q5PQ4IO2S:WO2Q5ZQ42Q5QQ5RQ5QQ:WQ43Q5QQ5QQ5[Q1=p-0Q5QQ5QO3eO3Q44Q13Q13Q1>Q13f0pB012:Q1>Q46Q5PQ5PQ5\Q2yQ4IQ4LO<O6Q43Q5ZQ5ZQ5^Q1=p-0Q5ZQ5ZO3eO3O6f:O4Q5YQ5aQ5bQ13Q13Q1hQ1iO1Q11Q1iO1Q4SQ1kQ13O1Q1qQ1mQ13O1Q1nQ1oQ1oQ1pQ1rQ13Q2KQ13Q2KQ13Q1tQ8EQ13Q2MQ1tO3O3Q4TO3Q2NQ4TO4Q1wO7Q1~Q23pB2124pB2125pB2126pB012<pB012CQ13Q13Q1=Q13Q1NQ1NQ1AQ36f0Q1AO2O2f1O2f1O3pB112<pB112Cf0Q3IQ13Q36Q8?Q3QO2pB012PQ3NQ2tO3Q1OQ1]fWO2O2pB2127pB2128pB212DpB212EQ3IQ13Q1ApB0000Q1AQ2vO3g03MbQ13Q1ApB0000Q1AQ2vQ13Q9cQ49pB0000pB0122O4O6Q:NQ4\Q:KQ:TQ3NQ2tQ13Q8RQ2<Q1PQ3MQ3Nf1O2S:XQ1aQ13Q13Q1BQ1=Q1PQ3Mf1f0O2S:YQ1aO3Q14f2f1O2S:ZpB1000Q14f1f0O2Q1=Q1PQ3Mf2f1O2S:[Q1aO3pB1000S:\Q:ZQ1=Q1PQ3Mf3f2O2S:]Q1aO3pB1000g01<Of1f0O2f0n2001000000120000000pB012BpB012@Q13Q13Q:\pB112BpB112@f0Q3Nf2Q8:Q7DQ8<Q7RQ7XQ7Yp-0Q13Q1hQ1iO1Q11Q1iO1Q2JQ1kQ13O1Q2VQ1mQ13O1Q1nQ1oQ1oQ1pQ6CQ2XQ1oO1Q6>O8Q1~Q23pB2124pB2125pB2126pB012<pB012Mp-0Q13Q6FQ14Q3Nf1O2pB1000pB112<pB112Mf0Q1>f6Q90O2f6f5O3pB2127pB2128pB212DpB212EO3pB212;O4Q1=Q1PQ1aQ:XO3Q2BQ1PQ1aQ1PQ1=Q13Q36Q1Of3fWO2S:^Q1PQ13f0Q3OQ3Pf3Q3NO2O1S:_Q1An0100000020000O2S:`Q36Q:^Q:_O2O3pB0120Q1cQ13Q36Q1Of2fVO2S:aQ3OQ3Pf2Q3NO2O1S:bO2O2Q3MQ3Nf2O2S:cf0O6pB212;pB012FpB012GO5O6Q:LQ4\Q:KQ13Q1ApB012:Q1AQ2vQ13Q9cQ2<Q1PQ:XQ2=Q13Q13Q1BQ1=Q1PQ:YQ2=O3Q1>f1f2O2S:dpB1000Q1>f0f1O2Q1=Q1PQ:[Q2=O3pB1000S:eQ:dQ1=Q1PQ:]Q2=O3pB1000g02_Vf1f0O2f0n2001000000120000000pB0129pB012:Q13Q13Q:epB1129pB112:f0Q3Nf2Q8:Q7DQ8<Q7RQ7XQ7YQ1BQ2UQ9tQ1>f6Q3NO2f4Q9uQ9vQ13Q1hQ1iO1Q11Q1iO1Q2JQ1kQ13O1Q2VQ1mQ13O1Q1nQ1oQ1oQ1pQ9xQ2XQ1oO1Q1qQ1mQ13O1Q1nQ1oQ1oQ1pQ1rQ13Q2MQ1yQ6=O4Q1wO7O8Q1~Q23pB2124pB2125pB2126pB012<Q13Q9zQ1>f1Q3NO2pB1000pB112<f0f:f1O2pB2127pB012=pB012;f1f0O2n2001000000121000000pB2128pB212DpB212EO3pB212;O4Q1=Q1PQ2=Q:XO3Q2BQ1PQ2=Q1PQ1=Q13Q:`Q1AO3pB0120Q4oQ4pQ4qQ13Q:^Q1hQ13O1O3Q11Q13O1Q4rQ4sf0f1Q4tQ13Q4wQ4zO3S:fQ4zQ4|Q21Q1=Q1PQ50Q51Q52Q13Q1QQ53Q13Q1AQ17Q19O1Q1NQ36Q3PQ4}Q1QQ4~Q4sf0Q:fO<Q53Q13Q1AQ17Q19O1Q1NQ36Q3PQ4}Q1QQ4~Q4sf0Q4zO<O4pB212HQ1aO3dO7pB212IpB212JQ1=Q13Q36Q:aQ1AO2Q1AO3eQ:cf0O6pB212;pB012FpB012GO5O6Q3IQ:KQ1AQ2wO3S:gQ:IQ:KO1O6Q1=Q13Q:gQ:UO3Q1^Q13Q3IQ13Q1NQ7rQ:OO2pB012PS:hQ3NQ2tO3Q13Q1=Q13f0Q1NQ7kQ3IQ13Q36Q7hQ3QO2pB012PQ3NQ2tO3O2O3pB0123Q4YQ7sQ:PQ3NQ2tO4Q3IQ13Q36Q7dQ1NQ7qQ3QO2O2pB012PS:iQ3NQ2tO3S:jQ4\Q:iQ:hQ3NQ2tQ13Q8RQ4oQ4pQ4qQ13Q8VQ4qQ13Q8WQ4qQ13Q:bQ1hQ13O1O3O3O3Q11Q13O1Q4rQ4sf0f1Q4tQ13Q4wQ4yQ13Q5=Q4vQ13Q18Q19O1O2S:kO3O3S:lQ4yQ13Q5>Q4tQ13Q4wQ:kO3O3S:mQ4|Q21Q1=Q1PQ50Q51Q52Q13Q1QQ53Q13Q1AQ17Q19O1Q1NQ36Q3PQ4}Q1QQ4~Q4sf0Q:lO<Q53Q13Q1AQ17Q19O1Q1NQ36Q3PQ4}Q1QQ4~Q4sf0Q:mO<O4pB212HQ1aO3dO7pB212IpB212JQ1=Q13Q36Q8SQ1NQ9`Q3OQ3Pf1Q3NO2O1S:nO2O2Q1NQ9aQ36Q8SQ:nO2O2O3epB0000pB0122O5O6Q1=Q13Q:jQ1NQ7tQ:QO2O3Q1^Q13Q3IQ13Q1NQ36Q3bQ1Vf0fVO2S:oO2S:pQ36Q:oQ3Sf0O1O2S:qO2S:rpB012AS:sQ1AQ2uO3Q13Q1=Q13f0Q1NQ36Q3bQ3IQ13Q1Vf0fWO2S:tpB012AQ1AQ2uO3O2Q3IQ13Q36Q:tQ3Sf0O1O2S:upB0122Q1AQ2uO3O2S:vO3pB0123S:wQ1^Q13Q1NQ3IQ13Q:ppB012AS:xQ1AQ2uO3Q3IQ13Q:qpB012AS:yQ1AQ2uO3O2Q:wQ1^Q13Q36Q3bQ3IQ13Q:opB012AS:zQ1AQ2uO3O2S:{Q13Q1=Q13Q1Nf0Q3IQ13Q:upB012AQ1AQ2uO3O2Q:vO3pB0123Q1cQ13Q1NQ:{Q3IQ13Q:qpB0122Q1AQ2uO3O2S:|O2Q3IQ13Q:ppB0122Q1AQ2uO3Q9bQ3bQ:zQ1AQ2uO4O6Q3IQ13Q:rpB0122Q1AQ2uO3Q4YQ:xQ:yQ1AQ2uO4O6Q3IQ13Q36Q:oQ7aO2pB012AS:}Q1AQ2uO3S:~Q4\Q:}Q:sQ1AQ2uQ13Q1BQ1CQ1>f0Q30O2O2Q4oQ4pQ4qQ13Q1Vf2fXO2Q4qQ13Q3Sf2O1Q1hQ13O1O3O3Q11Q13O1Q4rQ4sf0f1Q4tQ13Q4wQ4yQ13Q4uQ13Q3bO2S;0Q5=O3O3S;1Q4yQ13Q4tQ13Q;0Q4wO3Q5>O3S;2Q4|Q21Q1=Q1PQ50Q51Q52Q13Q1QQ53Q13Q1AQ17Q19O1Q1NQ36Q3PQ4}Q1QQ4~Q4sf0Q;1O<Q53Q13Q1AQ17Q19O1Q1NQ36Q3PQ4}Q1QQ4~Q4sf0Q;2O<O4pB212HQ1aO3dO7pB212IpB212JQ1=Q13Q36Q1Vf1fWO2S;3Q1NQ3bQ3Sf1O1O2O2Q1NQ36Q3bQ;3O2Q36Q;3Q3Sf1O1O2O2O3epB0000pB0122O5O6Q1=Q13Q:~Q:|O3Q8:Q7DQ8<Q7RQ7XQ7YQ13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q4qQ1iQ5eQ5fQ13Q5iQ13Q5jQ5gQ13Q2sO2O3Q5fQ13Q5iQ13Q5jQ5gQ13Q2rO2O3Q5fQ13Q5gQ13Q2qO2Q5fQ13Q5gQ13Q2pO2Q5fQ13Q5gQ13Q2oO2Q5fQ13Q5gQ13Q2nO2Q5fQ13Q5gQ13Q2mO2Q5fQ13Q9wQ5fQ13Q5hQ5kO3O3O3O3O3O3O3O3O3Q5mO2Q1hQ1iO1O3Q11Q1iO1Q4QQ13Q4QQ13Q4QQ13Q4QQ13Q2IQ13f:O2f8Q2IQ13fBO2O4f4Q4QQ13Q2IQ13f>O2fBQ1jQ13O1O4O4f2Q4QQ13Q4QQ13Q2IQ13f<O2fBQ1jQ13O1O4f6Q4QQ13Q2IQ13f@O2fBQ1jQ13O1O4O4O4f1Q4QQ13Q4QQ13Q4QQ13Q2IQ13f;O2f9Q1jQ13O1O4f5Q4QQ13Q2IQ13f?O2fBQ1jQ13O1O4O4f3Q4QQ13Q4QQ13Q2IQ13f=O2fBQ1jQ13O1O4f7Q4QQ13Q2IQ13fAO2fBQ1jQ13O1O4O4O4O4Q1kQ13O1Q2VQ1mQ13O1Q1nQ1oQ1oQ1pQ1qQ1mQ13O1Q1nQ1oQ1oQ1pQ1rQ13Q2LQ13Q1?Q18Q38O1S;4O1O2S;5Q2NQ2KQ13Q8EQ13Q1sQ13Q3bO2Q2LQ13Q1FO2O3S;6Q2LQ13Q1DO2S;7O3O4Q1wO7Q2XQ1oO1Q2VQ1mQ13O1Q1nQ1oQ1oQ1pQ1qQ1mQ13O1Q1nQ1oQ1oQ1pQ1rQ13Q2LQ13Q3:O2S;8Q2NQ2KQ13Q2LQ13Q18Q;4O1O2S;9Q2LQ13Q3^O2S;:O3O4Q1wO7Q2XQ1oO1Q2VQ1mQ13O1Q1nQ1oQ1oQ1pQ1qQ1mQ13O1Q1nQ1oQ1oQ1pQ1rQ13Q4TQ2NQ;:O4Q1wO7Q2XQ1oO1Q2VQ1mQ13O1Q1nQ1oQ1oQ1pQ1qQ1mQ13O1Q1nQ1oQ1oQ1pQ1rQ13Q2LQ13Q1?Q1EO1O2S;;Q2NQ2KQ13Q2KQ13Q8EQ13Q8FQ2LQ13Q1?Q39O1O2O3Q8IO3S;<Q;9O3O4Q1wO7Q2XQ1oO1Q2VQ1mQ13O1Q1nQ1oQ1oQ1pQ1qQ1mQ13O1Q1nQ1oQ1oQ1pQ1rQ13Q2KQ13Q2KQ13Q2KQ13Q2KQ13Q2KQ13Q2KQ13Q;<Q;8O3Q;5O3Q1sQ13Q5}O2S;=O3Q1sQ13Q3ZO2S;>O3Q1sQ13Q3_O2S;?O3Q1sQ13Q3cO2S;@O3Q1uQ2KQ13Q8EQ13Q1sQ13Q37O2Q5rO3Q1sQ13Q3;O2O3S;AO4Q1wO7Q2XQ1oO1Q2VQ1mQ13O1Q1nQ1oQ1oQ1pQ1qQ1mQ13O1Q1nQ1oQ1oQ1pQ1rQ13Q2KQ13Q2KQ13Q2KQ13Q1sQ13Q3UO2Q8EQ13Q1sQ13Q3VO2Q2KQ13Q2LQ13Q3YO2Q8HO3O3O3S;BQ2LQ13Q1:O2S;CO3Q2LQ13Q1YO2S;DO3Q1uQ;=O4Q1wO7Q2XQ1oO1Q2VQ1mQ13O1Q1nQ1oQ1oQ1pQ1qQ1mQ13O1Q1nQ1oQ1oQ1pQ1rQ13Q2KQ13Q2MQ2LQ13Q38O2S;EO3Q2NQ2LQ13Q1zO2S;FO4Q1wO7Q2XQ1oO1Q2VQ1mQ13O1Q1nQ1oQ1oQ1pQ1qQ1mQ13O1Q1nQ1oQ1oQ1pQ1rQ13Q2LQ13Q18Q19O1O2S;GQ1uQ2KQ13Q;6Q;@O3O4Q1wO7Q2XQ1oO1Q2VQ1mQ13O1Q1nQ1oQ1oQ1pQ1qQ1mQ13O1Q1nQ1oQ1oQ1pQ1rQ13Q;FQ1uQ2KQ13Q;;Q;?O3O4Q1wO7Q2XQ1oO1Q2VQ1mQ13O1Q1nQ1oQ1oQ1pQ1qQ1mQ13O1Q1nQ1oQ1oQ1pQ1rQ13Q1vQ1uQ2LQ13Q1ZO2O4Q1wO7Q2XQ1oO1Q1qQ1mQ13O1Q1nQ1oQ1oQ1pQ1rQ13Q2KQ13Q2KQ13Q2KQ13Q2KQ13Q2KQ13Q2KQ13Q2KQ13Q4UQ;GO3Q;7O3Q;EO3Q;BO3Q;CO3Q;DO3Q;>O3Q1uQ;AO4Q1wO7O8O8O8O8O8O8O8O8O8O8Q1~Q23pB2124pB2125pB2126pB012<pB012CpB012Si2T4__x4pB012Ti2U4__x5pB012Ui2V4__x6pB012Vi2W4__x7pB012Wi2X4__x8pB012Xi2Y4__x9pB012Yi2Z5__x10pB012Zi2[5__x11pB012[i2\5__x12pB012\i2]5__x13pB012]i2^5__x14pB012^i2_5__x15pB012_i2`5__x16pB012`i2a5__x17pB012ai2b5__x18pB012bQ13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q1=Q13f?Q1NQ36Q3bf<O2f3O2O3Q1=Q13f?Q1NfAfBO2O3Q1=Q13f3fCO3Q1=Q13f>Q1NQ1NQ36Q7]f@O2Q7^O2fCO2O3Q14Q1NQ1NQ1NQ1NQ1NQ1NQ1NQ36Q7]fAO2Q7^O2fBO2fCO2Q5}O2Q3ZO2Q3_O2Q3cO2Q1NQ36Q37f<O2Q3;O2O2Q14Q1NQ1NQ1NQ3UQ36Q3VQ1Nf:Q17Q19O1O2O2O2f;O2f<O2Q5}O2Q1=Q13Q1Nf6f:O2f@O3Q14f9Q1NQ36Q3bfCO2Q3cO2O2Q14fBQ1NfCQ3_O2O2Q14Q1]fBO2Q14Q1NQ1NQ1NQ1NQ1NQ1NQ1NQ1Nf:f;O2f<O2f=O2f>O2Q1NQ3UQ36Q3VQ1Nf?Q17Q19O1O2O2O2O2f@O2fAO2Q3ZO2Q1NQ36Q37fBO2Q3;O2O2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB112<pB112CpB112SpB112TpB112UpB112VpB112WpB112XpB112YpB112ZpB112[pB112\pB112]pB112^pB112_pB112`pB112apB112bf0Q3IQ13Q36Q8KQ3QO2pB012PQ3NQ2tO3Q8OQ3IQ13Q36Q1Vf0f[O2S;HQ7aO2pB012AQ1AQ2uO3Q3IQ13Q36Q8KQ1NQ8NQ3QO2O2pB012PQ3NQ2tO3Q8PQ3IQ13Q;HpB012AQ1AQ2uO3Q3IQ13Q36Q1GQ8Lf0O2S;IQ3]Q8Lf0O2O2pB012@Q1AQ2wO3Q3IQ13Q36Q;IQ1IQ1HQ8tQ1JO2f0O2S;JO2pB012@Q1AQ2wO3Q8>fYQ3Xf[Q1KO2Q3Xf[Q1JO2Q3Wf[O1Q1IQ1HQ8=Q1JO2Q1]O2Q3IQ13Q36Q;HQ3Sf0O1O2pB0122Q1AQ2uO3Q3IQ13Q36Q1GQ1Hf\Q1KO2f0O2Q1IQ1HQ9>Q1KO2f0O2O2pB0122Q1AQ2uO3Q3IQ13Q36Q8KQ3RO2pB0122Q1AQ2wO3Q3IQ13Q36Q8KQ;JO2pB0122Q1AQ2wO3f4f5f6f7f8f;f<f=f>fDOLpB2127pB2128pB212DpB212Ei2c6EcertDpB212ci2d5EcombpB212di2e3ExbpB212ei2f6EcostCpB212fi2g5HcertpB212gi2h5HsmaxpB212hi2i5HdmaxpB212ii2j4HcappB212ji2k5HLlenpB212ki2l2HDpB212li2m6HmainLpB212mO5i2n3HdDpB012ni2o3HdLpB012of1f0O2n2111000000121000000pB012;i2p6H256mcpB012pf1f0O2n2011000000121000000i2q1apB212qi2r4HfDcpB212ri2s4HfLcpB212si2t6HfL256pB212ti2u5Hc256pB212ui2v3HFDpB212vi2w3HFLpB212wi2x4HnnDpB012xi2y4HnnLpB012yi2z4HblZpB012zi2{3HFIpB012{i2|3HblpB012|i2}3HslpB012}i2~3HolpB012~i305HslenpB0130i314HextpB0131i324HlenpB0132i334HencpB0133i344slenpB0134i354tokspB0135i362tspB0136o").
Qed.
