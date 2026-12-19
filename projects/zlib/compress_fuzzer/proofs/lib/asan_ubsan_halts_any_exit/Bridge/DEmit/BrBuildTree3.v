(* SPDX-License-Identifier: MIT *)
(** * Bridge.DEmit.BrBuildTree3 — pair D27: [gen_bitlen], S5 vs RT.

    Three passes on both sides:
    - pass 1 (S5 [gen_bitlen_loop1], RT [gb_pass1]): walk the heap array
      top-down, a node's length is its parent's plus one, capped at
      [max_length] (counting the overflows);
    - pass 2 (S5 [gen_bitlen_loop2], RT [gb_adjust]): move overflowed
      leaves down; both search [bl_count] for the deepest populated length
      below [max_length] (S5 in 15 steps, RT in 16), and S5's own
      [gb2_ok] says the search succeeds, so both find the same length;
    - pass 3 (S5's nested [gen_bitlen_loop3]/[loop3i], RT's one flattened
      [gb_pass2]): reassign lengths in heap order, S5's inner loop matched
      by a run of RT steps ([pass3i_rel]).

    S5's per-step safety facts come from [GenBitlenModel.bt_safe]
    ([gb1_ok], [gb2_ok], [gb3_ok]); they keep every array index inside the
    related ranges. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require DeflateState Trees TreeModel GenBitlenModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import BuildTreeModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.PngModel Require Base Trees.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Bridge Require Import IRelArr IRelDefl.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Bridge Require BrBits.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Bridge.DEmit Require Import DEmitDefs DTreeDefs BrBuildTree0 BrBuildTree1.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Bridge.DEmit Require BrTally.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_BrBuildTree3 () := "I47Corelib4Init9Datatypes3nat00C47Corelib4Init9Datatypes7nat_indI99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=deflate_state00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS7tree_id00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface3arrI47Corelib7Numbers7BinNums1Z00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2RT4Tree00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel4Base4zarrI:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge5DEmit<BrBuildTree04brel00I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z03K47Corelib7Numbers7BinNums8positive03C56Stdlib6ZArith6BinInt1Z2ltC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS8sd_elemsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge5DEmit<BrBuildTree33bcrK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums1Z01K47Corelib7Numbers7BinNums8positive02I47Corelib4Init5Peano2le00C56Stdlib6ZArith6BinInt1Z6to_natC47Corelib4Init5Peano2ltC47Corelib4Init3Nat3addC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge5DEmit<BrBuildTree33GBM6gb3_okC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z>BuildTreeModel6bt_updI47Corelib4Init5Logic2ex00I47Corelib4Init5Logic2eq00C;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge5DEmit9DEmitDefs2DT@gen_bitlen_loop3C47Corelib4Init9Datatypes3fstC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2RT8gb_pass2C47Corelib4Init9Datatypes3sndK47Corelib4Init9Datatypes3nat01C46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z3maxC56Stdlib6ZArith6BinInt1Z6of_natC46Stdlib9micromega;ZifyClasses5mkrelC56Stdlib6ZArith4Znat5Nat2Z6inj_ltC46Stdlib9micromega;ZifyClasses6mkapp2C56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqK47Corelib4Init5Logic2eq01C56Stdlib6ZArith4Znat5Nat2Z6inj_leC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC56Stdlib6ZArith6BinInt1Z8max_specI47Corelib4Init5Logic2or00K47Corelib4Init9Datatypes4list02I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib4Init9Datatypes3nat02K46Stdlib9micromega:ZMicromega;ZArithProof01K47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula06K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega=RingMicromega3Op201K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega5Tauto8GFormula03K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundI47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC47Corelib4Init5Logic8eq_ind_rC47Corelib4Init9Datatypes4negbC56Stdlib6ZArith6BinInt1Z3eqbI47Corelib4Init9Datatypes4prod00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z5TreesAgen_bitlen_loop3iC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z5Trees<bl_count_getC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z5Trees@gen_bitlen_loop3C56Stdlib6ZArith6BinInt1Z3subC47Corelib4Init5Logic6eq_symK47Corelib4Init9Datatypes4bool02C46Stdlib4Bool4Bool=negb_true_iffC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z7eqb_neqC56Stdlib6ZArith4Znat5Nat2Z8inj_succK46Stdlib9micromega5Tauto8GFormula07I47Corelib4Init5Logic5False00C47Corelib4Init5Logic6eq_indC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge5DEmit<BrBuildTree33GBM7gb3i_okI47Corelib4Init5Logic4True00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface7arr_getC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z>BuildTreeModel?bt_bl_count_getC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge5DEmit<BrBuildTree3:pass3i_relC46Stdlib9micromega;ZifyClasses;rew_iff_revC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge5DEmit9DEmitDefs2DTAgen_bitlen_loop3iK47Corelib4Init9Datatypes4prod01C47Corelib4Init3Nat3subC47Corelib4Init5Logic7iff_symC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC56Stdlib5Arith8PeanoNat3Nat3subC56Stdlib6ZArith4Znat5Nat2Z;inj_sub_maxK46Stdlib9micromega7EnvRing5PExpr04K46Stdlib9micromega7EnvRing5PExpr03C56Stdlib6ZArith6BinInt1Z3lebC56Stdlib6ZArith6BinInt1Z3ltbC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2RT5t_lenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2RT8t_setlenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2RT3u64C56Stdlib6ZArith6BinInt1Z3mulC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2RT6t_freqC56Stdlib6ZArith6BinInt1Z8leb_specI47Corelib4Init9Datatypes8BoolSpec00K47Corelib4Init5Logic2ex01K47Corelib4Init5Logic3and01C;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge5DEmit<BrBuildTree33GBM8GL3_doneC56Stdlib6ZArith6BinInt1Z8eqb_reflC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge5DEmit<BrBuildTree0;brel_bc_getC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge5DEmit<BrBuildTree33GBM8GL3_step".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Module GBM := OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z.GenBitlenModel.

(* ------------------------------------------------------------------------- *)
(* 1.  Tables and constants                                                  *)
(* ------------------------------------------------------------------------- *)

Lemma ml_agree : forall t, RT.sd_max_length (tk_of t) = DS.sd_max_length t.
Proof. intros []; reflexivity. Qed.
Lemma base_agree : forall t, RT.sd_extra_base (tk_of t) = DS.sd_extra_base t.
Proof. intros []; reflexivity. Qed.
Lemma ml_range : forall t, 7 <= DS.sd_max_length t <= 15.
Proof. intros []; cbn; unfold DS.MAX_BITS, DS.MAX_BL_BITS; lia. Qed.
Lemma base_range : forall t, 0 <= DS.sd_extra_base t.
Proof. intros []; cbn; unfold DS.LITERALS; lia. Qed.

Lemma xbits_agree : forall t n, 0 <= n ->
  GBM.xbits t n = (if DS.sd_extra_base t <=? n then RT.sd_extra (tk_of t) (n - DS.sd_extra_base t) else 0).
Proof.
  intros t n Hn. unfold GBM.xbits. destruct (Z.leb_spec (DS.sd_extra_base t) n); [|reflexivity].
  destruct t; cbn [DS.sd_extra_bits RT.sd_extra tk_of]; cbn [RT.TK_L RT.TK_D RT.TK_BL Z.eqb];
    unfold DS.extra_lbits_a, DS.extra_dbits_a, DS.extra_blbits_a, RT.extra_lbits, RT.extra_dbits, RT.extra_blbits;
    rewrite BrTally.arr_of_list_zlist by lia; reflexivity.
Qed.

Lemma stree_agree_n : forall t node, 0 <= node ->
  match RT.sd_stree (tk_of t) with
  | None => DS.stree_has t = false
  | Some st => DS.stree_has t = true /\ DS.stree_Len t node = RT.t_len st node
  end.
Proof.
  intros [] node Hn; cbn [RT.sd_stree tk_of DS.stree_has DS.stree_Len]; try reflexivity;
    (split; [reflexivity|]); unfold RT.t_len; cbn [RT.tr_dl RT.static_ltree RT.static_dtree];
    unfold DS.static_ltree_dl, DS.static_dtree_dl; rewrite BrTally.arr_of_list_zlist by lia; reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  Pass 1                                                                *)
(* ------------------------------------------------------------------------- *)

Definition dlr (t : DS.tree_id) (DL : arr) : Prop := forall i, 0 <= i < TM.tsize t -> 0 <= arr_get DL i < 65536.
Definition bcr (BC : arr) : Prop := forall i, 0 <= i < 16 -> 0 <= arr_get BC i < 65536.

Lemma dlr_set : forall t DL i v, dlr t DL -> dlr t (arr_set DL i (wrap16 v)).
Proof.
  intros t DL i v H j Hj. rewrite arr_get_set. destruct (_ && _); [pose proof (wrap16_range v); lia | apply H; exact Hj].
Qed.
Lemma bcr_set : forall BC i v, bcr BC -> bcr (arr_set BC i (wrap16 v)).
Proof.
  intros BC i v H j Hj. rewrite arr_get_set. destruct (_ && _); [pose proof (wrap16_range v); lia | apply H; exact Hj].
Qed.

Ltac csplit := repeat match goal with |- _ /\ _ => split end.

Ltac p1_close IH :=
  match goal with |- context [RT.gb_pass1 ?a ?b ?c ?d ?e ?f ?g ?h ?i ?j ?k ?l ?m ?n] =>
    destruct (RT.gb_pass1 a b c d e f g h i j k l m n) as [[[[?T' ?blc'] ?ol'] ?sl'] ?ov'] end;
  let DL' := fresh "DL'" in let BC' := fresh "BC'" in let OL' := fresh "OL'" in let SL' := fresh "SL'" in
  destruct IH as (DL' & BC' & OL' & SL' & ? & ? & ? & ? & ? & ? & ? & ?);
  exists DL', BC', OL', SL'; csplit; first [assumption | lia].

Lemma pass1_rel : forall f g s0 t FC DL HP HL HM DP BC OL SL MC T hp dep blc h ovf,
  brel t FC DL HP DP BC T hp dep blc -> 0 <= h <= 573 -> -1 <= MC < DS.sd_elems t ->
  (forall h', h <= h' < 573 -> 0 <= arr_get HP h' < TM.tsize t) ->
  dlr t DL -> bcr BC -> 0 <= ovf ->
  GBM.gb1_ok t MC f (bt_upd s0 t FC DL HP HL HM DP BC OL SL MC) h ovf ->
  (Z.to_nat (573 - h) <= f)%nat -> (Z.to_nat (573 - h) < g)%nat ->
  let r := DT.gen_bitlen_loop1 f (bt_upd s0 t FC DL HP HL HM DP BC OL SL MC) t MC
             (DS.sd_extra_base t) (DS.sd_max_length t) h ovf in
  match RT.gb_pass1 g (tk_of t) hp MC (DS.sd_max_length t) (DS.sd_extra_base t)
                    (RT.sd_extra (tk_of t)) (RT.sd_stree (tk_of t)) h T blc OL SL ovf with
  | (T', blc', ol', sl', ov') =>
    exists DL' BC' OL' SL', fst r = bt_upd s0 t FC DL' HP HL HM DP BC' OL' SL' MC /\ snd r = ov'
      /\ brel t FC DL' HP DP BC' T' hp dep blc' /\ OL' = ol' /\ SL' = sl' /\ ovf <= ov' <= ovf + (573 - h)
      /\ dlr t DL' /\ bcr BC'
  end.
Proof.
  induction f as [|f IH]; intros g s0 t FC DL HP HL HM DP BC OL SL MC T hp dep blc h ovf
    H Hh HMC Hhp Hdl Hbc Hov Hok Hf Hg r; subst r;
    pose proof (tsize_le t) as Ht; pose proof (ml_range t) as Hml; destruct (elems_range t) as [HE Hts].
  - assert (h = 573) by lia. subst h.
    destruct g as [|g]; [lia|]. cbn [DT.gen_bitlen_loop1 RT.gb_pass1 fst snd]. change RT.HEAP_SIZE with 573.
    rewrite Z.leb_refl. exists DL, BC, OL, SL. csplit; first [assumption | reflexivity | lia].
  - destruct g as [|g]; [lia|].
    rewrite GBM.GL1_step. cbn [RT.gb_pass1]. change RT.HEAP_SIZE with 573. change DS.HEAP_SIZE with 573.
    destruct (Z.ltb_spec h 573) as [Hlt|Hge].
    2:{ assert (h = 573) by lia. subst h. rewrite Z.leb_refl. cbn [fst snd].
        exists DL, BC, OL, SL. csplit; first [assumption | reflexivity | lia]. }
    replace (573 <=? h) with false by (symmetry; apply Z.leb_gt; lia).
    cbn [GBM.gb1_ok] in Hok. change DS.HEAP_SIZE with 573 in Hok.
    replace (h <? 573) with true in Hok by (symmetry; apply Z.ltb_lt; lia).
    autorewrite with btupd in Hok.
    rewrite GBM.GB1_flat in Hok |- *. cbv zeta in Hok |- *.
    destruct Hok as [Hd Hok].
    rewrite <- (brel_hp_get _ _ _ _ _ _ _ _ _ _ h H) by lia.
    assert (Hn : 0 <= arr_get HP h < TM.tsize t) by (apply Hhp; lia).
    set (n := arr_get HP h) in *.
    unfold RT.t_dad, RT.t_len.
    rewrite <- (brel_dl_get _ _ _ _ _ _ _ _ _ _ n H) by lia.
    rewrite <- (brel_dl_get _ _ _ _ _ _ _ _ _ _ (arr_get DL n) H) by lia.
    assert (Hb0 : 1 <= arr_get DL (arr_get DL n) + 1) by (pose proof (Hdl (arr_get DL n) Hd); lia).
    set (bits0 := arr_get DL (arr_get DL n) + 1) in *.
    set (bits := if DS.sd_max_length t <? bits0 then DS.sd_max_length t else bits0) in *.
    set (ovf' := if DS.sd_max_length t <? bits0 then ovf + 1 else ovf) in *.
    assert (Hbits : 1 <= bits <= 15 /\ ovf <= ovf' <= ovf + 1)
      by (subst bits ovf'; destruct (Z.ltb_spec (DS.sd_max_length t) bits0); lia).
    assert (B1 : brel t FC (arr_set DL n (wrap16 bits)) HP DP BC (RT.t_setlen T n bits) hp dep blc)
      by (apply brel_dl_set; [exact H | lia]).
    destruct (Z.ltb_spec MC n) as [Cm|Cm].
    + specialize (IH g s0 t FC (arr_set DL n (wrap16 bits)) HP HL HM DP BC OL SL MC (RT.t_setlen T n bits) hp dep blc
                    (h + 1) ovf' B1 ltac:(lia) HMC ltac:(intros; apply Hhp; lia) (dlr_set _ _ _ _ Hdl) Hbc ltac:(lia) Hok
                    ltac:(lia) ltac:(lia)).
      cbv zeta in IH. p1_close IH.
    + unfold RT.t_freq. cbn [RT.tr_fc RT.t_setlen].
      rewrite <- (brel_fc_get _ _ _ _ _ _ _ _ _ _ n H) by lia.
      rewrite <- (brel_bc_get _ _ _ _ _ _ _ _ _ _ bits H) by lia.
      rewrite xbits_agree in Hok |- * by lia.
      set (xb := if DS.sd_extra_base t <=? n then RT.sd_extra (tk_of t) (n - DS.sd_extra_base t) else 0) in *.
      pose proof (stree_agree_n t n ltac:(lia)) as ST.
      set (SL' := if DS.stree_has t then wrap64 (SL + arr_get FC n * (DS.stree_Len t n + xb)) else SL) in *.
      set (sl' := match RT.sd_stree (tk_of t) with
                  | Some st => RT.u64 (SL + arr_get FC n * (RT.tr_dl st n + xb)) | None => SL end).
      assert (ESL : SL' = sl').
      { subst SL' sl'. destruct (RT.sd_stree (tk_of t)) as [st|];
          [destruct ST as [-> ->]; apply wrap64_u64 | rewrite ST; reflexivity]. }
      rewrite <- ESL. rewrite <- wrap64_u64.
      assert (B2 : brel t FC (arr_set DL n (wrap16 bits)) HP DP (arr_set BC bits (wrap16 (arr_get BC bits + 1)))
                     (RT.t_setlen T n bits) hp dep (Base.zset blc bits (Base.u16 (arr_get BC bits + 1))))
        by (apply brel_bc_set; [exact B1 | lia]).
      specialize (IH g s0 t FC (arr_set DL n (wrap16 bits)) HP HL HM DP (arr_set BC bits (wrap16 (arr_get BC bits + 1)))
                    (wrap64 (OL + arr_get FC n * (bits + xb))) SL' MC (RT.t_setlen T n bits) hp dep
                    (Base.zset blc bits (Base.u16 (arr_get BC bits + 1))) (h + 1) ovf' B2 ltac:(lia) HMC
                    ltac:(intros; apply Hhp; lia) (dlr_set _ _ _ _ Hdl) (bcr_set _ _ _ Hbc) ltac:(lia) Hok
                    ltac:(lia) ltac:(lia)).
      cbv zeta in IH. p1_close IH.
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  Pass 2: the overflow adjustment                                       *)
(* ------------------------------------------------------------------------- *)

Lemma findbits_at : forall F (blc : Base.zarr) b r,
  r <= b -> (forall j, r < j <= b -> blc j = 0) -> blc r <> 0 -> (Z.to_nat (b - r) < F)%nat ->
  RT.gb_findbits F blc b = r.
Proof.
  induction F as [|F IH]; intros blc b r Hr Hz Hnz HF; [lia|].
  cbn [RT.gb_findbits]. destruct (Z.eq_dec b r) as [->|Ne].
  - replace (blc r =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hnz). reflexivity.
  - rewrite (Hz b) by lia. rewrite Z.eqb_refl. apply IH; [lia | intros; apply Hz; lia | exact Hnz | lia].
Qed.

(** S5's search ([gen_bitlen_find], [max_length] steps) and RT's
    ([gb_findbits], 16 steps) agree once S5's succeeds. *)
Lemma find_agree : forall s0 t FC DL HP HL HM DP BC OL SL MC T hp dep blc ML,
  brel t FC DL HP DP BC T hp dep blc -> 1 <= ML <= 15 ->
  0 <= DT.gen_bitlen_find (Z.to_nat ML) (bt_upd s0 t FC DL HP HL HM DP BC OL SL MC) (ML - 1) ->
  RT.gb_findbits (Z.to_nat RT.MAX_BITS + 1) blc (ML - 1)
  = DT.gen_bitlen_find (Z.to_nat ML) (bt_upd s0 t FC DL HP HL HM DP BC OL SL MC) (ML - 1)
  /\ 0 <= DT.gen_bitlen_find (Z.to_nat ML) (bt_upd s0 t FC DL HP HL HM DP BC OL SL MC) (ML - 1) <= ML - 1.
Proof.
  intros s0 t FC DL HP HL HM DP BC OL SL MC T hp dep blc ML H HML Hr.
  destruct (GBM.find_spec _ _ _ Hr) as (A & B & C).
  set (r := DT.gen_bitlen_find (Z.to_nat ML) (bt_upd s0 t FC DL HP HL HM DP BC OL SL MC) (ML - 1)) in *.
  assert (Cr : DT.bl_count_get (bt_upd s0 t FC DL HP HL HM DP BC OL SL MC) r <> 0) by (destruct C; [lia | exact H0]).
  autorewrite with btupd in B, Cr.
  split; [|lia].
  apply findbits_at; [lia | | | change RT.MAX_BITS with 15; lia].
  - intros j Hj. rewrite <- (brel_bc_get _ _ _ _ _ _ _ _ _ _ j H) by lia.
    pose proof (B j Hj) as Bj. autorewrite with btupd in Bj. exact Bj.
  - rewrite <- (brel_bc_get _ _ _ _ _ _ _ _ _ _ r H) by lia. exact Cr.
Qed.

Lemma pass2_rel : forall f g s0 t FC DL HP HL HM DP BC OL SL MC T hp dep blc ovf,
  brel t FC DL HP DP BC T hp dep blc -> bcr BC -> 1 <= ovf -> ovf <= 2 * Z.of_nat f ->
  (Z.to_nat ovf < g)%nat ->
  GBM.gb2_ok (DS.sd_max_length t) f (bt_upd s0 t FC DL HP HL HM DP BC OL SL MC) ovf ->
  exists BC', DT.gen_bitlen_loop2 f (bt_upd s0 t FC DL HP HL HM DP BC OL SL MC) (DS.sd_max_length t) ovf
              = bt_upd s0 t FC DL HP HL HM DP BC' OL SL MC
    /\ brel t FC DL HP DP BC' T hp dep (RT.gb_adjust g (DS.sd_max_length t) blc ovf) /\ bcr BC'.
Proof.
  induction f as [|f IH]; intros g s0 t FC DL HP HL HM DP BC OL SL MC T hp dep blc ovf H Hbc Hov1 Hov2 Hg Hok; [lia|].
  destruct g as [|g]; [lia|].
  pose proof (ml_range t) as Hml.
  destruct (GBM.gb2_ok_step t (DS.sd_max_length t) f s0 FC DL HP HL HM DP BC OL SL MC ovf Hok) as [Hr Hnext].
  cbv zeta in Hr, Hnext.
  destruct (find_agree s0 t FC DL HP HL HM DP BC OL SL MC T hp dep blc (DS.sd_max_length t) H ltac:(lia) Hr)
    as [Ef Rr].
  rewrite GBM.GL2_step. cbn [RT.gb_adjust]. cbv zeta. rewrite Ef.
  set (r := DT.gen_bitlen_find (Z.to_nat (DS.sd_max_length t)) (bt_upd s0 t FC DL HP HL HM DP BC OL SL MC)
                               (DS.sd_max_length t - 1)) in *.
  set (ML := DS.sd_max_length t) in *.
  unfold GBM.bl_adj. cbv zeta.
  rewrite <- (brel_bc_get _ _ _ _ _ _ _ _ _ _ r H) by lia.
  set (BC1 := arr_set BC r (wrap16 (arr_get BC r - 1))).
  assert (B1 : brel t FC DL HP DP BC1 T hp dep (Base.zset blc r (Base.u16 (arr_get BC r - 1))))
    by (apply brel_bc_set; [exact H | lia]).
  rewrite <- (brel_bc_get _ _ _ _ _ _ _ _ _ _ (r + 1) B1) by lia.
  set (BC2 := arr_set BC1 (r + 1) (wrap16 (arr_get BC1 (r + 1) + 2))).
  assert (B2 : brel t FC DL HP DP BC2 T hp dep
                 (Base.zset (Base.zset blc r (Base.u16 (arr_get BC r - 1))) (r + 1) (Base.u16 (arr_get BC1 (r + 1) + 2))))
    by (apply brel_bc_set; [exact B1 | lia]).
  rewrite <- (brel_bc_get _ _ _ _ _ _ _ _ _ _ ML B2) by lia.
  set (BC3 := arr_set BC2 ML (wrap16 (arr_get BC2 ML - 1))).
  assert (B3 : brel t FC DL HP DP BC3 T hp dep
                 (Base.zset (Base.zset (Base.zset blc r (Base.u16 (arr_get BC r - 1))) (r + 1)
                                       (Base.u16 (arr_get BC1 (r + 1) + 2))) ML (Base.u16 (arr_get BC2 ML - 1))))
    by (apply brel_bc_set; [exact B2 | lia]).
  assert (R3 : bcr BC3) by (subst BC3 BC2 BC1; apply bcr_set, bcr_set, bcr_set, Hbc).
  destruct (Z.ltb_spec 0 (ovf - 2)) as [C|C].
  - replace (2 <? ovf) with true by (symmetry; apply Z.ltb_lt; lia).
    destruct (IH g s0 t FC DL HP HL HM DP BC3 OL SL MC T hp dep _ (ovf - 2) B3 R3 ltac:(lia) ltac:(lia) ltac:(lia)
                (Hnext C)) as (BC' & E1 & E2 & E3).
    exists BC'. split; [exact E1|]. split; [exact E2 | exact E3].
  - replace (2 <? ovf) with false by (symmetry; apply Z.ltb_ge; lia).
    exists BC3. split; [reflexivity|]. split; [exact B3 | exact R3].
Qed.

(* ------------------------------------------------------------------------- *)
(* 4.  Pass 3: S5's inner loop is a run of RT steps                          *)
(* ------------------------------------------------------------------------- *)

Lemma pass3i_rel : forall fi s0 t FC DL HP HL HM DP BC OL SL MC T hp dep blc bits n h,
  brel t FC DL HP DP BC T hp dep blc -> -1 <= MC < DS.sd_elems t -> 1 <= bits <= 15 ->
  0 <= n -> 0 <= h <= 573 -> (Z.to_nat h < fi)%nat ->
  GBM.gb3i_ok t MC fi (bt_upd s0 t FC DL HP HL HM DP BC OL SL MC) bits n h ->
  exists DL' OL' h' T',
    DT.gen_bitlen_loop3i fi (bt_upd s0 t FC DL HP HL HM DP BC OL SL MC) t MC bits n h
      = (bt_upd s0 t FC DL' HP HL HM DP BC OL' SL MC, h')
    /\ 0 <= h' <= h
    /\ (forall F, RT.gb_pass2 (Z.to_nat (h - h') + F) hp MC T blc bits n h OL
                  = RT.gb_pass2 F hp MC T' blc bits 0 h' OL')
    /\ brel t FC DL' HP DP BC T' hp dep blc.
Proof.
  induction fi as [|fi IH]; intros s0 t FC DL HP HL HM DP BC OL SL MC T hp dep blc bits n h H HMC Hb Hn Hh Hf Hok; [lia|].
  pose proof (tsize_le t) as Ht. destruct (elems_range t) as [HE Hts].
  rewrite GBM.GL3i_step.
  destruct (Z.eqb_spec n 0) as [E0|E0].
  - subst n. cbn [negb]. exists DL, OL, h, T. split; [reflexivity|]. split; [lia|]. split; [|exact H].
    intros F. replace (h - h) with 0 by lia. reflexivity.
  - cbn [negb]. cbn [GBM.gb3i_ok] in Hok.
    replace (negb (n =? 0)) with true in Hok by (symmetry; apply negb_true_iff, Z.eqb_neq; exact E0).
    destruct Hok as (Hh1 & Hm & Hok). autorewrite with btupd in Hm.
    rewrite GBM.GB3i_flat in Hok |- *. cbv zeta in Hok |- *.
    set (m := arr_get HP (h - 1)) in *.
    assert (Hstep : forall F, RT.gb_pass2 (S F) hp MC T blc bits n h OL
                    = if MC <? m then RT.gb_pass2 F hp MC T blc bits n (h - 1) OL
                      else if RT.t_len T m =? bits then RT.gb_pass2 F hp MC T blc bits (n - 1) (h - 1) OL
                      else RT.gb_pass2 F hp MC (RT.t_setlen T m bits) blc bits (n - 1) (h - 1)
                                       (RT.u64 (OL + (bits - RT.t_len T m) * RT.t_freq T m))).
    { intros F. cbn [RT.gb_pass2]. replace (n =? 0) with false by (symmetry; apply Z.eqb_neq; exact E0).
      cbv zeta. rewrite <- (brel_hp_get _ _ _ _ _ _ _ _ _ _ (h - 1) H) by lia. reflexivity. }
    destruct (Z.ltb_spec MC m) as [Cm|Cm].
    + destruct (IH s0 t FC DL HP HL HM DP BC OL SL MC T hp dep blc bits n (h - 1) H HMC Hb Hn ltac:(lia) ltac:(lia) Hok)
        as (DL' & OL' & h' & T' & E1 & E2 & E3 & E4).
      exists DL', OL', h', T'. split; [exact E1|]. split; [lia|]. split; [|exact E4].
      intros F. replace (Z.to_nat (h - h') + F)%nat with (S (Z.to_nat (h - 1 - h') + F)) by lia.
      rewrite Hstep. replace (MC <? m) with true by (symmetry; apply Z.ltb_lt; lia). apply E3.
    + destruct (Z.eqb_spec (arr_get DL m) bits) as [Cb|Cb].
      * destruct (IH s0 t FC DL HP HL HM DP BC OL SL MC T hp dep blc bits (n - 1) (h - 1) H HMC Hb ltac:(lia) ltac:(lia) ltac:(lia) Hok)
          as (DL' & OL' & h' & T' & E1 & E2 & E3 & E4).
        exists DL', OL', h', T'. split; [exact E1|]. split; [lia|]. split; [|exact E4].
        intros F. replace (Z.to_nat (h - h') + F)%nat with (S (Z.to_nat (h - 1 - h') + F)) by lia.
        rewrite Hstep. replace (MC <? m) with false by (symmetry; apply Z.ltb_ge; lia).
        unfold RT.t_len. rewrite <- (brel_dl_get _ _ _ _ _ _ _ _ _ _ m H) by lia. rewrite Cb, Z.eqb_refl. apply E3.
      * rewrite wrap64_u64 in Hok |- *.
        assert (B1 : brel t FC (arr_set DL m (wrap16 bits)) HP DP BC (RT.t_setlen T m bits) hp dep blc)
          by (apply brel_dl_set; [exact H | lia]).
        destruct (IH s0 t FC (arr_set DL m (wrap16 bits)) HP HL HM DP BC (RT.u64 (OL + (bits - arr_get DL m) * arr_get FC m))
                     SL MC (RT.t_setlen T m bits) hp dep blc bits (n - 1) (h - 1) B1 HMC Hb ltac:(lia) ltac:(lia) ltac:(lia) Hok)
          as (DL' & OL' & h' & T' & E1 & E2 & E3 & E4).
        exists DL', OL', h', T'. split; [exact E1|]. split; [lia|]. split; [|exact E4].
        intros F. replace (Z.to_nat (h - h') + F)%nat with (S (Z.to_nat (h - 1 - h') + F)) by lia.
        rewrite Hstep. replace (MC <? m) with false by (symmetry; apply Z.ltb_ge; lia).
        unfold RT.t_len, RT.t_freq. rewrite <- (brel_dl_get _ _ _ _ _ _ _ _ _ _ m H) by lia.
        rewrite <- (brel_fc_get _ _ _ _ _ _ _ _ _ _ m H) by lia.
        replace (arr_get DL m =? bits) with false by (symmetry; apply Z.eqb_neq; exact Cb). apply E3.
Qed.

Lemma pass3_rel : forall f g s0 t FC DL HP HL HM DP BC OL SL MC T hp dep blc bits h,
  brel t FC DL HP DP BC T hp dep blc -> -1 <= MC < DS.sd_elems t -> bcr BC -> 1 <= bits <= 15 -> 0 <= h <= 573 ->
  (Z.to_nat bits <= f)%nat -> (Z.to_nat h + Z.to_nat bits < g)%nat ->
  GBM.gb3_ok t MC f (bt_upd s0 t FC DL HP HL HM DP BC OL SL MC) bits h ->
  exists DL' OL',
    DT.gen_bitlen_loop3 f (bt_upd s0 t FC DL HP HL HM DP BC OL SL MC) t MC bits h
      = bt_upd s0 t FC DL' HP HL HM DP BC OL' SL MC
    /\ brel t FC DL' HP DP BC (fst (RT.gb_pass2 g hp MC T blc bits (blc bits) h OL)) hp dep blc
    /\ OL' = snd (RT.gb_pass2 g hp MC T blc bits (blc bits) h OL).
Proof.
  ltac2:(KReplay.run1 (kr_t_BrBuildTree3 ()) [] "p%1p%2p%3p%4p%5p%6p%7p'2p'3g0000S10g000OQ10Q10g0010S11g002US12g0048S13Q13Q13g005KS14Q14Q13Q13Q14Q14Q14g005iS15g007IS16Q16Q16Q14Q14g008gS17f@f?f>f=f:f9f5f4f3f2O:S18g00:NS19g00:iS1:g00;ES1;g00;cS1<O1f7O2g00<HS1=f7g00<dfAO1O2O2S1>g00>FS1?f;O1Q19Q1:g00?jS1@Q1<O1f4O2Q1:f4Q1@g00@HS1AQ1AQ1AQ1<O1O1S1BO1S1CO1S1DO2O2S1EQ19Q1:g00@mS1Ff4O2S1GQ1:f4Q1@Q1Ag00AKS1HQ1AQ1AQ1AQ1AQ1HQ1HQ1HQ1<O1O1S1IO1S1JO1O1O1O1S1KO1O1O1S1LO2O2S1Mg00B0S1Ng00BJS1Of6O1fHO2g00BjS1Pg00CBS1QQ1Of6O1Q1Of7O1O2fHO2S1Rg00CYS1SfGf=fJg00EDS1TfHfGfFfEfDfCfBfAf@f?f>f=O<S1Uf8f7O6g00FbS1VQ13Q13Q1VQ14Q14Q19g00G<S1WQ11g00GVS1XfMQ1TfKfJfIfHfGfFfEfDfCfBfAf@O<S1YfJf@f;f:O6Q1TfKfJfIf1fGfFfEfDfCf0fAf@O<O3Q19Q17fJfIf1fGfDfCg00IGS1ZQ15Q14g00IdS1[fLf>f@f?f<f;f<f;O1f:fBO9S1\O3f>f=f<O:Q1WQ14f0g00KFS1]Q15Q14Q1\O3O3O2O2i203OL'pB0120O2i213DL'pB0121O2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000i221hpB1122i234bitspB1123i243blcpB1124i253deppB1125i262hppB1126i271TpB1127i282MCpB1128i292SLpB1129i2:2OLpB112:i2;2BCpB112;i2<2DPpB112<i2=2HMpB112=i2>2HLpB112>i2?2HPpB112?i2@2DLpB112@i2A2FCpB112Ai2B1tpB112Bi2C2s0pB112Ci2D1gpB112DS1^i2E1fpB012EQ10Q11Q12Q13Q13Q13Q14Q14Q13Q13Q14Q14Q14Q15Q16Q16Q16Q14Q14Q18Q1>Q1?f;O1Q1EQ1MQ1NQ1Of6O1g00KcS1_O2Q1RQ1SfGf=Q1_Q1Uf8f7O6g00LBS1`Q1PQ1QQ1Of8O1Q1Of9O1O2S1afJO2Q1=g00LiS1bg00MFS1cQ1Ff8O2Q1cQ1Ff9O2O2g00McS1dfJO1O2S1eg00NCS1fQ10Q14Q1PQ1dQ1=g00NhS1gQ1aQ1bQ14Q1cQ1Ff0O2i2F1xpB012FS1hf8O1S1iQ1hf9O1S1jO2g00OJS1kQ10Q10Q10Q14Q14Q14g00P0S1lQ1dQ1dQ1dQ1bg00PPS1mQ1Of8O1Q1ig00Q3S1nQ14Q10Q14Q14Q1OQ14f0pB012FQ1dQ1hg00QXS1of8f8g00RES1pQ14f8O2O<Q1Of9O1Q1jQ1nQ14Q10Q14Q14Q1OQ14f0pB012FQ1dQ1hQ1of9f9Q1pQ14f9O2O<OBfJQ1dfJO1Q1pQ14Q1dfJO1O2O<f1O4Q1eQ1`Q1NQ1Of:O1Q1_O2Q1:Q1cQ1Ff:O2S1qQ1FO2S1rQ1fQ10Q14Q1NQ1dQ1:g00R_S1sQ1Of:O1Q1hf:O1S1tQ1nQ14Q10Q14Q14Q1OQ14f0pB012FQ1dQ1hQ1of:f:Q1pQ14f:O2O<S1uQ1_Q1FQ1pQ14Q1FO2O<f3O4Q1rg00SAS1vfLO1Q1:Q1FQ1dfLO1O2g00SfS1wQ1Ff<O2g00THS1xQ19Q1=Q1Ff<O2Q1WQ14Q1cQ1Ff<O2S1yf<O3O2Q19Q1:f<Q1FO2Q1WQ14Q1yQ1FO3O2O2Q1cQ1Ff=O2S1zQ14Q1wQ1Ff=O2Q1xQ19Q1=Q1Ff=O2Q1WQ14Q1zf=O3O2Q19Q1:f=Q1FO2Q1WQ14Q1zQ1FO3O2O2Q1cQ1Ff>O2Q14p-0p-0p-0Q14Q14g00TbS1{g00UBS1|g00UnS1}g00VZS1~Q14g00WCS20Q14Q1_O2S21Q1~Q14g00WlS22Q14g00XUQ14Q1;Q1<O1O2S23Q20Q14g00Y6S24Q24Q1_O1O1S25O2S26O3Q20Q14Q24Q1_O1O2S27O3O3g00YUS28O2g00ZAS29Q1|O1O3g00ZaS2:Q1|O1g00[AS2;Q14Q2;Q14g00[_S2<Q14O1f2g00\=S2=Q14f2O2S2>O4f2Q2=Q14f1O2S2?O4g00\[S2@Q14O1g00]9S2Ag00]]S2BQ14O1g00^HS2Cg00^gS2DQ2Dg00_GS2Eg00_gS2FQ2BQ14O1Q2CQ2DQ2DQ2Eg00`KS2GQ2BQ14O1Q2CQ2DQ2DQ2Eg00`oS2HQ2BQ14O1Q2CQ2DQ2DQ2Eg00aSS2IQ14g00b>S2JQ14Q1FO2S2Kg00baS2Lg00cHS2MQ14Q1AQ1<O1O2S2NO4g00ckS2OO7Q2HQ2BQ14O1Q2CQ2DQ2DQ2EQ2IQ14Q2MQ14Q1HQ1AQ1<O1O1S2PO2S2Qg00dKS2RQ2NO4Q2OO7O7Q2GQ2BQ14O1Q2CQ2DQ2DQ2EQ2HQ2BQ14O1Q2CQ2DQ2DQ2EQ2IQ14Q2Ng00e2S2SQ2KO4Q2OO7g00eYS2TQ2BQ14O1Q2CQ2DQ2DQ2Ef4O6O7O7g00f=S2UQ2DO1Q2AQ2BQ14O1Q2CQ2DQ2DQ2EQ2HQ2BQ14O1Q2CQ2DQ2DQ2EQ2IQ14Q2QQ2SQ2KO4Q2OO7S2VQ2UQ2DO1Q2AQ2BQ14O1Q2CQ2DQ2DQ2EQ2GQ2BQ14O1Q2CQ2DQ2DQ2EQ2HQ2BQ14O1Q2CQ2DQ2DQ2EQ2IQ14Q2JQ14Q1@Q1<O1O2S2WQ2SQ2NO4Q2OO7Q2TQ2BQ14O1Q2CQ2DQ2DQ2Ef5O6S2XO7Q2UQ2DO1Q2TQ2BQ14O1Q2CQ2DQ2DQ2Ef6O6S2YO8O8O8g00f_Q2BQ14O1Q2EO2S2Zg00gAf0f2Q1pg00h3S2[g00hSS2\O2Q1WQ2[g00i3f0f2O2Q2\O3dg00i_Q14Q1Ff1O3O4S2]i2G4__ffpB212Gi2H8__varmappB212Hi2I5__witpB212Ii2J4__x1pB012Ji2K4__x2pB012Ki2L4__p1pB012Li2M4__p2pB012Mi2N4__p3pB012Np-0p-0p-0Q14Q14Q1xQ19Q1=Q1Ff0O2Q1WQ14f1f0O3S2^O2Q19Q1:f0Q1FO2f2O2O2Q1:f2Q1FO2S2_Q19Q1:Q1@Q1<O1f2O2f5O2f7pB1000pB1000pB1000pB112JpB112KpB112LpB112MpB112Nf0Q1VQ13Q13Q1VQ14Q14Q19Q1WQ11Q1XQ1_Q1TfSfRfQfPfOfNfMfLfKfJfIfHO<fRfHfCfBO6Q1TfSfRfQf1fOfNfMfLfKf0fIfHO<O3Q19Q17fRfQf1fOfLfKQ1ZQ15Q14Q1[fTfFfHfGfDfCfDfCO1fBfJO9S2`O3fFfEfDO:Q1WQ14f0Q1]Q15Q14Q2`O3O3O2O2pB0120O2pB0121O2Q1:fAQ1DO2Q1WQ14f3Q1FO3S2af3fAf4f6f<O8i2O7__arithpB212Oi2P2z2pB212Pi2Q2H2pB212Qi2R2z1pB212Ri2S2H1pB212Si2T4cstrpB212Ti2U3Hf0pB212Ui2V3Hg0pB212Vi2W3HokpB012Wi2X2HgpB012Xi2Y2HfpB012Yi2Z2HhpB012Zi2[2HbpB012[i2\3HbcpB012\i2]3HMCpB012]i2^1HpB012^pB0122pB0123pB0124pB0125pB0126pB0127pB0128pB0129pB012:pB012;pB012<pB012=pB012>pB012?pB012@pB012ApB012BpB012CpB012DQ10Q1^Q10Q11Q12Q13Q13Q13Q14Q14Q13Q13Q14Q14Q14Q15Q16Q16Q16Q14Q14Q18Q1>Q1?f;O1Q1EQ1MQ1NQ1Of6O1Q24fIO1O2Q1RQ1SfGf=Q24fKO1Q1Uf8f7O6g00j>S2bQ11Q2[Q11g00j\S2cg00k:S2df9Q1FO2O1S2eg00kWS2fQ11Q14Q11g00l7S2gQ24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q24Q25O1S2hO1S2iO1S2jO1S2kO1S2lO1S2mO1S2nO1S2oO1S2pO1S2qO1S2rO1S2sO1S2tO1S2uO1S2vO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S2wQ1TfIfHfGfFfEfDfCfBfAf@f?f>O<S2xfHf>f9g00mWS2yQ2xf9O2f8O7g00o2S2zfNf1fJf@g010QS2{f;Q1@Q1<O1O2S2|f0O6i2_2X'i2`2h'n200112F00012012_12`Q2xn0100000020100Q11Q1VQ13Q13Q1VQ14Q14Q19Q1WQ11f2Q1TfLfKfJf1fHfGfFfEfDf0fBfAO<O3Q19Q17fKfJf1fHfEfDQ1ZQ15Q14Q1[fMf?fAf@f=f<f=f<O1f;fCO9S2}O3f?f>f=O:Q1WQ14f0Q1]Q15Q14Q2}O3O3O2O2pB0120O2pB0121O2i2a1dpB012ag010nQ2[Q2eQ2\Q2[Q19Q1WQ2[Q2cf0O1Q2\O3Q1WQ2[f1g011JS2~O3S30pB1000Q1WQ2[f0Q2~O3Q1WQ2[Q2cf1O1Q2\O3pB1000S31Q30Q1WQ2[Q2cf2O1Q2\O3pB1000g011jf0O1f0n2001000000120000000i2b1bpB012bQ2[Q31pB112bf0Q2df:Q1FO2S32Q14Q14Q19Q1WQ2[Q2df1f0O2Q2~O3g012KS33Q1WQ14f2f1O3O1S34pB1000Q33Q2^O1Q1WQ2[Q2df2f1O2Q2~O3pB1000S35Q34Q1WQ2[Q2df3f2O2Q2~O3pB1000g012df1f0O2f0n2001000000120000000i2c1ypB012cpB012FQ14Q14Q35pB112cpB112Ff0f;Q1FQ1`Q1PQ1QQ1Of:O1Q1Of;O1O2S36fLO2Q1=Q1bQ1qQ1cQ1Ff;O2O2Q1dfLO1O2S37Q1fQ10Q14Q1PQ1dQ1=Q1gQ36Q1bQ1tQ1hf;O1S38O2Q1kQ10Q10Q10Q14Q14Q14Q1lQ1dQ1dQ1dQ1bQ1mQ1Of:O1Q1tQ1uQ1Of;O1Q38Q1nQ14Q10Q14Q14Q1OQ14f0pB012FQ1dQ1hQ1of;f;Q1pQ14f;O2O<OBfLQ1dfLO1Q1pQ14Q1dfLO1O2O<f3O4Q37Q1`Q1NQ1Of<O1Q24fOO1O2Q1:Q1yQ1bQ1dfOO1Q1@Q1<O1O2O2S39Q1fQ10Q14Q1NQ1dQ1:Q1sQ1Of<O1Q1hf<O1Q1nQ14Q10Q14Q14Q1OQ14f0pB012FQ1dQ1hQ1of<f<Q1pQ14f<O2O<Q24fOO1Q14Q1bf0Q1@Q1<O1O2pB012FS3:Q1dfOO1O1Q1nQ10Q10Q14Q14Q24Q1dQ1dQ3:g013ES3;fOQ1dfOO1Q1pQ14Q1dfOO1O2O<O<f5O4Q39Q1vfPO1Q1:Q1FQ1dfPO1O2Q1vfOO1Q1:Q1FQ1dfOO1O2Q1wQ1Ff?O2Q1xQ19Q1=Q1Ff?O2Q1WQ14Q1cQ1Ff?O2S3<f?O3O2Q19Q1:f?Q1FO2Q1WQ14Q3<Q1FO3O2O2Q1cQ1Ff@O2S3=Q14Q1wQ1Ff@O2Q1xQ19Q1=Q1Ff@O2Q1WQ14Q3=f@O3O2Q19Q1:f@Q1FO2Q1WQ14Q3=Q1FO3O2O2Q1cQ1FfAO2S3>Q14p-0Q14Q29Q1|O1Q2:Q1|O1Q2?Q2@Q14O1Q2AQ2BQ14O1Q2CQ2DQ2DQ2EQ2GQ2BQ14O1Q2CQ2DQ2DQ2EQ2HQ2BQ14O1Q2CQ2DQ2DQ2EQ2IQ14Q2WQ2SQ2MQ14Q1<O2S3?O4Q2OO7S3@Q2TQ2BQ14O1Q2CQ2DQ2DQ2Ef3O6S3AO7S3BQ2UQ2DO1g013iQ2BQ14O1Q2CQ2DQ2DQ2EQ2HQ2BQ14O1Q2CQ2DQ2DQ2EQ2IQ14Q3?Q2RQ2KO4Q2OO7S3CO6O8Q2ZQ2]pB212GpB212HpB212IpB012JpB012Lp-0Q14Q19Q1:Q1@Q1<O1f0O2S3Df1O2Q1WQ14f1Q1FO3g014MpB1000pB1000pB112JpB112Lf0Q1:fDQ1DO2fDf?O3pB212OpB212PpB212QpB212RpB212Si2d5cstr0pB212dpB212TpB212UpB212VO3i2e2H0pB212eO2pB212eO4Q1WQ2[Q2\Q2eO3g014jS3EQ2[Q2\Q2[Q1VQ13Q13Q1VQ14Q14Q19Q1WQ11Q2[Q11f2Q2fQ11Q14Q11Q2gQ2wQ1TfMfLfKfJfIfHfGfFfEfDfCfBO<S3FfLfBf=Q2yQ3Ff=O2S3Gf<O7Q2zfRf1fNfDQ2{f?Q1@Q1<O1O2f0O6n200112F00012012_12`Q3Fn0100000020100Q1TfMfLfKf1fIfHfGfFfEf0fCfBO<O3Q19Q17fLfKf1fIfFfEQ1ZQ15Q14Q1[fNf@fBfAf>f=f>f=O1f<fDO9S3HO3f@f?f>O:Q1WQ14f0Q1]Q15Q14Q3HO3O3O2O2pB0120O2pB0121O2pB012bQ2bQ2[Q2cQ32O1S3IQ2[Q2[p-0f0Q19g015FS3JfJf@Q2wQ1Yf;Q2yQ1Yf;O2S3Kf:O7S3LQ2fQ11Q14p-0Q2gQ2wQ1YfJf@f;Q3Kf:O7Q1SfLfBfPf1Q2{f=Q1@Q1<O1O2f0O6n200112F00012012_12`S3MO2g0172n0100000020100pB012bf1Q2\f0O6Q19Q3JfIf?Q2wQ1TfJfIfHfGfFfEfDfCfBfAf@f?O<S3Nf:Q2yQ3Nf:O2S3Of9O7Q2fQ11Q14p-0Q2gQ2wQ3NfIf?f:Q3Of9O7Q1SfKfAfOf1Q2{f<Q1@Q1<O1O2f0O6n200112F00012012_12`O2Q19Q3LQ3MQ1VQ13Q13Q1VQ14Q14Q19Q1WQ11Q2fQ11Q14Q11Q2gQ2wQ1TfNfMfLfKfJfIfHfGfFfEfDfCO<S3PfMfCf>Q2yQ3Pf>O2f=O7S3QQ2zfSf1fOfEQ2{f@Q1@Q1<O1O2S3Rf0O6n200112F00012012_12`Q1TfNfMfLf1fJfIfHfGfFf0fDfCO<O3Q19Q17fMfLf1fJfGfFQ1ZQ15Q14Q1[fOfAfCfBf?f>f?f>O1f=fEO9S3SO3fAf@f?O:Q1WQ14f0Q1]Q15Q14Q3SO3O3O2O2pB0120O2pB0121O2f0Q3JfLfBQ2wQ3Ff=Q3Gf<O7Q2fQ11Q14p-0Q3QQ1SfOfEfSf1Q3Rf0O6n200112F00012012_12`Q2bQ14g017NS3TQ14fGf?O3S3UQ14Q1VQ13Q13Q1VQ14Q14Q19Q1WQ11Q2fQ11Q14Q11Q2gQ2wQ1TfRfQfPfOfNfMfLfKfJfIfHfGO<fQfGfBf2fAO7Q2zfWf1fSfIQ2{fDQ1@Q1<O1O2f0O6n200112F00012012_12`Q1TfRfQfPf1fNfMfLfKfJf0fHfGO<O3Q19Q17fQfPf1fNfKfJQ1ZQ15Q14Q1[fSfEfGfFfCfBfCfBO1fAfIO9S3VO3fEfDfCO:Q1WQ14f0Q1]Q15Q14Q3VO3O3O2O2pB0120O2pB0121O2i2f1zpB012fQ3EQ14Q2yQ1TfOfNfMfLfKfJfIfHfGfFfEfDO<S3Wf?O2S3XQ14Q3JfOfEQ2wQ1TfPfOfNfMfLfKfJfIfHfGfFfEO<S3Yf@f0f?O7pB012ff1Q3Ug018eS3ZfOfNfMfLfKfJfIfHfGfFfEfDf?O=S3[O6Q3JfNfDQ2wQ3Wf?Q3Uf>O7Q3EQ14Q2yQ3Yf@O2Q14Q2fQ11Q14p-0Q2gQ2wQ1TfQfPfOfNfMfLfKfJfIfHfGfFO<fPfFfAf0f@O7Q1SfRfHfVf1Q2{fCQ1@Q1<O1O2f0O6n200112F00012012_12`pB012ff1Q3TQ14fHf@O3S3\Q3ZfPfOfNfMfLfKfJfIfHfGfFfEf@O=O6Q2fQ11Q14p-0Q2gQ2wQ3YfOfEf@Q3\f?O7Q1SfQfGfUf1Q2{fBQ1@Q1<O1O2f0O6n200112F00012012_12`f=fAQ1`Q1PQ1QQ1Of@O1Q1OfAO1O2S3]fRO2Q1=Q1bQ3=Q3>O2Q1dfRO1O2S3^Q1fQ10Q14Q1PQ1dQ1=Q1gQ3]Q1bQ1hf@O1S3_Q1hfAO1S3`O2Q1kQ10Q10Q10Q14Q14Q14Q1lQ1dQ1dQ1dQ1bQ1mQ1Of@O1Q3_Q1nQ14Q10Q14Q14Q1OQ14f0pB012FQ1dQ1hQ1of@f@Q1pQ14f@O2O<Q1OfAO1Q3`Q1nQ14Q10Q14Q14Q1OQ14f0pB012FQ1dQ1hQ1ofAfAQ1pQ14fAO2O<S3aOBfRQ1dfRO1Q1pQ14Q1dfRO1O2O<f9O4Q3^Q1`Q1NQ1OfBO1Q24fUO1O2Q1:Q1cQ1FfBO2S3bQ1bQ1dfUO1Q1@Q1<O1O2O2S3cQ1fQ10Q14Q1NQ1dQ1:Q1sQ1OfBO1Q1hfBO1S3dQ1nQ14Q10Q14Q14Q1OQ14f0pB012FQ1dQ1hQ1ofBfBQ1pQ14fBO2O<S3eQ24fUO1Q3:Q1dfUO1O1Q1nQ10Q10Q14Q14Q24Q1dQ1dQ3:Q3;fUQ1dfUO1Q1pQ14Q1dfUO1O2O<O<f;O4Q3cQ1vfVO1Q1:Q1FQ1dfVO1O2S3fQ1vfUO1Q1:Q1FQ1dfUO1O2Q1wQ1FfEO2S3gQ1xQ19Q1=Q1FfEO2Q1WQ14Q1cQ1FfEO2S3hfEO3O2Q19Q1:fEQ1FO2Q1WQ14Q3hQ1FO3O2O2S3iQ1cQ1FfFO2S3jQ14Q1wQ1FfFO2S3kQ1xQ19Q1=Q1FfFO2Q1WQ14Q3jfFO3O2Q19Q1:fFQ1FO2Q1WQ14Q3jQ1FO3O2O2S3lQ1cQ1FfGO2S3mQ14Q14Q29Q1|O1Q2:Q1|O1Q2?Q2@Q14O1Q2AQ2BQ14O1Q2CQ2DQ2DQ2EQ2GQ2BQ14O1Q2CQ2DQ2DQ2EQ3@Q2HQ2BQ14O1Q2CQ2DQ2DQ2EQ2IQ14Q3?Q2SQ2JQ14Q1DO2S3nO4Q2OO7S3oO7Q2UQ2DO1Q2GQ2BQ14O1Q2CQ2DQ2DQ2EQ2HQ2BQ14O1Q2CQ2DQ2DQ2EQ2IQ14Q2KQ2SQ3?O4Q2OO7S3pQ2HQ2BQ14O1Q2CQ2DQ2DQ2EQ2IQ14Q3?Q2LQ2JQ14Q1@Q1HQ1JO1S3qO1S3rO2O4Q2OO7O7O8Q2ZQ2]pB212GpB212HpB212IpB012JS3sQ14Q19Q3DQ1:f0Q1DO2O2S3tQ19Q1:Q1Ff1O2S3uQ1=f1Q3rO2O2pB1000pB112JS3vf0fJfEO2pB212OpB212PpB212QpB212RpB212SpB212dpB212TpB212UpB212VO2Q19Q1:Q1FQ3TQ14fIfAO3S3wO2S3xQ1=Q3wQ1@Q1HQ1HQ1HQ1HQ1HQ1HQ1HQ1HQ1HQ1HQ1HQ1HQ3qO1O1O1O1O1O1O1O1O1O1O1O1O1S3yO2O2Q1`Q1PQ1QQ1OfAO1Q1OfBO1O2S3zfSO2Q1=Q1bQ3>Q3bO2Q1dfSO1O2S3{Q1fQ10Q14Q1PQ1dQ1=Q1gQ3zQ1bQ3`Q3dO2Q1kQ10Q10Q10Q14Q14Q14Q1lQ1dQ1dQ1dQ1bQ1mQ1OfAO1Q3`Q3aQ1OfBO1Q3dQ3eOBfSQ1dfSO1Q1pQ14Q1dfSO1O2O<f:O4S3|Q3{Q1`Q1NQ1OfCO1Q24fVO1O2Q1:Q1cQ1FfCO2Q1bQ1dfVO1Q1@Q1<O1O2O2S3}Q1fQ10Q14Q1NQ1dQ1:Q1sQ1OfCO1Q1hfCO1Q1nQ14Q10Q14Q14Q1OQ14f0pB012FQ1dQ1hQ1ofCfCQ1pQ14fCO2O<Q24fVO1Q3:Q1dfVO1O1Q1nQ10Q10Q14Q14Q24Q1dQ1dQ3:Q3;fVQ1dfVO1Q1pQ14Q1dfVO1O2O<O<f<O4S3~Q3}Q1vfWO1Q1:Q1FQ1dfWO1O2S40Q1vfVO1Q3fQ3kQ3lQ3mQ14Q1wQ1FfGO2Q1xQ19Q1=Q1FfGO2Q1WQ14Q3mfGO3O2Q19Q1:fGQ1FO2Q1WQ14Q3mQ1FO3O2O2Q1cQ1FfHO2S41Q14Q19Q1:Q1FQ3TQ14fRfJO3S42O2Q1=Q42Q3yO2Q1:Q1FQ3TQ14fSfKO3S43O2f8Q1:Q1FQ3TQ14fTfLO3S44O2Q1=Q3TQ14fUfMO3S45Q3yO2Q14Q29Q1|O1Q2:Q1|O1Q2?Q2@Q14O1Q2AQ2BQ14O1Q2CQ2DQ2DQ2EQ3pQ2UQ2DO1Q3pO8Q2ZQ2]pB212GpB212HpB212IpB012JQ14Q1:Q1Ff0O2S46Q3upB1000pB112Jf0Q3TQ14fWfOO3S47f2O2pB212Oi2g2H3pB012gpB012ef1f0O2n2001000000121000000pB212PpB212QpB212RpB212SpB212dpB212TpB212UpB212VpB212eQ3xg01:LQ2wfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBQ3TQ14fJfBO3fAf@f?f=f0f<g01<7S48Q1PQ1OfAO1Q2wO2Q1=Q3>Q1@Q1HQ1AQ1KO1O1O1S49O2Q1fQ10Q14Q1PQ1dQ1=Q1gQ1OfAO1Q3>Q3aQ2wQ49Q1pQ14Q49O2O<Q3|Q3{Q3~Q3}Q1vfWO1Q40Q1vfVO1Q3fQ3gQ3iQ3jQ14Q1wQ1FfHO2Q1xQ19Q1=Q1FfHO2Q1WQ14Q41fHO3O2Q19Q1:fHQ1FO2Q1WQ14Q41Q1FO3O2O2Q1cQ1FfIO2Q14p-0p-0p-0p-0Q14Q14Q14Q1{Q1|Q1}Q1~Q14Q20Q14Q2hO2S4:Q1~Q14Q26Q21O3S4;O3Q28O2Q29Q1|O1O3S4<Q2:Q1|O1Q2;Q14Q2;Q14Q2>f3Q2<Q14O1O4f1Q2;Q14Q2=Q14f3O2S4=f3Q2<Q14O1O4O4S4>Q2@Q14O1Q2AQ2BQ14O1Q2CQ2DQ2DQ2EQ2FQ2BQ14O1Q2CQ2DQ2DQ2EQ2GQ2BQ14O1Q2CQ2DQ2DQ2EQ2XQ2HQ2BQ14O1Q2CQ2DQ2DQ2EQ2IQ14Q3?Q2RQ2MQ14Q1AQ1HQ1<O1O1S4?O2S4@O4Q2OO7O7Q2GQ2BQ14O1Q2CQ2DQ2DQ2EQ2YQ3CO7O7Q2UQ2DO1Q2AQ2BQ14O1Q2CQ2DQ2DQ2EQ2GQ2BQ14O1Q2CQ2DQ2DQ2EQ2TQ2BQ14O1Q2CQ2DQ2DQ2Ef7O6S4AQ2HQ2BQ14O1Q2CQ2DQ2DQ2EQ2IQ14Q4@Q2SQ2JQ14Q1LO2S4BO4Q2OO7S4CO7Q2UQ2DO1Q2AQ2BQ14O1Q2CQ2DQ2DQ2EQ2GQ2BQ14O1Q2CQ2DQ2DQ2EQ2HQ2BQ14O1Q2CQ2DQ2DQ2EQ2IQ14Q2WQ2SQ2MQ14Q1IO2O4Q2OO7S4DQ2TQ2BQ14O1Q2CQ2DQ2DQ2Ef8O6S4EO7Q2UQ2DO1Q2HQ2BQ14O1Q2CQ2DQ2DQ2EQ2IQ14Q3?Q2LQ2JQ14Q49O2O4Q2OO7O8O8O8Q2ZQ2]pB212GpB212HpB212IpB012JpB012Ki2h4__x3pB012hpB012LpB012MpB012Ni2i4__p4pB012ip-0p-0p-0p-0Q14Q14Q14Q1xQ19f3Q1WQ14f0f2O3O2Q19f4Q1WQ14f0Q1FO3O2O2Q19f6Q1:f3Q1LO2S4FO2Q19Q1:Q1@Q1<O1f3O2S4Gf8O2Q1=f3Q49O2pB1000pB1000pB1000pB112JpB112KpB112hpB112LpB112MpB112NpB112if0Q1:fKQ1DO2Q1:Q1FfJO2Q1:fJQ1FO2Q1=Q1FfJO2fJfKf3f4fEfFO:pB212OpB212PpB212QpB212RpB212SpB212dpB212TpB212UpB212VO4f2OKQ1VQ13Q13Q1VQ14Q14Q1VQ14Q14Q1VQ15Q15Q19Q1WQ2fQ11Q14O2S4Hg01<bS4IQ2wQ1TfVfUfTfSfRfQfPfOfNfMfLfKO<S4JfUfKfFQ3TQ14fNfFO3S4KfEO7g01>TS4LQ11Q14Q1TfVfUfTf3fRfQfPfOfNf2fLfKO<f1O4O3Q19Q19Q3uQ1:f1fEO2O2Q19Q10Q1WQ2fQ15Q14O2S4MQ1[Q1QQ1OQ2{fFf2O2O1f0O2fJfLfKfHfGQ3TQ14fOfGO3S4NfFfNO9Q1[f0fJfLf1fHfGQ1Ff2f3O9O3i2j1FpB112jQ17fUfTf3fRfOfNf0fIfHfGO:O2O2O2i2k2T'pB012kO2pB012`O2pB0120O2pB0121O2Q1VQ13Q13Q1VQ14Q14Q1VQ14Q14Q1VQ15Q15Q19Q1WQ4HQ4IQ2wQ1TfWfVfUfTfSfRfQfPfOfNfMfLO<fVfLfGQ4NfFO7Q4LQ11Q14Q1TfWfVfUf3fSfRfQfPfOf2fMfLO<f1O4O3Q19Q19Q3uQ1:f1fFO2O2Q19Q10Q1WQ4MQ1[Q1QQ1OQ2{fGf2O2O1f0O2fKfMfLfIfHQ3TQ14fPfHO3fGfOO9Q1[f0fKfMf1fIfHQ1Ff2f3O9O3pB112jQ17fVfUf3fSfPfOf0fJfIfHO:O2O2O2pB012kO2pB012`O2pB0120O2pB0121Q1VQ13Q13Q1VQ14Q14Q19Q1WQ11Q2fQ11Q14Q11Q2gQ2wQ4JfUfKfFQ4KfEO7Q2zf[f1fWfMQ2{fHQ1@Q1<O1O2f0O6n200112F00012012_12`Q1TfVfUfTf1fRfQfPfOfNf0fLfKO<O3Q19Q17fUfTf1fRfOfNQ1ZQ15Q14Q1[fWfIfKfJfGfFfGfFO1fEfMO9S4OO3fIfHfGO:Q1WQ14f0Q1]Q15Q14Q4OO3O3O2O2pB0120O2pB0121O2f0Q13Q1VQ14Q14Q1VQ14Q14Q1VQ15Q15Q19Q1WQ4HQ4IQ2wQ1TfYfXfWfVfUfTfSfRfQfPfOfNO<fXfNfIQ3TQ14fQfIO3fHO7Q4LQ11Q14Q1TfYfXfWf3fUfTfSfRfQf2fOfNO<f1O4O3Q19Q19Q3uQ1:f1fHO2O2Q19Q10Q1WQ4MQ1[Q1QQ1OQ2{fIf2O2O1f0O2fMfOfNfKfJQ42fIfQO9Q1[f0fMfOf1fKfJQ1Ff2f3O9O3pB112jQ17fXfWf3fUfRfQf0fLfKfJO:O2O2O2pB012kO2pB012`O2pB0120O2Q1VQ14Q14Q1VQ14Q14Q1VQ15Q15Q19Q1WQ4HQ4IQ2wQ1TfZfYfXfWfVfUfTfSfRfQfPfOO<S4PfYfOfJQ42fIO7Q4LQ11Q14Q1TfZfYfXf4fVfUfTfSfRf2fPfOO<f1O4O3Q19Q19Q3uQ1:f1fIO2O2Q19Q10Q1WQ4MQ1[Q1QQ1OQ2{fJf2O2O1f0O2fNfPfOfLfKQ43fJfRO9Q1[f0fNfPf1fLfKQ1Ff2f3O9O3pB112jQ17fYfXf4fVfSfRf0fMfLfKO:O2O2O2pB012kO2pB012`O2pB0120Q1VQ13Q13Q1VQ14Q14Q19Q1WQ11Q2fQ11Q14Q11Q2gQ2wQ4PfYfOfJQ42fIO7Q2zf_f1f[fQQ2{fLQ1@Q1<O1O2f0O6n200112F00012012_12`Q1TfZfYfXf1fVfUfTfSfRf0fPfOO<O3Q19Q17fYfXf1fVfSfRQ1ZQ15Q14Q1[f[fMfOfNfKfJfKfJO1fIfQO9S4QO3fMfLfKO:Q1WQ14f0Q1]Q15Q14Q4QO3O3O2O2pB0120O2pB0121O2f0Q14Q1VQ14Q14Q1VQ15Q15Q19Q1WQ4HQ4IQ2wQ1Tf\f[fZfYfXfWfVfUfTfSfRfQO<f[fQfLQ44fKO7Q4LQ11Q14Q1Tf\f[fZf6fXfWfVfUfTf2fRfQO<f1O4O3Q19Q19Q3uQ1:f1fKO2O2Q19Q10Q1WQ4MQ1[Q1QQ1OQ2{fLf2O2O1f0O2fPfRfQfNfMQ45fLfTO9Q1[f0fPfRf1fNfMQ1Ff2f3O9O3pB112jQ17f[fZf6fXfUfTf0fOfNfMO:O2O2O2pB012kO2pB012`O2Q1VQ14Q14Q1VQ15Q15Q19Q1WQ4HQ4IQ2wQ1Tf]f\f[fZfYfXfWfVfUfTfSfRO<f\fRfMQ45fLO7Q4LQ11Q14Q1Tf]f\f[f7fYfXfWfVfUf3fSfRO<f1O4O3Q19Q19Q3uQ1:f1fLO2O2Q19Q10Q1WQ4MQ1[Q1QQ1OQ2{fMf2O2O1f0O2fQfSfRfOfNQ3TQ14fVfNO3S4RfMfUO9Q1[f0fQfSf1fOfNQ1Ff2f4O9O3pB112jQ17f\f[f7fYfVfUf0fPfOfNO:O2O2O2pB012kO2pB012`Q1VQ13Q13Q1VQ14Q14Q19Q1WQ11Q2fQ11Q14Q11Q2gQ2wQ1Tf^f]f\f[fZfYfXfWfVfUfTfSO<f]fSfNQ4RfMO7Q2zfcf1f_fUQ2{fPQ1@Q1<O1O2f0O6n200112F00012012_12`Q1Tf^f]f\f1fZfYfXfWfVf0fTfSO<O3Q19Q17f]f\f1fZfWfVQ1ZQ15Q14Q1[f_fQfSfRfOfNfOfNO1fMfUO9S4SO3fQfPfOO:Q1WQ14f0Q1]Q15Q14Q4SO3O3O2O2pB0120O2pB0121O2f0Q14Q1VQ15Q15Q19Q1WQ4HQ4IQ2wQ1Tf_f^f]f\f[fZfYfXfWfVfUfTO<f^fTfOQ47fNO7Q4LQ11Q14Q1Tf_f^f]f9f[fZfYfXfWf5fUfTO<f1O4O3Q19Q19Q3uQ1:f1fNO2O2Q19Q10Q1WQ4MQ1[Q1QQ1OQ2{fOf2O2O1f0O2fSfUfTfQfPQ3TQ14fXfPO3S4TfOfWO9Q1[f0fSfUf1fQfPQ1Ff2f6O9O3pB112jQ17f^f]f9f[fXfWf0fRfQfPO:O2O2O2pB012kO2Q1VQ15Q15Q19Q1WQ4HQ4IQ2wQ1Tf`f_f^f]f\f[fZfYfXfWfVfUO<f_fUfPQ4TfOO7Q4LQ11Q14Q1Tf`f_f^f:f\f[fZfYfXf6fVfUO<f2O4O3Q19Q19Q1:Q1Ff2O2Q1:f2fOO2O2Q19Q10Q1WQ4MQ1[Q1QQ1OQ2{fPf3O2O1f0O2fTfVfUfRfQQ3TQ14fYfQO3fPfXO9Q1[f0fTfVf1fRfQQ1Ff3f7O9O3pB112jQ17f_f^f:f\fYfXf0fSfRfQO:O2O2O2pB012kQ1VQ13Q13Q1VQ14Q14Q19Q1WQ11Q2fQ11Q14Q11Q2gQ2wQ1Tfbfaf`f_f^f]f\f[fZfYfXfWO<S4UfafWfRQ3TQ14fZfRO3S4VfQO7Q2zfgf1fcfYQ2{fTQ1@Q1<O1O2f0O6n200112F00012012_12`Q1Tfbfaf`f1f^f]f\f[fZf0fXfWO<O3Q19Q17faf`f1f^f[fZQ1ZQ15Q14Q1[fcfUfWfVfSfRfSfRO1fQfYO9S4WO3fUfTfSO:Q1WQ14f0Q1]Q15Q14Q4WO3O3O2O2pB0120O2pB0121O2f0Q15Q19Q1WQ4HQ4IQ2wQ4UfafWfRQ4VfQO7Q4LQ11Q14Q1Tfbfaf`f<f^f]f\f[fZf8fXfWO<f4O4O3Q19Q19Q1GQ1:f4fQO2O2Q19Q10Q1WQ4MQ1[Q1QQ1OQ2{fRf5O2O1f0O2fVfXfWfTfSQ3TQ14f[fSO3S4XfRfZO9Q1[f0fVfXf1fTfSQ1Ff5f9O9O3pB112jQ17faf`f<f^f[fZf0fUfTfSO:O2O2O2Q19Q1WQ4HQ4IQ2wQ1Tfcfbfaf`f_f^f]f\f[fZfYfXO<fbfXfSQ4XfRO7Q4LQ11Q14Q1Tfcfbfaf=f_f^f]f\f[f9fYfXO<f5O4O3Q19Q19Q1:Q1Ff5O2Q1:f5fRO2O2Q19Q10Q1WQ4MQ1[Q1QQ1OQ2{fSf6O2O1f0O2fWfYfXfUfTQ3TQ14f\fTO3fSf[O9Q1[f0fWfYf2fUfTQ1Ff6f:O9O3pB112jQ17fbfaf=f_f\f[f1fVfUfTO:O2O2Q1VQ13Q13Q1VQ14Q14Q19Q1WQ11Q2fQ11Q14Q11Q2gQ2wQ1Tfffefdfcfbfaf`f_f^f]f\f[O<fef[fVQ3TQ14f^fVO3fUO7Q2zfkf1fgf]Q2{fXQ1@Q1<O1O2f0O6n200112F00012012_12`Q1Tfffefdf1fbfaf`f_f^f0f\f[O<O3Q19Q17fefdf1fbf_f^Q1ZQ15Q14Q1[fgfYf[fZfWfVfWfVO1fUf]O9S4YO3fYfXfWO:Q1WQ14f0Q1]Q15Q14Q4YO3O3O2O2pB0120O2pB0121O2f0Q1WQ4HQ4IQ2wQ1Tfefdfcfbfaf`f_f^f]f\f[fZO<fdfZfUQ3TQ14f]fUO3fTO7Q4LQ11Q14Q1Tfefdfcf?faf`f_f^f]f;f[fZO<f7O4O3Q19Q19Q1:Q1Ff8O2Q1:f8fUO2O2Q19Q10Q1WQ4MQ1[Q1QQ1OQ2{fVf9O2O1f0O2fZf\f[fXfWQ3TQ14f_fWO3fVf^O9Q1[f0fZf\f5fXfWQ1Ff9f=O9O3pB112jQ17fefdf@fbf_f^f4fYfXfWO:O2O2Q19Q19Q1:Q1Ff9O2Q1:f9fVO2O2Q19Q10Q1WQ4MQ1[Q1QQ1OQ2{fWf:O2O1f0O2f[f]f\fYfXQ3TQ14f`fXO3fWf_O9Q1[f0f[f]f6fYfXQ1Ff:f>O9O3pB112jQ17fffefAfcf`f_f5fZfYfXO:O2Q1VQ13Q13Q1VQ14Q14Q19Q1WQ11Q2fQ11Q14Q11Q2gQ2wQ1Tfjfifhfgfffefdfcfbfaf`f_O<fif_fZQ3TQ14fbfZO3fYO7Q2zfof1fkfaQ2{f\Q1@Q1<O1O2f0O6n200112F00012012_12`Q1Tfjfifhf1fffefdfcfbf0f`f_O<O3Q19Q17fifhf1fffcfbQ1ZQ15Q14Q1[fkf]f_f^f[fZf[fZO1fYfaO9S4ZO3f]f\f[O:Q1WQ14f0Q1]Q15Q14Q4ZO3O3O2O2pB0120O2pB0121O2f0Q19Q1:Q1Ff;O2S4[Q1:f;fXO2O2Q19Q10Q1WQ4MQ1[Q1QQ1OQ2{fZf=O2O1f0O2f^f`f_f\f[Q3TQ14fcf[O3fZfbO9Q1[f0f^f`f9f\f[Q1Ff=fAO9O3pB112jQ17fifhfDfffcfbf8f]f\f[O:O2Q19Q10Q1WQ4MQ1[Q1QQ1OQ2{f[f>O2O1f0O2f_faf`f]f\Q3TQ14fdf\O3f[fcO9Q1[f0f_faf:f]f\Q1Ff>fBO9O3pB112jQ17fjfifEfgfdfcf9f^f]f\O:Q1VQ13Q13Q1VQ14Q14Q19Q1WQ11Q2fQ11Q14Q11Q2gQ2wQ1TfnfmflfkfjfifhfgfffefdfcO<fmfcf^Q3TQ14fff^O3S4\f]O7Q2zfsf1fofeQ2{f`Q1@Q1<O1O2f0O6n200112F00012012_12`Q1Tfnfmflf1fjfifhfgfff0fdfcO<O3Q19Q17fmflf1fjfgffQ1ZQ15Q14Q1[fofafcfbf_f^f_f^O1f]feO9S4]O3faf`f_O:Q1WQ14f0Q1]Q15Q14Q4]O3O3O2O2pB0120O2pB0121O2f0Q10Q1WQ4MQ1[Q1QQ1OQ2{f]f@O2O1f0O2fafcfbf_f^Q4\f]feO9Q1[f0fafcf<f_f^Q1Ff@fDO9O3pB112jQ17fmflfHfjfgfff<faf`f_O:Q2bQ4HQ4LQ11Q14Q1TfofnfmfIfkfjfifhfgfEfefdO<S4^fAO4S4_Q4HQ1VQ13Q13Q1VQ14Q14Q19Q1WQ11Q2fQ11Q14Q11f2Q2zfwf1fsfiQ2{fdQ1@Q1<O1O2S4`f0O6n200112F00012012_12`Q1Tfrfqfpf1fnfmflfkfjf0fhfgO<O3Q19Q17fqfpf1fnfkfjQ1ZQ15Q14Q1[fsfefgfffcfbfcfbO1fafiO9S4aO3fefdfcO:Q1WQ14f0Q1]Q15Q14Q4aO3O3O2O2pB0120O2pB0121O2i2l1ppB012lQ3EQ4HQ4IQ2wQ1TfofnfmflfkfjfifhfgfffefdO<fnfdf_Q3TQ14fgf_O3f^O7S4bQ4HQ2fQ11Q14p-0f0Q1Sfqfgfuf1Q2{fbQ1@Q1<O1O2f0O6n200112F00012012_12`pB012lfNQ4_f9O6Q1SfnfdfrQ4^Q2{f_Q1@Q1<O1O2fAO6Q3EQ14Q3TQ14fhf`O3Q14Q1VQ13Q13Q1VQ14Q14Q19Q1WQ11Q2zfvQ1TfsfrfqfMfofnfmflfkfIfifhO<frfhQ2{fcQ1@Q1<O1O2fEO6Q1Tfsfrfqf1fofnfmflfkf0fifhO<O3S4cQ19Q17frfqf1foflfkQ1ZQ15Q14Q1[ftfffhfgfdfcf2fbfjO9S4dO3fffefdO:Q1WQ14f0Q1]Q15Q14Q4dO3O3O2O2pB0120O2pB0121O2pB012fQ48Q1WQ10Q1QQ1OQ2{f_fBO2S4eO1S4fQ24g01?4S4gQ4gfqQ4fO2S4hQ24Q1_O1O2S4iO1S4jO2S4kfqO3S4lQ1WQ14Q1bQ1cQ1FQ4eO2S4mQ1bQ1cQ1FQ2{Q1cQ1FQ2{Q1dfqO1Q4mO2O2S4nQ1@Q1<O1O2O2S4oQ1@Q1<O1O2S4pO2S4qQ1dfqO1O3Q1fQ10Q14Q1WQ10O1Q1dQ1WQ14O1Q10Q10g01?KQ1WQ14Q1df1O1Q1df0O1O3Q1WQ10f1f0O3g01?hf1f0O2O3pB012cpB012FQ4kQ4qQ1kQ10Q10Q10Q14Q14Q14Q1lQ1dQ1dQ1dQ1bQ1mQ4fQ4mQ1nQ14Q10Q14Q14Q1OQ14f0pB012FQ1dQ1hQ1oQ4eQ4eQ1pQ14Q4eO2O<S4rQ4jQ4pQ1nQ10Q10Q14Q14Q24Q1dQ1dQ3:Q3;Q4iQ4oQ1kQ10Q10Q10Q14Q14Q14g01@KS4sQ1dQ1dQ1dQ14Q14Q1cQ1FQ2{f1f0O2O2i2m1mpB012mi2n1npB012nS4tg01@kS4uQ4hQ4nQ1kQ10Q10Q10Q14Q14Q14Q4sQ1dQ1dQ1dQ4tQ4ufqQ1dfqO1Q1pQ14Q1dfqO1O2S4vQ4fQ4mQ4rOBQ24Q1_O1Q1@Q1<O1Q1pQ14Q1@Q1<O1O2S4wOBO<OBfqQ1dfqO1Q4vO<Q1`Q1PQ1QQ1Of_O1Q1Of`O1O2S4xfqO2Q1=Q1bQ1cQ1Ff_O2Q1cQ1Ff`O2O2Q1dfqO1O2S4yQ1fQ10Q14Q1PQ1dQ1=Q1gQ4xQ1bQ1hf_O1S4zQ1hf`O1S4{O2Q1kQ10Q10Q10Q14Q14Q14Q1lQ1dQ1dQ1dQ1bQ1mQ1Of_O1Q4zQ1nQ14Q10Q14Q14Q1OQ14f0pB012FQ1dQ1hQ1of_f_Q1pQ14f_O2O<Q1Of`O1Q4{Q1nQ14Q10Q14Q14Q1OQ14f0pB012FQ1dQ1hQ1of`f`Q1pQ14f`O2O<OBfqQ1dfqO1Q4vO<fXO4S4|Q4yQ1`Q1NQ1OfaO1Q24ftO1O2Q1:Q1cQ1FfaO2Q1bQ1dftO1Q1@Q1<O1O2O2S4}Q1fQ10Q14Q1NQ1dQ1:Q1sQ1OfaO1Q1hfaO1Q1nQ14Q10Q14Q14Q1OQ14f0pB012FQ1dQ1hQ1ofafaQ1pQ14faO2O<Q24ftO1Q3:Q1dftO1O1Q1nQ10Q10Q14Q14Q24Q1dQ1dQ3:Q3;ftQ1dftO1Q1pQ14Q1dftO1O2O<O<fZO4S4~Q4}Q1vfuO1Q1:Q1FQ1dfuO1O2S50Q1vftO1Q1:Q1FQ1dftO1O2S51Q1wQ1FQ2{fcfFO2S52O2Q1xQ19Q1=Q1FQ52O2Q1WQ14Q1cQ1FQ52O2S53Q52O3O2Q19Q1:Q52Q1FO2Q1WQ14Q53Q1FO3O2O2Q1cQ1FQ2{fdfGO2S54O2S55Q14Q1wQ1FQ2{Q1dfwO1f0O2S56O2Q1xQ19Q1=Q1FQ56O2Q1WQ14Q1cQ1FQ56O2S57Q56O3O2Q19Q1:Q56Q1FO2Q1WQ14Q57Q1FO3O2O2Q1cQ1FQ2{Q1dfxO1f1O2O2Q14Q1wQ1FQ2{f0Q1@Q1<O1O2S58O2S59Q1xQ19Q1=Q1FQ58O2Q1WQ14Q1cQ1FQ58O2S5:Q58O3O2Q19Q1:Q58Q1FO2Q1WQ14Q5:Q1FO3O2O2S5;Q1cQ1FQ2{f1Q1@Q1<O1O2O2S5<Q14Q1wQ1FfjO2S5=Q1xQ19Q1=Q1FfjO2Q1WQ14Q1cQ1FfjO2S5>fjO3O2Q19Q1:fjQ1FO2Q1WQ14Q5>Q1FO3O2O2S5?Q1cQ1FfkO2S5@Q14Q1wQ1FfkO2S5AQ1xQ19Q1=Q1FfkO2Q1WQ14Q5@fkO3O2Q19Q1:fkQ1FO2Q1WQ14Q5@Q1FO3O2O2S5BQ1cQ1FflO2S5CQ14p-0p-0p-0p-0p-0Q14Q14Q14Q14Q14Q14Q14Q14Q14Q1{Q1|Q1}Q1~Q14Q20Q14Q2lO2S5DQ1~Q14Q20Q14Q2jO2S5EQ21O3S5FO3Q28O2S5GQ1{Q1|Q1}Q1~Q14Q22Q14Q23Q5DO3S5HQ1~Q14Q22Q14Q23Q5EO3S5IQ21O3O3S5JQ28O2S5KQ1{Q1|Q5KQ1{Q1|Q5GQ1{Q1|Q1}Q1~Q14Q22Q14Q23Q20Q14Q2pO2S5LO3S5MQ1~Q14Q27Q1~Q14Q22Q14Q23Q20Q14Q2nO2S5NO3S5OQ1~Q14Q5DQ1~Q14Q20Q14Q2iO2S5PQ1~Q14Q4:Q21O3S5QO3S5RO3O3O3O3Q28O2S5SQ1{Q1|Q1}Q1~Q14Q20Q14Q2mO2S5TQ5JO3Q28O2S5UQ1{Q1|Q5UQ1{Q1|Q1}Q1~Q14Q5DQ1~Q14Q20Q14Q2kO2S5VQ21O3S5WO3Q28O2S5XQ1{Q1|Q1}Q1~Q14Q20Q14Q2qO2S5YQ1~Q14Q5MQ1~Q14Q27Q1~Q14Q5OQ1~Q14Q5VQ1~Q14Q5PQ1~Q14Q4:Q26O3O3O3O3O3O3S5ZO3Q28O2S5[Q1{Q1|Q5[Q1{Q1|Q1}Q1~Q14Q5HQ5WO3Q28O2S5\Q1{Q1|Q5SQ1{Q1|Q1}Q1~Q14Q5YQ1~Q14Q5MQ1~Q14Q27Q1~Q14Q5OQ1~Q14Q5VQ1~Q14Q5PQ4:O3O3O3O3O3O3Q28O2Q1{Q1|Q5\Q1{Q1|Q5\Q1{Q1|Q1}Q5ZQ28O2Q1{Q1|Q5XQ1{Q1|Q5UQ1{Q1|Q5UQ1{Q1|Q5XQ1{Q1|Q5GQ1{Q1|Q5KQ1{Q1|Q5KQ1{Q1|Q5GQ29Q1|O1O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3Q2:Q1|O1Q2;Q14Q2;Q14Q2<Q14O1f2Q2;Q14Q2=Q14f7O2S5]f4Q2<Q14O1O4O4f1Q2;Q14Q2;Q14Q2=Q14f6O2S5^f9Q2=Q14f9O2S5_O4f3Q2;Q14Q2=Q14f8O2S5`f5Q2<Q14O1O4O4O4Q2@Q14O1Q2AQ2BQ14O1Q2CQ2DQ2DQ2EQ2FQ2BQ14O1Q2CQ2DQ2DQ2EQ2GQ2BQ14O1Q2CQ2DQ2DQ2EQ2HQ2BQ14O1Q2CQ2DQ2DQ2EQ2IQ14Q2KQ2LQ2MQ14Q1BO2S5aO4Q2OO7Q2HQ2BQ14O1Q2CQ2DQ2DQ2EQ2IQ14Q2MQ14Q1HQ4?O1O2S5bQ2RQ5aO4Q2OO7O7Q2GQ2BQ14O1Q2CQ2DQ2DQ2EQ2HQ2BQ14O1Q2CQ2DQ2DQ2EQ2IQ14Q5aQ2SQ2KO4Q2OO7Q2HQ2BQ14O1Q2CQ2DQ2DQ2EQ2IQ14Q5bQ2RQ2KO4Q2OO7O7O7S5cQ2UQ2DO1Q2AQ2BQ14O1Q2CQ2DQ2DQ2EQ2FQ2BQ14O1Q2CQ2DQ2DQ2EQ2GQ2BQ14O1Q2CQ2DQ2DQ2EQ2HQ2BQ14O1Q2CQ2DQ2DQ2EQ2IQ14Q2KQ2LQ2QO4Q2OO7Q2HQ2BQ14O1Q2CQ2DQ2DQ2EQ2IQ14Q2MQ14Q1AQ4?O1O2S5dQ2RQ2QO4Q2OO7S5eO7Q2GQ2BQ14O1Q2CQ2DQ2DQ2EQ2VQ2TQ2BQ14O1Q2CQ2DQ2DQ2Ef;O6O7O7Q2UQ2DO1Q2AQ2BQ14O1Q2CQ2DQ2DQ2EQ2FQ2BQ14O1Q2CQ2DQ2DQ2EQ2GQ2BQ14O1Q2CQ2DQ2DQ2EQ2HQ2BQ14O1Q2CQ2DQ2DQ2EQ2IQ14Q2KQ2Lg01ARS5fQ14Q2MQ14Q1AQ2PO1O2S5gQ2WO3S5hO4Q2OO7Q2HQ2BQ14O1Q2CQ2DQ2DQ2EQ2IQ14Q2MQ14Q1HQ1<O1O2S5iQ2RQ5hO4Q2OO7O7Q2GQ2BQ14O1Q2CQ2DQ2DQ2EQ2HQ2BQ14O1Q2CQ2DQ2DQ2EQ2IQ14Q5hQ2SQ2KO4Q2OO7Q2HQ2BQ14O1Q2CQ2DQ2DQ2EQ2IQ14Q5iQ2RQ2KO4Q2OO7O7O7Q2UQ2DO1Q2AQ2BQ14O1Q2CQ2DQ2DQ2EQ2FQ2BQ14O1Q2CQ2DQ2DQ2EQ2GQ2BQ14O1Q2CQ2DQ2DQ2EQ2HQ2BQ14O1Q2CQ2DQ2DQ2EQ2IQ14Q2KQ2LQ5fQ14Q2NQ3?O3S5jO4Q2OO7Q2HQ2BQ14O1Q2CQ2DQ2DQ2EQ2IQ14Q5gQ2RQ5jO4Q2OO7O7Q2GQ2BQ14O1Q2CQ2DQ2DQ2EQ2HQ2BQ14O1Q2CQ2DQ2DQ2EQ2IQ14Q5jQ2SQ2KO4Q2OO7Q2HQ2BQ14O1Q2CQ2DQ2DQ2EQ2IQ14Q5gQ2RQ2KO4Q2OO7O7O7Q2UQ2DO1Q2AQ2BQ14O1Q2CQ2DQ2DQ2EQ2FQ2BQ14O1Q2CQ2DQ2DQ2EQ2GQ2BQ14O1Q2CQ2DQ2DQ2EQ2TQ2BQ14O1Q2CQ2DQ2DQ2Ef<O6Q2HQ2BQ14O1Q2CQ2DQ2DQ2EQ2IQ14Q3?Q2RQ5fQ14Q5aQ2MQ14Q1AQ1IO1O2S5kO3S5lO4Q2OO7O7Q2GQ2BQ14O1Q2CQ2DQ2DQ2EQ2TQ2BQ14O1Q2CQ2DQ2DQ2Ef=O6S5mQ3CO7O7Q2UQ2DO1Q2AQ2BQ14O1Q2CQ2DQ2DQ2EQ2HQ2BQ14O1Q2CQ2DQ2DQ2EQ2IQ14g01B5S5nQ14Q5bQ5dO3S5oQ2LQ2NO4Q2OO7Q2UQ2DO1Q2AQ2BQ14O1Q2CQ2DQ2DQ2EQ2GQ2BQ14O1Q2CQ2DQ2DQ2EQ2HQ2BQ14O1Q2CQ2DQ2DQ2EQ2IQ14Q2KQ2SQ5kO4Q2OO7S5pQ2TQ2BQ14O1Q2CQ2DQ2DQ2Ef>O6S5qO7Q2UQ2DO1Q2AQ2BQ14O1Q2CQ2DQ2DQ2EQ2GQ2BQ14O1Q2CQ2DQ2DQ2EQ2HQ2BQ14O1Q2CQ2DQ2DQ2EQ2IQ14Q2WQ2SQ2QO4Q2OO7S5rQ2TQ2BQ14O1Q2CQ2DQ2DQ2Ef?O6S5sO7Q2UQ2DO1Q2HQ2BQ14O1Q2CQ2DQ2DQ2EQ2IQ14Q5nQ14Q3?Q5nQ14Q5iQ2WO3S5tO3Q2RQ2NO4Q2OO7O8O8O8O8O8O8O8O8Q2ZQ2]pB212GpB212HpB212IpB012JpB012KpB012hi2o4__x4pB012oi2p4__x5pB012pi2q4__x6pB012qi2r4__x7pB012ri2s4__x8pB012si2t4__x9pB012tpB012LpB012MpB012NpB012ii2u4__p5pB012up-0p-0p-0p-0p-0Q14Q14Q14Q14Q14Q14Q14Q14Q14Q1xQ19Q1=Q1Ff4O2S5uQ1WQ14f6f4O3O2Q19Q1:f4Q1FO2S5vQ1WQ14f6Q1FO3O2O2S5wQ1xQ19Q5uQ1WQ14f8f4O3S5xO2Q19Q5vf:O2O2Q1xQ19Q1=Q1FQ2{f:Q1@Q1<O1O2S5yO2Q1WQ14f3Q5yO3O2Q19Q1:Q5yQ1FO2Q2aO2O2Q1xQ19Q1=Q1FQ2{f5f3O2S5zO2Q1WQ14f;Q5zO3O2Q19Q1:Q5zQ1FO2Q1WQ14f;Q1FO3O2O2Q1xQ19f>Q1WQ14f4Q2{f8f9O2O3O2Q19f?Q1WQ14f4Q1FO3O2O2Q1=Q1bf;f<O2S5{f7O2Q19Q4[fBO2Q19Q1:Q1@Q1<O1f:O2fDO2Q1WQ14Q1bf8Q1bf9Q1@Q1<O1O2O2f:O3pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB112JpB112KpB112hpB112opB112ppB112qpB112rpB112spB112tpB112LpB112MpB112NpB112ipB112uf0Q1:foQ1DO2Q1:fQfnO2Q1:Q2{fnfQO2S5|Q1FO2Q1=Q1FQ5|O2Q2af7f3f1fQfnfoQ1dp+01AO1f5f9f2f4f6f8f:f>fEfjOFpB212Oi2v2z9pB212vi2w2H9pB212wi2x2z8pB212xi2y2H8pB212yi2z2z7pB212zi2{2H7pB212{i2|2z6pB212|i2}2H6pB212}i2~2z5pB212~i302H5pB2130pB212dpB212TpB212UpB212VO4Q4lQ3EQ10Q1QQ1OQ2{f`fCO2O1S5}Q24Q4gQ4gfrQ5}O2Q24Q1_O1O2O1S5~O2S60Q10Q1VQ13Q13Q1VQ14Q14Q19Q1WQ11Q2zfwQ1TftfsfrfNfpfofnfmflfJfjfiO<fsfiQ4`fFO6Q1Tftfsfrf1fpfofnfmflf0fjfiO<O3S61Q19Q17fsfrf1fpfmflQ1ZQ15Q14Q1[f2fgfifhfefdQ3TQ14flfdO3fcfkO9S62O3fgfffeO:Q1WQ14f0Q1]Q15Q14Q62O3O3O2O2pB0120O2pB0121O2pB012DQ2bQ4MQ1[Q5~fdfff?fbfaQ1FfCfGO9Q4MQ1VQ13Q13Q1VQ14Q14Q19Q61Q19Q17fsfrf1fpfmflQ1ZQ15Q14f2O3fgfffeO:Q1WQ14f0Q1]Q15Q14f2O3O3O2O2pB0120O2pB0121O2pB012lQ2bQ2[Q2\Q2[Q1VQ13Q13Q1VQ14Q14Q19Q61Q19Q17fsfrf1fpfmflQ1ZQ15Q14Q2[Q4Mf2Q2[Q4Mg01BXS63fdQ1@Q1<O1O2Q4LQ15Q14fBfJO4Q1[Q4gQ4gfuQ1OQ52O1O2Q24Q1_O1O2S64fgfifBfeQ4`feQ4`O1fFfJO9n0100000020000Q2[Q4Mg01C5fifgQ2{fFQ1@Q1<O1O2S65O1S66O2Q1[Q64fgfifBfefdQ1FQ65fJO9Q2[Q4MQ2dg01CRfBQ66O2S67fdO2Q1[Q64fgfifBfefdQ2{Q1FQ1@Q1<O1O2S68Q65fJO9Q1[Q64fgfig01E1fBQ66fdO3fefdQ68Q65g01FSQ1bfJg01H0Q2{fdQ67O2g01HMfBQ66O2O2O2O1O9n0100000020001n0100000020001n0100000020001S69O3fgfffeO:Q1WQ14f0Q1]Q15Q14Q69O3O3O2O2pB0120O2pB0121O2pB012bg01ImfaQ1@Q1<O1O2g01JOS6:Q1:faQ1@Q1<O1O2Q1=Q1@Q1<O1faO2Q63faQ1@Q1<O1O2O3Q63fbQ1@Q1<O1O2Q2[Q6:Q1:fcQ1@Q1<O1O2Q1=Q1@Q1<O1fcO2Q1VQ13Q13Q1VQ14Q14Q19Q1WQ11Q2zfzQ1TfwfvfufQfsfrfqfpfofMfmflO<S6;fvflQ2{fgQ1@Q1<O1O2S6<fIO6Q1Tfwfvfuf1fsfrfqfpfof0fmflO<S6=O3Q19Q17fvfuf1fsfpfoQ1ZQ15Q14Q2[Q4Mf3Q4LQ15Q14fEfMO4Q1[Q4gQ4gfxQ1OQ2{fffIO2O1O2Q24Q1_O1O2fjflfEfhQ6<fhQ6<O1fIfMO9S6>n0100000020000S6?O3fjfifhO:Q1WQ14f0Q1]Q15Q14Q6?O3O3O2O2pB0120O2pB0121O2f1Q1:fdQ1@Q1<O1O2Q1`Q1PQ1QQ1OfdO1Q1OfeO1O2S6@fvO2Q1=Q1bQ1cQ1FfdO2S6AQ1cQ1FfeO2S6BO2Q1dfvO1O2S6CQ1fQ10Q14Q1PQ1dQ1=Q1gQ6@Q1bQ1hfdO1S6DQ1hfeO1S6EO2Q1kQ10Q10Q10Q14Q14Q14Q1lQ1dQ1dQ1dQ1bQ1mQ1OfdO1Q6DQ1nQ14Q10Q14Q14Q1OQ14f0pB012FQ1dQ1hQ1ofdfdQ1pQ14fdO2O<Q1OfeO1Q6EQ1nQ14Q10Q14Q14Q1OQ14f0pB012FQ1dQ1hQ1ofefeQ1pQ14feO2O<OBfvQ1dfvO1Q1pQ14Q1dfvO1O2S6FO<f]O4S6GQ6CQ1`Q1NQ1OffO1Q24fyO1O2Q1:Q1cQ1FffO2S6HQ1bQ1dfyO1Q1@Q1<O1O2O2S6IQ1fQ10Q14Q1NQ1dQ1:Q1sQ1OffO1Q1hffO1Q1nQ14Q10Q14Q14Q1OQ14f0pB012FQ1dQ1hQ1offffQ1pQ14ffO2O<Q24fyO1Q3:Q1dfyO1O1Q1nQ10Q10Q14Q14Q24Q1dQ1dQ3:Q3;fyQ1dfyO1Q1pQ14Q1dfyO1O2O<O<f_O4S6JQ6IQ1vfzO1Q1:Q1FQ1dfzO1O2S6KQ1vfyO1Q1:Q1FQ1dfyO1O2S6LQ1wQ1FfiO2S6MQ1xQ19Q1=Q1FfiO2Q1WQ14Q1cQ1FfiO2S6NfiO3O2Q19Q1:fiQ1FO2Q1WQ14Q6NQ1FO3O2O2S6OQ5>Q14Q5=Q5?Q5@Q14p-0Q14Q29Q1|O1Q2:Q1|O1Q2?Q2@Q14O1Q2AQ2BQ14O1Q2CQ2DQ2DQ2EQ2HQ2BQ14O1Q2CQ2DQ2DQ2EQ2IQ14Q3?Q2SQ2WO4Q2OO7Q2UQ2DO1Q2AQ2BQ14O1Q2CQ2DQ2DQ2EQ3BQ2UQ2DO1Q2HQ2BQ14O1Q2CQ2DQ2DQ2EQ2IQ14Q3?Q2RQ2WO4Q2OO7O8O8Q2ZQ2]pB212GpB212HpB212IpB012JpB012Lp-0Q14Q1:f0Q1@Q1<O1O2Q19Q1:Q1@Q1<O1f1O2f2O2Q1WQ14f2Q1@Q1<O1O3pB1000pB1000pB112JpB112Lf0Q1:fnQ1DO2S6Pfnf9fiO4pB212OpB212|pB212}pB212~pB2130pB212dpB212TpB212UpB212VQ1WQ14feQ1@Q1<O1O3Q2bQ14Q1@Q1<O1Q14Q3tQ1NQ1Of1O1Q24f{O1O2Q1PQ1QQ1OfhO1Q1Of2O1O2fzO2Q3JfyfoQ2wQ1TfzfyfxfwfvfuftfsfrfqfpfoO<f3Q3TQ14frf3O3fiO7Q1Sfzfpf~Q1Tf{fzfyfUfwfvfuftfsfQfqfpO<S6QQ2{f4Q1@Q1<O1O2fMO6Q1:Q1FQ3TQ14ftf5O3O2Q1WQ4HQ4IQ2wQ1Tf}f|f{fzfyfxfwfvfuftfsfrO<f|frf6Q3TQ14fuf6O3flO7Q4LQ11Q14Q1Tf}f|f{fWfyfxfwfvfufSfsfrO<S6RfOO4O3Q10Q1WQ4MQ1[Q1QQ1OQ5|O1f0O2frftfsfpf8Q3TQ14fwf8O3fnfvO9Q1[f0frftfMfpf8Q1FfQfUO9O3pB112jQ1:f8Q1@Q1<O1O2Q1VQ13Q13Q1VQ14Q14Q19Q1WQ11Q2zp+01FQ1Tp+01Cp+01Bp+01Af\f~f}f|f{fzfXfxfwO<p+01BfwQ2|fTO6Q1Tp+01Cp+01Bp+01Af1f~f}f|f{fzf0fxfwO<S6SO3Q19Q17p+01Bp+01Af1f~f{fzQ1ZQ15Q14Q4LQ15Q14fPfXO4S6TO3fuftfsO:Q1WQ14f0Q1]Q15Q14Q6TO3O3O2S6UO2pB0120O2pB0121O2i312C1pB1131i322E3pB1132i332E1pB1133i342HnpB1134pB112Wi352HipB1135pB112XpB112YpB112[pB0123Q19Q1:Q1@Q1<O1Q1@Q1<O1O2S6VQ1:Q1@Q1<O1Q1DO2O2Q1NQ1OQ1@Q1<O1O1S6WQ24fzO1O2Q1PQ1QQ1OfgO1Q6WO2fyO2Q3JfxfnQ2wQ1TfyfxfwfvfuftfsfrfqfpfofnO<Q1@Q1<O1Q3TQ14fqQ1@Q1<O1O3fhO7Q1Sfyfof}Q1TfzfyfxfTfvfuftfsfrfPfpfoO<S6XQ2{Q1@Q1<O1Q1@Q1<O1O2fLO6Q1:Q1FQ3TQ14fsQ1@Q1<O1O3O2Q1WQ4HQ4IQ2wQ1Tf|f{fzfyfxfwfvfuftfsfrfqO<f{fqQ1@Q1<O1Q3TQ14ftQ1@Q1<O1O3fkO7Q4LQ11Q14Q1Tf|f{fzfVfxfwfvfuftfRfrfqO<fNO4O3Q10Q1WQ4MQ1[Q1QQ1OQ2{fmfPO2O1S6Yf0O2fqfsfrfoQ1@Q1<O1Q3TQ14fvQ1@Q1<O1O3fmfuO9Q1[f0fqfsfLfoQ1@Q1<O1Q1FfPfTO9O3pB112jQ6VQ2bQ11Q1Tp+01@f~f}fYf{fzfyfxfwfUfuftO<S6ZQ11Q1VQ13Q13Q1VQ14Q14Q19Q1WQ11f2Q6SO3Q6UO2pB0120O2pB0121O2pB012ag01K3S6[Q13Q13Q1VQ14Q14Q19Q1WQ11Q1Tp+01Bp+01Ap+01@f[f}f|f{fzfyfWfwfvO<S6\Q1Tp+01Bp+01Ap+01@f1f}f|f{fzfyf0fwfvO<S6]O3S6^Q19Q17p+01Ap+01@f1f}fzfyfOftfsfrO:Q1WQ14f0fWO3O2O2pB0120O2pB0121fYQ6[Q14Q14Q19Q1WQ11Q1Tp+01Ap+01@f~fZf|f{fzfyfxfVfvfuO<S6_Q1Tp+01Ap+01@f~fZf|f{fzfyfxf0fvfuO<O3Q19Q17p+01@f~fZf|fyfxfNfsfrfqO:Q1WQ14f0fVO3O2O2pB0120fUg01KMS6`Q1WQ11Q6ZQ6ZO3Q19Q17f~f}fYf{fxfwfMfrfqfpO:S6aQ1WQ14fUfUO3S6bO2Q1pQ11Q6ZO2Q6`Q6aQ6bf@Q1pQ14fUO2O4O4O4O4Q1VQ13Q13Q1VQ14Q14Q19Q6^Q19Q17p+01Ap+01@f1f}fzfyQ1ZQ15Q14Q4LQ15Q14fOfWO4S6cO3ftfsfrO:Q1WQ14f0Q1]Q15Q14Q6cO3O3O2O2pB0120O2pB0121O2eQ2zp+01CQ6Zf~ftQ1FfQO6g01Khf~ftp+01CQ6ZfQO5O6pB0131pB0132pB0133pB0134pB012WpB0135pB012XpB012YpB012[fff0faf_f^fVf6fTf@f8f1O?pB212epB0131f0O1Q1=Q1@Q1<O1fdO2fwQ4gQ4gfvQ1OQ54O1S6dO2S6eQ24Q1_O1O2S6ffuftfsfOfqfpfofnfmfKfkfjfCfhfgffQ2{feQ1@Q1<O1O2S6gfGf6fbfaQ6GQ6CQ6JQ6IQ1vfzO1Q6KQ1vfyO1Q6LQ6MQ6OQ5>Q14Q5=Q5?Q5@Q14p-0Q14Q29Q1|O1Q2:Q1|O1Q2?Q2@Q14O1Q2AQ2BQ14O1Q2CQ2DQ2DQ2EQ2HQ2BQ14O1Q2CQ2DQ2DQ2EQ2IQ14Q2WQ2LQ3?O4Q2OO7Q2UQ2DO1Q2AQ2BQ14O1Q2CQ2DQ2DQ2EQ2GQ2BQ14O1Q2CQ2DQ2DQ2EQ3AQ3oO7Q2UQ2DO1Q2GQ2BQ14O1Q2CQ2DQ2DQ2EQ2HQ2BQ14O1Q2CQ2DQ2DQ2EQ2IQ14Q2WQ2SQ5fQ14Q3?Q2WO3S6hO4Q2OO7Q2HQ2BQ14O1Q2CQ2DQ2DQ2EQ2IQ14Q6hQ2SQ3nO4Q2OO7O7O8O8Q2ZQ2]pB212GpB212HpB212IpB012JpB012Lp-0Q14Q1=Q1@Q1<O1f0O2Q19f2Q1:f1Q1DO2O2Q19Q1:Q1@Q1<O1Q2{f2Q1@Q1<O1O2S6iO2Q1:Q6iQ1DO2O2pB1000pB1000pB112JpB112Lf0Q1:Q1@Q1<O1fnO2fnf9fiO4pB212OpB212|pB212}pB212~pB2130pB212dpB212TpB212UpB212VQ6GQ6CQ6JQ6IQ1vfzO1Q6KQ1vfyO1Q6LQ6MQ6OQ5>Q14Q5=Q5?Q5@Q14p-0p-0Q14Q14Q14Q4<Q2:Q1|O1Q4>Q2@Q14O1Q2AQ2BQ14O1Q2CQ2DQ2DQ2EQ2GQ2BQ14O1Q2CQ2DQ2DQ2EQ3pQ2HQ2BQ14O1Q2CQ2DQ2DQ2EQ2IQ14Q3?Q2SQ4@O4Q2OO7O7Q2UQ2DO1Q2AQ2BQ14O1Q2CQ2DQ2DQ2EQ2GQ2BQ14O1Q2CQ2DQ2DQ2EQ2XQ4CO7Q2UQ2DO1Q2AQ2BQ14O1Q2CQ2DQ2DQ2EQ2GQ2BQ14O1Q2CQ2DQ2DQ2EQ4DQ2YO7Q2UQ2DO1Q2GQ2BQ14O1Q2CQ2DQ2DQ2EQ3pQ2HQ2BQ14O1Q2CQ2DQ2DQ2EQ2IQ14Q3?Q2SQ4BO4Q2OO7O7O8O8O8Q2ZQ2]pB212GpB212HpB212IpB012JpB012KpB012hpB012LpB012Mp-0p-0Q14Q14Q14Q19Q46Q1:f0f2O2O2Q19f4Q4FO2Q19Q4Gf6O2Q19Q1:Q1Ff3O2Q4FO2pB1000pB1000pB1000pB112JpB112KpB112hpB112LpB112Mf0Q6PQ1:Q1FfmO2fmfnfPfDfhfiO8pB212OpB212|pB212}pB212~pB2130pB212dpB212TpB212UpB212VQ48Q1NQ1OQ6gO1S6jfxO2Q1:Q1cQ1FQ6gO2S6kQ1dfxO1O2Q1fQ10Q14Q1NQ1dQ1:Q1sQ6jQ6kQ1nQ14Q10Q14Q14Q1OQ14f0pB012FQ1dQ1hQ1oQ6gQ6gQ1pQ14Q6gO2O<S6lfxQ1dfxO1Q1pQ14Q1dfxO1O2O<Q6GQ6CQ6JQ6IQ1vfzO1Q6KQ1vfyO1Q6LQ1wQ1FQ2{fiQ1@Q1<O1O2S6mO2Q1xQ19Q1=Q1FQ6mO2Q1WQ14Q1cQ1FQ6mO2S6nQ6mO3O2Q19Q1:Q6mQ1FO2Q1WQ14Q6nQ1FO3O2O2Q1cQ1FQ2{fjQ1@Q1<O1O2S6oO2Q14Q5AQ5BQ5CQ14Q1wQ1FflO2Q1xQ19Q1=Q1FflO2Q1WQ14Q5CflO3O2Q19Q1:flQ1FO2Q1WQ14Q5CQ1FO3O2O2Q1cQ1FfmO2Q14p-0p-0p-0p-0p-0Q14Q14Q14Q14Q1{Q1|Q1}Q1~Q14Q5IQ5RO3Q28O2Q29Q1|O1O3Q2:Q1|O1Q2;Q14Q2;Q14Q2<Q14O1f2Q2;Q14Q2=Q14f4O2f4Q2<Q14O1O4O4f1Q2;Q14Q4=f4Q2<Q14O1O4O4Q2@Q14O1Q2AQ2BQ14O1Q2CQ2DQ2DQ2EQ2FQ2BQ14O1Q2CQ2DQ2DQ2EQ2GQ2BQ14O1Q2CQ2DQ2DQ2EQ2YQ2HQ2BQ14O1Q2CQ2DQ2DQ2EQ2IQ14Q5bQ2RQ4@O4Q2OO7O7Q2GQ2BQ14O1Q2CQ2DQ2DQ2EQ2HQ2BQ14O1Q2CQ2DQ2DQ2EQ2IQ14Q4@Q2SQ2KO4Q2OO7Q4AO7O7Q2UQ2DO1Q2AQ2BQ14O1Q2CQ2DQ2DQ2EQ2FQ2BQ14O1Q2CQ2DQ2DQ2EQ2GQ2BQ14O1Q2CQ2DQ2DQ2EQ4EQ2HQ2BQ14O1Q2CQ2DQ2DQ2EQ2IQ14Q3?Q2RQ5fQ14Q4@Q2WO3S6pO4Q2OO7O7Q2GQ2BQ14O1Q2CQ2DQ2DQ2EQ2HQ2BQ14O1Q2CQ2DQ2DQ2EQ2IQ14Q6pQ2SQ2KO4Q2OO7Q2TQ2BQ14O1Q2CQ2DQ2DQ2Ef9O6O7O7Q2UQ2DO1Q2AQ2BQ14O1Q2CQ2DQ2DQ2EQ2HQ2BQ14O1Q2CQ2DQ2DQ2EQ2IQ14Q5bQ2SQ5tO4Q2OO7Q2UQ2DO1Q2AQ2BQ14O1Q2CQ2DQ2DQ2EQ2HQ2BQ14O1Q2CQ2DQ2DQ2EQ2IQ14Q2WQ2LQ4@O4Q2OO7Q2UQ2DO1Q2AQ2BQ14O1Q2CQ2DQ2DQ2EQ2GQ2BQ14O1Q2CQ2DQ2DQ2EQ2HQ2BQ14O1Q2CQ2DQ2DQ2EQ2IQ14Q2WQ2SQ4@O4Q2OO7Q2TQ2BQ14O1Q2CQ2DQ2DQ2Ef:O6O7Q2UQ2DO1Q2HQ2BQ14O1Q2CQ2DQ2DQ2EQ2IQ14Q3?Q2SQ5iO4Q2OO7O8O8O8O8O8Q2ZQ2]pB212GpB212HpB212IpB012JpB012KpB012hpB012opB012LpB012MpB012NpB012ipB012up-0p-0p-0p-0p-0Q14Q14Q14Q14Q1xQ19f4Q1WQ14f3f2O3O2Q19Q2_f5O2O2Q1xQ19f7Q1WQ14f1Q2{f3Q1@Q1<O1O2S6qO3O2Q19Q1:Q6qQ1FO2f8O2O2Q1:f5Q1bf3Q1@Q1<O1O2O2Q1=Q1@Q1<O1f5O2Q19Q1:Q1@Q1<O1f6O2f<O2Q1:f5f6O2pB1000pB1000pB1000pB1000pB1000pB112JpB112KpB112hpB112opB112LpB112MpB112NpB112ipB112uf0Q1:fpQ1DO2Q1WQ14f5Q1FO3Q1=Q1FQ2{fpQ1@Q1<O1O2S6rO2Q2aQ1=Q1FfpO2f3fpQ1dp+01DO1f5f4f6f9f;fkO>pB212OpB212zpB212{pB212|pB212}pB212~pB2130pB212dpB212TpB212UpB212VO4Q48Q1PQ1QQ1OfGO1Q6jO2S6sQ6fO2Q1=Q1bQ3mQ6kO2S6tQ1cQ1FQ2{Q1cQ1FQ2{Q1dfvO1Q55O2O2S6uQ1@Q1<O1O2O2S6vO2Q1fQ10Q14Q1PQ1dQ1=Q1gQ6sQ6tQ1kQ10Q10Q10Q14Q14Q14Q1lQ1dQ1dQ1dQ1bQ1mQ1OfGO1Q3mQ1nQ14Q10Q14Q14Q1OQ14f0pB012FQ1dQ1hQ1ofGfGQ1pQ14fGO2O<Q6jQ6kQ6lOBQ6fQ6vQ1kQ10Q10Q10Q14Q14Q14Q4sQ1dQ1dQ1dQ4tQ4uQ6eQ6uQ1kQ10Q10Q10Q14Q14Q14Q4sQ1dQ1dQ1dQ4tQ4ufvQ1dfvO1Q6FQ6dQ55Q1nQ14Q10Q14Q14Q1OQ14f0pB012FQ1dQ1hQ1oQ54Q54Q1pQ14Q54O2O<OBQ24Q1_O1Q1@Q1<O1Q4wOBO<Q6GQ6CQ6JQ6IQ1vfzO1Q6KQ1vfyO1Q6LQ1wQ1FQ2{fhfKO2S6wO2Q1xQ19Q1=Q1FQ6wO2Q1WQ14Q1cQ1FQ6wO2S6xQ6wO3O2Q19Q1:Q6wQ1FO2Q1WQ14Q6xQ1FO3O2O2Q1cQ1FQ2{fifLO2S6yO2Q14Q1wQ1FQ2{Q1df|O1f0O2S6zO2Q1xQ19Q1=Q1FQ6zO2Q1WQ14Q1cQ1FQ6zO2S6{Q6zO3O2Q19Q1:Q6zQ1FO2Q1WQ14Q6{Q1FO3O2O2Q1cQ1FQ2{Q1df}O1f1O2O2Q14Q59Q5;Q5<Q14Q1wQ1FQ2{foQ1@Q1<O1O2S6|O2Q1xQ19Q1=Q1FQ6|O2Q1WQ14Q1cQ1FQ6|O2S6}Q6|O3O2Q19Q1:Q6|Q1FO2Q1WQ14Q6}Q1FO3O2O2Q1cQ1FQ6rO2Q14Q1wQ1FfSO2Q1xQ19Q1=Q1FfSO2Q1WQ14Q1cQ1FfSO2S6~fSO3O2Q19Q1:fSQ1FO2Q1WQ14Q6~Q1FO3O2O2Q1cQ1FfTO2Q14Q1wQ1FfsO2Q1xQ19Q1=Q1FfsO2Q1WQ14Q1cQ1FfsO2S70fsO3O2Q19Q1:fsQ1FO2Q1WQ14Q70Q1FO3O2O2Q1cQ1FftO2S71Q14Q1wQ1FftO2Q1xQ19Q1=Q1FftO2Q1WQ14Q71ftO3O2Q19Q1:ftQ1FO2Q1WQ14Q71Q1FO3O2O2Q1cQ1FfuO2Q14p-0p-0p-0p-0p-0p-0p-0p-0Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q1{Q1|Q1}Q1~Q14Q20Q14Q2vO2Q1~Q14Q20Q14Q2sO2S72Q5DO3O3Q28O2S73Q1{Q1|Q1}Q1~Q14Q20Q14Q2uO2S74Q1~Q14Q22Q14Q23Q20Q14Q2tO2S75O3S76Q1~Q14Q22Q14Q23Q72O3S77Q1~Q14Q5YQ1~Q14Q20Q14Q2oO2S78Q1~Q14Q22Q14Q23Q5TO3S79Q1~Q14Q5HQ1~Q14Q5VQ1~Q14Q5EQ4;O3O3O3O3O3O3O3O3S7:O3Q28O2Q1{Q1|Q1}Q1~Q14Q77Q1~Q14Q22Q14Q23Q20Q14Q2rO2S7;O3S7<Q1~Q14Q5PQ1~Q14Q5TQ1~Q14Q5HQ1~Q14Q5VQ5EO3S7=O3O3O3S7>O3O3S7?Q28O2Q1{Q1|Q1}Q1~Q14Q74Q1~Q14Q7;Q5DO3O3Q28O2Q1{Q1|Q73Q1{Q1|Q1}Q1~Q14Q76Q1~Q14Q77Q1~Q14Q5PQ1~Q14Q5TQ7=O3O3S7@O3O3S7AQ28O2Q1{Q1|Q1}Q1~Q14Q77Q1~Q14Q7<Q7@O3O3S7BQ28O2Q1{Q1|Q1}Q1~Q14Q74Q1~Q14Q76Q1~Q14Q77Q1~Q14Q5PQ1~Q14Q5NQ1~Q14Q5VQ1~Q14Q5EQ4:O3O3S7CO3O3S7DO3O3S7EO3Q28O2Q1{Q1|Q1}Q1~Q14Q75Q1~Q14Q77Q1~Q14Q7<Q1~Q14Q5PQ1~Q14Q5NQ1~Q14Q79Q7CO3O3O3S7FO3O3S7GO3Q28O2Q1{Q1|Q1}Q1~Q14Q7<Q1~Q14Q22Q14Q23Q5YO3Q7>O3O3S7HQ28O2Q1{Q1|Q1}Q1~Q14Q77Q1~Q14Q7<Q1~Q14Q5YQ1~Q14Q78Q1~Q14Q79Q1~Q14Q5HQ1~Q14Q5VQ5FO3S7IO3O3O3O3O3O3S7JQ28O2Q1{Q1|Q1}Q1~Q14Q74Q1~Q14Q5DQ4:O3O3Q28O2Q1{Q1|Q1}Q1~Q14Q76Q1~Q14Q77Q1~Q14Q7;Q1~Q14Q5LQ1~Q14Q5OQ1~Q14Q79Q1~Q14Q5VQ1~Q14Q5EQ5QO3O3O3O3O3O3O3O3Q28O2Q1{Q1|Q1}Q1~Q14Q75Q7JO3Q28O2Q1{Q1|Q1}Q1~Q14Q72Q7HO3Q28O2Q1{Q1|Q1}Q7GQ28O2Q1{Q1|Q1}Q7EQ28O2Q1{Q1|Q1}Q1~Q14Q75Q7BO3Q28O2Q1{Q1|Q1}Q1~Q14Q74Q7AO3Q28O2Q1{Q1|Q1}Q1~Q14Q22Q14Q23Q74O3S7KQ1~Q14Q76Q7DO3O3Q28O2Q1{Q1|Q1}Q1~Q14Q76Q1~Q14Q77Q7FO3O3Q28O2Q1{Q1|Q1}Q1~Q14Q75Q7?O3Q28O2Q1{Q1|Q1}Q7:Q28O2Q1{Q1|Q1}Q1~Q14Q7KQ1~Q14Q76Q1~Q14Q7;Q1~Q14Q5LQ1~Q14Q5OQ1~Q14Q79Q7IO3O3O3O3O3O3Q28O2Q29Q1|O1O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3Q2:Q1|O1Q2;Q14Q2;Q14Q2;Q14Q2<Q14O1f;Q5_O4f2Q2;Q14Q5]f4Q2=Q14f:O2O4O4f1Q2;Q14Q2;Q14Q5^f;Q2<Q14O1O4f3Q2;Q14Q5`f5Q2=Q14f;O2O4O4O4Q2@Q14O1Q2AQ2BQ14O1Q2CQ2DQ2DQ2EQ5cQ2UQ2DO1Q2AQ2BQ14O1Q2CQ2DQ2DQ2EQ2FQ2BQ14O1Q2CQ2DQ2DQ2EQ2GQ2BQ14O1Q2CQ2DQ2DQ2EQ5mQ5eO7Q2GQ2BQ14O1Q2CQ2DQ2DQ2EQ2VQ5qO7O7Q2UQ2DO1Q2AQ2BQ14O1Q2CQ2DQ2DQ2EQ2FQ2BQ14O1Q2CQ2DQ2DQ2EQ2GQ2BQ14O1Q2CQ2DQ2DQ2EQ2HQ2BQ14O1Q2CQ2DQ2DQ2EQ2IQ14Q2KQ2LQ5kO4Q2OO7Q2HQ2BQ14O1Q2CQ2DQ2DQ2EQ2IQ14Q3?Q2RQ5kO4Q2OO7O7Q2GQ2BQ14O1Q2CQ2DQ2DQ2EQ5sQ3CO7O7Q2UQ2DO1Q2AQ2BQ14O1Q2CQ2DQ2DQ2EQ2FQ2BQ14O1Q2CQ2DQ2DQ2EQ2GQ2BQ14O1Q2CQ2DQ2DQ2EQ2HQ2BQ14O1Q2CQ2DQ2DQ2EQ2IQ14Q2KQ2LQ5fQ14Q2QQ2WO3S7LO4Q2OO7Q2HQ2BQ14O1Q2CQ2DQ2DQ2EQ2IQ14Q5iQ2RQ7LO4Q2OO7O7Q2GQ2BQ14O1Q2CQ2DQ2DQ2EQ2HQ2BQ14O1Q2CQ2DQ2DQ2EQ2IQ14Q7LQ2SQ2KO4Q2OO7Q2TQ2BQ14O1Q2CQ2DQ2DQ2Ef@O6O7O7Q2UQ2DO1Q2AQ2BQ14O1Q2CQ2DQ2DQ2EQ2FQ2BQ14O1Q2CQ2DQ2DQ2EQ2GQ2BQ14O1Q2CQ2DQ2DQ2EQ2HQ2BQ14O1Q2CQ2DQ2DQ2EQ2IQ14Q2KQ2LQ5fQ14Q2MQ14Q1CO2S7MQ2WO3S7NO4Q2OO7Q2HQ2BQ14O1Q2CQ2DQ2DQ2EQ2IQ14Q2NQ2RQ7NO4Q2OO7O7Q2GQ2BQ14O1Q2CQ2DQ2DQ2EQ2HQ2BQ14O1Q2CQ2DQ2DQ2EQ2IQ14Q7NQ2SQ2KO4Q2OO7Q2TQ2BQ14O1Q2CQ2DQ2DQ2EfAO6O7O7Q2UQ2DO1Q2AQ2BQ14O1Q2CQ2DQ2DQ2EQ2FQ2BQ14O1Q2CQ2DQ2DQ2EQ2GQ2BQ14O1Q2CQ2DQ2DQ2EQ2TQ2BQ14O1Q2CQ2DQ2DQ2EfBO6Q2HQ2BQ14O1Q2CQ2DQ2DQ2EQ2IQ14Q7MQ2RQ5fQ14Q2MQ14Q1HQ2PO1O2S7OQ2MQ14Q1HQ1BO1O2S7PO3S7QO4Q2OO7O7Q2GQ2BQ14O1Q2CQ2DQ2DQ2EQ2HQ2BQ14O1Q2CQ2DQ2DQ2EQ2IQ14Q7QQ2SQ2KO4Q2OO7Q2HQ2BQ14O1Q2CQ2DQ2DQ2EQ2IQ14Q7MQ2RQ2KO4Q2OO7O7O7Q2UQ2DO1Q2AQ2BQ14O1Q2CQ2DQ2DQ2EQ2FQ2BQ14O1Q2CQ2DQ2DQ2EQ2GQ2BQ14O1Q2CQ2DQ2DQ2EQ2HQ2BQ14O1Q2CQ2DQ2DQ2EQ2IQ14Q2KQ2LQ5lO4Q2OO7Q2HQ2BQ14O1Q2CQ2DQ2DQ2EQ2IQ14Q7PQ2RQ5lO4Q2OO7O7Q2GQ2BQ14O1Q2CQ2DQ2DQ2EQ2TQ2BQ14O1Q2CQ2DQ2DQ2EfCO6Q2HQ2BQ14O1Q2CQ2DQ2DQ2EQ2IQ14Q7PQ2RQ2KO4Q2OO7O7O7Q2UQ2DO1Q2AQ2BQ14O1Q2CQ2DQ2DQ2EQ2HQ2BQ14O1Q2CQ2DQ2DQ2EQ2IQ14Q5oQ2LQ7OO4Q2OO7Q2UQ2DO1Q2AQ2BQ14O1Q2CQ2DQ2DQ2EQ2HQ2BQ14O1Q2CQ2DQ2DQ2EQ2IQ14Q2WQ2LQ2QO4Q2OO7Q2UQ2DO1Q2AQ2BQ14O1Q2CQ2DQ2DQ2EQ2GQ2BQ14O1Q2CQ2DQ2DQ2EQ5pQ2HQ2BQ14O1Q2CQ2DQ2DQ2EQ2IQ14Q5kQ2SQ5aO4Q2OO7O7Q2UQ2DO1Q2AQ2BQ14O1Q2CQ2DQ2DQ2EQ2GQ2BQ14O1Q2CQ2DQ2DQ2EQ5rQ2TQ2BQ14O1Q2CQ2DQ2DQ2EfDO6O7Q2UQ2DO1Q2HQ2BQ14O1Q2CQ2DQ2DQ2EQ2IQ14Q5nQ14Q3?Q5iO3Q2LQ2NO4Q2OO7O8O8O8O8O8O8O8O8O8O8O8Q2ZQ2]pB212GpB212HpB212IpB012JpB012KpB012hpB012opB012ppB012qpB012rpB012spB012ti365__x10pB0136i375__x11pB0137pB012LpB012MpB012NpB012ipB012ui384__p6pB0138i394__p7pB0139i3:4__p8pB013:p-0p-0p-0p-0p-0p-0p-0p-0Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q5wQ1xQ19f<Q5xO2Q19Q5vf=O2O2Q1xQ19Q1=Q1Ff7O2Q1WQ14f2f7O3O2Q19f?Q1WQ14f2Q1FO3O2O2Q1xQ19Q1=Q1FQ2{f6Q1@Q1<O1O2S7RO2Q1WQ14f4Q7RO3O2Q19Q1:Q7RQ1FO2fAO2O2Q1xQ19Q1=Q1FQ2{f>Q1@Q1<O1O2S7SO2Q1WQ14f6Q7SO3O2Q19Q1:Q7SQ1FO2fCO2O2Q1xQ19fEQ1WQ14f?Q2{f=f>O2S7TO3O2Q19Q1:Q7TQ1FO2Q1WQ14f?Q1FO3S7UO2O2Q1xQ19Q1=Q1FQ2{f:f;O2S7VO2Q1WQ14f?Q7VO3O2Q19fGQ7UO2O2Q1=Q1bf=f>O2f?O2Q1=Q1@Q1<O1f;O2Q19Q1:Q1Ff>O2Q1:f>f=O2O2Q19Q1:Q1@Q1<O1f=O2fLO2Q1=Q5{f=O2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB112JpB112KpB112hpB112opB112ppB112qpB112rpB112spB112tpB1136pB1137pB112LpB112MpB112NpB112ipB112upB1138pB1139pB113:f0Q1:fxQ1DO2Q1:Q2{fwfZO2S7WQ1FO2Q1=Q1FQ2{Q1dp+01JO1f=O2O2Q1WQ14f9Q1FO3Q1WQ14f7Q1FO3Q1:fZQ1FO2Q2aQ1=Q1FfxO2f;f=Q1dp+01JO1f3f1fZfwfxf9f7f5f2f4f6f8f:f<f>fBfCfNfsONpB212Oi3;3z11pB213;i3<3H11pB213<i3=3z10pB213=i3>3H10pB213>pB212vpB212wpB212xpB212ypB212zpB212{pB212|pB212}pB212~pB2130pB212dpB212TpB212UpB212VO4f5OKQ1VQ13Q13Q1VQ14Q14Q19Q1WQ11Q1XfzQ6;fvflQ6<fIO6Q6=O3Q19Q17fvfuf1fsfpfoQ1ZQ15Q14Q6>O3fjfifhO:Q1WQ14f0Q1]Q15Q14Q6>O3O3O2O2pB0120O2pB0121O2Q1VQ13Q13Q1VQ14Q14Q19Q1WQ11Q1Xf{Q1TfxfwfvfRftfsfrfqfpfNfnfmO<fwfmQ2{fhQ1@Q1<O1O2S7XfJO6Q1Tfxfwfvf1ftfsfrfqfpf0fnfmO<O3Q19Q17fwfvf1ftfqfpQ1ZQ15Q14Q1[Q4gQ4gfyQ1OQ2{fgfJO2O1O2Q24Q1_O1O2fkfmfFfiQ7XfiQ7XO1fJfNO9S7YO3fkfjfiO:Q1WQ14f0Q1]Q15Q14Q7YO3O3O2O2pB0120O2pB0121Q1VQ13Q13Q1VQ14Q14Q19Q1WQ11Q2zf|Q1TfyfxfwfSfuftfsfrfqfOfofnO<fxfnQ6mfKO6Q1Tfyfxfwf1fuftfsfrfqf0fofnO<O3Q19Q17fxfwf1fufrfqQ1ZQ15Q14Q1[Q4gQ4gfzQ1OQ6wO1O2Q24Q1_O1O2flfnfGfjQ6mfjQ6mO1fKfOO9S7ZO3flfkfjO:Q1WQ14f0Q1]Q15Q14Q7ZO3O3O2O2pB0120O2pB0121O2f0Q13Q1VQ14Q14Q19Q1WQ11Q1Xf}Q6XfyfoQ6ofLO6Q1Tfzfyfxf1fvfuftfsfrf0fpfoO<O3Q19Q17fyfxf1fvfsfrQ1ZQ15Q14Q1[Q4gQ4gf{Q1OQ6yO1O2Q24Q1_O1O2fmfofHfkQ6ofkQ6oO1fLfPO9S7[O3fmflfkO:Q1WQ14f0Q1]Q15Q14Q7[O3O3O2O2pB0120O2Q1VQ14Q14Q19Q1WQ11Q1Xf~Q6QfzfpQ2{fkQ1@Q1<O1O2S7\fMO6Q1Tf{fzfyf2fwfvfuftfsf0fqfpO<O3Q19Q17fzfyf2fwftfsQ1ZQ15Q14Q1[Q4gQ4gf|Q1OQ2{fjfMO2O1O2Q24Q1_O1O2fnfpfIflQ7\flQ7\O1fMfQO9S7]O3fnfmflO:Q1WQ14f0Q1]Q15Q14Q7]O3O3O2O2pB0120Q1VQ13Q13Q1VQ14Q14Q19Q1WQ11Q2zp+01AQ6Rf|frQ2{fmQ1@Q1<O1O2S7^fOO6Q1Tf}f|f{f1fyfxfwfvfuf0fsfrO<O3Q19Q17f|f{f1fyfvfuQ1ZQ15Q14Q1[Q4gQ4gf~Q1OQ2{flfOO2O1O2Q24Q1_O1O2fpfrfKfnQ7^fnQ7^O1fOfSO9S7_O3S7`fpfofnO:Q1WQ14f0Q1]Q15Q14Q7_O3O3S7aO2O2pB0120O2pB0121O2f0Q14Q19Q1WQ11Q1Xp+01AQ6Rf|frQ7^fOO6Q1Tf}f|f{f4fyfxfwfvfuf0fsfrO<O3Q19Q17f|f{f4fyfvfuQ7`fpfofnO:Q7aO2O2Q19Q1WQ11Q1Xp+01BQ1Tf~f}f|fXfzfyfxfwfvfTftfsO<f}fsQ2{fnQ1@Q1<O1O2S7bfPO6Q1Tf~f}f|f5fzfyfxfwfvf1ftfsO<O3Q19Q17f}f|f5fzfwfvQ1ZQ15Q14Q1[Q4gQ4gp+01@Q6YO2Q24Q1_O1O2fqfsfLfoQ7bfoQ7bO1fPfTO9S7cO3fqfpfoO:Q1WQ14f1Q1]Q15Q14Q7cO3O3O2Q1VQ13Q13Q1VQ14Q14Q19Q1WQ11Q2zp+01EQ6\p+01AfvQ2{fqQ1@Q1<O1O2S7dfSO6Q6]O3Q19Q17p+01Ap+01@f1f}fzfyQ1ZQ15Q14Q1[Q4gQ4gp+01CQ1OQ2{fpfSO2O1O2Q24Q1_O1O2ftfvfOfrQ7dfrQ7dO1fSfWO9S7eO3S7fftfsfrO:Q1WQ14f0Q1]Q15Q14Q7eO3S7gO3O2O2pB0120O2pB0121O2f0Q1WQ11Q1Xp+01DQ6_p+01@fuQ6rfRO6Q1Tp+01Ap+01@f~f7f|f{fzfyfxf3fvfuO<O3Q19Q17p+01Ap+01@f8f}fzfyQ7fftfsfrO:Q1WQ14f4Q7gO3O2Q19Q17p+01Bp+01Af9f~f{fzQ1ZQ15Q14Q1[Q4gQ4gp+01DQ1OQ2{fqfTO2O1O2Q24Q1_O1O2fufwfPfsQ2{frQ1@Q1<O1O2S7hfsQ7hO1fTfXO9S7iO3fuftfsO:Q1WQ14f5Q1]Q15Q14Q7iO3O3Q1VQ13Q13Q1VQ14Q14Q19Q1WQ11Q2zp+01IQ1Tp+01Fp+01Ep+01Df_p+01Bp+01Ap+01@f~f}f[f{fzO<p+01EfzQ2{fuQ1@Q1<O1O2S7jfWO6Q1Tp+01Fp+01Ep+01Df1p+01Bp+01Ap+01@f~f}f0f{fzO<O3Q19Q17p+01Ep+01Df1p+01Bf~f}Q1ZQ15Q14Q1[Q4gQ4gp+01GQ1OQ2{ftfWO2O1O2Q24Q1_O1O2fxfzfSfvQ7jfvQ7jO1fWf[O9S7kO3fxfwfvO:Q1WQ14f0Q1]Q15Q14Q7kO3S7lO3O2O2pB0120O2pB0121O2f0Q17p+01Dp+01Cf;p+01Af}f|Q1ZQ15Q14Q1[Q4gQ4gp+01FQ1OQ2{fsfVO2O1O2Q24Q1_O1O2fwfyfRfuQ2{ftQ1@Q1<O1O2S7mfuQ7mO1fVfZO9O3fwfvfuO:Q1WQ14f8Q7lO3Q6[Q13Q13Q1VQ14Q14Q19Q1WQ11Q2zp+01LQ1Tp+01Ip+01Hp+01Gfbp+01Ep+01Dp+01Cp+01Bp+01Af^f~f}O<p+01Hf}Q2{fxQ1@Q1<O1O2S7nfZO6Q1Tp+01Ip+01Hp+01Gf1p+01Ep+01Dp+01Cp+01Bp+01Af0f~f}O<O3Q19Q17p+01Hp+01Gf1p+01Ep+01Bp+01AQ1ZQ15Q14Q1[Q4gQ4gp+01JQ1OQ7WO1O2Q24Q1_O1O2f{f}fVfyQ7nfyQ7nO1fZf^O9S7oO3f{fzfyO:Q1WQ14f0Q1]Q15Q14Q7oO3O3O2O2pB0120O2pB0121f=Q6[Q14Q14Q19Q1WQ11Q2zp+01KQ1Tp+01Hp+01Gp+01Ffap+01Dp+01Cp+01Bp+01Ap+01@f]f}f|O<p+01Gf|Q2{fwQ1@Q1<O1O2S7pfYO6Q1Tp+01Hp+01Gp+01Ff>p+01Dp+01Cp+01Bp+01Ap+01@f0f}f|O<O3Q19Q17p+01Gp+01Ff>p+01Dp+01Ap+01@Q1ZQ15Q14Q1[Q4gQ4gp+01IQ1OQ2{fvfYO2O1O2Q24Q1_O1O2fzf|fUfxQ7pfxQ7pO1fYf]O9S7qO3fzfyfxO:Q1WQ14f0Q1]Q15Q14Q7qO3O3O2O2pB0120f9Q6`Q1WQ11Q2zp+01JQ1Tp+01Gp+01Fp+01Ef`p+01Cp+01Bp+01Ap+01@f~f\f|f{O<p+01Ff{Q2{fvQ1@Q1<O1O2S7rfXO6Q1Tp+01Gp+01Fp+01Ef=p+01Cp+01Bp+01Ap+01@f~f9f|f{O<O3Q19Q17p+01Fp+01Ef=p+01Cp+01@f~Q1ZQ15Q14Q1[Q4gQ4gp+01HQ1OQ2{fufXO2O1O2Q24Q1_O1O2fyf{fTfwQ7rfwQ7rO1fXf\O9S7sO3fyfxfwO:S7tQ1WQ14f9Q1]Q15Q14Q7sO3O3S7uO2f5Q6`Q7tQ7uf1f0O4O4O4O4i3?2F3pB013?i3@2F2pB013@f1f0O2n2001000010121000000pB012ei3A2F1pB013Af1f0O2n2011000010121000000pB012ei3B3OL2pB013Bf1f0O2n201100001012112F000pB012ei3C3DL2pB013Cf1f0O2n201100001012112F000i3D1epB213DpB0131f0O1n200212b00001021100011000i3E2b0pB213EpB212bQ2dQ1FQ1FO2g01MUQ1FO1O6Q1VQ13Q13Q1VQ14Q14Q19Q4cQ19Q17frfqf1foflfkQ1ZQ15Q14Q1[Q24Q4gQ4gftQ1OQ2{fbfEO2O1O2Q24Q1_O1O2O1fffhfAfdfcQ1FfEfIO9S7vO3fffefdO:Q1WQ14f0Q1]Q15Q14Q7vO3O3O2O2pB0120O2pB0121O2eQ1[Q60fdfffefbfaQ3TQ14fifaO3f`fhO9f3Q5~O1O6frf0O6pB212efaf`O1g01N7fofnfmflfifhfdfcfbfaf`f^Q4|Q4yQ4~Q4}Q1vfuO1Q50Q1vftO1Q51Q1wQ1FfdO2Q1xQ19Q1=Q1FfdO2Q1WQ14Q6AfdO3O2Q19Q1:fdQ1FO2Q1WQ14Q6AQ1FO3O2O2Q6BQ14Q1wQ1FfeO2Q1xQ19Q1=Q1FfeO2Q1WQ14Q6BfeO3O2Q19Q1:feQ1FO2Q1WQ14Q6BQ1FO3O2O2Q6HQ14Q3sQ3vf0fifdO2pB212OpB212|pB212}pB212~pB2130pB212dpB212TpB212UpB212VO=O6pB212WQ4bf9O6i3F2E4pB013FpB0132f1f0O2n2001000010121000000pB012ei3G2E2pB013Gf1f0O2n2001000010121000000pB012epB0133f1f0O2n2111000010121000000pB012ei3H2T1pB013Hf1f0O2n201100001012112F000pB012ei3I2h1pB013If1f0O2n201100001012112F000pB012ei3J3OL1pB013Jf1f0O2n201100001012112F000pB012ei3K3DL1pB013Kf1f0O2n201100001012112F000pB213DpB2134pB212WpB2135Q3XQ3[O6pB012WpB0135f1f0O2n2111000010121000000pB212WQ3If0O6pB212eQ2zQ24fLO1Q2xfHf>f9f8O6g01OcfHf>fLQ2xf9f8O6O6pB012WpB012XpB012YpB012ZpB012[pB012\pB012]pB012^pB0122pB0123pB0124pB0125pB0126pB0127pB0128pB0129pB012:pB012;pB012<pB012=pB012>pB012?pB012@pB012ApB012BpB012CpB012Di3L2IHpB013LpB012Ef0O4pB012Eo").
Qed.

(* ------------------------------------------------------------------------- *)
(* 5.  [gen_bitlen]                                                          *)
(* ------------------------------------------------------------------------- *)

Lemma brel_bc_replace : forall t FC DL HP DP BC BC' T hp dep blc blc',
  brel t FC DL HP DP BC T hp dep blc -> arr_rel BC' blc' 0 16 -> arr_len BC' = 16 ->
  brel t FC DL HP DP BC' T hp dep blc'.
Proof. intros t FC DL HP DP BC BC' T hp dep blc blc' H R L. destruct H. constructor; assumption. Qed.

Lemma fill_zero : forall BC (blc : Base.zarr), arr_len BC = 16 ->
  arr_rel (arr_fill BC 0 (DS.MAX_BITS + 1) 0) (RT.arr_zero (Z.to_nat RT.MAX_BITS + 1) 0 blc) 0 16
  /\ bcr (arr_fill BC 0 (DS.MAX_BITS + 1) 0) /\ arr_len (arr_fill BC 0 (DS.MAX_BITS + 1) 0) = 16.
Proof.
  intros BC blc HL. change (DS.MAX_BITS + 1) with 16. change (Z.to_nat RT.MAX_BITS + 1)%nat with 16%nat.
  assert (F : forall i, 0 <= i < 16 -> arr_get (arr_fill BC 0 16 0) i = 0).
  { intros i Hi. rewrite arr_get_fill. unfold arr_inb. rewrite HL.
    replace ((0 <=? i) && (i <? 0 + Z.max 0 16) && ((0 <=? i) && (i <? 16))) with true
      by (symmetry; rewrite !andb_true_iff, !Z.leb_le, !Z.ltb_lt; lia). reflexivity. }
  split; [|split; [|rewrite arr_len_fill; exact HL]].
  - intros i Hi. rewrite F by exact Hi. rewrite RT.arr_zero_hit by (cbn; lia). reflexivity.
  - intros i Hi. rewrite F by exact Hi. lia.
Qed.

Lemma rt_gb_install : forall k T blc ol sl (ts : RT.TSt),
  let ts' := RT.set_statlen sl (RT.set_optlen ol (RT.set_blcount blc (RT.set_tree k T ts))) in
  RT.ts_trees ts' k = T /\ RT.ts_blcount ts' = blc /\ RT.ts_optlen ts' = ol /\ RT.ts_statlen ts' = sl
  /\ RT.ts_heap ts' = RT.ts_heap ts /\ RT.ts_depth ts' = RT.ts_depth ts
  /\ RT.ts_heaplen ts' = RT.ts_heaplen ts /\ RT.ts_heapmax ts' = RT.ts_heapmax ts
  /\ RT.ts_maxcode ts' = RT.ts_maxcode ts
  /\ (forall j, j <> k -> RT.ts_trees ts' j = RT.ts_trees ts j)
  /\ RT.ts_symbuf ts' = RT.ts_symbuf ts /\ RT.ts_symnext ts' = RT.ts_symnext ts
  /\ RT.ts_matches ts' = RT.ts_matches ts /\ RT.ts_bw ts' = RT.ts_bw ts.
Proof.
  intros k T blc ol sl ts ts'. subst ts'. cbn.
  rewrite Z.eqb_refl. csplit; try reflexivity.
  intros j Hj. replace (j =? k) with false by (symmetry; apply Z.eqb_neq; exact Hj). reflexivity.
Qed.

Lemma gen_bitlen_rel : forall s0 t FC DL HP HL HM DP BC OL SL MC (ts : RT.TSt),
  brel t FC DL HP DP BC (RT.ts_trees ts (tk_of t)) (RT.ts_heap ts) (RT.ts_depth ts) (RT.ts_blcount ts) ->
  HM = RT.ts_heapmax ts -> MC = RT.ts_maxcode ts (tk_of t) -> OL = RT.ts_optlen ts -> SL = RT.ts_statlen ts ->
  0 <= HM < 573 -> -1 <= MC < DS.sd_elems t ->
  0 <= arr_get HP HM < TM.tsize t ->
  (forall h, HM + 1 <= h < 573 -> 0 <= arr_get HP h < TM.tsize t) ->
  dlr t DL ->
  GBM.gb1_ok t MC 573 (bt_upd s0 t FC (arr_set DL (arr_get HP HM) (wrap16 0)) HP HL HM DP
                         (arr_fill BC 0 (DS.MAX_BITS + 1) 0) OL SL MC) (HM + 1) 0 ->
  (let '(X10, ovf) := DT.gen_bitlen_loop1 573 (bt_upd s0 t FC (arr_set DL (arr_get HP HM) (wrap16 0)) HP HL HM DP
                                                 (arr_fill BC 0 (DS.MAX_BITS + 1) 0) OL SL MC)
                         t MC (DS.sd_extra_base t) (DS.sd_max_length t) (HM + 1) 0 in
   ovf <> 0 -> GBM.gb2_ok (DS.sd_max_length t) 573 X10 ovf
               /\ GBM.gb3_ok t MC (Z.to_nat (DS.sd_max_length t)) (DT.gen_bitlen_loop2 573 X10 (DS.sd_max_length t) ovf)
                     (DS.sd_max_length t) DS.HEAP_SIZE) ->
  exists DL' BC' OL' SL',
    DT.gen_bitlen (bt_upd s0 t FC DL HP HL HM DP BC OL SL MC) t = bt_upd s0 t FC DL' HP HL HM DP BC' OL' SL' MC
    /\ brel t FC DL' HP DP BC' (RT.ts_trees (RT.gen_bitlen (tk_of t) ts) (tk_of t))
            (RT.ts_heap (RT.gen_bitlen (tk_of t) ts)) (RT.ts_depth (RT.gen_bitlen (tk_of t) ts))
            (RT.ts_blcount (RT.gen_bitlen (tk_of t) ts))
    /\ OL' = RT.ts_optlen (RT.gen_bitlen (tk_of t) ts) /\ SL' = RT.ts_statlen (RT.gen_bitlen (tk_of t) ts)
    /\ RT.ts_heap (RT.gen_bitlen (tk_of t) ts) = RT.ts_heap ts /\ RT.ts_depth (RT.gen_bitlen (tk_of t) ts) = RT.ts_depth ts
    /\ RT.ts_heaplen (RT.gen_bitlen (tk_of t) ts) = RT.ts_heaplen ts
    /\ RT.ts_heapmax (RT.gen_bitlen (tk_of t) ts) = RT.ts_heapmax ts
    /\ RT.ts_maxcode (RT.gen_bitlen (tk_of t) ts) = RT.ts_maxcode ts
    /\ (forall j, j <> tk_of t -> RT.ts_trees (RT.gen_bitlen (tk_of t) ts) j = RT.ts_trees ts j)
    /\ RT.ts_symbuf (RT.gen_bitlen (tk_of t) ts) = RT.ts_symbuf ts
    /\ RT.ts_symnext (RT.gen_bitlen (tk_of t) ts) = RT.ts_symnext ts
    /\ RT.ts_matches (RT.gen_bitlen (tk_of t) ts) = RT.ts_matches ts
    /\ RT.ts_bw (RT.gen_bitlen (tk_of t) ts) = RT.ts_bw ts.
Proof.
  intros s0 t FC DL HP HL HM DP BC OL SL MC ts H EHM EMC EOL ESL HHM HMC Hroot Htop Hdl Hg1 Hg2.
  pose proof (ml_range t) as Hml. pose proof (tsize_le t) as Ht.
  unfold DT.gen_bitlen. cbv zeta. autorewrite with btupd.
  unfold RT.gen_bitlen. cbv zeta. rewrite <- EHM, <- EMC, <- EOL, <- ESL, ml_agree, base_agree.
  rewrite <- (brel_hp_get _ _ _ _ _ _ _ _ _ _ HM H) by lia.
  destruct (fill_zero BC (RT.ts_blcount ts) (b_lbc _ _ _ _ _ _ _ _ _ _ H)) as (FZ1 & FZ2 & FZ3).
  assert (B9 : brel t FC (arr_set DL (arr_get HP HM) (wrap16 0)) HP DP (arr_fill BC 0 (DS.MAX_BITS + 1) 0)
                 (RT.t_setlen (RT.ts_trees ts (tk_of t)) (arr_get HP HM) 0) (RT.ts_heap ts) (RT.ts_depth ts)
                 (RT.arr_zero (Z.to_nat RT.MAX_BITS + 1) 0 (RT.ts_blcount ts))).
  { apply brel_bc_replace with (BC := arr_fill BC 0 (DS.MAX_BITS + 1) 0)
      (blc := RT.arr_zero (Z.to_nat RT.MAX_BITS + 1) 0 (RT.ts_blcount ts)); [|exact FZ1 | exact FZ3].
    apply brel_dl_set; [|lia]. apply brel_bc_replace with (BC := BC) (blc := RT.ts_blcount ts); [exact H | exact FZ1 | exact FZ3]. }
  pose proof (pass1_rel 573 (Z.to_nat RT.HEAP_SIZE + 1) s0 t FC (arr_set DL (arr_get HP HM) (wrap16 0)) HP HL HM DP
                (arr_fill BC 0 (DS.MAX_BITS + 1) 0) OL SL MC _ _ _ _ (HM + 1) 0 B9 ltac:(lia) HMC
                ltac:(intros; apply Htop; lia) (dlr_set _ _ _ _ Hdl) FZ2 ltac:(lia) Hg1 ltac:(lia)
                ltac:(change RT.HEAP_SIZE with 573; lia)) as P1.
  cbv zeta in P1.
  destruct (DT.gen_bitlen_loop1 573 _ t MC (DS.sd_extra_base t) (DS.sd_max_length t) (HM + 1) 0) as [X10 ovf] eqn:EL1.
  match goal with |- context [RT.gb_pass1 ?a ?b ?c ?d ?e ?f ?g ?h ?i ?j ?k ?l ?m ?n] =>
    destruct (RT.gb_pass1 a b c d e f g h i j k l m n) as [[[[T2 blc1] ol1] sl1] ov] end.
  destruct P1 as (DL10 & BC10 & OL10 & SL10 & E1 & E2 & B10 & EO & ES & Hov & Hdl10 & Hbc10).
  cbn [fst snd] in E1, E2. subst X10 ovf.
  try rewrite EL1 in Hg2. cbv beta iota in Hg2 |- *.
  destruct (Z.eqb_spec ov 0) as [Z0|Z0].
  - subst ov.
    destruct (rt_gb_install (tk_of t) T2 blc1 ol1 sl1 ts) as (I1 & I2 & I3 & I4 & I5 & I6 & I7 & I8 & I9 & I10 & I11 & I12 & I13 & I14).
    exists DL10, BC10, OL10, SL10. rewrite I1, I2, I3, I4, I5, I6.
    csplit; first [reflexivity | assumption | rewrite I8; symmetry; exact EHM].
  -
    destruct (Hg2 Z0) as [G2 G3].
    destruct (pass2_rel 573 (Z.to_nat ov + 1) s0 t FC DL10 HP HL HM DP BC10 OL10 SL10 MC T2 (RT.ts_heap ts) (RT.ts_depth ts)
                blc1 ov B10 Hbc10 ltac:(lia) ltac:(lia) ltac:(lia) G2) as (BC11 & E11 & B11 & Hbc11).
    rewrite E11 in G3 |- *.
    change DS.HEAP_SIZE with 573 in G3 |- *.
    destruct (pass3_rel (Z.to_nat (DS.sd_max_length t)) (2 * Z.to_nat RT.HEAP_SIZE + Z.to_nat RT.MAX_BITS + 4)
                s0 t FC DL10 HP HL HM DP BC11 OL10 SL10 MC T2 (RT.ts_heap ts) (RT.ts_depth ts)
                (RT.gb_adjust (Z.to_nat ov + 1) (DS.sd_max_length t) blc1 ov) (DS.sd_max_length t) 573
                B11 HMC Hbc11 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(change RT.HEAP_SIZE with 573; change RT.MAX_BITS with 15; lia) G3)
      as (DL12 & OL12 & E12 & B12 & EO12).
    rewrite E12. change RT.HEAP_SIZE with 573. rewrite <- EO.
    destruct (RT.gb_pass2 _ (RT.ts_heap ts) MC T2 _ (DS.sd_max_length t) _ 573 OL10) as [T3 ol2] eqn:EP.
    cbn [fst snd] in B12, EO12.
    destruct (rt_gb_install (tk_of t) T3 (RT.gb_adjust (Z.to_nat ov + 1) (DS.sd_max_length t) blc1 ov) ol2 sl1 ts)
      as (I1 & I2 & I3 & I4 & I5 & I6 & I7 & I8 & I9 & I10 & I11 & I12 & I13 & I14).
    exists DL12, BC11, OL12, SL10. rewrite I1, I2, I3, I4, I5, I6.
    csplit; first [reflexivity | assumption | rewrite I8; symmetry; exact EHM].
Qed.
