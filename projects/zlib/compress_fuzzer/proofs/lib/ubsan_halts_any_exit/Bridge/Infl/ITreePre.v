(* SPDX-License-Identifier: MIT *)
(** * Bridge.Infl.ITreePre — part 1: the table kit and RT's pre-loop phases.

    The route (S5's [inflate_table] against RT's [it_model]): S5 already proves
    its own [inflate_table] equal to an abstract description [ItDefs.it_abs] (return code,
    the list of table writes, the new [next], the new [bits]; [ItSim2.inflate_table_abs]).
    These files prove RT's [it_model] follows the same abstract description, trip by trip,
    reusing S5's abstract theory ([ItMath], [ItSort], [ItSim1], [ItSim2]) for every fact
    about the abstract quantities.

    This file: the table relation [TRel] between an S5 table (absolute indices) and RT's
    shifted view (written back by [codes_wb]); its write and fill lemmas; and RT's
    pre-loop phases ([it_count], [it_findmax], [it_findmin], [it_kraft], [it_offs],
    [it_sort]) against the abstract [W], [MAXL], [MINL], [LEFT], [OFF], [wsym]. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Z Require Import Inftrees InftreesCoverage ItDefs ItGen ItMath ItSort ItSimPre ItSim1.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Z Require InflateState.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Base Inftrees Inflate.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Bridge Require Import IRelArr IRelInfl.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Bridge.Infl Require Import IInv.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_ITreePre () := "C99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z8ItSimPre9ll_lengthI47Corelib4Init5Logic2eq00I47Corelib4Init9Datatypes3nat00C47Corelib4Init9Datatypes6lengthI47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z6to_natC47Corelib4Init9Datatypes7nat_indC56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z01C56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z6of_natI47Corelib4Init5Logic3and00K47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive03K47Corelib7Numbers7BinNums8positive01C99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z6ItDefs3OFFC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z6ItDefs6countzC47Corelib5Lists7ListDef6firstnC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl8ITreePre7zapplywC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z8ItSimPre2SWC;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl4IInv3RBa5zzeroC47Corelib4Init9Datatypes3sndC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel4Base4zarrC;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl8ITreePre3RIT7it_sortK47Corelib4Init9Datatypes3nat01C47Corelib4Init5Logic8eq_ind_rK47Corelib4Init9Datatypes4prod01C56Stdlib6ZArith6BinInt1Z7add_0_rK47Corelib4Init9Datatypes3nat02C99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z6ZIface7arr_getC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z6ItDefs4LofSK47Corelib4Init5Logic2eq01C99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z8ItSimPre7LofS_llC46Stdlib9micromega;ZifyClasses7rew_iffC46Stdlib9micromega;ZifyClasses5mkrelC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses6mkapp2C46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega8ZifyInst7Inj_Z_ZC46Stdlib9micromega;ZifyClasses5mkappC56Stdlib6ZArith4Znat5Nat2Z8inj_succC56Stdlib6ZArith6BinInt1Z3maxC47Corelib4Init5Logic7iff_symC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqK47Corelib7Numbers7BinNums8positive02C56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC56Stdlib6ZArith6BinInt1Z8max_specI47Corelib4Init5Logic2or00C56Stdlib6ZArith6BinInt1Z2ltK47Corelib4Init9Datatypes4list02I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega:ZMicromega;ZArithProof01K47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega=RingMicromega3Op205C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundI47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findK46Stdlib9micromega6VarMap1t01I47Corelib4Init9Datatypes4prod00C56Stdlib6ZArith6BinInt1Z3eqbC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel4Base4zsetC46Stdlib9micromega;ZifyClasses;rew_iff_revK46Stdlib9micromega=RingMicromega3Op201C47Corelib4Init5Logic6eq_indC56Stdlib6ZArith6BinInt1Z8eqb_specI47Corelib4Init9Datatypes7reflect00K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega5Tauto8GFormula06K46Stdlib9micromega5Tauto8GFormula03C47Corelib5Lists7ListDef3nthC47Corelib4Init5Logic3notC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z6ItSort?countz_firstn_SC47Corelib4Init5Peano2ltC56Stdlib6ZArith4Znat5Nat2Z6inj_ltC47Corelib4Init9Datatypes3appC46Stdlib5Lists4List9app_nil_rC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z8ItSimPre7SW_stepK46Stdlib9micromega5Tauto8GFormula07I47Corelib4Init5Logic5False00C47Corelib4Init5Logic9False_indC;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl4IInv3RBa4zarrC;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl4IInv3RBa4zsetC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge4Infl8ITreePre<zapplyw_snoc".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Module RIT := OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel.Inftrees.

(** S5's codetype as RT's [type] argument (the same as [ITree.ty_rt]). *)
Definition rtype (ty : IS.codetype) : Z :=
  match ty with IS.CODES => RIT.CT_CODES | IS.LENS => RIT.CT_LENS | IS.DISTS => RIT.CT_DISTS end.

(* ------------------------------------------------------------------------- *)
(* 1.  Codes and the table relation                                          *)
(* ------------------------------------------------------------------------- *)

Lemma code_pack_enc : forall op bits val,
  IS.code_pack op bits val = RBa.code_enc (RBa.mkCodeT op bits val).
Proof.
  intros op bits val. unfold IS.code_pack, RBa.code_enc, RBa.mkCodeT, RBa.u8, RBa.u16, wrap8, wrap16.
  cbn [RBa.c_op RBa.c_bits RBa.c_val].
  change 255 with (2 ^ 8 - 1). change 65535 with (2 ^ 16 - 1). rewrite !land_ones' by lia. reflexivity.
Qed.

Lemma code_rng_mk : forall op bits val, code_rng (RBa.mkCodeT op bits val).
Proof.
  intros op bits val. unfold code_rng, RBa.mkCodeT, RBa.u8, RBa.u16. cbn [RBa.c_op RBa.c_bits RBa.c_val].
  pose proof (Z.mod_pos_bound op 256 ltac:(lia)). pose proof (Z.mod_pos_bound bits 256 ltac:(lia)).
  pose proof (Z.mod_pos_bound val 65536 ltac:(lia)). lia.
Qed.

Section Kit.
  Variable tc : RBa.ztbl.
  Variable table : Z.

  (** S5's table [a] (absolute indices) against RT's view [t] (indices from [table]),
      written back into [tc]: they agree on all of [[0, ENOUGH)]. *)
  Definition TRel (a : arr) (t : RBa.ztbl) : Prop :=
    arr_len a = ENOUGH /\ tbl_rel a (RI.codes_wb tc table t) 0 ENOUGH.

  Definition TRng (t : RBa.ztbl) : Prop := forall j, code_rng (t j).

  Lemma TRel_set : forall a t off c, 0 <= table -> 0 <= off -> TRel a t ->
    TRel (arr_set a (table + off) (RBa.code_enc c)) (RBa.tset t off c).
  Proof.
    intros a t off c Ht Ho [L R]. split; [rewrite arr_len_set; exact L|].
    intros j Hj. rewrite arr_get_set. unfold arr_inb. rewrite L. unfold RI.codes_wb.
    destruct (Z.eqb_spec (table + off) j) as [E|E].
    - subst j. destruct (Z.leb_spec 0 (table + off)); [|lia].
      destruct (Z.ltb_spec (table + off) ENOUGH); [|lia]. cbn [andb].
      destruct (Z.leb_spec table (table + off)); [|lia].
      replace (table + off - table) with off by lia. rewrite RBa.tset_same. reflexivity.
    - cbn [andb]. rewrite (R j Hj). unfold RI.codes_wb.
      destruct (Z.leb_spec table j); [|reflexivity].
      rewrite RBa.tset_other by lia. reflexivity.
  Qed.

  Lemma TRng_set : forall t off c, code_rng c -> TRng t -> TRng (RBa.tset t off c).
  Proof.
    intros t off c Hc Ht j. unfold RBa.tset. destruct (Z.eqb j off); [exact Hc | apply Ht].
  Qed.

  (** RT's [it_fill] against S5's write list [fill_list] (the C's descending [fill]). *)
  Lemma TRel_fill : forall m a t bi incr h, 0 <= table -> 0 <= bi -> 0 <= incr -> code_rng h ->
    TRel a t -> TRng t ->
    TRel (applyw (fill_list (RBa.code_enc h) incr (table + bi) m) a) (RIT.it_fill m t bi incr h) /\
    TRng (RIT.it_fill m t bi incr h).
  Proof.
    induction m as [|m IH]; intros a t bi incr h Ht Hb Hi Hh HT HR.
    - unfold fill_list. cbn [seq List.rev map]. unfold applyw. cbn [fold_left RIT.it_fill].
      split; assumption.
    - rewrite fill_list_S, applyw_cons. cbn [RIT.it_fill].
      replace (table + bi + Z.of_nat m * incr) with (table + (bi + Z.of_nat m * incr)) by lia.
      apply IH; try assumption.
      + apply TRel_set; [assumption | nia | assumption].
      + apply TRng_set; assumption.
  Qed.
End Kit.

(* ------------------------------------------------------------------------- *)
(* 2.  Small RT/S5 equations                                                 *)
(* ------------------------------------------------------------------------- *)

Lemma shift_down_ib : forall h w n, (w + 2 <= n)%nat ->
  RIT.it_shift_down n h (2 ^ Z.of_nat w) = ib w h.
Proof.
  intros h w. induction w as [|w IH]; intros n Hn.
  - destruct n as [|n]; [lia|]. cbn [RIT.it_shift_down]. rewrite land_pow2_eq0 by lia. cbn [ib].
    destruct (Z.odd (h / 2 ^ Z.of_nat 0)); cbn [negb].
    + destruct n as [|n]; [lia|]. cbn [RIT.it_shift_down].
      change (Z.shiftr (2 ^ Z.of_nat 0) 1) with 0. rewrite Z.land_0_r. reflexivity.
    + reflexivity.
  - destruct n as [|n]; [lia|]. cbn [RIT.it_shift_down]. rewrite land_pow2_eq0 by lia. cbn [ib].
    destruct (Z.odd (h / 2 ^ Z.of_nat (S w))); cbn [negb]; [|reflexivity].
    rewrite Z.shiftr_div_pow2 by lia. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
    replace (2 * 2 ^ Z.of_nat w / 2 ^ 1) with (2 ^ Z.of_nat w)
      by (rewrite Z.mul_comm; apply eq_sym, Z.div_mul; lia).
    apply IH. lia.
Qed.

(** RT's backwards increment is S5's ([inftrees.c:226-233]). *)
Lemma rt_rev_incr : forall h len, 1 <= len <= 15 ->
  RIT.it_rev_incr h len =
  (if negb (it_incr_back h len =? 0) then Z.land h (it_incr_back h len - 1) + it_incr_back h len else 0).
Proof.
  intros h len Hl. unfold RIT.it_rev_incr. rewrite it_incr_back_ib by lia.
  assert (E : Z.shiftl 1 (len - 1) = 2 ^ Z.of_nat (Z.to_nat (len - 1)))
    by (rewrite Z.shiftl_1_l, Z2Nat.id by lia; reflexivity).
  rewrite E, shift_down_ib by lia.
  destruct (Z.eqb_spec (ib (Z.to_nat (len - 1)) h) 0); reflexivity.
Qed.

Lemma rt_enough : forall ty u, RIT.it_enough (rtype ty) u = it_not_enough ty u.
Proof.
  intros ty u. destruct ty; unfold RIT.it_enough, it_not_enough, rtype; cbn [Z.eqb andb orb].
  - reflexivity.
  - rewrite Bool.orb_false_r. reflexivity.
  - reflexivity.
Qed.

Lemma rt_incomplete : forall ty lft mx,
  RIT.it_incomplete (rtype ty) lft mx = (0 <? lft) && (codetype_eqb ty IS.CODES || negb (mx =? 1)).
Proof. intros ty lft mx. destruct ty; reflexivity. Qed.

Lemma hf_nonneg : forall wl k, 0 <= hf wl k.
Proof.
  intros wl k. unfold hf. destruct (k =? 0); [lia|]. cbv zeta.
  destruct (_ <? _); [|lia]. unfold rev. apply brev_bound.
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  Write lists on RT arrays                                              *)
(* ------------------------------------------------------------------------- *)

Definition zapplyw (ws : list (Z * Z)) (z : RBa.zarr) : RBa.zarr :=
  fold_left (fun a iv => RBa.zset a (fst iv) (snd iv)) ws z.

Lemma zapplyw_snoc : forall ws i v z, zapplyw (ws ++ [(i, v)]) z = RBa.zset (zapplyw ws z) i v.
Proof. intros. unfold zapplyw. rewrite fold_left_app. reflexivity. Qed.

Lemma zapplyw_ext : forall ws z1 z2, (forall j, z1 j = z2 j) -> forall j, zapplyw ws z1 j = zapplyw ws z2 j.
Proof.
  induction ws as [|[i v] ws IH]; intros z1 z2 H j; [apply H|].
  cbn [zapplyw fold_left fst snd]. apply IH. intros j'. unfold RBa.zset. rewrite H. reflexivity.
Qed.

Lemma applyw_zapplyw : forall ws a z, (forall j, 0 <= j < arr_len a -> arr_get a j = z j) ->
  forall j, 0 <= j < arr_len a -> arr_get (applyw ws a) j = zapplyw ws z j.
Proof.
  induction ws as [|[i v] ws IH]; intros a z H j Hj; [apply H, Hj|].
  rewrite applyw_cons. cbn [zapplyw fold_left fst snd]. fold (zapplyw ws (RBa.zset z i v)).
  rewrite <- (arr_len_set a i v) in Hj. apply (IH _ _); [|exact Hj].
  intros j' Hj'. rewrite arr_len_set in Hj'. rewrite arr_get_set. unfold arr_inb, RBa.zset.
  destruct (Z.eqb_spec i j') as [<-|NE].
  - rewrite Z.eqb_refl. destruct (Z.leb_spec 0 i); [|lia]. destruct (Z.ltb_spec i (arr_len a)); [|lia]. reflexivity.
  - cbn [andb]. destruct (Z.eqb_spec j' i); [congruence|]. apply H, Hj'.
Qed.

Lemma zcount_map : forall n i (f : Z -> Z) b,
  RIT.zcount n i f b = countz b (map (fun k => f (i + Z.of_nat k)) (seq 0 n)).
Proof.
  induction n as [|n IH]; intros i f b; cbn [RIT.zcount seq map].
  - rewrite countz_nil. reflexivity.
  - rewrite countz_cons, IH. rewrite <- seq_shift, map_map. rewrite Z.add_0_r, Z.eqb_sym. f_equal. f_equal.
    apply map_ext. intros k. f_equal. lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* 4.  RT's pre-loop phases                                                  *)
(* ------------------------------------------------------------------------- *)

Section RtPre.
  Variable lens : arr.
  Variable lens_ofs codes : Z.
  Variable ll wl : list Z.
  Variable lensR : RBa.zarr.
  Hypothesis Hcodes : 0 <= codes <= 288.
  Hypothesis Hlens : forall i, lens_ofs <= i < lens_ofs + codes -> 0 <= arr_get lens i <= 15.
  Hypothesis Ell : ll = lens_list lens lens_ofs codes.
  Hypothesis Ewl : wl = wl_of ll.
  Hypothesis Hlr : forall i, 0 <= i < codes -> lensR i = arr_get lens (lens_ofs + i).
  #[local] Set Default Proof Using "Hcodes Hlens Ell Ewl Hlr".

  Let HW := HW lens lens_ofs codes ll wl Hcodes Hlens Ell Ewl.
  Let HL := HL lens lens_ofs codes ll wl Hcodes Hlens Ell Ewl.

  Lemma rt_count : forall l, 0 <= l <= 15 -> RIT.it_count (Z.to_nat codes) 0 lensR RBa.zzero l = W wl l.
  Proof.
    intros l Hl. rewrite RIT.it_count_zzero, zcount_map.
    rewrite (W_count lens lens_ofs codes ll wl Hcodes Hlens Ell Ewl l Hl). rewrite Ell. unfold lens_list.
    f_equal. apply map_ext_in. intros k Hk. apply in_seq in Hk. rewrite Hlr by lia. f_equal; lia.
  Qed.

  Section WithCnt.
    Variable cnt : RBa.zarr.
    Hypothesis HC : forall l, 1 <= l <= 15 -> cnt l = W wl l.
    #[local] Set Default Proof Using "Hcodes Hlens Ell Ewl Hlr HC".

    Lemma rt_findmax : RIT.it_findmax 15 RIT.MAXBITS cnt = MAXL wl.
    Proof.
      pose proof (MAXL_spec wl HW HL) as [M1 [M2 M3]].
      assert (G : forall n m, Z.of_nat n = m -> m <= 15 -> MAXL wl <= m -> RIT.it_findmax n m cnt = MAXL wl).
      { induction n as [|n IH]; intros m Hn Hm HMm; cbn [RIT.it_findmax].
        - lia.
        - rewrite HC by lia. destruct (Z.eq_dec m (MAXL wl)) as [E|E].
          + subst m. rewrite E. destruct (Z.eqb_spec (W wl (MAXL wl)) 0); [specialize (M3 ltac:(lia)); lia | reflexivity].
          + rewrite M2 by lia. cbn [Z.eqb]. apply IH; lia. }
      apply G; unfold RIT.MAXBITS; lia.
    Qed.

    Lemma rt_findmin : 1 <= MAXL wl -> RIT.it_findmin 16 1 (MAXL wl) cnt = MINL wl.
    Proof.
      intros HM. pose proof (MINL_spec wl HW HL HM) as [A [B D]]. pose proof (MAXL_spec wl HW HL) as [M1 _].
      assert (G : forall n m, 1 <= m <= MINL wl -> MINL wl - m < Z.of_nat n ->
                RIT.it_findmin n m (MAXL wl) cnt = MINL wl).
      { induction n as [|n IH]; intros m Hm Hf; cbn [RIT.it_findmin]; [lia|].
        rewrite Z.geb_leb. destruct (Z.leb_spec (MAXL wl) m); [lia|].
        rewrite HC by lia. destruct (Z.eq_dec m (MINL wl)) as [E|E].
        - subst m. destruct (Z.eqb_spec (W wl (MINL wl)) 0); [lia|reflexivity].
        - rewrite D by lia. cbn [Z.eqb]. apply IH; lia. }
      apply G; [lia | cbn; lia].
    Qed.

    Lemma rt_kraft : RIT.it_kraft 15 1 1 cnt = (if LEFT wl <? 0 then None else Some (LEFT wl)).
    Proof.
      pose proof (count_spec lens lens_ofs codes ll wl Hcodes Hlens Ell Ewl) as [_ CC].
      set (C := CNT lens lens_ofs codes) in CC.
      pose proof (Lft_S lens lens_ofs codes ll wl Hcodes Hlens Ell Ewl C CC) as LS.
      pose proof (Lft_15 lens lens_ofs codes ll wl Hcodes Hlens Ell Ewl C CC) as L15.
      pose proof (Lft_neg_persist lens lens_ofs codes ll wl Hcodes Hlens Ell Ewl C CC) as LN.
      pose proof (Lft_0 lens lens_ofs codes ll wl Hcodes Hlens Ell Ewl C CC) as L0.
      assert (G : forall n m v, 1 <= m <= 16 -> Z.of_nat n = 16 - m -> v = Lft wl (m - 1) -> 0 <= v ->
                RIT.it_kraft n m v cnt = (if LEFT wl <? 0 then None else Some (LEFT wl))).
      { induction n as [|n IH]; intros m v Hm Hn Hv Hpos; cbn [RIT.it_kraft].
        - replace (m - 1) with 15 in Hv by lia. rewrite L15 in Hv. subst v.
          destruct (Z.ltb_spec (LEFT wl) 0); [lia|reflexivity].
        - rewrite HC by lia.
          assert (E : v * 2 - W wl m = Lft wl m) by (rewrite (LS m) by lia; subst v; lia). rewrite E.
          destruct (Z.ltb_spec (Lft wl m) 0).
          + pose proof (LN m 15 ltac:(lia) ltac:(lia)) as P. rewrite L15 in P.
            destruct (Z.ltb_spec (LEFT wl) 0); [reflexivity|lia].
          + apply IH; try lia. f_equal. lia. }
      apply G; try lia. rewrite <- L0. f_equal.
    Qed.

    Lemma rt_offs : forall l, 1 <= l <= 15 -> RIT.it_offs 14 1 cnt (RBa.zset RBa.zzero 1 0) l = OFF wl l.
    Proof.
      assert (G : forall n len o, 1 <= len -> len + Z.of_nat n = 15 -> (forall l, 1 <= l <= len -> o l = OFF wl l) ->
                forall l, 1 <= l <= 15 -> RIT.it_offs n len cnt o l = OFF wl l).
      { induction n as [|n IH]; intros len o H1 H2 Ho l Hl; cbn [RIT.it_offs].
        - apply Ho. lia.
        - apply IH; try lia. intros l' Hl'. unfold RBa.zset. destruct (Z.eqb_spec l' (len + 1)) as [->|NE].
          + rewrite Ho, HC by lia. rewrite (OFF_step wl HW HL) by lia. reflexivity.
          + apply Ho. lia. }
      apply G; try lia. intros l Hl. replace l with 1 by lia. rewrite RBa.zset_same. symmetry. apply (OFF_1 wl HW HL).
    Qed.
  End WithCnt.

  Lemma rt_sort_gen : forall n i o w, 0 <= i -> i + Z.of_nat n <= codes ->
    (forall l, 1 <= l <= 15 -> o l = OFF wl l + countz l (firstn (Z.to_nat i) ll)) ->
    (forall j, w j = zapplyw (SW ll wl i) RBa.zzero j) ->
    forall j, snd (RIT.it_sort n i lensR o w) j = zapplyw (SW ll wl (i + Z.of_nat n)) RBa.zzero j.
  Proof.
    ltac2:(KReplay.run1 (kr_t_ITreePre ()) [] "p%1p%2p%3p%4p%5p%6p'2g0000p,4lensp,8lens_ofsp,5codesp,2llp,2wlp,6Hcodesp,5Hlensp,3Ellp,3EwlO9g001FS10g001`S11g002?S12g002_S13p,2llO2S14g003=S15p,5codesO1O3S16Q11g003]Q11Q13Q13Q13i201xpB1120Q13Q13pB1120g004>S17g004ZS18f2O2S19Q17g0058S1:f3g005US1;f4O1O2p,5codesO2Q13g0065S1<Q17g006PS1=g006nS1>O1f0O2Q17f0Q1=g007SS1?Q1?Q1?Q1>O1O1S1@O1O1S1AO2S1BO2S1CQ10Q13f5f1O1Q1:g0088S1Dp,2wlf1O2S1Eg009FS1Ff1g00:WS1GQ13Q15f6O1p,2llO3O2O2O3pB1000i211lpB1121S1HQ13Q10Q13f4f0O1g00;6S1Ig00<TS1Jp,2llp,2wlf6O3g00=cS1Kf0O3O3i221jpB1122S1LQ13Q10Q13g00??S1Mg00?\S1NQ1Ng00A5S1Of8f7p,5lensRf6f5O5f0O4Q1IQ1Jp,2llp,2wlQ1:f7Q1;f8O1O2O3Q1Kf0O3O3pB1122pB1000pB1000pB1000pB1000i231wpB1123i241opB1124i251ipB1125S1Pi261npB0126Q13Q13Q13pB1120Q13Q13pB1120Q19Q17Q1:f3Q1;g00BWS1QO1O2p,5codesO2Q1HQ1LQ13g00C6S1RQ13f7Q13Q10Q13Q1MQ1NQ1Ng00CTS1SQ1NQ1Nf7f6O4f1O4Q1IQ1Jp,2llp,2wlf0O3S1TQ1Kf1O3O3i271zpB0127f1f0O1Q1:f7Q18O2g00D4f7O1O6Q10Q13Q1MQ1NQ1NQ1OQ1Qf7p,5lensRf6f5O5f0O4Q1IQ1Jp,2llp,2wlQ1:f7Q1;Q1QO1O2O3Q1Kf0O3O3epB0122i282HwpB0128i292HopB0129i2:2HnpB012:i2;2HipB012;pB0123pB0124pB0125Q11Q1PQ13Q13Q13pB1120Q13Q13pB1120Q19Q17Q1:f3Q1;g00DUS1Uf5O1O1O2p,5codesO2Q1HQ1LQ13Q1RQ13g00E4S1VQ13p,4lensQ1:p,8lens_ofsf7O2O3S1WQ13Q10Q13f0g00FFS1Xp,2llf8O2O3pB0127Q1RQ13Q1WQ13Q10Q13Q1VQ13p,4lensQ1:p,8lens_ofsf8O2S1YO3S1Zf0O3pB0127g00GUS1[Q13Q1WO2Q1Xp,2llf7O2S1\g00GoS1]p,4lensp,8lens_ofsp,5codesp,2llp,2wlp,6Hcodesp,5Hlensp,3Ellp,3Ewlf7g00ICS1^Q17Q1:f7Q1;Q1Uf9O1O1S1_O2S1`p,5codesO2Q17Q1:f7Q1:Q1;f9O1Q1=Q1>O1O2O2p,5codesO2S1ag00IjS1bQ13Q13Q17Q13f0pB0120Q17Q13Q13g00JOS1cQ17f1f0O2O1i2<1ypB012<pB0120S1dQ1`Q1:f7Q13f0pB0120Q13Q1:f0Q1=Q1>O1O2S1epB0120S1fQ1;f9O1O1S1gO1S1hO2g00JmS1iQ13Q13Q13Q13Q13Q13Q1:Q13f0pB0120Q13f0pB0120Q13f0pB0120Q1:Q13Q13Q1[Q13g00KSQ13Q13g00L6Q1:f1f0O2O4O2i2=1mpB012=pB0126S1jf7f7Q1[Q13f7O2Q1_Q1hg00LZS1kQ11Q13Q13Q13Q1;Q1;Q13f0pB0120Q13f0pB0120Q11Q1[Q13Q1;f0O1O2pB0120S1lQ1Uf9O1Q1gQ1kQ11Q11Q13Q13Q1UQ1;Q1;Q1fg00M?S1mf9Q1;f9O1Q1[Q13Q1;f9O1O2O<O<OBp,5codesp,5codesQ1[Q13p,5codesO2S1nO<f3O4Q1aQ1^Q16Q10Q13Q1;Q14O1S1og00McS1pQ18p,5codesO2S1qO3S1rQ1bQ11Q13Q10Q11O1Q1;Q10Q13O1Q11Q11g00N@Q10Q13Q1;f1O1Q1;f0O1O3Q10Q11f1f0O3g00N]f1f0O2O3pB012<pB0120S1sQ14Q1oQ1[Q13Q1oO2S1tQ15p,5codesO1Q13Q1pQ18f0O2pB0120S1up,5codesO1Q1kQ13Q11Q13Q13Q15Q13f0pB0120Q1;Q1ug00O@S1vp,5codesp,5codesQ1nO<O<S1wf<O4Q1rQ1^Q10Q11Q12Q13p,2wlO2S1xQ1UQ1UQ1UQ1UQ1UQ1UQ1UQ1UQ1UQ1UQ1UQ1UQ1UQ1UQ1UQ1UQ1QO1O1S1yO1S1zO1S1{O1S1|O1S1}O1S1~O1S20O1S21O1O1O1O1O1O1O1S22O3Q10Q13Q1;Q1xO1S23Q1=g00OmS24Q24Q24Q24Q1>O1O1S25O1S26O1O1S27O3S28Q1bQ11Q13Q10Q11O1Q1;Q10Q13O1Q1sQ1xQ23Q1[Q13Q23O2Q22Q27Q1[Q13Q27O2O<p,2HLO4S29Q28g00PRS2:Q1xO1S2;Q17Q18Q23O2S2<Q2:f=O1Q17Q18Q1;f=O1O2Q2:Q14O1S2=Q17Q18Q1oO2S2>g00Q7S2?Q18p,5codesO2S2@g00QYS2AQ1<g00R3S2BQ18p,5codesO2Q10Q13Q1qp,5codesO3O2Q1<Q17p,5codesQ18O2Q10Q13Q1qQ18O3O2O2S2CQ1qQ13Q13Q13Q13g00ROS2Dg00RoS2Eg00S[S2Fg00TGS2GQ13g00U0S2HQ13Q1zO2S2IQ2GQ13Q2HQ13Q1yO2S2JQ2HQ13Q1QO2S2KO3S2LO3g00UYS2MO2g00VES2NQ2EO1O3S2Og00VeS2PQ2EO1g00WES2QQ13g00WcS2RQ13f2O2S2Sf1Q2RQ13f3O2S2TO4S2Ug00XAS2VQ13O1g00X_S2Wg00YCS2XQ13O1g00YnS2Yg00ZMS2ZQ2Zg00ZmS2[g00[MS2\Q2XQ13O1Q2YQ2ZQ2ZQ2[g00\1S2]Q13g00\\S2^Q13Q18O2S2_g00]?S2`g00]fS2aQ13Q1?Q1>O1O2S2bO4g00^IS2cO7g00^iS2dQ2ZO1Q2WQ2XQ13O1Q2YQ2ZQ2ZQ2[Q2\Q2XQ13O1Q2YQ2ZQ2ZQ2[Q2]Q13g00_KS2eQ13Q2aQ13Q1>O2S2fQ2eQ13Q2bQ2^Q13Q1=Q1>O1O2S2gO3O3Q2`Q2aQ13Q24Q1>O1O2S2hO4Q2cO7Q2dQ2ZO1Q2WQ2XQ13O1Q2YQ2ZQ2ZQ2[Q2\Q2XQ13O1Q2YQ2ZQ2ZQ2[Q2]Q13Q2_Q2`Q2fO4Q2cO7S2iQ2dQ2ZO1g00_nS2jQ2XQ13O1Q2YQ2ZQ2ZQ2[Q2iQ2\Q2XQ13O1Q2YQ2ZQ2ZQ2[Q2]Q13Q2fg00`RS2kQ2hO4Q2cO7S2lO7O8S2mO8O8g00a9Q2XQ13O1Q2[O2S2ng00a[f0f2Q1[g00bMS2og00bmS2pO2Q10Q2og00cMf0f2O2Q2pO3dg00d9Q13Q18f1O3O4S2qi2>4__ffpB212>i2?8__varmappB212?i2@5__witpB212@i2A4__x1pB012Ai2B4__x2pB012Bi2C4__x3pB012CQ13Q13Q13Q19Q17Q1:f1Q1:f3Q1=Q1>O1O2S2rO2f2O2Q19Q1<Q17Q18f3O2S2sQ2Bf3f4O2O2pB1000pB1000pB1000pB112ApB112BpB112CS2tf0Q1;fBO1p,5codesf@f4f8f=O6i2D7__arithpB212Di2E2z2pB212Ei2F2H2pB212Fi2G5cstr1pB212Gi2H5cstr0pB212Hi2I4cstrpB212Ii2J3HL0pB212Ji2K5LLen0pB212Ki2L3Hn0pB212LS2uO;O6p,5lensRf7O1p,3Hlrf7Q2uO2O6Q10Q13p,5lensRf7O1Q1\O3p,5HlensQ1YQ1^Q17Q1:f8Q1;Q1Uf:O1O1S2vO2S2wp,5codesO2Q17Q1:f8Q1:Q1;f:O1Q1=Q1>O1O2O2p,5codesO2S2xQ1bQ13Q13Q17Q13f0pB0120Q17Q1dQ2wQ1:f8Q13f0pB0120Q1fQ1;f:O1O1S2yO1S2zO2Q1iQ13Q13Q13Q13Q13Q13Q1:Q13f0pB0120Q13f0pB0120Q13f0pB0120Q1:Q1jf8f8Q1[Q13f8O2Q2vQ2zQ1kQ11Q13Q13Q13Q1;Q1;Q13f0pB0120Q13f0pB0120Q1lQ1Uf:O1Q2yQ1kQ11Q11Q13Q13Q1UQ1;Q1;Q1fQ1mf:Q1;f:O1Q1[Q13Q1;f:O1O2O<O<OBp,5codesp,5codesQ1nO<f4O4Q2xQ1^Q16Q1rQ1wf=O4Q1rQ29Q28Q2;Q2<Q2:f>O1Q17Q18Q1;f>O1O2Q2=Q2>Q2@Q2CQ1qQ13Q13Q13Q13Q13Q2OQ2PQ2EO1Q2QQ13Q2QQ13g00dXS2{Q13O1f2Q2RQ13f4O2S2|O4f1Q2TO4Q2VQ13O1Q2WQ2XQ13O1Q2YQ2ZQ2ZQ2[Q2\Q2XQ13O1Q2YQ2ZQ2ZQ2[Q2]Q13Q2_Q2`Q2aQ13Q24Q1?Q1>O1O1O2S2}O4Q2cO7S2~Q2dQ2ZO1Q2WQ2XQ13O1Q2YQ2ZQ2ZQ2[Q2\Q2XQ13O1Q2YQ2ZQ2ZQ2[Q2]Q13Q2eQ13Q2hQ2eQ13Q2}Q2gO3S30O3Q2`Q2bO4Q2cO7Q2dQ2ZO1Q2WQ2XQ13O1Q2YQ2ZQ2ZQ2[Q2\Q2XQ13O1Q2YQ2ZQ2ZQ2[Q2]Q13Q2_Q2`Q2hO4Q2cO7Q2dQ2ZO1Q2jQ2XQ13O1Q2YQ2ZQ2ZQ2[Q2\Q2XQ13O1Q2YQ2ZQ2ZQ2[Q2]Q13Q2fQ2`Q2eQ13Q2fQ2hO3S31O4Q2cO7Q2\Q2XQ13O1Q2YQ2ZQ2ZQ2[Q2]Q13Q31Q2kQ2eQ13Q2fQ2bO3O4Q2cO7O7O8O8O8Q2nQ2qpB212>pB212?pB212@pB012ApB012BpB012Ci2M4__x4pB012MQ13Q13Q13Q13Q2sQ17Q1:f2Q1:f4Q1=Q1>O1O2S32O2f3O2Q2sQ1<Q17f3Q1:f3f4O2S33O2Q2BQ33Q1:f3f5O2O2O2pB1000pB1000pB1000pB112ApB112BpB112CpB112Mf0Q1;fCO1p,5codesfAp,8lens_ofsf4f8f>O7pB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LO2Q1<Q17Q18Q1ZO2Q17Q1ZQ1AO2O2Q1RQ13Q1VQ13p,4lensQ1:p,8lens_ofsf9O2O3Q13Q1<Q17Q18f0O2S34Q1BO2pB0127f0Q1Xp,2llf9O2S35Q1]p,4lensp,8lens_ofsp,5codesp,2llp,2wlp,6Hcodesp,5Hlensp,3Ellp,3Ewlf9Q1^Q17Q1:f9Q1;Q1Uf;O1O1S36O2S37p,5codesO2Q17Q1:f9Q1:Q1;f;O1Q1=Q1>O1O2O2p,5codesO2S38Q1bQ13Q13Q17Q13f0pB0120Q17Q1dQ37Q1:f9Q13f0pB0120Q1fQ1;f;O1O1S39O1S3:O2Q1iQ13Q13Q13Q13Q13Q13Q1:Q13f0pB0120Q13f0pB0120Q13f0pB0120Q1:Q1jf9f9Q1[Q13f9O2Q36Q3:Q1kQ11Q13Q13Q13Q1;Q1;Q13f0pB0120Q13f0pB0120Q1lQ1Uf;O1Q39Q1kQ11Q11Q13Q13Q1UQ1;Q1;Q1fQ1mf;Q1;f;O1Q1[Q13Q1;f;O1O2O<O<OBp,5codesp,5codesQ1nO<f5O4Q38Q1^Q16Q1rQ1wf>O4Q1rQ29Q28Q2;Q2<Q2:f?O1Q17Q18Q1;f?O1O2Q2=Q2>Q2@Q2CQ1qQ13Q13Q13Q13Q2OQ2PQ2EO1Q2QQ13Q2QQ13Q2{Q13O1f2Q2TO4f1Q2{Q13O1O4Q2VQ13O1Q2WQ2XQ13O1Q2YQ2ZQ2ZQ2[Q2~Q2dQ2ZO1Q2WQ2XQ13O1Q2YQ2ZQ2ZQ2[Q2\Q2XQ13O1Q2YQ2ZQ2ZQ2[Q2]Q13Q2eQ13Q2fQ30O3Q2`Q2hO4Q2cO7Q2dQ2ZO1Q2mO8O8Q2nQ2qpB212>pB212?pB212@pB012ApB012BpB012CQ2tf0Q1;fDO1p,5codesfBf4f8f?O6pB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LO;O6Q1<Q17Q18Q35O2Q17Q35Q1AO2O2Q1RQ13Q1Xp,2llf:O2Q13Q10Q13Q1MQ1NQ1NQ2og00e6S3;Q1NQ1NO2S3<g00eVS3=f0Q18O2S3>Q1Of=Q1:f;Q1=Q1>O1O2S3?p,5lensRf:f9O5Q1Of=Q3?p,5lensRg00f3S3@f:f0Q1:f:f0O1Q1=Q1>O1O2O3Q3@f9f:f0O1f;O3O5n0100000020000f4O4Q1IQ1Jp,2llp,2wlQ1:f;Q1;Q1Uf=O1O1O2S3AO3Q1Kf4O3O3pB0127g00gLS3BQ10Q13Q1:Q1:f:Q1=Q1>O1O2Q1;f<O1O2S3CQ1:f:Q1;Q1Uf<O1O1S3DO2S3EO3S3FQ10Q13Q3CQ1:f:Q1:Q1;f<O1Q1=Q1>O1O2S3GO2S3HO3Q1bQ13Q13Q10Q13O1Q13f0pB0120Q10Q13O1Q13Q13Q1cQ10Q13f1f0O3O1pB012<pB0120Q3CQ3CQ1[Q13Q3CO2Q3EQ3HQ1iQ13Q13Q13Q13Q13Q13Q1:Q13f0pB0120Q13f0pB0120Q13f0pB0120Q1:Q1jf:f:Q1[Q13f:O2S3IQ3DQ3GQ1kQ11Q13Q13Q13Q1;Q1;Q13f0pB0120Q13f0pB0120Q1lQ1Uf<O1Q3GQ1kQ11Q11Q13Q13Q1UQ1;Q1;Q1fQ1mf<Q1;f<O1Q1[Q13Q1;f<O1O2O<S3JO<OBO<Q1^Q17Q3Ep,5codesO2Q17Q3Hp,5codesO2S3KQ1bQ13Q13Q17Q13f0pB0120Q17Q1dQ3EQ1:f:Q13f0pB0120Q1fQ1;f<O1O1S3LO1S3MO2Q1iQ13Q13Q13Q13Q13Q13Q1:Q13f0pB0120Q13f0pB0120Q13f0pB0120Q1:Q1jf:f:Q3IQ3DQ3MQ1kQ11Q13Q13Q13Q1;Q1;Q13f0pB0120Q13f0pB0120Q1lQ1Uf<O1Q3LQ3JO<OBp,5codesp,5codesQ1nO<f6O4Q3KQ1^Q16Q1rQ1wf?O4Q1rQ29Q28Q2;Q2<Q2:f@O1Q17Q18Q1;f@O1O2Q2=Q2>Q2@Q2CQ1qQ13Q13Q13Q2NQ2EO1Q2PQ2EO1Q2QQ13Q2Sf1Q2{Q13O1O4S3NQ2VQ13O1Q2\Q2XQ13O1Q2YQ2ZQ2ZQ2[Q2]Q13Q2eQ13Q2eQ13Q2fQ2gO3S3OQ2hO3S3Pg00h7S3QQ2eQ13Q2fQ2eQ13Q2hQ2gO3O3S3RO4Q2cO7Q2nQ2qpB212>pB212?pB212@pB012ApB012BQ13Q13Q10Q13Q1:Q1ef1O2Q1:f0Q1:f1Q1=Q1>O1O2S3SO2S3TO3pB112ApB112Bf0Q1;fEO1fCO2pB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LO4Q3Fg00h^S3UQ13Q1:Q3?Q1;f=O1O2Q13Q10Q13Q1MQ1NQ1NQ2oQ3<Q3=Q1Xp,2llf<O2S3VQ18O2S3WQ1Of>Q1:f<Q1=Q1>O1O2S3Xp,5lensRf;f:O5Q1Of>Q3Xp,5lensRQ3@f;Q3VQ1:f;Q3VO1S3YQ1=Q1>O1O2O3Q3@f:Q3Yf<O3O5n0100000020000f5O4Q1IQ1TQ1Kf5O3O3pB0127g00i:S3ZQ1Xp,2llf;O2S3[Q18O2g00i\S3\Q10Q13Q3[Q18O3Q3=Q3[Q18O2O2Q3WQ2oQ3\Q10Q13Q1Xp,2llf=O2Q18O3Q10Q13Q1MQ1NQ1NQ2oQ3<f1Q1OfAQ1:f?Q1=Q1>O1O2S3]p,5lensRf>f=O5Q1OfAQ3]p,5lensRQ3@f>Q1Xp,2llf?O2S3^Q1:f>Q3^O1S3_Q1=Q1>O1O2O3S3`Q3@f=Q3_f?O3S3aO5n0100000020000f8O4Q1IQ1Jp,2llp,2wlQ1:Q3]Q1;fAO1O2O3Q1Kf8O3O3f1Q10Q13Q1Xp,2llf>O2Q18O3S3bf@Q3]f>f=Q1^Q17Q1:f?Q1;Q1UfAO1O1S3cO2S3dp,5codesO2Q17Q1:f?Q1:Q1;fAO1Q1=Q1>O1O2O2p,5codesO2S3eQ1bQ13Q13Q17Q13f0pB0120Q17Q1dQ3dQ1:f?Q13f0pB0120Q1fQ1;fAO1O1S3fO1S3gO2Q1iQ13Q13Q13Q13Q13Q13Q1:Q13f0pB0120Q13f0pB0120Q13f0pB0120Q1:Q1jf?f?Q1[Q13f?O2Q3cQ3gQ1kQ11Q13Q13Q13Q1;Q1;Q13f0pB0120Q13f0pB0120Q1lQ1UfAO1Q3fQ1kQ11Q11Q13Q13Q1UQ1;Q1;Q1fQ1mfAQ1;fAO1Q1[Q13Q1;fAO1O2O<O<OBp,5codesp,5codesQ1nO<f;O4S3hQ3eQ1^Q16Q1rQ1wfDO4S3iQ1rQ29Q28Q2;Q2<Q2:fEO1Q17Q18Q1;fEO1O2S3jQ2=Q2>Q2@Q2CQ1qQ13Q13Q2NQ2EO1Q2PQ2EO1Q2RQ13f1O2S3kQ2VQ13O1Q2WQ2XQ13O1Q2YQ2ZQ2ZQ2[Q2iQ2dQ2ZO1Q2\Q2XQ13O1Q2YQ2ZQ2ZQ2[Q2]Q13Q2_Q2`Q3OO4Q2cO7O8Q2nQ2qpB212>pB212?pB212@pB012AQ13Q34Q17Q18Q3SO2pB1000pB112Af0fHfEO2pB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LS3lQ3hQ3eQ3iQ1rQ29Q28Q2;Q2<Q2:fEO1Q3jQ2=Q2>Q2@Q2CQ1qQ13Q13Q13Q13Q2NQ2EO1Q2PQ2EO1Q2UQ2VQ13O1Q2WQ2XQ13O1Q2YQ2ZQ2ZQ2[Q2\Q2XQ13O1Q2YQ2ZQ2ZQ2[Q2]Q13Q3RQ2`Q2bO4Q2cO7S3mQ2dQ2ZO1Q2\Q2XQ13O1Q2YQ2ZQ2ZQ2[Q2]Q13Q3PQ2`Q2bO4Q2cO7S3nO8Q2nQ2qpB212>pB212?pB212@pB012ApB012BpB012CQ13Q13Q13Q17Q3Tf2O2S3oQ17Q1:Q3Sf2O2f3O2pB1000pB112ApB112BpB112Cf0p,5codesQ1;fJO1fHf8O4pB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LQ13Q1CQ1RQ13Q1:Q1EQ1Ff1Q1GQ13Q15fAO1p,2llO3S3pO2O2Q13Q10Q13f0Q1:Q1Dp,2wlf2O2Q1Ff2Q1GQ13Q15Q1:fBQ1=Q1>O1O2O1S3qp,2llO3O2O2O3pB0127Q3BQ10Q11Q1UQ15fAO1O1S3rQ15Q1:fAQ1=Q1>O1O2S3sO1S3tO3S3uQ10Q13Q1:Q1pQ18fAO2S3vQ1=Q1>O1O2S3wQ1pQ18Q3sO2S3xO3S3yQ1bQ11Q13Q10Q11O1Q1;Q10Q13O1Q1sQ3rQ3wQ1kQ11Q11Q13Q13Q1UQ1;Q1;Q1fQ1mQ15fAO1Q3vQ1kQ13Q11Q13Q13Q15Q13f0pB0120Q1;Q1uQ1vfAfAQ1[Q13fAO2S3zO<O<Q3tQ3xQ1kQ13Q11Q13Q13Q15Q13f0pB0120Q1;Q1uQ1vQ3sQ3sQ1[Q13Q3sO2O<O<S3{Q1^Q17Q1:fAQ1;Q1UfCO1O1S3|O2S3}p,5codesO2Q17Q1:fAQ1:Q1;fCO1Q1=Q1>O1O2O2p,5codesO2S3~Q1bQ13Q13Q17Q13f0pB0120Q17Q1dQ3}Q1:fAQ13f0pB0120Q1fQ1;fCO1O1S40O1S41O2Q1iQ13Q13Q13Q13Q13Q13Q1:Q13f0pB0120Q13f0pB0120Q13f0pB0120Q1:Q1jfAfAQ3zQ3|Q41Q1kQ11Q13Q13Q13Q1;Q1;Q13f0pB0120Q13f0pB0120Q1lQ1UfCO1Q40Q1kQ11Q11Q13Q13Q1UQ1;Q1;Q1fQ1mfCQ1;fCO1Q1[Q13Q1;fCO1O2O<O<OBp,5codesp,5codesQ1nO<f=O4S42Q3~Q1^Q16Q1rQ1wfFO4S43Q1rQ29Q28Q2;Q2<Q2:fGO1Q17Q18Q1;fGO1O2S44Q2=Q2>Q2?Q18Q1:fGQ1=Q1>O1O2S45O2S46Q2AQ1<Q2BQ18Q45O2Q10Q13Q1pQ18Q45O2S47Q45O3O2Q1<Q17Q45Q18O2Q10Q13Q47Q18O3O2O2S48Q1pQ18Q1:fHQ1=Q1>O1O2O2S49Q13Q2?Q18fIO2S4:Q2AQ1<Q2BQ18fIO2Q10Q13Q1pQ18fIO2S4;fIO3O2Q1<Q17fIQ18O2Q10Q13Q4;Q18O3O2O2S4<Q1pQ18fJO2S4=Q13Q2@Q2CQ1qQ13p-0p-0Q13Q13Q13Q13Q13Q2DQ2EQ2FQ2GQ13Q2HQ13Q1~O2S4>Q2GQ13g00j?S4?Q13g00jhQ13g00kIQ1>O1O2S4@Q2HQ13Q1}O2S4AO3S4BQ2GQ13Q2HQ13Q1{O2S4CQ2KO3S4DO3S4EO3Q2MO2Q2DQ2EQ2FQ2GQ13Q4AQ2GQ13Q2HQ13Q1UQ1QO1O2S4FQ2GQ13Q4?Q13Q4@Q4CO3Q2KO3S4GO3O3Q2MO2Q2DQ2EQ2FQ2GQ13Q4AQ4GO3Q2MO2Q2DQ2EQ2FQ4EQ2MO2Q2NQ2EO1O3O3O3O3Q2PQ2EO1Q2QQ13Q2QQ13Q2QQ13Q2RQ13f5O2S4Hf4Q2{Q13O1O4f2Q2{Q13O1O4S4If1Q2TO4Q2VQ13O1Q2WQ2XQ13O1Q2YQ2ZQ2ZQ2[g00kgS4JQ2XQ13O1Q2YQ2ZQ2ZQ2[Q2jQ2XQ13O1Q2YQ2ZQ2ZQ2[g00lKS4KQ2XQ13O1Q2YQ2ZQ2ZQ2[f7O6Q2\Q2XQ13O1Q2YQ2ZQ2ZQ2[Q2]Q13Q2fQ3QQ2aQ13Q25O2S4LO4Q2cO7S4MO7Q2jQ2XQ13O1Q2YQ2ZQ2ZQ2[Q2\Q2XQ13O1Q2YQ2ZQ2ZQ2[Q2]Q13Q4LQ2`Q2_O4Q2cO7Q2\Q2XQ13O1Q2YQ2ZQ2ZQ2[Q2]Q13Q2fQ3QQ2_O4Q2cO7S4NO7S4OO7Q2dQ2ZO1Q2WQ2XQ13O1Q2YQ2ZQ2ZQ2[Q4JQ2XQ13O1Q2YQ2ZQ2ZQ2[Q2jQ2XQ13O1Q2YQ2ZQ2ZQ2[Q2\Q2XQ13O1Q2YQ2ZQ2ZQ2[Q2]Q13Q2_Q2kQ2eQ13Q4LQ2gO3S4PO4Q2cO7Q2\Q2XQ13O1Q2YQ2ZQ2ZQ2[Q2]Q13Q2hQ3QQ4PO4Q2cO7O7S4QQ2jQ2XQ13O1Q2YQ2ZQ2ZQ2[Q2\Q2XQ13O1Q2YQ2ZQ2ZQ2[Q2]Q13Q4PQ2`Q2_O4Q2cO7S4RQ4KQ2XQ13O1Q2YQ2ZQ2ZQ2[f8O6S4SO7O7Q2dQ2ZO1Q2WQ2XQ13O1Q2YQ2ZQ2ZQ2[Q2\Q2XQ13O1Q2YQ2ZQ2ZQ2[Q2]Q13Q2_Q2`Q2aQ13Q26O2S4TO4Q2cO7S4UQ2dQ2ZO1Q2WQ2XQ13O1Q2YQ2ZQ2ZQ2[Q2\Q2XQ13O1Q2YQ2ZQ2ZQ2[Q2]Q13Q2eQ13Q4LQ2eQ13Q4TQ2gO3O3Q2`Q2bO4Q2cO7S4VQ2dQ2ZO1Q2WQ2XQ13O1Q2YQ2ZQ2ZQ2[Q2\Q2XQ13O1Q2YQ2ZQ2ZQ2[Q2]Q13Q2_Q2`Q4LO4Q2cO7S4WQ2dQ2ZO1Q2\Q2XQ13O1Q2YQ2ZQ2ZQ2[Q2]Q13Q3OQ3QQ2hO4Q2cO7O8S4XO8O8O8O8Q2nQ2qpB212>pB212?pB212@pB012ApB012BpB012CpB012Mi2N4__x5pB012Ni2O4__p1pB012Oi2P4__p2pB012Pp-0p-0Q13Q13Q13Q13Q13Q2AQ1<f5Q10Q13f0f3O3S4YO2Q1<Q17f3Q18O2Q10Q13f0Q18O3S4ZO2S4[O2Q2AQ1<Q2BQ18Q32O2Q10Q13f2Q32O3O2S4\Q1<Q17Q32Q18O2S4]f7O2O2Q17Q18f6O2S4^Q17Q1:f6Q1:f7Q1=Q1>O1O2S4_O2f5O2Q17Q18f7O2S4`Q10Q13Q1:f5Q1=Q1>O1O2f6O3pB1000pB1000pB1000pB1000pB1000pB112ApB112BpB112CpB112MpB112NpB112OpB112Pf0Q10Q13f5Q18O3S4aQ2BQ18fNO2S4bQ1;fPO1fNp,5codesf5f3f4f6f8f<fKO<pB212Di2Q2z4pB212Qi2R2H4pB212Ri2S2z3pB212Si2T2H3pB212TpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LO4Q3uQ3UQ11Q1UQ15fBO1O1S4cQ11Q10Q13Q1:Q1Dp,2wlf3O2S4dQ1Ff3Q1GQ13Q15fCO1p,2llO3O2S4eO2S4fQ1:Q4dQ1Ff3Q1GQ13f0p,2llO3O2O2S4gO3pB0126Q1RQ13Q1:Q1Ff2Q1GQ13Q15fBO1p,2llO3O2Q2oQ13Q3=f2g00loQ13Q15fBO1p,2llQ18O4O2Q1=Q1>O1Q18n0100000020000O2S4hQ13Q10Q13Q4fQ1:Q4df0O2S4iO3pB0127Q1RQ13Q18Q13Q10Q13Q4fQ1:Q4dQ1:Q4eQ2oQ13Q3=f3f0O2Q1=Q1>O1Q18n0100000020000O2O2O3pB0127Q3Zf2Q18O2Q3\Q10Q13f2Q18O3S4jQ3=f2Q18O2O2Q3=f3Q18O2Q2oQ3\Q10Q13f4Q18O3S4kQ10Q13Q1:Q1Dp,2wlf6O2S4lQ1Ff6Q1GQ13Q15fFO1p,2llO3O2S4mO2S4nQ1:Q4lQ1:Q4mQ2oQ13f1Q1=Q1>O1Q18n0100000020000O2O2S4oO3f1Q4aQ1^Q17Q1:fFQ1;Q1UfHO1O1S4pO2S4qp,5codesO2Q17Q1:fFQ1:Q1;fHO1Q1=Q1>O1O2O2p,5codesO2S4rQ1bQ13Q13Q17Q13f0pB0120Q17Q1dQ4qQ1:fFQ13f0pB0120Q1fQ1;fHO1O1S4sO1S4tO2Q1iQ13Q13Q13Q13Q13Q13Q1:Q13f0pB0120Q13f0pB0120Q13f0pB0120Q1:Q1jfFfFQ1[Q13fFO2Q4pQ4tQ1kQ11Q13Q13Q13Q1;Q1;Q13f0pB0120Q13f0pB0120Q1lQ1UfHO1Q4sQ1kQ11Q11Q13Q13Q1UQ1;Q1;Q1fQ1mfHQ1;fHO1Q1[Q13Q1;fHO1O2O<O<OBp,5codesp,5codesQ1nO<fBO4S4uQ4rQ1^Q16Q1rQ1wfKO4S4vQ1rQ29Q28Q2;Q2<Q2:fLO1Q17Q18Q1;fLO1O2S4wQ2=Q2>Q2@Q2CQ1qQ13p-0Q13Q13Q13Q2NQ2EO1Q2PQ2EO1Q2QQ13Q2Sf1Q2QQ13Q2{Q13O1f3Q2TO4O4Q2VQ13O1Q2WQ2XQ13O1Q2YQ2ZQ2ZQ2[Q2\Q2XQ13O1Q2YQ2ZQ2ZQ2[Q2]Q13Q2aQ13Q1@O2S4xQ3QQ2_O4Q2cO7Q2dQ2ZO1Q2WQ2XQ13O1Q2YQ2ZQ2ZQ2[Q2jQ2XQ13O1Q2YQ2ZQ2ZQ2[Q2\Q2XQ13O1Q2YQ2ZQ2ZQ2[Q2]Q13Q2gQ2`Q4xO4Q2cO7Q4KQ2XQ13O1Q2YQ2ZQ2ZQ2[f5O6O7Q2dQ2ZO1Q2\Q2XQ13O1Q2YQ2ZQ2ZQ2[Q2]Q13Q31Q3QQ3RO4Q2cO7O8O8Q2nQ2qpB212>pB212?pB212@pB012ApB012BpB012CpB012Op-0Q13Q13Q13Q4jQ1<Q17Q1=Q1>O1f3O2S4yf4O2Q10Q13Q1:f2f3O2Q1:f2Q2rO2O3pB1000pB1000pB112ApB112BpB112CpB112Of0Q17f?Q1AO2f?Q1Ff?Q1GQ13Q15fOO1p,2llO3O2S4zQ1Dp,2wlf?O2S4{f9f>O6pB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212Li2U1epB012Uf0O1g00mKS4|Q4aO1Q4uQ4rQ4vQ1rQ29Q28Q2;Q2<Q2:fLO1Q4wQ2=Q2>Q2@Q2CQ1qQ13Q13Q13Q2NQ2EO1Q2PQ2EO1Q3NQ2VQ13O1Q2\Q2XQ13O1Q2YQ2ZQ2ZQ2[Q2]Q13Q31Q3QQ2eQ13Q2fQ2eQ13Q2hQ2_O3O3O4Q2cO7Q2nQ2qpB212>pB212?pB212@pB012ApB012BQ13Q13Q10Q13Q1:f0f1O2S4}Q1:f0Q1:f1Q18O2O2O3pB112ApB112Bf0Q4zQ4{O2pB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LS4~i2V2n0pB012Vf0O1i2W1bi2X1rn10212W12X00021112U11126pB212WpB212XQ1Xp,2llfBO2S50f3O6Q1Ff2Q1GQ13Q4cp,2llO3O2S51g00mdS52f2p,2llQ15fBO1Q3Bg00o>S53Q15fBO1Q14O2S54Q2BQ1pQ18fBO2S55Q1oO2S56Q1bQ11Q13Q53Q1;Q2Bg00oVQ15fBO1Q55Q1kQ13Q11Q13Q13Q15Q13f0pB0120Q1;Q1uQ1vfBfBQ1[Q13fBO2S57O<Q14Q1oQ1tO<S58Q1^Q17Q1:fBQ1;Q1UfDO1O1S59O2S5:p,5codesO2Q17Q1:fBQ1:Q1;fDO1Q1=Q1>O1O2O2p,5codesO2S5;Q1bQ13Q13Q17Q13f0pB0120Q17Q1dQ5:Q1:fBQ13f0pB0120Q1fQ1;fDO1O1S5<O1S5=O2Q1iQ13Q13Q13Q13Q13Q13Q1:Q13f0pB0120Q13f0pB0120Q13f0pB0120Q1:Q1jfBfBQ57Q59Q5=Q1kQ11Q13Q13Q13Q1;Q1;Q13f0pB0120Q13f0pB0120Q1lQ1UfDO1Q5<Q1kQ11Q11Q13Q13Q1UQ1;Q1;Q1fQ1mfDQ1;fDO1Q1[Q13Q1;fDO1O2O<O<OBp,5codesp,5codesQ1nO<f>O4S5>Q5;Q1^Q16Q1rQ1wfGO4S5?Q1rQ29Q28Q2;Q2<Q2:fHO1Q17Q18Q1;fHO1O2S5@Q2=Q2>Q2?Q18fHO2S5AQ2AQ1<Q2BQ18fHO2Q10Q13Q1pQ18fHO2S5BfHO3O2Q1<Q17fHQ18O2Q10Q13Q5BQ18O3O2O2S5CQ4;Q13Q2@Q2CQ1qQ13p-0p-0Q13Q13Q13Q13Q13Q13Q2DQ2EQ2FQ2GQ13Q4AQ2GQ13Q4CQ2GQ13Q2JQ4FO3O3S5DO3Q2MO2Q2DQ2EQ2FQ2GQ13Q4>Q5DO3Q2MO2Q2DQ2EQ2FQ2GQ13Q4?Q13Q4@Q4>O3Q2GQ13Q2HQ13Q1|O2S5EQ2GQ13Q4CQ2GQ13Q4?Q13Q4@Q2IO3S5FQ2LO3O3O3O3Q2MO2Q2DQ2EQ2FQ2GQ13Q4>Q2GQ13Q4BQ2GQ13Q5EQ2GQ13Q5FQ2KO3O3O3O3Q2MO2Q2NQ2EO1O3O3O3O3Q2PQ2EO1Q2QQ13Q4If1Q2QQ13Q2QQ13Q2RQ13f6O2S5Gf6Q2{Q13O1O4f3Q2{Q13O1O4O4Q2VQ13O1Q2WQ2XQ13O1Q2YQ2ZQ2ZQ2[Q4JQ2XQ13O1Q2YQ2ZQ2ZQ2[Q2jQ2XQ13O1Q2YQ2ZQ2ZQ2[Q2\Q2XQ13O1Q2YQ2ZQ2ZQ2[Q2]Q13Q2_Q2kQ2bO4Q2cO7Q2\Q2XQ13O1Q2YQ2ZQ2ZQ2[Q2]Q13Q2aQ13Q1?Q25O1O2S5HQ3QQ2bO4Q2cO7O7S5IQ2jQ2XQ13O1Q2YQ2ZQ2ZQ2[Q2\Q2XQ13O1Q2YQ2ZQ2ZQ2[Q2]Q13Q2bQ2`Q2_O4Q2cO7S5JQ4SO7O7Q2dQ2ZO1Q2WQ2XQ13O1Q2YQ2ZQ2ZQ2[Q4JQ2XQ13O1Q2YQ2ZQ2ZQ2[Q2jQ2XQ13O1Q2YQ2ZQ2ZQ2[Q2\Q2XQ13O1Q2YQ2ZQ2ZQ2[Q2]Q13Q2_Q2kQ4LO4Q2cO7Q4MO7S5KQ2jQ2XQ13O1Q2YQ2ZQ2ZQ2[Q4KQ2XQ13O1Q2YQ2ZQ2ZQ2[f9O6S5LQ4NO7O7Q2dQ2ZO1Q2WQ2XQ13O1Q2YQ2ZQ2ZQ2[Q4UQ2dQ2ZO1Q2WQ2XQ13O1Q2YQ2ZQ2ZQ2[Q2\Q2XQ13O1Q2YQ2ZQ2ZQ2[Q2]Q13Q2hQ3QQ5HO4Q2cO7S5MQ2dQ2ZO1Q2WQ2XQ13O1Q2YQ2ZQ2ZQ2[Q4VQ2dQ2ZO1Q2WQ2XQ13O1Q2YQ2ZQ2ZQ2[Q4WQ2dQ2ZO1Q2lO8S5NO8O8O8O8O8Q2nQ2qpB212>pB212?pB212@pB012ApB012BpB012CpB012MpB012Ni2Y4__x6pB012YpB012OpB012Pp-0p-0Q13Q13Q13Q13Q13Q13Q2AQ1<Q2BQ18f2O2S5OQ10Q13f5f2O3O2Q1<Q17f2Q18O2S5Pf6O2O2Q2AQ1<Q2BQ18f4O2Q10Q13f1f4O3O2S5QQ1<f8Q10Q13f1Q18O3S5RO2O2Q4^Q10Q13f4f8O3Q17Q1:f7Q1:f8Q1=Q1>O1O2S5SO2f6O2Q17Q18f8O2Q2Bf6f7O2pB1000pB1000pB1000pB1000pB1000pB1000pB112ApB112BpB112CpB112MpB112NpB112YpB112OpB112Pf0Q17fMQ18O2S5TQ5Rf1Q1;fOO1fMp,5codesQ1of3f2f4f6f9f:fJO>pB212DpB212SpB212TpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LO4O4O6Q3qf0O6i2Z1HpB212Zf@f1O1f<f1Q42Q3~Q43Q1rQ29Q28Q2;Q2<Q2:fGO1Q44Q2=Q2>Q2@Q2CQ1qQ13Q13Q2NQ2EO1Q2PQ2EO1Q3kQ2VQ13O1Q2WQ2XQ13O1Q2YQ2ZQ2ZQ2[Q2jQ2XQ13O1Q2YQ2ZQ2ZQ2[Q2\Q2XQ13O1Q2YQ2ZQ2ZQ2[Q2]Q13Q2gQ2`Q2fO4Q2cO7Q2\Q2XQ13O1Q2YQ2ZQ2ZQ2[Q2]Q13Q2fQ2`Q2^Q13Q1AO2O4Q2cO7S5UO7S5VQ2dQ2ZO1Q5VO8Q2nQ2qpB212>pB212?pB212@pB012AQ13Q1CQ1<Q17Q1=Q1>O1f1O2Q17f1Q1AO2S5WO2pB1000pB112Af0f:f9O2pB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LO2O6i2[3Hl'pB012[i2\2l'pB012\Q13Q1RQ2PQ3;Q13Q13O2S5XO1S5Yg0108S5ZQ5XQ1Jp,2llp,2wlf@O3S5[Q2oQ5YQ3=Q1Xp,2llf@O2S5\Q18O2S5]Q2NQ5XO1S5^Q2DQ5XQ1SQ13Q13Q1:Q1Dp,2wlQ5\O2Q1FQ5\Q1GQ13Q15f@O1p,2llO3S5_O2O2f@O4Q5^O3n0100000020000O3S5`Q5YQ10Q13f?f1O1Q1If0Q1Kf1O3S5aO3pB0121S5bQ1RQ13Q18Q13Q10Q13f?f1O1Q1IQ5ZQ5XQ1Jp,2llp,2wlfAO3Q2oQ5YQ3>Q5^Q2DQ5XQ1SQ13Q13Q1:Q1Dp,2wlf0O2Q1Ff0Q3pO2O2fAO4Q5^O3n0100000020000O3Q1Kf1O3O3pB0127Q1RQ5YQ5[Q5bf:f0O1Q5ZQ5XQ5[Q5^O3g010UQ5XQ5[O2O6Q10Q13f>f0O1Q1IQ5ZQ5XQ5[Q2oQ5YQ3=Q18Q18O2Q5^Q2DQ5XQ1SQ13Q13Q1:Q1Dp,2wlQ18O2Q1FQ18Q5_O2O2f@O4Q5^O3n0100000020000O3Q1Kf0O3O3eQ5\f1O6Q1Jp,2llp,2wlQ1:f@Q1=Q1>O1O2O3S5cg0113p,4lensp,8lens_ofsp,5codesp,2llp,2wlp,6Hcodesp,5Hlensp,3Ellp,3Ewlf@Q1^Q17Q1:f@Q1;Q1UfBO1O1S5dO2S5ep,5codesO2Q17Q1:f@Q1:Q1;fBO1Q1=Q1>O1O2O2p,5codesO2S5fQ1bQ13Q13Q17Q13f0pB0120Q17Q1dQ5eQ1:f@Q13f0pB0120Q1fQ1;fBO1O1S5gO1S5hO2Q1iQ13Q13Q13Q13Q13Q13Q1:Q13f0pB0120Q13f0pB0120Q13f0pB0120Q1:Q1jf@f@Q1[Q13f@O2Q5dQ5hQ1kQ11Q13Q13Q13Q1;Q1;Q13f0pB0120Q13f0pB0120Q1lQ1UfBO1Q5gQ1kQ11Q11Q13Q13Q1UQ1;Q1;Q1fQ1mfBQ1;fBO1Q1[Q13Q1;fBO1O2O<O<OBp,5codesp,5codesQ1nO<f<O4Q5fQ1^Q16Q1rQ1wfEO4Q1rQ29Q28Q2;Q2<Q2:fFO1Q17Q18Q1;fFO1O2Q2=Q2>Q2@Q2CQ1qQ13Q13Q2NQ2EO1Q2PQ2EO1Q3kQ2VQ13O1Q2WQ2XQ13O1Q2YQ2ZQ2ZQ2[Q2iQ2dQ2ZO1Q2iO8Q2nQ2qpB212>pB212?pB212@pB012AQ13Q34Q17Q18f1O2S5ipB1000pB112Af0fIfFO2pB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LO;S5jO6i2]2j'pB012]f8O8i2^2Z0pB012^f0O1Q4|Q3bO1f@Q3]Q3`Q3aQ3lQ3hQ3eQ3iQ1rQ29Q28Q2;Q2<Q2:fEO1Q3jQ2=Q2>Q2@Q2CQ1qQ13p-0Q13Q13Q13Q13Q2NQ2EO1Q2PQ2EO1Q2QQ13Q2Sf1Q2QQ13Q2|f3Q2{Q13O1O4O4Q2VQ13O1Q2WQ2XQ13O1Q2YQ2ZQ2ZQ2[Q3mQ2dQ2ZO1Q2WQ2XQ13O1Q2YQ2ZQ2ZQ2[g012GS5kQ2XQ13O1Q2YQ2ZQ2ZQ2[Q2\Q2XQ13O1Q2YQ2ZQ2ZQ2[Q2]Q13Q2aQ13Q1?Q24Q1>O1O1O2S5lQ3QQ2_O4Q2cO7O6S5mQ2dQ2ZO1Q2WQ2XQ13O1Q2YQ2ZQ2ZQ2[Q2jQ2XQ13O1Q2YQ2ZQ2ZQ2[Q2\Q2XQ13O1Q2YQ2ZQ2ZQ2[Q2]Q13Q2_Q2`Q5lO4Q2cO7S5nQ4KQ2XQ13O1Q2YQ2ZQ2ZQ2[f6O6O7Q2dQ2ZO1Q3nO8O8O8Q2nQ2qpB212>pB212?pB212@pB012ApB012BpB012CpB012MpB012Op-0Q13Q13Q13Q13Q3oQ4kg012kS5opB1000Q1<Q17Q18f5O2f6O2Q17Q1:Q2rf4O2f5O2pB1000pB1000pB1000pB112ApB112BpB112CpB112MpB112Of0Q17Q1Xp,2llfHO2S5pQ1AO2Q5pp,5codesQ1;fJO1fHf8f9f>O8pB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LQ13Q1CQ3BQ3uQ3yQ3{Q42Q3~Q43Q1rQ29Q28Q2;Q2<Q2:fGO1Q44Q2=Q2>Q46Q48Q49Q13Q4:Q4<Q4=Q13Q2@Q2CQ1qQ13p-0p-0p-0Q13Q13Q13Q13Q13Q13Q2DQ2EQ2FQ2GQ13Q2HQ13Q20O2S5qQ2GQ13Q4FQ2GQ13Q4BQ2KO3S5rO3O3Q2MO2Q2DQ2EQ2FQ2GQ13Q2HQ13Q21O2S5sQ2GQ13Q4?Q13Q4@Q5qO3S5tQ2GQ13Q4AQ2KO3O3S5uO3Q2MO2Q2DQ2EQ2FQ5uQ2MO2Q2DQ2EQ2FQ2GQ13Q5qQ5rO3Q2MO2Q2NQ2EO1O3O3O3O3Q2PQ2EO1Q2QQ13Q2QQ13Q2QQ13Q5Gf4Q2{Q13O1O4f2Q4HO4S5vf1Q2TO4Q2VQ13O1Q2WQ2XQ13O1Q2YQ2ZQ2ZQ2[Q4JQ2XQ13O1Q2YQ2ZQ2ZQ2[Q2jQ2XQ13O1Q2YQ2ZQ2ZQ2[Q4SQ4MO7Q4OO7Q2dQ2ZO1Q2WQ2XQ13O1Q2YQ2ZQ2ZQ2[Q4JQ2XQ13O1Q2YQ2ZQ2ZQ2[Q4QQ2jQ2XQ13O1Q2YQ2ZQ2ZQ2[Q4RQ5LO7O7Q2dQ2ZO1Q2WQ2XQ13O1Q2YQ2ZQ2ZQ2[Q4UQ2dQ2ZO1Q2WQ2XQ13O1Q2YQ2ZQ2ZQ2[Q4VQ2dQ2ZO1Q2WQ2XQ13O1Q2YQ2ZQ2ZQ2[Q5kQ2XQ13O1Q2YQ2ZQ2ZQ2[Q2\Q2XQ13O1Q2YQ2ZQ2ZQ2[Q2]Q13Q2}Q3QQ2_O4Q2cO7O6S5wQ2dQ2ZO1Q2WQ2XQ13O1Q2YQ2ZQ2ZQ2[Q2jQ2XQ13O1Q2YQ2ZQ2ZQ2[Q2~Q4KQ2XQ13O1Q2YQ2ZQ2ZQ2[f:O6S5xO7Q2dQ2ZO1Q4XO8O8O8O8O8O8Q2nQ2qpB212>pB212?pB212@pB012ApB012BpB012CpB012MpB012NpB012YpB012OpB012Pi2_4__p3pB012_p-0p-0p-0Q13Q13Q13Q13Q13Q13Q2AQ1<f6Q4YO2Q4[O2Q2AQ4\Q1<Q4]f8O2O2Q4`Q17Q1:f6Q5SO2f5O2Q10Q13f8Q18O3Q5opB1000Q1<Q17Q18f9O2S5yf=O2Q5yQ10Q13Q4_f8O3pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB112ApB112BpB112CpB112MpB112NpB112YpB112OpB112PpB112_f0Q17Q1Xp,2llfNO2S5zQ1AO2Q4aQ4bQ1;fPO1Q5zfNp,5codesf5f3f4f6f8f<f?fDfKO@pB212DpB212QpB212RpB212SpB212TpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LO4Q3uQ3UQ11Q4cQ11Q10Q13Q2oQ13Q3=f3Q1Xp,2llfCO2S5{O2S5|Q1:fBQ5{O1Q1=Q1>O1O2fBf3O1n0100000020000S5}Q4gO3pB0126Q1RQ13Q4hQ13Q10Q13Q5}Q4iO3pB0127Q3Zf2Q50O2Q3\Q10Q13f2Q50O3Q3=f2Q50O2O2Q5|Q2oQ3\Q10Q13f4Q1Xp,2llfDO2S5~O3Q10Q13Q2oQ13f1Q1:fEQ1Xp,2llfFO2S60O1Q1=Q1>O1O2fEf6O1n0100000020000Q4oO3f1Q10Q13f5Q1Xp,2llfEO2S61O3S62Q1RQ13Q60Q13Q1CQ10Q13Q1:fGQ5pO1Q1=Q1>O1O2Q1:Q1EQ1:Q1Ff1Q1GQ13Q15fHO1p,2llO3S63O2Q1=Q1>O1O2O2O3pB112[pB012\Q1<Q17Q1=Q1>O1Q60O2Q17Q60Q1AO2O2Q1RQ13Q1:Q1Dp,2wlQ1Xp,2llfGO2S64O2Q1FQ64Q1GQ13Q15fGO1p,2llO3S65O2O2Q13Q10Q13Q1eQ1:Q1Dp,2wlQ5pO2Q1:Q1FQ5pQ63O2Q1=Q1>O1O2O2O3pB0127Q1^Q17Q1:fGQ1;Q1UfIO1O1S66O2S67p,5codesO2Q17Q1:fGQ1:Q1;fIO1Q1=Q1>O1O2O2p,5codesO2S68Q1bQ13Q13Q17Q13f0pB0120Q17Q1dQ67Q1:fGQ13f0pB0120Q1fQ1;fIO1O1S69O1S6:O2Q1iQ13Q13Q13Q13Q13Q13Q1:Q13f0pB0120Q13f0pB0120Q13f0pB0120Q1:Q1jfGfGQ1[Q13fGO2Q66Q6:Q1kQ11Q13Q13Q13Q1;Q1;Q13f0pB0120Q13f0pB0120Q1lQ1UfIO1Q69Q1kQ11Q11Q13Q13Q1UQ1;Q1;Q1fQ1mfIQ1;fIO1Q1[Q13Q1;fIO1O2O<O<OBp,5codesp,5codesQ1nO<fCO4S6;Q68Q1^Q16Q1rQ1wfLO4S6<Q1rQ29Q28Q2;Q2<Q2:fMO1Q17Q18Q1;fMO1O2S6=Q2=Q2>Q2@Q2CQ1qQ13Q13Q13Q2NQ2EO1Q2PQ2EO1Q3NQ2VQ13O1Q2\Q2XQ13O1Q2YQ2ZQ2ZQ2[Q2]Q13Q2eQ13Q31Q2gO3Q3QQ3RO4Q2cO7Q2nQ2qpB212>pB212?pB212@pB012ApB012BQ13Q13Q10Q13Q1:Q4}Q1=Q1>O1O2Q3TO3pB112ApB112Bf0Q1FQ1Xp,2llfPO2S6>Q1GQ13Q15fPO1p,2llO3O2Q1Dp,2wlQ6>O2O2pB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LfFQ64O1fBQ64Q6;Q68Q6<Q1rQ29Q28Q2;Q2<Q2:fMO1Q6=Q2=Q2>Q2@Q2CQ1qQ13Q13Q2NQ2EO1Q2PQ2EO1Q3kQ2VQ13O1Q2WQ2XQ13O1Q2YQ2ZQ2ZQ2[Q5kQ2XQ13O1Q2YQ2ZQ2ZQ2[Q4NO6Q2dQ2ZO1Q2WQ2XQ13O1Q2YQ2ZQ2ZQ2[Q2jQ2XQ13O1Q2YQ2ZQ2ZQ2[Q2iQ5UO7Q2dQ2ZO1Q5VO8O8Q2nQ2qpB212>pB212?pB212@pB012AS6?Q13Q4ZQ5opB1000Q1<Q5iQ5WO2Q1<Q17Q1=Q1>O1f2O2Q17f2Q1AO2O2pB1000pB1000pB112AS6@f0Q6>fAfFO3pB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LO2O6pB012[f6f0f5O7pB012Uf0O1Q4|Q62O1Q1RQ13Q4nQ13Q10Q13f0Q1:Q1Dp,2wlf7O2Q1:Q1Ff7Q65O2Q18O2O2O3pB0127Q4~fEf6O1fAf6Q4uQ4rQ4vQ1rQ29Q28Q2;Q2<Q2:fLO1Q4wQ2=Q2>Q2@Q2CQ1qQ13p-0Q13Q13Q2NQ2EO1Q2PQ2EO1Q2QQ13Q2{Q13O1f1Q2QQ13Q2Sf2Q2{Q13O1O4O4Q2VQ13O1Q2WQ2XQ13O1Q2YQ2ZQ2ZQ2[Q5VQ2dQ2ZO1Q2WQ2XQ13O1Q2YQ2ZQ2ZQ2[Q5mQ2dQ2ZO1Q2WQ2XQ13O1Q2YQ2ZQ2ZQ2[Q2jQ2XQ13O1Q2YQ2ZQ2ZQ2[Q5nQ4KQ2XQ13O1Q2YQ2ZQ2ZQ2[f4O6O7Q2dQ2ZO1Q5VO8O8O8Q2nQ2qpB212>pB212?pB212@pB012ApB012BpB012Op-0Q13Q13Q1CQ4jQ5opB1000Q1<Q2sf4O2Q1<Q4yQ17f3Q1AO2O2pB1000pB1000pB1000pB112ApB112BpB112Of0Q17Q1Xp,2llfOO2S6AQ1AO2Q6Af?f>f@fEO6pB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LO2O6i2`2NEpB012`f0O1n10212W12X00021112U11126pB212WpB212XQ51Q52f2p,2llQ15fBO1Q3BQ54Q56Q58Q5>Q5;Q5?Q1rQ29Q28Q2;Q2<Q2:fHO1Q5@Q2=Q2>Q5AQ5CQ4;Q13Q2@Q2CQ1qQ13p-0p-0p-0Q13Q13Q13Q13Q13Q13Q13Q2DQ2EQ2FQ2GQ13Q5qQ2GQ13Q4AQ2GQ13Q4CQ4FO3O3S6BO3Q2MO2Q2DQ2EQ2FQ2GQ13Q5sQ6BO3Q2MO2Q2DQ2EQ2FQ2GQ13Q4?Q13Q4@Q5sO3Q2GQ13Q4>Q2GQ13Q4AQ2GQ13Q4?Q13Q4@Q5EO3S6CQ4DO3O3O3O3Q2MO2Q2DQ2EQ2FQ2GQ13Q5sQ2GQ13Q5tQ2GQ13Q4>Q2GQ13Q6CQ2KO3O3O3O3Q2MO2Q2NQ2EO1O3O3O3O3Q2PQ2EO1Q2QQ13Q5vf1Q2QQ13Q2QQ13Q2RQ13f7O2f7Q2{Q13O1O4f3Q2{Q13O1O4O4Q2VQ13O1Q2WQ2XQ13O1Q2YQ2ZQ2ZQ2[Q4JQ2XQ13O1Q2YQ2ZQ2ZQ2[Q5IQ2jQ2XQ13O1Q2YQ2ZQ2ZQ2[Q5JQ5LO7O7Q2dQ2ZO1Q2WQ2XQ13O1Q2YQ2ZQ2ZQ2[Q4JQ2XQ13O1Q2YQ2ZQ2ZQ2[Q5KQ2jQ2XQ13O1Q2YQ2ZQ2ZQ2[Q5xQ4NO7O7Q2dQ2ZO1Q2WQ2XQ13O1Q2YQ2ZQ2ZQ2[Q4UQ2dQ2ZO1Q2WQ2XQ13O1Q2YQ2ZQ2ZQ2[Q5MQ2dQ2ZO1Q2WQ2XQ13O1Q2YQ2ZQ2ZQ2[Q4VQ2dQ2ZO1Q2WQ2XQ13O1Q2YQ2ZQ2ZQ2[Q5wQ2dQ2ZO1Q2WQ2XQ13O1Q2YQ2ZQ2ZQ2[Q2jQ2XQ13O1Q2YQ2ZQ2ZQ2[Q2~Q4KQ2XQ13O1Q2YQ2ZQ2ZQ2[f;O6O7Q2dQ2ZO1Q5NO8O8O8O8O8O8O8Q2nQ2qpB212>pB212?pB212@pB012ApB012BpB012CpB012MpB012NpB012Yi2a4__x7pB012apB012OpB012PpB012_p-0p-0p-0Q13Q13Q13Q13Q13Q13Q13Q2AQ1<Q5OQ10Q13f6f2O3O2Q1<Q5Pf7O2O2Q2AQ5QQ1<f9Q5RO2O2Q4`Q10Q13f4f9O3Q17Q1:f7Q1:f9Q1=Q1>O1O2O2f6O2Q10Q13f9Q18O3Q5opB1000Q1<Q17Q18f:O2S6Df?O2Q6DQ2Bf8f9O2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB112ApB112BpB112CpB112MpB112NpB112YpB112apB112OpB112PpB112_f0Q17Q1Xp,2llfMO2S6EQ1AO2Q5TQ5Rf1Q1;fOO1Q6EfMp,5codesQ1of3f2f4f6f9f:f>fCfJOBpB212DpB212SpB212TpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LO4O4O6Q3qf0O6pB212ZQ10Q13Q3@f@Q1Xp,2llfAO2S6FQ1:f@Q6FO1S6GQ1=Q1>O1O2f1O4Q1:Q1EQ1Ff1Q1GQ13Q3tp,2llO3O2O2O3epB012[pB012\Q13Q1RQ5YQ5`Q5YQ10Q13Q3@f?Q6GfAf1O4Q5aO3pB0121Q3ZQ5\Q18O2Q3\Q10Q13Q5\Q18O3Q5]O2Q3=Q6FQ18O2Q2oQ3\Q10Q13Q50Q18O3Q10Q13Q3@fBfCQ5~O1S6HfDf4O4S6IQ1IQ5ZQ5XQ1Jp,2llp,2wlfDO3S6JQ2oQ5Yf1Q5^Q2DQ5XQ1SQ13Q13Q1:Q1Dp,2wlQ5~O2Q1FQ5~Q1GQ13Q15fDO1p,2llO3O2O2S6KfDO4Q5^O3S6Ln0100000020000O3Q1Kf4O3O3f1Q10Q13Q5{Q18O3S6Mf0Q10Q13Q5~Q18O3g013HQ10Q13Q3@fCfDQ61O1S6NfEf5O4S6OQ1IQ5ZQ5XQ1Jp,2llp,2wlfEO3S6PQ5^O3Q1Kf5O3O3f6f0O1O2i2b3HeqpB212bpB012Uf0O1Q4|Q6MO1Q1Rg013gS6Qg015BS6RQ1IQ6JQ1KO2S6SQ6KfDO3Q6QQ10Q13Q6Of0f5O1O3pB0127Q1RQ13Q1IQ6JQ1Kf4O3S6TQ13Q10Q13Q2oQ13Q3=f5Q6NO2fEf0n0100000020000Q2oQ13Q3=f5Q1:Q1Dp,2wlQ61O2Q1FQ61Q1GQ13Q15fEO1p,2llO3O2O2O2fEQ1IQ6PQ1Kf5O3S6Un0100000020000S6VO3pB0127Q1RQ13Q6KQ13Q10Q13Q2oQ13Q3=f5f0O2fEQ6Un0100000020000Q6VO3pB0127Q1[Q13Q2oQ13Q3=f4Q6KO2fDQ6Tn0100000020000O2Q6Hf?Q5~Q1^Q17Q1:fDQ1;Q1UfFO1O1S6WO2S6Xp,5codesO2Q17Q1:fDQ1:Q1;fFO1Q1=Q1>O1O2O2p,5codesO2S6YQ1bQ13Q13Q17Q13f0pB0120Q17Q1dQ6XQ1:fDQ13f0pB0120Q1fQ1;fFO1O1S6ZO1S6[O2Q1iQ13Q13Q13Q13Q13Q13Q1:Q13f0pB0120Q13f0pB0120Q13f0pB0120Q1:Q1jfDfDQ1[Q13fDO2Q6WQ6[Q1kQ11Q13Q13Q13Q1;Q1;Q13f0pB0120Q13f0pB0120Q1lQ1UfFO1Q6ZQ1kQ11Q11Q13Q13Q1UQ1;Q1;Q1fQ1mfFQ1;fFO1Q1[Q13Q1;fFO1O2O<O<OBp,5codesp,5codesQ1nO<f@O4Q6YQ1^Q16Q1rQ1wfIO4Q1rQ29Q28Q2;Q2<Q2:fJO1Q17Q18Q1;fJO1O2Q2=Q2>Q2@Q2CQ1qQ13Q6?Q6@f0Q6Ef>fCO3pB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LO2O6fBf4O1f>f4O1O6Q10Q13Q6IQ6RQ6SQ6KfDf4O4O3eQ1IQ5ZQ5XQ6JQ6LO3Q1KO2g016]Q6JQ6KfDQ1KO4O6pB012Vf0O1n10212W12X01021012U11126pB212WpB212XQ5cQ5jO6pB012]f8O8i2c3NZ0pB012cf0O1n10212W12X01021112U11126pB212WpB212XQ3Af0O6pB212Zp,5lensRf:O1f2O6i2d1RpB212dpB212di2e2HlpB212eQ10Q13Q1MQ1NQ1NQ1OQ1Uf9O1f7p,5lensRf6f5O5f0O4Q1IQ1Jp,2llp,2wlQ1`O3Q1Kf0O3O3epB0122pB0128pB0129pB012:pB012;pB0123pB0124pB0125i2f2IHpB012fpB0126f0O4pB0126i2g4LLenpB212go").
Qed.

  Lemma rt_work : forall o, (forall l, 1 <= l <= 15 -> o l = OFF wl l) ->
    forall j, 0 <= j < NZ wl -> snd (RIT.it_sort (Z.to_nat codes) 0 lensR o RBa.zzero) j = wsym wl ll j.
  Proof.
    intros o Ho j Hj.
    assert (HO0 : forall l, 1 <= l <= 15 -> o l = OFF wl l + countz l (firstn (Z.to_nat 0) ll)).
    { intros l Hl. rewrite Ho by lia. change (firstn (Z.to_nat 0) ll) with (@nil Z). rewrite countz_nil. lia. }
    rewrite (rt_sort_gen (Z.to_nat codes) 0 o RBa.zzero ltac:(lia) ltac:(lia) HO0 (fun j' => eq_refl)).
    rewrite Z.add_0_l, Z2Nat.id by lia.
    rewrite (SW_all lens lens_ofs codes ll wl Hcodes Hlens Ell Ewl).
    pose proof (NZ_le_codes lens lens_ofs codes ll wl Hcodes Hlens Ell Ewl) as NZC.
    rewrite <- (applyw_zapplyw (sort_writes wl ll) (arr_make 288 0) RBa.zzero)
      by (try (rewrite arr_len_make; lia); intros; rewrite arr_get_make; reflexivity).
    pose proof (Hll lens lens_ofs codes ll wl Hcodes Hlens Ell Ewl) as FL.
    rewrite Ewl in Hj |- *. apply (sorted_work ll FL); [rewrite arr_len_make; rewrite <- Ewl; lia | exact Hj].
  Qed.
End RtPre.
