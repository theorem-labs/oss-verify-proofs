(** * spec/zmodel/InfBackFuelInst — BK_FUEL:        's [back_step_fuel] (g-residue,           )

    InfBackFuelArms's [back_step_fuel_gen] at the DSL's in() / out() (ZArmsGen's [ib_in] / [ib_out]): the pending
    count is InfBackMu's [back_pend] (the staged bytes until in() serves them, once), the callback invariant that the
    staged bytes are bytes.  [bk_finv] is [FI] and [back_mu] is [MU] at these. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState InflateArms InfBack InflateInv InfBackMu InfBackFuelBM InfBackFuelArms.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

Definition pend_ib (i : ZArmsGen.ib_inst) : Z := if fst i then 0 else zlength (snd i).
Definition PI_ib (i : ZArmsGen.ib_inst) : Prop := forall j, 0 <= arr_get (arr_of_list (snd i)) j < 256.

Lemma arr_get_of_list_nth_b : forall l i, 0 <= i < zlength l -> arr_get (arr_of_list l) i = nth (Z.to_nat i) l 0.
Proof.
  intros l i Hi. unfold arr_of_list, parr_of_list. rewrite (arr_get_upd l _ 0 i 0).
  unfold arr_inb, arr_make. rewrite arr_len_init.
  replace ((0 <=? i) && (i <? 0 + zlength l) && ((0 <=? i) && (i <? zlength l))) with true
    by (symmetry; rewrite !andb_true_iff; rewrite !Z.leb_le, !Z.ltb_lt; lia).
  rewrite Z.sub_0_r. reflexivity.
Qed.

Lemma HIN_ib : forall i, PI_ib i -> 0 <= pend_ib i /\ PI_ib (fst (ZArmsGen.ib_in i)) /\
  (snd (ZArmsGen.ib_in i) = [] \/
   (pend_ib (fst (ZArmsGen.ib_in i)) + zlength (snd (ZArmsGen.ib_in i)) = pend_ib i
    /\ Forall (fun v => 0 <= v < 256) (snd (ZArmsGen.ib_in i)))).
Proof.
  intros [served bs] HP. unfold pend_ib, PI_ib in *. cbn [fst snd] in *.
  split; [destruct served; [lia | apply zlength_nonneg]|].
  unfold ZArmsGen.ib_in. destruct served; cbn [fst snd].
  - split; [exact HP | left; reflexivity].
  - destruct bs as [|y ys]; cbn [fst snd].
    + split; [exact HP | left; reflexivity].
    + split; [exact HP | right]. split; [lia|].
      apply Forall_forall. intros v Hv. apply (In_nth _ _ 0) in Hv. destruct Hv as (k & Hk & <-).
      pose proof (HP (Z.of_nat k)) as Hb. rewrite arr_get_of_list_nth_b in Hb by (unfold zlength; lia).
      rewrite Nat2Z.id in Hb. exact Hb.
Qed.

Lemma bk_finv_FI : forall b : @bst ZArmsGen.ib_inst ZArmsGen.ib_outst, bk_finv b <-> FI pend_ib PI_ib b.
Proof.
  intros b. assert (P0 : 0 <= back_pend b) by (unfold back_pend; destruct (fst (b_i b)); [lia | apply zlength_nonneg]).
  unfold bk_finv, FI, IW. change (back_pend b) with (pend_ib (b_i b)) in *. unfold PI_ib. split.
  - intros (I1 & I2 & I3 & I4 & I5 & I6 & I7 & I8 & I9 & I10 & I11 & I12 & I13 & I14 & I15 & I16 & I17 & I18 & I19 & I20
            & I21 & I22).
    split; [| split; [exact I2 | exact I7]].
    split; [lia|]. split; [exact I3|]. split; [exact I4|]. split; [exact I5|]. split; [exact I6|]. split; [exact I8|].
    split; [exact I9|]. split; [exact I10|]. split; [exact I11|]. split; [exact I12|]. split; [exact I13|].
    split; [exact I14|]. split; [exact I15|]. split; [exact I16|]. split; [exact I17|]. split; [exact I18|].
    split; [exact I19|]. split; [exact I20|]. split; [exact I21 | exact I22].
  - intros ((I1 & I3 & I4 & I5 & I6 & I8 & I9 & I10 & I11 & I12 & I13 & I14 & I15 & I16 & I17 & I18 & I19 & I20 & I21
             & I22) & I2 & I7).
    split; [lia|]. split; [exact I2|]. split; [exact I3|]. split; [exact I4|]. split; [exact I5|]. split; [exact I6|].
    split; [exact I7|]. split; [exact I8|]. split; [exact I9|]. split; [exact I10|]. split; [exact I11|].
    split; [exact I12|]. split; [exact I13|]. split; [exact I14|]. split; [exact I15|]. split; [exact I16|].
    split; [exact I17|]. split; [exact I18|]. split; [exact I19|]. split; [exact I20|]. split; [exact I21 | exact I22].
Qed.

Lemma back_mu_MU : forall b : @bst ZArmsGen.ib_inst ZArmsGen.ib_outst, back_mu b = MU pend_ib b.
Proof. reflexivity. Qed.

Lemma back_step_fuel : forall (b b' : @bst ZArmsGen.ib_inst ZArmsGen.ib_outst) (x : bool),
  bk_finv b -> back_step ZArmsGen.ib_in ZArmsGen.ib_out b = BOk bool x b' ->
  bk_finv b' /\ back_mu b' < back_mu b.
Proof.
  intros b b' x Hb E.
  pose proof (back_step_fuel_gen ZArmsGen.ib_in ZArmsGen.ib_out pend_ib PI_ib HIN_ib b (proj1 (bk_finv_FI b) Hb)) as G.
  rewrite E in G. cbn [BPX] in G. destruct G as (F' & M' & _).
  split; [exact (proj2 (bk_finv_FI b') F') | rewrite !back_mu_MU; exact M'].
Qed.
