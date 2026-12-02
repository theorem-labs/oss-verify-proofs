(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface DeflateState Trees DeflateLz DeflateBlk Deflate FillWinModel GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateSetters DslModelEq.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require Import Defl6_M_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Defl6x_1 Defl6x_1E Defl6x_2 Defl6x_2E.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6U Require Import Defl6x_G.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import MemRel.
Import ListNotations.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Defl6x_T0.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

 
Lemma gzx_name_stE : forall h X, snd (Defl6x_2E.gzx_nameE h X) = false ->
  ds_status (fst (Defl6x_2E.gzx_nameE h X)) = COMMENT_STATE.
Proof.
  intros h X Hb. unfold Defl6x_2E.gzx_nameE in *.
  destruct (gzh_name h) as [l|]; [|apply status_set_status_x].
  lazymatch goal with |- context [Defl6x_2E.str_loopmE ?n ?a ?b ?c ?d] =>
    destruct (Defl6x_2E.str_loopmE n a b c d) as [[s1 beg1]|x] end;
    cbn [fst snd] in Hb |- *; [apply status_set_status_x | discriminate Hb].
Qed.

Lemma gzx_comment_stE : forall h X, snd (Defl6x_2E.gzx_commentE h X) = false ->
  ds_status (fst (Defl6x_2E.gzx_commentE h X)) = HCRC_STATE.
Proof.
  intros h X Hb. unfold Defl6x_2E.gzx_commentE in *.
  destruct (gzh_comment h) as [l|]; [|apply status_set_status_x].
  lazymatch goal with |- context [Defl6x_2E.str_loopmE ?n ?a ?b ?c ?d] =>
    destruct (Defl6x_2E.str_loopmE n a b c d) as [[s1 beg1]|x] end;
    cbn [fst snd] in Hb |- *; [apply status_set_status_x | discriminate Hb].
Qed.

 
Definition hstr_okxE (o : option (list Z)) (g : Z) : Prop :=
  match o with Some l => 0 <= g <= Z.of_nat (Defl6x_1E.nul_lenE l) | None => g = 0 end.



Definition hstxE (gzh : gz_header) (ds X : deflate_state) : Prop :=
  12 <= ds_lit_bufsize ds * 4
  /\ Defl6x_2E.SIE ds X (ds_pending X)
  /\ (ds_status X = EXTRA_STATE -> hext_okx gzh (ds_gzindex X))
  /\ (ds_status X = NAME_STATE -> hstr_okxE (gzh_name gzh) (ds_gzindex X))
  /\ (ds_status X = COMMENT_STATE -> hstr_okxE (gzh_comment gzh) (ds_gzindex X)).

 
Definition hpreE (gzh : gz_header) (ds : deflate_state) (f : Z) : Prop := G3 ds f -> hstxE gzh ds (X3 ds f).

Lemma SI_putkE : forall ds Y v k, Defl6x_2E.SIE ds Y 0 /\ ds_pending Y = k - 1 -> k - 1 < ds_lit_bufsize ds * 4 ->
  Defl6x_2E.SIE ds (put_byte Y v) 0 /\ ds_pending (put_byte Y v) = k.
Proof.
  intros ds Y v k [H Hp] Hlt. split; [| rewrite DeflateSetters.pending_put_byte; lia].
  pose proof (Defl6x_2E.SI_copyE ds Y 0 (ds_gzindex Y) v H ltac:(lia)) as H'.
  rewrite set_gzindex_same in H'. exact H'.
Qed.

Lemma SI_gzx_stE : forall ds h X, Defl6x_2E.SIE ds X 0 -> ds_pending X = 0 -> 12 <= ds_lit_bufsize ds * 4 ->
  Defl6x_2E.SIE ds (Defl6x_1E.gzx_stE h X) (ds_pending (Defl6x_1E.gzx_stE h X)).
Proof.
  intros ds h X HSI Hp0 HPL.
  assert (H1 : Defl6x_2E.SIE ds (Defl6x_1E.gzx1_stE h X) 0 /\ ds_pending (Defl6x_1E.gzx1_stE h X) = 8).
  { unfold Defl6x_1E.gzx1_stE. do 8 (apply SI_putkE; [| lia]).
    split; [apply Defl6x_2E.SI_adlerE; [exact HSI | unfold crc32_init; lia]
           | rewrite DeflateSetters.pending_set_strm; lia]. }
  destruct H1 as [H1 E1].
  assert (H2 : Defl6x_2E.SIE ds (Defl6x_1E.gzx2_stE h (Defl6x_1E.gzx1_stE h X)) 0
               /\ ds_pending (Defl6x_1E.gzx2_stE h (Defl6x_1E.gzx1_stE h X)) <= 12).
  { unfold Defl6x_1E.gzx2_stE. cbv zeta. destruct (gzh_extra h).
    - apply (and_eq_le _ _ 12); [| lia]. do 4 (apply SI_putkE; [| lia]). split; [exact H1 | lia].
    - apply (and_eq_le _ _ 10); [| lia]. do 2 (apply SI_putkE; [| lia]). split; [exact H1 | lia]. }
  destruct H2 as [H2 E2].
  unfold Defl6x_1E.gzx_stE, Defl6x_1E.gzx3_stE. rewrite <- Defl6x_1E.status_gzindex_commE.
  apply (Defl6x_2E.SI_sgE ds _ 0).
  destruct (negb (gzh_hcrc h =? 0)); [| exact H2].
  unfold crc_pending. apply Defl6x_2E.SI_adlerE; [exact H2|].
  pose proof H2 as (_ & Hb & _ & _ & _ & Hby & _).
  match goal with |- 0 <= crc32_upd ?c ?l < _ =>
    assert (R : 0 <= crc32_upd c l < 2 ^ 32) end; [| lia].
  apply crc32_upd_range. intros b Hb'. unfold arr_slice in Hb'.
  eapply arr_slice_nat_In; [| exact Hb']. intros i Hi. rewrite Z2Nat.id in Hi by lia. apply Hby. lia.
Qed.

Lemma gzhead_gzx_stE : forall h X, ds_gzhead (Defl6x_1E.gzx_stE h X) = ds_gzhead X.
Proof.
  intros h X. unfold Defl6x_1E.gzx_stE, Defl6x_1E.gzx3_stE, Defl6x_1E.gzx2_stE, Defl6x_1E.gzx1_stE. cbv zeta.
  rewrite DeflateSetters.gzhead_set_gzindex, DeflateSetters.gzhead_set_status.
  destruct (negb (gzh_hcrc h =? 0)); [unfold crc_pending; rewrite DeflateSetters.gzhead_set_strm|];
    destruct (gzh_extra h); rewrite ?DeflateSetters.gzhead_put_byte, DeflateSetters.gzhead_set_strm; reflexivity.
Qed.

Lemma gzindex_gzx_stE : forall h X, ds_gzindex (Defl6x_1E.gzx_stE h X) = 0.
Proof. intros h X. unfold Defl6x_1E.gzx_stE, Defl6x_1E.gzx3_stE. apply DeflateSetters.gzindex_set_gzindex. Qed.

End FXG.
