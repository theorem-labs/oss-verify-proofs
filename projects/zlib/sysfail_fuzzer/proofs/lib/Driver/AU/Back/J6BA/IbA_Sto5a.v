(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbPull6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Definition sto_bb (w : iw) : iw :=
  wset_r w (irset_bits (irset_hold (w_r w) (Z.shiftr (ir_hold (w_r w)) (Z.land (ir_bits (w_r w)) 7)))
                       (wrap32 (ir_bits (w_r w) - Z.land (ir_bits (w_r w)) 7))).
Lemma bytebits_run : forall w, BYTEBITS w = ARun tt (sto_bb w).
Proof. reflexivity. Qed.
Definition sto_okw (w1 : iw) : iw :=
  wset_r (wset_s w1 (iset_length (w_s w1) (Z.land (ir_hold (w_r w1)) 65535))) (irset_bits (irset_hold (w_r w1) 0) 0).
Definition sto_badw (w1 : iw) : iw :=
  wset_s (wset_c w1 (icset_msg (w_c w1) MSG_invalid_stored_block_lengths)) (iset_mode (w_s w1) BAD).
Lemma sto_am_leave : forall w w1, NEEDBITS 32 (sto_bb w) = ALeave w1 -> back_stored_am w = ALeave w1.
Proof.
  intros w w1 HN. unfold back_stored_am, abind at 1. cbv beta. rewrite bytebits_run. cbv beta iota.
  unfold abind at 1. cbv beta. rewrite HN. reflexivity.
Qed.
Lemma sto_am_ok : forall w w1, NEEDBITS 32 (sto_bb w) = ARun tt w1 ->
  Z.land (ir_hold (w_r w1)) 65535 = Z.lxor (Z.shiftr (ir_hold (w_r w1)) 16) 65535 ->
  back_stored_am w = ARun true (sto_okw w1).
Proof.
  intros w w1 HN Hc. unfold back_stored_am, abind at 1. cbv beta. rewrite bytebits_run. cbv beta iota.
  unfold abind at 1. cbv beta. rewrite HN. cbv beta iota.
  cbv beta iota delta [abind HOLD gr aret us ur INITBITS negb].
  rewrite (proj2 (Z.eqb_eq _ _) Hc). reflexivity.
Qed.
Lemma sto_am_bad : forall w w1, NEEDBITS 32 (sto_bb w) = ARun tt w1 ->
  Z.land (ir_hold (w_r w1)) 65535 <> Z.lxor (Z.shiftr (ir_hold (w_r w1)) 16) 65535 ->
  back_stored_am w = ARun false (sto_badw w1).
Proof.
  intros w w1 HN Hc. unfold back_stored_am, abind at 1. cbv beta. rewrite bytebits_run. cbv beta iota.
  unfold abind at 1. cbv beta. rewrite HN. cbv beta iota.
  cbv beta iota delta [abind HOLD gr aret go_bad set_msg set_mode uc us negb].
  rewrite (proj2 (Z.eqb_neq _ _) Hc). reflexivity.
Qed.
Lemma chk_iff : forall h, 0 <= h ->
  (Z.land h 65535 = Z.lxor (Z.shiftr h 16) 65535) <-> (Z.lxor (h / 2 ^ 16) (h mod 2 ^ 16) = 65535).
Proof.
  intros h Hh.
  replace (Z.land h 65535) with (h mod 2 ^ 16) by (change 65535 with (Z.ones 16); rewrite Z.land_ones by lia; reflexivity).
  rewrite Z.shiftr_div_pow2 by lia.
  set (a := h mod 2 ^ 16). set (c := h / 2 ^ 16).
  split; intros E.
  - rewrite E, <- Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_l. reflexivity.
  - rewrite <- E. rewrite <- Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_l. reflexivity.
Qed.
Lemma back_step_stored : forall (b : @bst OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_inst OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_outst),
  is_mode (w_s (b_w b)) = STORED ->
  back_step OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_in OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_out b =
  match back_STORED OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_in OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_out b with
  | BOk _ _ b' => BOk bool true b'
  | BOut _ b' => BOut bool b'
  end.
Proof.
  intros b Hm. unfold back_step, bbind at 1, bgets at 1. rewrite Hm. cbv beta iota.
  change (STORED =? TYPE) with false. change (STORED =? STORED) with true. cbv iota.
  unfold bseq, bbind, bret. destruct (back_STORED OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_in OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_out b); reflexivity.
Qed.
Lemma pull1_hold : forall w, 0 <= ir_hold (w_r w) < 2 ^ ir_bits (w_r w) -> 0 <= ir_bits (w_r w) <= 24 ->
  0 <= arr_get (ic_input (w_c w)) (ir_next (w_r w)) < 256 ->
  ir_hold (w_r (pull1 w)) = ir_hold (w_r w) + arr_get (ic_input (w_c w)) (ir_next (w_r w)) * 2 ^ ir_bits (w_r w).
Proof.
  intros w Hh Hb Hby. unfold pull1. cbn [w_r wset_r ir_hold]. unfold shl64. rewrite Z.shiftl_mul_pow2 by lia.
  assert (P : 2 ^ ir_bits (w_r w) <= 2 ^ 24) by (apply Z.pow_le_mono_r; lia).
  rewrite (wrap64_id (_ * _)) by nia. apply wrap64_id. nia.
Qed.
Definition sto_cond (w : iw) : bool := negb (is_length (w_s w) =? 0).
Definition sto_body := bseq (PULL OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_in) (bseq (ROOM OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_out) (bmod stored_copy)).
Definition sto_fin (r : @bres OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_inst OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_outst unit) : @bres OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_inst OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_outst bool :=
  match r with
  | BOk _ _ b' => BOk bool true (bset_w b' (wset_s (b_w b') (iset_mode (w_s (b_w b')) TYPE)))
  | BOut _ b' => BOut bool b'
  end.
Lemma back_STORED_eq : forall (b : @bst OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_inst OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_outst),
  back_STORED OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_in OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_out b =
  match lift OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_in back_stored_am b with
  | BOk _ ok b1 => if ok then
                     match bwhile 65537 sto_cond sto_body b1 with
                     | BOk _ _ b2 => BOk unit tt (bset_w b2 (wset_s (b_w b2) (iset_mode (w_s (b_w b2)) TYPE)))
                     | BOut _ b2 => BOut unit b2
                     end
                   else BOk unit tt b1
  | BOut _ b1 => BOut unit b1
  end.
Proof.
  intros b. unfold back_STORED, bbind at 1.
  destruct (lift OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_in back_stored_am b) as [[|] b1 | b1]; try reflexivity.
Qed.
Lemma sto_body_eq : forall (b : ibst), sto_body b =
  match PULL OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_in b with
  | BOk _ _ b1 => match ROOM OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_out b1 with
                  | BOk _ _ b2 => BOk unit tt (bset_w b2 (stored_copy (b_w b2)))
                  | BOut _ b2 => BOut unit b2
                  end
  | BOut _ b1 => BOut unit b1
  end.
Proof.
  intros b. unfold sto_body, bseq, bbind, bmod.
  destruct (PULL OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_in b); [| reflexivity]. destruct (ROOM OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_out b0); reflexivity.
Qed.
Lemma bwhile_trip : forall F (b : ibst), 0 < F -> 0 < is_length (w_s (b_w b)) ->
  bwhile F sto_cond sto_body b =
  match sto_body b with BOk _ _ b' => bwhile (F - 1) sto_cond sto_body b' | BOut _ b' => BOut unit b' end.
Proof.
  intros F b HF Hl. unfold bwhile at 1. rewrite iterZ_step by exact HF. unfold sto_cond at 1. cbv beta.
  replace (negb (is_length (w_s (b_w b)) =? 0)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; lia).
  destruct (sto_body b); reflexivity.
Qed.
Lemma bwhile_done : forall F (b : ibst), is_length (w_s (b_w b)) = 0 -> bwhile F sto_cond sto_body b = BOk unit tt b.
Proof.
  intros F b Hl. unfold bwhile. destruct (Z_lt_le_dec 0 F) as [HF|HF].
  - rewrite iterZ_step by exact HF. unfold sto_cond. rewrite Hl. reflexivity.
  - rewrite iterZ_le0 by exact HF. reflexivity.
Qed.
Lemma pull_keeps : forall (b b1 : ibst), PULL OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_in b = BOk unit tt b1 ->
  w_s (b_w b1) = w_s (b_w b) /\ ir_put (w_r (b_w b1)) = ir_put (w_r (b_w b))
  /\ ir_left (w_r (b_w b1)) = ir_left (w_r (b_w b)).
Proof.
  intros b b1 HP.
  destruct (Z.eq_dec (ir_have (w_r (b_w b))) 0) as [H0|H1].
  2:{ rewrite (pull_have b H1) in HP. injection HP as <-. auto. }
  destruct (b_i b) as [[|] bs] eqn:Ebi.
  - rewrite (pull_null b H0 ltac:(rewrite Ebi; reflexivity)) in HP. discriminate HP.
  - destruct bs as [|y bs'].
    + rewrite (pull_null b H0 ltac:(rewrite Ebi; reflexivity)) in HP. discriminate HP.
    + rewrite (pull_refill b (y :: bs') H0 Ebi ltac:(discriminate)) in HP. injection HP as <-. auto.
Qed.
Lemma room_keeps : forall (b b2 : ibst), ROOM OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_out b = BOk unit tt b2 ->
  is_length (w_s (b_w b2)) = is_length (w_s (b_w b)) /\ ir_have (w_r (b_w b2)) = ir_have (w_r (b_w b)).
Proof.
  intros b b2 HR.
  destruct (Z.eq_dec (ir_left (w_r (b_w b))) 0) as [L0|L1].
  2:{ rewrite (room_left b L1) in HR. injection HR as <-. auto. }
  rewrite (room_flush b L0) in HR. cbv zeta in HR.
  destruct (snd _); [discriminate HR|]. injection HR as <-. auto.
Qed.
Lemma fnv_fold_rng : forall l h, 0 <= h < 2 ^ 64 -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.fnv_fold h l < 2 ^ 64.
Proof.
  induction l as [|x l IH]; intros h H; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.fnv_fold in *;
    cbn [fold_left]; [exact H|].
  apply IH. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.fnv_step_spec.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.two64. apply Z.mod_pos_bound. lia.
Qed.
Section SI.
  Variable v : ibcv.
  Definition SI (b : ibst) : Prop :=
    0 < is_length (w_s (b_w b)) <= 65535 /\ is_mode (w_s (b_w b)) = STORED
    /\ ir_hold (w_r (b_w b)) = 0 /\ ir_bits (w_r (b_w b)) = 0
    /\ 0 <= ir_have (w_r (b_w b)) < 2 ^ 31 /\ 0 <= ir_put (w_r (b_w b)) /\ 0 <= ir_left (w_r (b_w b))
    /\ ir_put (w_r (b_w b)) + ir_left (w_r (b_w b)) = is_wsize (w_s (b_w b))
    /\ 0 < is_wsize (w_s (b_w b)) <= 32768 /\ is_wsize (w_s (b_w b)) <= bc_WN v
    /\ is_wsize (w_s (b_w b)) <= arr_len (is_window (w_s (b_w b)))
    /\ (forall j, 0 <= j < is_wsize (w_s (b_w b)) -> 0 <= arr_get (is_window (w_s (b_w b))) j < 256)
    /\ (forall j, 0 <= j < ir_have (w_r (b_w b)) ->
                  0 <= arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)) + j) < 256)
    /\ (forall j, 0 <= arr_get (arr_of_list (snd (b_i b))) j < 256) /\ zlength (snd (b_i b)) < 2 ^ 31
    /\ 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ibo_total (b_o b) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.IB_OUT_MAX
    /\ 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ibo_calls (b_o b) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ibo_total (b_o b)
    /\ 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ibo_h (b_o b) < 2 ^ 64.
  Lemma si_pull : forall b b1, SI b -> PULL OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_in b = BOk unit tt b1 -> SI b1.
  Proof.
    intros b b1 HS HP.
    destruct (Z.eq_dec (ir_have (w_r (b_w b))) 0) as [H0|H1].
    2:{ rewrite (pull_have b H1) in HP. injection HP as <-. exact HS. }
    destruct (b_i b) as [[|] bs] eqn:Ebi.
    - rewrite (pull_null b H0 ltac:(rewrite Ebi; reflexivity)) in HP. discriminate HP.
    - destruct bs as [|y bs'].
      + rewrite (pull_null b H0 ltac:(rewrite Ebi; reflexivity)) in HP. discriminate HP.
      + rewrite (pull_refill b (y :: bs') H0 Ebi ltac:(discriminate)) in HP. injection HP as <-.
        destruct HS as (S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8 & S9 & S10 & S11 & S12 & S13 & S14 & S15 & S16 & S17 & S18).
        rewrite Ebi in S14, S15. cbn [snd] in S14, S15.
        unfold SI. cbn [b_w b_i b_o snd].
        assert (Hhv : ir_have (w_r (refill (b_w b) (y :: bs'))) = zlength (y :: bs'))
          by (rewrite refill_have by lia; rewrite H0; lia).
        assert (Es : w_s (refill (b_w b) (y :: bs')) = w_s (b_w b)) by reflexivity.
        assert (E1 : ir_hold (w_r (refill (b_w b) (y :: bs'))) = ir_hold (w_r (b_w b))) by reflexivity.
        assert (E2 : ir_bits (w_r (refill (b_w b) (y :: bs'))) = ir_bits (w_r (b_w b))) by reflexivity.
        assert (E3 : ir_put (w_r (refill (b_w b) (y :: bs'))) = ir_put (w_r (b_w b))) by reflexivity.
        assert (E4 : ir_left (w_r (refill (b_w b) (y :: bs'))) = ir_left (w_r (b_w b))) by reflexivity.
        rewrite Es, E1, E2, E3, E4.
        split; [exact S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
        split; [rewrite Hhv; split; [unfold zlength; lia | exact S15]|]. split; [exact S6|]. split; [exact S7|]. split; [exact S8|].
        split; [exact S9|]. split; [exact S10|]. split; [exact S11|]. split; [exact S12|].
        split.
        { intros j Hj. rewrite Hhv in Hj. rewrite refill_next, Z.add_0_l.
          pose proof (refill_new (b_w b) (y :: bs') j ltac:(lia) ltac:(lia)) as Hn. rewrite H0, Z.add_0_l in Hn.
          rewrite Hn. apply S14. }
        split; [exact S14|]. split; [exact S15|]. split; [exact S16|]. split; [exact S17| exact S18].
  Qed.
  Lemma si_room : forall b b2, SI b -> ROOM OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_out b = BOk unit tt b2 -> SI b2.
  Proof.
    intros b b2 HS HR.
    destruct (Z.eq_dec (ir_left (w_r (b_w b))) 0) as [L0|L1].
    2:{ rewrite (room_left b L1) in HR. injection HR as <-. exact HS. }
    rewrite (room_flush b L0) in HR. cbv zeta in HR.
    destruct HS as (S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8 & S9 & S10 & S11 & S12 & S13 & S14 & S15 & S16 & S17 & S18).
    revert HR. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_out. cbv zeta.
    set (buf := arr_slice (is_window (w_s (b_w b))) 0 (is_wsize (w_s (b_w b)))).
    assert (Lb : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength buf = is_wsize (w_s (b_w b))).
    { change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength buf) with (zlength buf). subst buf.
      rewrite arr_slice_length. lia. }
    destruct (Z.ltb_spec OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.IB_OUT_MAX (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ibo_total (b_o b) + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength buf))
      as [St|St]; cbn [fst snd]; intros HR; [discriminate HR|]. injection HR as <-.
    unfold SI, room_w. cbn [b_w b_i b_o w_s w_c w_r iset_whave irset_left irset_put is_length is_mode ir_hold ir_bits
                           ir_have ir_put ir_left is_wsize is_window ir_next OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ibo_total OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ibo_calls
                           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ibo_h].
    rewrite Lb in *.
    split; [exact S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|]. split; [exact S5|].
    split; [lia|]. split; [lia|]. split; [lia|]. split; [exact S9|]. split; [exact S10|]. split; [exact S11|].
    split; [exact S12|]. split; [exact S13|]. split; [exact S14|]. split; [exact S15|].
    split; [lia|]. split; [lia|]. apply fnv_fold_rng. lia.
  Qed.
  Lemma si_copy : forall b, SI b -> 0 < ir_have (w_r (b_w b)) -> 0 < ir_left (w_r (b_w b)) ->
    is_length (w_s (stored_copy (b_w b))) <> 0 -> SI (bset_w b (stored_copy (b_w b))).
  Proof.
    intros b HS Hh Hl Hne.
    destruct HS as (S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8 & S9 & S10 & S11 & S12 & S13 & S14 & S15 & S16 & S17 & S18).
    set (cp := Z.min (Z.min (is_length (w_s (b_w b))) (ir_have (w_r (b_w b)))) (ir_left (w_r (b_w b)))) in *.
    assert (Hcp : 0 < cp /\ cp <= is_length (w_s (b_w b)) /\ cp <= ir_have (w_r (b_w b)) /\ cp <= ir_left (w_r (b_w b)))
      by (subst cp; lia).
    assert (Ew : wrap32 (ir_have (w_r (b_w b)) - cp) = ir_have (w_r (b_w b)) - cp).
    { apply wrap32_id. lia. }
    assert (El : wrap32 (ir_left (w_r (b_w b)) - cp) = ir_left (w_r (b_w b)) - cp) by (apply wrap32_id; lia).
    assert (EL : wrap32 (is_length (w_s (b_w b)) - cp) = is_length (w_s (b_w b)) - cp) by (apply wrap32_id; lia).
    unfold stored_copy in Hne |- *. cbn [w_s iset_length is_length] in Hne. fold cp in Hne. rewrite EL in Hne.
    unfold SI. cbn [b_w bset_w b_i b_o w_s w_c w_r iset_length iset_window is_length is_mode ir_hold ir_bits ir_have
                    ir_put ir_left is_wsize is_window ir_next irset_left irset_put irset_have irset_next].
    fold cp. rewrite EL, Ew, El, arr_len_blit.
    split; [lia|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|]. split; [lia|].
    split; [lia|]. split; [lia|]. split; [lia|]. split; [exact S9|]. split; [exact S10|]. split; [exact S11|].
    split.
    { intros j Hj. rewrite arr_get_blit.
      destruct ((ir_put (w_r (b_w b)) <=? j) && (j <? ir_put (w_r (b_w b)) + Z.max 0 cp)
                && arr_inb (is_window (w_s (b_w b))) j) eqn:Eb.
      - apply andb_true_iff in Eb as [Eb _]. apply andb_true_iff in Eb as [E1 E2].
        apply Z.leb_le in E1. apply Z.ltb_lt in E2.
        apply S13. lia.
      - apply S12. lia. }
    split.
    { intros j Hj. replace (ir_next (w_r (b_w b)) + cp + j) with (ir_next (w_r (b_w b)) + (cp + j)) by lia.
      apply S13. lia. }
    split; [exact S14|]. split; [exact S15|]. split; [exact S16|]. split; [exact S17| exact S18].
  Qed.
End SI.
