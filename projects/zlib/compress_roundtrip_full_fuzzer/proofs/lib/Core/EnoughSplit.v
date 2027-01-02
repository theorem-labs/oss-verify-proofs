(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * EnoughSplit — facts about the enough.c table search with its memo.

    enough_phase walks every reachable (n, left) seed for n = 3..syms with
    ONE shared memo ([done], enough.c's been_here).  EnoughFast computes the
    same walk with a smaller memo; its proof uses the facts below.

    The memo only skips states it has already counted.
    - [examine_upper]: a walk never exceeds the memo-free maximum
      [dp_max] (EnoughFitsB1) of what it starts from — skipping can only
      lower the result.
    - EnoughFitsB11.examine_sound: from a sound memo (MINV) it reaches it.
    - So each seed call returns exactly [Z.max large dp_max] ([call_eq]).
    - [enough_run_open]: enough_run, with its guards computed, is the
      count phase ([cntR]) followed by enough_phase. *)

From Stdlib Require Import ZArith List Lia Bool FMapPositive.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.EnoughDP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.EnoughFitsDesign Core.EnoughFitsB1
  Core.EnoughFitsB9 Core.EnoughFitsB11 Core.EnoughFitsB12.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

(* ==========================================================================
   1.  A walk never exceeds the memo-free maximum.
   ========================================================================== *)

Lemma eloop_upper : forall f mxa rt syms left len subsz n use mem rem st acc,
  (forall s l L m r lg dn,
     fst (examineF f mxa rt s l L m r (lg, dn)) <= Z.max lg (dp_max f mxa rt s l L m r)) ->
  fst (eloopF f mxa rt syms left len subsz n use mem rem st)
  <= Z.max (fst st)
       (dpm_loop (fun u m r => dp_max f mxa rt (syms - u) (2 * (left - u)) (len + 1)
                                 (m + (if r =? 0 then 0 else subsz)) (2 * r))
                 subsz n use mem rem acc).
Proof.
  intros f mxa rt syms left len subsz n.
  induction n as [|n IH]; intros use mem rem st acc HU.
  - cbn [eloopF dpm_loop]. lia.
  - cbn [eloopF dpm_loop]. unfold chain_code. destruct st as [lg dn].
    destruct (rem =? 0); cbv beta iota;
      (eapply Z.le_trans; [eapply IH; exact HU|]);
      match goal with
      | |- Z.max (fst (examineF _ _ _ ?s ?l ?L ?m ?r (lg, dn))) (dpm_loop ?ch ?sz ?nn ?u ?mm ?rr ?ac1)
           <= Z.max _ (dpm_loop _ _ _ _ _ _ ?ac2) =>
          unify ac1 ac2;
          pose proof (HU s l L m r lg dn) as Hc;
          pose proof (dpm_loop_acc_le ch sz nn u mm rr ac2) as Hacc
      end;
      cbn [fst] in *; lia.
Qed.

Lemma examine_upper : forall f mxa rt syms left len mem rem lg dn,
  fst (examineF f mxa rt syms left len mem rem (lg, dn))
  <= Z.max lg (dp_max f mxa rt syms left len mem rem).
Proof.
  induction f as [|f IH]; intros mxa rt syms left len mem rem lg dn.
  - cbn [examineF dp_max fst]. lia.
  - destruct (syms =? left) eqn:Hc.
    + cbn [examineF dp_max]. rewrite Hc. cbv beta iota zeta.
      destruct (drain (Z.to_nat left + 2) (2 ^ (len - rt)) left mem rem) as [[u m1] r1].
      cbn [fst]. lia.
    + destruct (PM.find (key5 syms left len mem rem) dn) as [[]|] eqn:HF.
      * cbn [examineF]. rewrite Hc. cbv beta iota zeta. rewrite HF. cbn [fst]. lia.
      * rewrite (examineF_fresh_eq f mxa rt syms left len mem rem lg dn Hc HF).
        cbn [dp_max]. rewrite Hc. unfold dpm_least, dpm_most. cbv beta iota zeta.
        destruct (drain (Z.to_nat (Z.max 0 (2 * left - syms)) + 2) (2 ^ (len - rt))
                    (Z.max 0 (2 * left - syms)) mem rem) as [[u1 m1] r1].
        cbv beta iota.
        eapply Z.le_trans; [apply eloop_upper with (acc := 0); intros; apply IH|].
        cbn [fst]. lia.
Qed.

(* ==========================================================================
   2.  Each seed call returns exactly max(large, dp_max).
   ========================================================================== *)

Definition SEGH (mx rt B : Z) : Prop :=
  1 <= rt /\ rt <= mx <= 15 /\ B = mx + rt + 2 /\ rt + 1 <= mx - 1.

(** The phase's state invariant (EnoughFitsB12.PHINV, spelled out). *)
Definition SINV (mx rt B : Z) (st : Z * PM.t unit) : Prop :=
  0 <= fst st /\ MINV mx rt B (snd st) (fst st) (rt + 1).

Lemma minv_empty : forall mxa rt B large ell, MINV mxa rt B (PM.empty unit) large ell.
Proof.
  intros mxa rt B large ell s l L m r _ _ Hf. rewrite PM.gempty in Hf. discriminate.
Qed.

Lemma sinv_empty : forall mx rt B large, 0 <= large -> SINV mx rt B (large, PM.empty unit).
Proof. intros mx rt B large H. split; [exact H | apply minv_empty]. Qed.

Lemma efuel_link_s : forall mx rt B, SEGH mx rt B ->
  Z.of_nat (Z.to_nat mx + 1) = B - (rt + 1).
Proof.
  intros mx rt B (Hrt & Hmx & HB & Hlt).
  rewrite Nat2Z.inj_add, Z2Nat.id by lia. lia.
Qed.

Lemma doms_seed : forall mx rt B, SEGH mx rt B -> forall n left,
  0 <= n <= 2 ^ 21 -> 0 <= left <= n ->
  DOMS rt mx n left (rt + 1) (2 ^ rt) 0.
Proof.
  intros mx rt B (Hrt & Hmx & HB & Hlt) n left Hn Hl.
  unfold DOMS.
  assert (H15 : (2:Z) ^ 15 = 32768) by (vm_compute; reflexivity).
  assert (Hprt : 2 ^ rt <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia).
  assert (Hprt0 : 0 < 2 ^ rt) by (apply Z.pow_pos_nonneg; lia).
  assert (Hp22 : 0 <= (rt + 1) * 2 ^ 22)
    by (apply Z.mul_nonneg_nonneg; [lia | apply Z.pow_nonneg; lia]).
  assert (Hsub0 : 0 <= 2 ^ (rt + 1 - rt)) by (apply Z.pow_nonneg; lia).
  split; [exact Hn|]. split; [exact Hl|]. split; [lia|].
  split; [left; lia|]. split; [lia|]. split; [lia | exact Hsub0].
Qed.

Lemma call_eq : forall mx rt B, SEGH mx rt B -> forall syms left st,
  0 <= syms <= 2 ^ 21 -> 0 <= left <= syms -> SINV mx rt B st ->
  fst (examineF (Z.to_nat mx + 1) mx rt syms left (rt + 1) (2 ^ rt) 0 st)
    = Z.max (fst st) (dp_max (Z.to_nat mx + 1) mx rt syms left (rt + 1) (2 ^ rt) 0)
  /\ SINV mx rt B (examineF (Z.to_nat mx + 1) mx rt syms left (rt + 1) (2 ^ rt) 0 st)
  /\ 0 <= dp_max (Z.to_nat mx + 1) mx rt syms left (rt + 1) (2 ^ rt) 0.
Proof.
  intros mx rt B HS syms left [lg dn] Hs Hl [Hg HM].
  cbn [fst snd] in Hg, HM.
  pose proof HS as (Hrt & Hmx & HB & Hlt).
  assert (Hd : DOMS rt mx syms left (rt + 1) (2 ^ rt) 0)
    by (apply (doms_seed mx rt B HS); lia).
  destruct (examine_sound (Z.to_nat mx + 1) rt mx B Hrt Hmx ltac:(lia)
              syms left (rt + 1) (2 ^ rt) 0 lg dn (efuel_link_s mx rt B HS) Hd Hg HM)
    as (Hga & HMc & _ & Hdp).
  pose proof (examine_upper (Z.to_nat mx + 1) mx rt syms left (rt + 1) (2 ^ rt) 0 lg dn) as Hup.
  pose proof (dp_nonneg (Z.to_nat mx + 1) mx rt syms left (rt + 1) (2 ^ rt) 0
                ltac:(apply Z.pow_nonneg; lia)) as Hnn.
  cbn [fst]. split; [lia|]. split; [split; [lia | exact HMc] | exact Hnn].
Qed.

(* ==========================================================================
   3.  enough_run, opened: the count phase, then enough_phase.
   ========================================================================== *)

(** enough_run's count phase (its inline [cnt] loop), as a constant. *)
Definition cntR (mx syms : Z) : Z * PM.t Z :=
  (fix cnt (i : nat) (n sum : Z) (memo : PM.t Z) {struct i} : Z * PM.t Z :=
     match i with
     | O => (sum, memo)
     | S i' =>
         let '(got, memo') := countF (Z.to_nat mx + 1)%nat mx n 2 1 memo in
         cnt i' (n + 1) (sum + got) memo'
     end) (Z.to_nat (syms - 1)) 2 0 (PM.empty Z).

Lemma enough_run_open : forall syms root max mx rt,
  ((syms <? 2) || (root <? 1) || (max <? 1))%bool = false ->
  mx = Z.min max (syms - 1) ->
  (syms - 1 >? 2 ^ mx - 1) = false ->
  ((mx >? 32) || (root >? 32) || (syms >? 2 ^ 20))%bool = false ->
  rt = Z.min root mx ->
  (syms <? 2 ^ (rt + 1)) = true ->
  enough_run syms root max
  = Some (fst (cntR mx syms), Some (enough_phase mx rt syms (snd (cntR mx syms)))).
Proof.
  intros syms root max mx rt G1 Emx G2 G3 Ert G4.
  unfold enough_run. rewrite G1. cbv beta iota zeta.
  rewrite <- Emx, G2. cbv iota. rewrite G3. cbv iota. rewrite <- Ert.
  fold (cntR mx syms).
  destruct (cntR mx syms) as [total numm]. cbn [fst snd].
  rewrite G4. reflexivity.
Qed.
