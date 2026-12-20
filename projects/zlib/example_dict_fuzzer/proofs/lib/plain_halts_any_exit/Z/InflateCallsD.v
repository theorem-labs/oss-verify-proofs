(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Prelim ZApi ZApiD ZHarnessD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.Z Require Import Inftrees.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import InflateFast.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.Z Require Import InflateArms Inflate.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ModelRel.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.Z Require Import InftreesCoverage.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import AdlerModel RefZApi.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.Z Require Import RefInflateRel RefUpdWin1 RefInflate_runA.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.Z Require Import RefInflateSafeD RefInflateSafeT RefInflateSafeH RefInflateSafeK RefInflateSafeS1 RefInflateSafeS2 RefInflateSafeS3.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.Z Require Import RefInflateEqD RefInflateEqA2 RefInflateEqF RefInflateEqS RefInflateEqU RefInflateEqB InflateFrameIn InflateCall.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.Z Require Import HarnessSmall ZApiInst ZTaintI InflateStall InflateStallC InflateStallCS InflateFrameDict ZInflDict ZInflCheck HarnessDict ZApiInstD ZApiOkD.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Section ModelLevel.

  Definition JX (x : istream) : Prop := IREL (iz_s x) x /\ ICKz (iz_s x) (iz_z x).

  Lemma JX_init : JX zi_init.
  Proof.
    split.
    -
      change (IREL is0 zi_init). rewrite is0_of. exact (IREL_init g0).
    - exact ICKz_zi_init.
  Qed.

  Lemma JX_facts : forall x, JX x -> INV (iz_s x) /\ UWS (iz_s x) /\ IEQ (iz_s x) (iz_s x) /\ ICKz (iz_s x) (iz_z x).
  Proof. intros x [(HQ & HU & HI & _) HK]. split; [exact HI|]. split; [exact HU|]. split; [exact HQ | exact HK]. Qed.

  Lemma JX_adler : forall x, JX x -> is_mode (iz_s x) = DICT -> zs_adler (iz_z x) = is_check (iz_s x) /\ 0 <= zs_adler (iz_z x) < 2 ^ 32.
  Proof. intros x [_ [K A]] M. rewrite (A M). split; [reflexivity | exact (K M)]. Qed.

  Theorem id_call_facts : forall x inp ao ok, JX x -> ZC (mkZCall inp ao (iz_z x)) ->
    let '(x', consumed, bs, rc) := zid_inflate inp x ao ok in
    JX x'
    /\ 0 <= zlength bs <= ao
    /\ (rc = Z_OK -> 0 <= consumed <= zlength inp /\ ((zlength bs = ao /\ OSTALLED (iz_s x')) \/ (consumed = zlength inp /\ STALLED (iz_s x'))))
    /\ (rc = Z_NEED_DICT -> 0 <= consumed <= zlength inp /\ is_havedict (iz_s x) = 0 /\ is_mode (iz_s x') = DICT /\ is_havedict (iz_s x') = 0)
    /\ (ao = 0 -> OSTALLED (iz_s x) -> rc = Z_BUF_ERROR \/ rc = Z_MEM_ERROR)
    /\ (inp = [] -> STALLED (iz_s x) -> rc = Z_BUF_ERROR \/ rc = Z_MEM_ERROR)
    /\ (rc <> Z_NEED_DICT -> is_mode (iz_s x') <> DICT).
  Proof.
    intros x inp ao ok HJ Hz. pose proof (JX_facts x HJ) as (HI & HUS & HQ & HK). pose proof Hz as (Hao & Hlen & Hby). cbn [zc_avail_out zc_input] in Hao, Hlen, Hby.
    pose proof (zid_inflate_facts inp x ao ok HI Hz) as F1.
    pose proof (zid_inflate_dict inp x ao ok ltac:(lia) HK) as F2.
    pose proof (zid_inflate_need_dict inp x ao ok HI HK Hz) as F3.
    pose proof (IREL_step (iz_s x) x (mkZCall inp ao (iz_z x)) g0 ok Z_NO_FLUSH (proj1 HJ) Hz) as RS'. cbv zeta in RS'. destruct RS' as (_ & _ & HR').
    change (wans_g g0 ok) with (wans ok) in HR'.
    pose proof (sq_call2 (iz_s x) (mkZCall inp ao (iz_z x)) (wans ok) HI HUS HQ Hz) as SQC. cbv zeta in SQC.
    pose proof (ostalled_call_rc (iz_s x) (mkZCall inp ao (iz_z x)) (wans ok) HI Hz) as OSC. cbv zeta in OSC.
    pose proof (stalled_call_rc (iz_s x) (mkZCall inp ao (iz_z x)) (wans ok) HI HUS Hz) as STC. cbv zeta in STC.
    unfold zid_inflate in *.
    destruct (inflate_p (wans ok) (iz_s x) (mkZCall inp ao (iz_z x)) Z_NO_FLUSH) as [[s' zr] asked].
    cbn [fst snd zc_avail_out zc_input iz_s] in SQC, OSC, STC, HR', F1, F2, F3 |- *.
    destruct F1 as (F1a & F1b & _ & _). destruct F2 as (F2a & F2b & F2c).
    split; [exact (conj HR' F2b)|]. split; [exact F1a|]. split; [| split; [exact F3 | split; [exact OSC | split; [exact STC | exact (proj2 (F2c (INV_check _ HI)))]]]].
    intros E. split; [exact (proj1 (F1b E)) | exact (SQC E)].
  Qed.

  Theorem id_setdict_facts : forall x dict ok, JX x ->
    let '(x', rc) := zi_setdict x dict ok in
    JX x' /\ (rc = Z_OK -> is_havedict (iz_s x') = 1).
  Proof.
    intros x dict ok [HR HK].
    pose proof (IREL_zi_setdict (iz_s x) x dict g0 ok HR) as R. cbv zeta in R. destruct R as (_ & _ & R3).
    change (wans_g g0 ok) with (wans ok) in R3.
    pose proof (zi_setdict_dict x dict ok) as D.
    unfold zi_setdict in *. destruct (isetdict_p (wans ok) (iz_s x) (iz_z x) dict) as [[s' zr] b]. cbn [fst snd iz_s] in R3, D |- *.
    destruct D as (_ & D1 & D2 & _). split; [split; [exact R3 | exact (D1 HK)] | intros E; exact (proj1 (D2 E))].
  Qed.

End ModelLevel.

Section SpecLevel.
  Import Prelim ZApiD ZHarnessD.

  Definition ST (x : idst zinstD) : Prop :=
    (ids_inp x = [] /\ STALLED (iz_s (ids_is x))) \/ (ids_ao x = 0 /\ OSTALLED (iz_s (ids_is x))).

  Definition WFX (x : idst zinstD) : Prop :=
    JX (ids_is x) /\ Forall (fun b => 0 <= b < 256) (ids_inp x) /\ Prelim.zlength (ids_inp x) < 2 ^ 32 /\ 0 <= ids_ao x < 2 ^ 32.

  Definition RANKP (k : nat) (x : idst zinstD) : Prop :=
    match k with
    | O => ST x
    | S O => ST x \/ is_havedict (iz_s (ids_is x)) <> 0
    | S (S _) => True
    end.

  Definition JD (k : nat) (x : idst zinstD) : Prop := WFX x /\ RANKP k x.

  Lemma RANKP_ST : forall k x, ST x -> RANKP k x.
  Proof. intros [|[|k]] x H; cbn [RANKP]; [exact H | left; exact H | exact I]. Qed.

  Theorem JD_init : forall comprc n, Forall (fun b => 0 <= b < 256) comprc -> Prelim.zlength comprc < 2 ^ 32 -> 0 <= n < 2 ^ 32 ->
    JD 2 (mkIDS (id_init zinstD) comprc n []).
  Proof.
    intros comprc n Hb Hl Hn. split; [| exact I]. split; [cbn [ids_is id_init zinstD]; exact JX_init|]. cbn [ids_inp ids_ao]. split; [exact Hb|]. split; [exact Hl | exact Hn].
  Qed.

  Lemma Forall_zdrop : forall (P : Z -> Prop) n (l : list Z), Forall P l -> Forall P (zdrop n l).
  Proof.
    intros P n l H. unfold zdrop. generalize (Z.to_nat n) as k. intros k. revert k.
    induction H as [|a l Ha Hl IH]; intros [|k]; cbn; [constructor|constructor|constructor; assumption|apply IH].
  Qed.

  Lemma zlength_zdrop_le : forall n (l : list Z), Prelim.zlength (zdrop n l) <= Prelim.zlength l.
  Proof. intros n l. unfold zdrop, Prelim.zlength. rewrite length_skipn. lia. Qed.

  Lemma zdrop_all : forall (l : list Z), zdrop (Prelim.zlength l) l = [].
  Proof. intros l. unfold zdrop, Prelim.zlength. rewrite Nat2Z.id. apply skipn_all. Qed.

  Theorem JD_step : forall k x dict dictId okw oks, JD k x ->
    idl_step zinstD dict dictId okw oks x <> inr IDstuck
    /\ forall x', idl_step zinstD dict dictId okw oks x = inl x' -> exists k', k = S k' /\ JD k' x'.
  Proof.
    intros k x dict dictId okw oks [(HJ & Hby & Hlen & Hao) HRK].
    pose proof (Zle_0_nat (length (ids_inp x))) as LN. change (Z.of_nat (length (ids_inp x))) with (Prelim.zlength (ids_inp x)) in LN.
    assert (HZC : ZC (mkZCall (ids_inp x) (ids_ao x) (iz_z (ids_is x)))).
    { unfold ZC. cbn [zc_avail_out zc_input]. split; [exact Hao|]. split; [change (ZIface.zlength (ids_inp x)) with (Prelim.zlength (ids_inp x)); exact Hlen | exact Hby]. }
    pose proof (id_call_facts (ids_is x) (ids_inp x) (ids_ao x) okw HJ HZC) as F.
    unfold idl_step. cbn [id_inflate id_adler id_setdict zinstD].
    destruct (zid_inflate (ids_inp x) (ids_is x) (ids_ao x) okw) as [[[is' consumed] bs] rc].
    destruct F as (FJ & Fbs & FOK & FND & FOS & FSS & _).
    change (ZIface.zlength bs) with (Prelim.zlength bs) in Fbs, FOK. change (ZIface.zlength (ids_inp x)) with (Prelim.zlength (ids_inp x)) in FOK, FND.

    unfold i_out_okD. replace (Prelim.zlength bs <=? ids_ao x) with true by (symmetry; apply Z.leb_le; lia). cbn [negb].

    assert (STOP : ST x -> rc = Z_BUF_ERROR \/ rc = Z_MEM_ERROR).
    { intros [[E HS]|[E HS]]; [exact (FSS E HS) | exact (FOS E HS)]. }

    destruct (Z.eqb_spec rc ZApi.Z_STREAM_END) as [EE|NE].
    { split; [intros X; discriminate X | intros x' X; discriminate X]. }
    destruct (Z.eqb_spec rc ZApiD.Z_NEED_DICT) as [ED|ND]; [| destruct (Z.eqb_spec rc ZApi.Z_OK) as [EO|NO]]; cbn [orb].
    -
      change ZApiD.Z_NEED_DICT with Z_NEED_DICT in ED.
      destruct (FND ED) as (Fc & Fh0 & Fm & Fh0'). unfold i_in_okD.
      replace ((0 <=? consumed) && (consumed <=? Prelim.zlength (ids_inp x))) with true
        by (symmetry; apply andb_true_iff; split; apply Z.leb_le; lia). cbn [negb].
      replace (rc =? ZApi.Z_OK) with false by (symmetry; apply Z.eqb_neq; rewrite ED; intros X; cbv in X; discriminate X).
      destruct (zs_adler (iz_z is') =? dictId); cbn [negb].
      2:{ split; [intros X; discriminate X | intros x' X; discriminate X]. }
      pose proof (id_setdict_facts is' dict oks FJ) as FS.
      destruct (zi_setdict is' dict oks) as [is2 rc2]. cbn [ids_inp ids_ao ids_out ids_is].
      destruct (Z.eqb_spec rc2 ZApi.Z_OK) as [E2|N2].
      2:{ split; [intros X; discriminate X | intros x' X; discriminate X]. }
      change ZApi.Z_OK with Z_OK in E2.
      destruct FS as [FJ2 Fh1]. specialize (Fh1 E2).
      split; [intros X; discriminate X|]. intros x' X. injection X as <-.

      destruct k as [|[|k']].
      { exfalso. cbn [RANKP] in HRK. destruct (STOP HRK) as [E|E]; rewrite E in ED; cbv in ED; discriminate ED. }
      { exfalso. cbn [RANKP] in HRK. destruct HRK as [HS|Hh]; [destruct (STOP HS) as [E|E]; rewrite E in ED; cbv in ED; discriminate ED | exact (Hh Fh0)]. }
      exists (S k'). split; [reflexivity|]. split.
      + split; [exact FJ2|]. cbn [ids_inp ids_ao]. split; [apply Forall_zdrop; exact Hby|]. split; [pose proof (zlength_zdrop_le consumed (ids_inp x)); lia | lia].
      + destruct k' as [|k'']; cbn [RANKP]; [right; cbn [ids_is]; rewrite Fh1; intros X; discriminate X | exact I].
    -
      replace (rc =? ZApi.Z_OK) with true by (symmetry; apply Z.eqb_eq; exact EO). change ZApi.Z_OK with Z_OK in EO.
      destruct (FOK EO) as [Fc FST]. unfold i_in_okD.
      replace ((0 <=? consumed) && (consumed <=? Prelim.zlength (ids_inp x))) with true
        by (symmetry; apply andb_true_iff; split; apply Z.leb_le; lia). cbn [negb].
      split; [intros X; discriminate X|]. intros x' X. injection X as <-.
      destruct k as [|k'].
      { exfalso. cbn [RANKP] in HRK. destruct (STOP HRK) as [E|E]; rewrite E in EO; cbv in EO; discriminate EO. }
      exists k'. split; [reflexivity|].
      assert (HST' : ST (@mkIDS zinstD is' (zdrop consumed (ids_inp x)) (ids_ao x - Prelim.zlength bs) (ids_out x ++ bs))).
      { unfold ST. cbn [ids_inp ids_ao ids_is]. destruct FST as [[A B]|[A B]].
        - right. split; [lia | exact B].
        - left. split; [rewrite A; apply zdrop_all | exact B]. }
      split; [| apply RANKP_ST; exact HST'].
      split; [exact FJ|]. cbn [ids_inp ids_ao]. split; [apply Forall_zdrop; exact Hby|]. split; [pose proof (zlength_zdrop_le consumed (ids_inp x)); lia | lia].
    -
      split; [intros X; discriminate X | intros x' X; discriminate X].
  Qed.

End SpecLevel.
