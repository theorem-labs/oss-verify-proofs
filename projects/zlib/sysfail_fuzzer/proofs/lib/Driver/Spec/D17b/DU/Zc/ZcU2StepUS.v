(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate ZcU2StepUS to the zlib scripted driver library from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefZApi.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate Uncompr GzHeader InflateHead HarnessFacts.
Import -(notations) ZIface InflateState Inflate Uncompr GzHeader InflateHead HarnessFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateCarDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateInvCall.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZLogFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZLogCompress.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZLogUncompress.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZArmsFacts12.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zc Require ZcU2LiftUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcU2StuckU.
Import ListNotations.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Open Scope Z_scope.

Definition CAR_INFLATE : Prop :=
  forall (St : Type) (hooks : zhooks St) (s : inflate_state) (zc : ZCall) (flush : Z) (hd : gz_header) (st : St)
         (x : (inflate_state * ZRet) * gz_header) (st' : St),
    ZcU2StuckU.u2_zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 ->
    InflateHead.inflate_hm ivar_16 hooks s zc flush hd st = Prog.MRet (x, st') ->
    InflateCarDef.CAR s -> InflateCarDef.CAR (fst (fst x)).

Definition UI_INFLATE : Prop :=
  forall (St : Type) (hooks : zhooks St) (s : inflate_state) (zc : ZCall) (flush : Z) (hd : gz_header) (st : St)
         (x : (inflate_state * ZRet) * gz_header) (st' : St),
    ZcU2StuckU.u2_zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 ->
    InflateHead.inflate_hm ivar_16 hooks s zc flush hd st = Prog.MRet (x, st') ->
    InflateCarDef.CAR s -> InflateInvCall.UI s ->
    InflateInvCall.UI (fst (fst x)) /\ 0 <= zr_consumed (snd (fst x)).

Definition UI_INIT2 : Prop :=
  forall (St : Type) (hooks : zhooks St) (zc : ZCall) (wb : Z) (st : St) (s : inflate_state) (r : ZRet) (st' : St),
    Inflate.inflateInit2_m ivar_16 hooks zc wb st = Prog.MRet ((Some s, r), st') -> InflateInvCall.UI s.

Definition u2_out (x : u2st) : list Z := List.rev_append (u2_out_rev x) [].

Lemma u2_out_mk : forall s z l lf ip ai ao (o : list Z) e x,
  u2_out (mkU2 s z l lf ip ai ao (List.rev_append o (u2_out_rev x)) e) = u2_out x ++ o.
Proof.
  intros. unfold u2_out. cbn [u2_out_rev]. rewrite !rev_append_rev, !app_nil_r, rev_app_distr, rev_involutive. reflexivity.
Qed.

Lemma u2_out_next : forall x r, u2_out (ZcU2LiftUS.u2_next x r) = u2_out x ++ zr_output (snd r).
Proof. intros x r. unfold ZcU2LiftUS.u2_next. apply u2_out_mk. Qed.

Definition u2M (x : u2st) : Z := u2_avail_in x + u2_len x + u2_avail_out x + u2_left x.

Definition zrng (z : zstrm) : Prop :=
  0 <= zs_total_in z < 2 ^ 64 /\ 0 <= zs_total_out z < 2 ^ 64 /\ 0 <= zs_adler z < 2 ^ 64 /\ - 2 ^ 31 <= zs_data_type z < 2 ^ 31.

Lemma ticks1 : forall t, 0 <= t -> t + 1 < 2^32 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.ticks 1 t = t + 1.
Proof.
  intros t H1 H2. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.ticks]. unfold m32, ones32. change 4294967295 with (Z.ones 32).
  rewrite Z.land_ones by lia. apply Z.mod_small. lia.
Qed.

Section Step.

  Hypothesis STUCK : ZcU2StuckU.INF_STUCK.

  Hypothesis CARI : CAR_INFLATE.

  Hypothesis UIINF : UI_INFLATE.

  Variables (inb : list Z) (cap t0 : Z) (b0 : N).

  Hypothesis H_INB : Forall (fun b => 0 <= b < 256) inb.

  Hypothesis H_INL : zlength inb + 4 < 2^31.

  Hypothesis H_CAP : 0 <= cap < 2^31.

  Hypothesis H_T0 : 0 <= t0 /\ t0 + 5 < 2^31.

  Definition u2_bk (x : u2st) : Prop :=
    0 <= u2_in_pos x /\ 0 <= u2_avail_in x /\ 0 <= u2_len x /\ u2_in_pos x + u2_avail_in x + u2_len x = zlength inb
    /\ 0 <= u2_avail_out x /\ 0 <= u2_left x /\ zlength (u2_out x) + u2_avail_out x + u2_left x = cap
    /\ (u2_avail_out x = 0 \/ u2_left x = 0) /\ (u2_avail_in x = 0 \/ u2_len x = 0)
    /\ Forall (fun b => 0 <= b < 256) (u2_out x).

  Definition u2_prime (x : u2st) : Prop :=
    u2_in_pos x = 0 \/ (u2_avail_in x = 0 /\ u2_len x = 0) \/ (u2_avail_out x = 0 /\ u2_left x = 0).

  Definition u2_mdl (x : u2st) : Prop :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZLogUncompress.JST b0 (u2_s x) /\ InflateCarDef.CAR (u2_s x) /\ InflateInvCall.UI (u2_s x).

  Definition u2_tk (x : u2st) (n : Z) : Prop :=
    t0 + 1 <= n <= t0 + 2 /\ (is_window_blk (u2_s x) = None -> n = t0 + 1).

  Lemma u2_refill : forall x, u2_bk x ->
    ZcU2LiftUS.u2_ai x = zlength inb - u2_in_pos x /\ ZcU2LiftUS.u2_ao x = cap - zlength (u2_out x)
    /\ ZcU2LiftUS.u2_ln x = 0 /\ ZcU2LiftUS.u2_lf x = 0 /\ 0 <= ZcU2LiftUS.u2_ai x < 2^31 /\ 0 <= ZcU2LiftUS.u2_ao x < 2^31.
  Proof.
    intros x (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10).
    assert (ZO : 0 <= zlength (u2_out x)) by (unfold zlength; lia).
    assert (AI : ZcU2LiftUS.u2_ai x = zlength inb - u2_in_pos x /\ ZcU2LiftUS.u2_ln x = 0).
    { unfold ZcU2LiftUS.u2_ln, ZcU2LiftUS.u2_ai. destruct (u2_avail_in x =? 0) eqn:EI; cbv iota.
      - apply Z.eqb_eq in EI. destruct (U2_MAX <? u2_len x) eqn:LT; cbv iota.
        + apply Z.ltb_lt in LT. unfold U2_MAX in LT. lia.
        + rewrite wrap32_id by lia. replace (u2_len x - u2_len x) with 0 by ring. split; [lia| reflexivity].
      - apply Z.eqb_neq in EI. destruct B9 as [B9|B9]; [contradiction| split; lia]. }
    assert (AO : ZcU2LiftUS.u2_ao x = cap - zlength (u2_out x) /\ ZcU2LiftUS.u2_lf x = 0).
    { unfold ZcU2LiftUS.u2_lf, ZcU2LiftUS.u2_ao. destruct (u2_avail_out x =? 0) eqn:EO; cbv iota.
      - apply Z.eqb_eq in EO. destruct (U2_MAX <? u2_left x) eqn:LT; cbv iota.
        + apply Z.ltb_lt in LT. unfold U2_MAX in LT. lia.
        + rewrite wrap32_id by lia. replace (u2_left x - u2_left x) with 0 by ring. split; [lia| reflexivity].
      - apply Z.eqb_neq in EO. destruct B8 as [B8|B8]; [contradiction| split; lia]. }
    destruct AI as [AI LN]. destruct AO as [AO LF]. rewrite AI, AO, LN, LF. repeat split; lia.
  Qed.

  Lemma u2_ao_nz : forall x, u2_avail_out x <> 0 -> ZcU2LiftUS.u2_ao x = u2_avail_out x /\ ZcU2LiftUS.u2_lf x = u2_left x.
  Proof. intros x H. unfold ZcU2LiftUS.u2_ao, ZcU2LiftUS.u2_lf. apply Z.eqb_neq in H. rewrite H. split; reflexivity. Qed.

  Lemma u2_ai_nz : forall x, u2_avail_in x <> 0 -> ZcU2LiftUS.u2_ai x = u2_avail_in x /\ ZcU2LiftUS.u2_ln x = u2_len x.
  Proof. intros x H. unfold ZcU2LiftUS.u2_ai, ZcU2LiftUS.u2_ln. apply Z.eqb_neq in H. rewrite H. split; reflexivity. Qed.

  Lemma u2_ao_z : forall x, u2_bk x -> u2_avail_out x = 0 -> ZcU2LiftUS.u2_ao x = u2_left x.
  Proof. intros x BK H. destruct (u2_refill x BK) as (_ & AO & _). pose proof BK as (_ & _ & _ & _ & _ & _ & B7 & _). lia. Qed.

  Lemma u2_ai_z : forall x, u2_bk x -> u2_avail_in x = 0 -> ZcU2LiftUS.u2_ai x = u2_len x.
  Proof. intros x BK H. destruct (u2_refill x BK) as (AI & _). pose proof BK as (_ & _ & _ & B4 & _). lia. Qed.

  Lemma u2_input : forall x, u2_bk x ->
    zc_input (ZcU2LiftUS.u2_zc inb x) = zskipn (u2_in_pos x) inb
    /\ zlength (zc_input (ZcU2LiftUS.u2_zc inb x)) = ZcU2LiftUS.u2_ai x.
  Proof.
    intros x BK. destruct (u2_refill x BK) as (AI & _). pose proof BK as (B1 & B2 & B3 & B4 & _).
    unfold ZcU2LiftUS.u2_zc. cbn [zc_input]. rewrite AI. unfold zfirstn, zskipn.
    rewrite firstn_all2 by (rewrite length_skipn; unfold zlength in *; lia).
    split; [reflexivity|]. unfold zlength. rewrite length_skipn. unfold zlength in B4. lia.
  Qed.

  Lemma u2_zcall : forall x, u2_bk x -> zrng (u2_z x) ->
    ZcU2StuckU.u2_zcall_ok (ZcU2LiftUS.u2_zc inb x) /\ zlength (zc_input (ZcU2LiftUS.u2_zc inb x)) + 4 < 2 ^ 32.
  Proof.
    intros x BK ZR. destruct (u2_refill x BK) as (AI & AO & _ & _ & AIR & AOR). destruct (u2_input x BK) as (EI & LI).
    pose proof BK as (B1 & _).
    split; [| rewrite LI; lia].
    unfold ZcU2StuckU.u2_zcall_ok. rewrite LI. unfold ZcU2LiftUS.u2_zc. cbn [zc_input zc_avail_out zc_strm].
    destruct ZR as (Z1 & Z2 & Z3 & Z4).
    split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZLogCompress.bytes_zfirstn_zskipn; exact H_INB|]. split; [lia|]. split; [lia|]. auto.
  Qed.

  Theorem u2_step : forall x (t sc : Z) (cf : list Z) (a1 : (inflate_state * ZRet) * gz_header) (g1 : zghost),
    u2_bk x -> u2_mdl x -> u2_tk x t -> zrng (u2_z x) ->
    ZcU2LiftUS.u2_m1 inb x (hooksD req_zc G0) (mkG t sc cf []) = Prog.MRet (a1, g1) ->
    zr_consumed (snd (fst a1)) <= ZcU2LiftUS.u2_ai x -> zlength (zr_output (snd (fst a1))) <= ZcU2LiftUS.u2_ao x ->
    Forall (fun b => 0 <= b < 256) (zr_output (snd (fst a1))) ->
    u2_bk (ZcU2LiftUS.u2_next x (fst a1)) /\ u2_mdl (ZcU2LiftUS.u2_next x (fst a1)) /\ t <= zg_tick g1 <= t0 + 2
    /\ (u2_err (ZcU2LiftUS.u2_next x (fst a1)) = Z_OK ->
        u2_tk (ZcU2LiftUS.u2_next x (fst a1)) (zg_tick g1) /\ u2_prime (ZcU2LiftUS.u2_next x (fst a1))
        /\ u2M (ZcU2LiftUS.u2_next x (fst a1)) < u2M x).
  Proof.
    intros x t sc cf a1 g1 BK (J & CR & UI0) (TK1 & TK2) ZR E1 CONSH OLEN OBY.
    remember (zg_tick g1) as n1 eqn:EN.
    destruct (u2_refill x BK) as (AI & AO & LN & LF & AIR & AOR). destruct (u2_input x BK) as (_ & LI).
    destruct (u2_zcall x BK ZR) as (ZOK & ZB).
    pose proof BK as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10).
    assert (ZO : 0 <= zlength (u2_out x)) by (unfold zlength; lia).
     
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZLogUncompress.inflate_h0_post t sc cf (u2_s x) (ZcU2LiftUS.u2_zc inb x) Z_NO_FLUSH 0 [] b0 J)
      as (s' & zr & i' & L' & EH & J' & WP).
    assert (EH1 : inflate_h0 ivar_16 (hooksD req_zc G0) (u2_s x) (ZcU2LiftUS.u2_zc inb x) Z_NO_FLUSH (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZLogCompress.gh t sc cf 0 [])
                  = Prog.MRet (fst a1, g1)).
    { unfold inflate_h0. rewrite (ZLogFacts.sbind_run _ _ _ _ _ E1). reflexivity. }
    rewrite EH1 in EH. injection EH as EA EG.
     
    pose proof (CARI _ (hooksD req_zc G0) (u2_s x) (ZcU2LiftUS.u2_zc inb x) Z_NO_FLUSH gz_header_zero (mkG t sc cf []) a1 g1
                  ZOK ZB E1 CR) as CR'.
    destruct (UIINF _ (hooksD req_zc G0) (u2_s x) (ZcU2LiftUS.u2_zc inb x) Z_NO_FLUSH gz_header_zero (mkG t sc cf []) a1 g1
                ZOK ZB E1 CR UI0) as (UI' & C0).
    assert (CONS : 0 <= zr_consumed (snd (fst a1)) <= ZcU2LiftUS.u2_ai x) by (split; [exact C0 | exact CONSH]).
    clear C0 CONSH.
    destruct a1 as [[s1 zr1] hd1]. cbn [fst snd] in *. injection EA as -> ->.
    set (c := zr_consumed zr) in *. set (o := zlength (zr_output zr)) in *.
    assert (OZ : 0 <= o) by (subst o; unfold zlength; lia).
    unfold ZcU2LiftUS.u2_next. cbn [fst snd u2_s u2_in_pos u2_avail_in u2_len u2_avail_out u2_left u2_err].
    rewrite LN, LF. rewrite (wrap32_id (ZcU2LiftUS.u2_ai x - c)) by lia. rewrite (wrap32_id (ZcU2LiftUS.u2_ao x - o)) by lia.
     
    assert (TKS : t <= n1 <= t0 + 2 /\
                  (zr_rc zr = Z_OK -> t0 + 1 <= n1 <= t0 + 2 /\ (is_window_blk s' = None -> n1 = t0 + 1))).
    { subst n1. rewrite EG. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZLogCompress.gh. cbn [zg_tick]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZLogCompress.tk.
      destruct WP as [(-> & -> & W)|(W0 & -> & -> & W & WR)].
      - cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.ticks]. split; [lia|]. intros _. split; [lia|]. intros N. apply TK2. rewrite <- W. exact N.
      - rewrite ticks1 by lia. pose proof (TK2 W0) as T1. split; [lia|]. intros EOK. split; [lia|]. intros N.
        exfalso. rewrite N in W. destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZLogCompress.gr t sc cf 0) as [[b g]|] eqn:G; cbn [option_map] in W;
          [discriminate W|]. rewrite (WR eq_refl) in EOK. discriminate EOK. }
    destruct TKS as (TKA & TKB).
    split.
    {  
      unfold u2_bk. cbn [u2_in_pos u2_avail_in u2_len u2_avail_out u2_left]. rewrite u2_out_mk.
      assert (ZA : zlength (u2_out x ++ zr_output zr) = zlength (u2_out x) + o) by (subst o; unfold zlength; rewrite length_app; lia).
      rewrite ZA. refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))))); try lia.
      apply Forall_app. split; [exact B10| exact OBY]. }
    split; [split; [exact J'| split; [exact CR'| exact UI']]|].
    split; [exact TKA|].
    intros EOK. cbn [u2_err] in EOK.
    destruct (STUCK _ (hooksD req_zc G0) (u2_s x) (ZcU2LiftUS.u2_zc inb x) gz_header_zero (mkG t sc cf []) ((s', zr), hd1) g1
                ZOK ZB CR UI0 E1 EOK) as [ST PG].
    cbn [fst snd] in ST, PG. rewrite LI in ST. unfold ZcU2LiftUS.u2_zc in ST. cbn [zc_avail_out] in ST. fold o in ST.
    split; [exact (TKB EOK)|].
    split.
    - unfold u2_prime. cbn [u2_in_pos u2_avail_in u2_len u2_avail_out u2_left]. destruct ST as [ST|ST]; [right; left| right; right]; lia.
    - unfold u2M. cbn [u2_avail_in u2_len u2_avail_out u2_left].
      assert (PG' : 0 < c \/ 0 < o).
      { destruct PG as [PG|PG]; [left; exact PG| right]. subst o. destruct (zr_output zr); [contradiction| unfold zlength; cbn; lia]. }
      lia.
  Qed.

  Lemma u2_init : forall s z, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZLogUncompress.JST b0 s -> InflateCarDef.CAR s -> InflateInvCall.UI s ->
    is_window_blk s = None ->
    let x0 := mkU2 s z (zlength inb) cap 0 0 0 [] Z_OK in
    u2_bk x0 /\ u2_prime x0 /\ u2_mdl x0 /\ u2_tk x0 (t0 + 1) /\ u2M x0 = zlength inb + cap.
  Proof.
    intros s z J CR UI0 W x0. subst x0. unfold u2_bk, u2_prime, u2_mdl, u2_tk, u2M, u2_out.
    cbn [u2_s u2_in_pos u2_avail_in u2_len u2_avail_out u2_left u2_out_rev List.rev_append].
    assert (LI : 0 <= zlength inb) by (unfold zlength; lia).
    split; [| split; [left; reflexivity| split; [split; [exact J| split; [exact CR| exact UI0]]|
                                                 split; [split; [lia| intros _; reflexivity]| ring]]]].
    change (zlength (@nil Z)) with 0. repeat split; try lia; auto.
  Qed.

End Step.
