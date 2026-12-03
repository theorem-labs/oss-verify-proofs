(* U twin of                (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.ZRestart4 — layer 3: CODELENS restart (pc-inflate,           ; Z1's S2)

    CODELENS reads the code lengths one by one, saving each in [lens] and [have]. A leave inside an item comes from
    its DECODE or its NEEDBITS, before the item changes anything. The restart reads the item again: the decode hits
    the same entry (       's replication, [rep_ok]), and the NEEDBITS restarts as in [needbits_restart]. The loop's
    fuel is irrelevant once it covers the items left. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inftrees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateGarbBase.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvTab.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvRun.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvDec.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMono.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsF.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZDisp.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRestart.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRestart2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRestart3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZCodeLens.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope am_scope.

(** A decode that hit at [b] bits hits the same entry with more bits. *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma rehit : forall (rd : Z -> Z) root h h' b, rep_ok rd root -> 0 <= root <= 15 ->
  0 <= h -> 0 <= h' -> 0 <= b -> h' mod 2 ^ b = h mod 2 ^ b ->
  0 <= code_bits (rd (h mod 2 ^ root)) <= b -> code_bits (rd (h mod 2 ^ root)) <= root ->
  (is_linkop (code_op (rd (h mod 2 ^ root))) = false \/ root <= b) ->
  rd (h' mod 2 ^ root) = rd (h mod 2 ^ root).
Proof.
  intros rd root h h' b REP Hr Hh Hh' Hb E Hl Hlr [NL | Rb].
  - exact (root_stable rd root REP (proj1 Hr) h h' b Hb E NL Hl Hlr).
  - rewrite <- (mod_pow2_le h root b), <- (mod_pow2_le h' root b) by lia. rewrite E. reflexivity.
Qed.

(** The CODES table, as CODELENS reads it. *)
Definition PCB (w : iw) : Prop :=
  0 <= ir_bits (w_r w) /\ 0 <= ir_hold (w_r w) /\ is_lencode (w_s w) = CDyn 0
  /\ (exists ext, tab_ok CODES (fun i => cat (is_codes (w_s w)) (CDyn 0) i) (is_lenbits (w_s w)) ext = true)
  /\ rep_ok (fun i => cat (is_codes (w_s w)) (CDyn 0) i) (is_lenbits (w_s w)).

Lemma codes_need1 : forall s ext, tab_ok CODES (fun i => cat (is_codes s) (CDyn 0) i) (is_lenbits s) ext = true ->
  forall h, code_bits (code_at s (CDyn 0) (BITSv h (is_lenbits s))) <= 15.
Proof.
  intros s ext T h. rewrite code_at_cat. destruct (tab_ok_root _ _ _ _ T) as (R1 & _).
  destruct (tab_root_entry CODES _ _ ext (BITSv h (is_lenbits s)) T (BITSv_root h (is_lenbits s) ltac:(lia))) as (B & _).
  lia.
Qed.

Lemma codes_rehit : forall s ext h h' b, tab_ok CODES (fun i => cat (is_codes s) (CDyn 0) i) (is_lenbits s) ext = true ->
  rep_ok (fun i => cat (is_codes s) (CDyn 0) i) (is_lenbits s) ->
  0 <= h -> 0 <= h' -> 0 <= b -> h' mod 2 ^ b = h mod 2 ^ b ->
  code_bits (code_at s (CDyn 0) (BITSv h (is_lenbits s))) <= b ->
  code_at s (CDyn 0) (BITSv h' (is_lenbits s)) = code_at s (CDyn 0) (BITSv h (is_lenbits s)).
Proof.
  intros s ext h h' b T REP Hh Hh' Hb E Hl. destruct (tab_ok_root _ _ _ _ T) as (R1 & _).
  rewrite !code_at_cat in *. rewrite !BITSv_idx in * by lia.
  destruct (tab_root_entry CODES _ _ ext (h mod 2 ^ is_lenbits s) T ltac:(apply Z.mod_pos_bound; apply Z.pow_pos_nonneg; lia))
    as (B & Hr & _ & [(NL & _) | (_ & BB & _)]); cbv beta in *.
  - apply (rehit (fun i => cat (is_codes s) (CDyn 0) i) (is_lenbits s) h h' b REP ltac:(lia) Hh Hh' Hb E);
      [lia | lia | left; exact NL].
  - apply (rehit (fun i => cat (is_codes s) (CDyn 0) i) (is_lenbits s) h h' b REP ltac:(lia) Hh Hh' Hb E);
      [lia | lia | right; lia].
Qed.

Lemma nb_leave_hold : forall k n w w', NEEDBITS_k k n w = ALeave w' -> 0 <= ir_bits (w_r w) -> n <= 32 ->
  0 <= ir_hold (w_r w) ->
  ir_bits (w_r w) <= ir_bits (w_r w') /\ 0 <= ir_hold (w_r w')
  /\ ir_hold (w_r w') mod 2 ^ ir_bits (w_r w) = ir_hold (w_r w) mod 2 ^ ir_bits (w_r w).
Proof.
  induction k as [|k IH]; intros n w w' E Hb Hn Hh.
  - cbn [NEEDBITS_k] in E. discriminate E.
  - rewrite nb_unfold in E. destruct (Z.ltb_spec (ir_bits (w_r w)) n) as [Lt|Ge]; [| discriminate E].
    destruct (PULLBYTE w) as [[] w2 | w2 | rc w2] eqn:P; [| | discriminate E].
    + destruct (pull_bits w w2 P) as (_ & _ & B2 & _). rewrite ?wrap32_id in B2 by lia.
      pose proof (pull_regs_hold w w2 P) as H2.
      destruct (IH n w2 w' E ltac:(lia) Hn ltac:(rewrite H2; apply wrap64_range)) as (A5 & A6 & A7).
      split; [lia|]. split; [exact A6|].
      rewrite B2 in A7. rewrite <- (mod_pow2_le (ir_hold (w_r w')) (ir_bits (w_r w)) (ir_bits (w_r w) + 8)) by lia.
      rewrite A7, (mod_pow2_le _ _ (ir_bits (w_r w) + 8)) by lia. rewrite H2. apply pull_hold_mod; lia.
    + injection E as <-. unfold PULLBYTE in P. destruct (ir_have (w_r w) =? 0); [| discriminate P].
      injection P as <-. repeat split; lia.
Qed.

Lemma bind_cong_l : forall {A B} (m : AM A) (f : A -> AM B) w1 w2, m w1 = m w2 -> abind m f w1 = abind m f w2.
Proof. intros A B m f w1 w2 H. rewrite !abind_run, H. reflexivity. Qed.

End RtBudS.
Ltac noleave2 := repeat (noleave_step || match goal with
  | |- NoLeave (lens_repeat _ _) => unfold lens_repeat
  | |- NoLeave (set_lens _ _) => unfold set_lens
  end).
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

(** ** One item of CODELENS *)

Lemma body_restart : forall dI dO Ws W V', More dI dO Ws W -> PCB Ws -> codelens_body Ws = ALeave V' ->
  w_s V' = w_s Ws /\ codelens_body (partner dI dO W V') = codelens_body W.
Proof.
  intros dI dO Ws W V' M (Hb & Hh & Hlc & (ext & T) & REP) E. pose proof (mo_s _ _ _ _ M) as Hs.
  pose proof (codes_need1 (w_s Ws) ext T) as N1.
  unfold codelens_body in E. rewrite gs_bind in E. cbv beta in E. rewrite Hlc in E.
  apply bind_leave in E. destruct E as [E1 | (here & Ws1 & ED & E2)].
  - (* the decode left *)
    unfold DECODE1 in E1.
    destruct (dk_leave_hold 8 _ _ _ 15 Ws V' E1 N1 Hb ltac:(lia) Hh) as (Sv & _). split; [exact Sv|].
    unfold codelens_body. rewrite !gs_bind. change (w_s (partner dI dO W V')) with (w_s V'). rewrite Sv, Hs, Hlc.
    cbv beta. rewrite (abind_run (DECODE1 _ _) _ (partner dI dO W V')), (abind_run (DECODE1 _ _) _ W).
    unfold DECODE1. rewrite (decode_restart 8 _ _ _ 15 dI dO Ws W V' M E1 N1 Hb ltac:(reflexivity) ltac:(cbn; lia)).
    reflexivity.
  - unfold DECODE1 in ED.
    destruct (dk_run 8 _ _ _ 15 Ws here Ws1 ED N1 Hb ltac:(lia) ltac:(cbn; lia) Hh)
      as (He & Hn & S1 & C1 & B1 & Hh1 & Hc1).
    cbv beta in He. rewrite S1 in He.
    destruct (MonoA_DECODE1 (CDyn 0) (is_lenbits (w_s Ws)) dI dO Ws W M) as (D1 & _ & _).
    destruct (D1 here Ws1 ED) as (W1 & EW1 & M1).
    cbv beta in E2.
    destruct (code_val here <? 16) eqn:V16.
    { exfalso. eapply NL_use; [| exact E2]. noleave2. }
    cbv iota in E2.
    apply bind_leave in E2. destruct E2 as [E3 | (lc & Ws2 & _ & E4)].
    2: { exfalso. cbv beta in E4. eapply NL_use; [| exact E4]. noleave2. }
    assert (CW : w_c W1 = w_c W) by exact (WC_DECODE_k _ _ _ _ _ _ _ EW1).
    assert (Nh : code_bits here <= 15) by (rewrite He; apply N1).
    (* the re-hit, for any NEEDBITS leave after the decode *)
    assert (RH : forall n, NEEDBITS n Ws1 = ALeave V' -> n <= 32 ->
      w_s V' = w_s Ws /\ DECODE1 (CDyn 0) (is_lenbits (w_s Ws)) (partner dI dO W V') = ARun here (partner dI dO W V')).
    { intros n NB Hn32.
      destruct (nb_leave8 n Ws1 V' NB ltac:(lia) Hn32) as (Sv & _).
      destruct (nb_leave_hold 8 n Ws1 V' NB ltac:(lia) Hn32 Hh1) as (Bv & Hhv & Hcv).
      assert (Hit : code_at (w_s V') (CDyn 0) (BITSv (ir_hold (w_r V')) (is_lenbits (w_s Ws))) = here).
      { rewrite Sv, S1, He.
        apply (codes_rehit (w_s Ws) ext (ir_hold (w_r Ws1)) (ir_hold (w_r V')) (ir_bits (w_r Ws1)) T REP Hh1 Hhv
                 ltac:(lia) Hcv).
        rewrite <- He. exact Hn. }
      split; [rewrite Sv; exact S1|].
      unfold DECODE1. rewrite (dk_hit 7 _ _ _ (partner dI dO W V')).
      - change (w_s (partner dI dO W V')) with (w_s V'). change (ir_hold (w_r (partner dI dO W V'))) with (ir_hold (w_r V')).
        cbv beta. rewrite Hit. reflexivity.
      - change (w_s (partner dI dO W V')) with (w_s V'). change (ir_hold (w_r (partner dI dO W V'))) with (ir_hold (w_r V')).
        change (ir_bits (w_r (partner dI dO W V'))) with (ir_bits (w_r V')). cbv beta. rewrite Hit. lia. }
    destruct (code_val here =? 16) eqn:C16; [| destruct (code_val here =? 17) eqn:C17];
      cbv iota in E3;
      (apply bind_leave in E3; destruct E3 as [NB | (x & w3 & _ & E5)];
       [| exfalso; cbv beta in E5; eapply NL_use; [| exact E5]; noleave2]);
      (destruct (RH _ NB ltac:(lia)) as (Sv & DH); split; [exact Sv|];
       unfold codelens_body; rewrite !gs_bind; change (w_s (partner dI dO W V')) with (w_s V'); rewrite Sv, Hs, Hlc;
       cbv beta; rewrite (abind_run (DECODE1 _ _) _ (partner dI dO W V')), (abind_run (DECODE1 _ _) _ W), EW1, DH;
       cbv beta iota; rewrite V16; try rewrite C16; try rewrite C17; cbv beta iota;
       rewrite (partner_icall dI dO W W1 V' (eq_sym CW));
       apply bind_cong_l; apply bind_cong_l; apply (nb_restart _ dI dO Ws1 W1 V' M1 NB); lia).
Qed.

(** ** What an item keeps *)

Lemma KT_lens_repeat : forall copy len, KT (lens_repeat copy len).
Proof.
  intros copy len. unfold lens_repeat. apply KT_us. intros s.
  destruct (loopZ _ _ _) as [[lens have] cp]. repeat split.
Qed.

End RtBudS.
Ltac kt2 := repeat (match goal with
  | |- KT (match ?x with Some _ => _ | None => _ end) => destruct x
  | |- KT (match ?x with pair _ _ => _ end) => destruct x
  | |- KT (lens_repeat _ _) => apply KT_lens_repeat
  | |- KT (set_lens _ _) => unfold set_lens
  end || kt_step).
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma KT_body : KT codelens_body.
Proof. unfold codelens_body. kt2. Qed.

Lemma KT_while : forall k, KT (codelens_while k).
Proof.
  induction k as [|k IH]; cbn [codelens_while]; [apply KT_ret|].
  apply KT_bind; [apply KT_gs | intros s]. apply KT_if; [| apply KT_ret].
  apply KT_bind; [apply KT_body | intros c]. apply KT_if; [exact IH | apply KT_ret].
Qed.

Lemma WC6_body : WC6k codelens_body.
Proof.
  unfold codelens_body, set_lens, lens_repeat.
  repeat (match goal with |- WC6k (match ?x with Some _ => _ | None => _ end) => destruct x end || wc6_step).
Qed.

Lemma WC6_while : forall k, WC6k (codelens_while k).
Proof.
  induction k as [|k IH]; cbn [codelens_while]; [apply WC6_of_WCk, WC_ret|].
  apply WC6_bind; [apply WC6_of_WCk, WC_gs | intros s]. apply WC6_if; [| apply WC6_of_WCk, WC_ret].
  apply WC6_bind; [apply WC6_body | intros c]. apply WC6_if; [exact IH | apply WC6_of_WCk, WC_ret].
Qed.

Lemma PCB_step : forall w c w1, PCB w -> codelens_body w = ARun c w1 -> PCB w1.
Proof.
  intros w c w1 (Hb & Hh & Hlc & (ext & T) & REP) E.
  destruct (KT_body _ _ _ _ _ w c w1 E (TBH_self w Hb Hh)) as (B1 & H1 & C1 & _ & _ & L1 & LB1).
  unfold PCB. rewrite C1, L1, LB1.
  split; [exact B1|]. split; [exact H1|]. split; [exact Hlc|]. split; [exists ext; exact T | exact REP].
Qed.

(** ** The loop: fuel past the items left is irrelevant, and a leave inside an item restarts the loop *)

Definition msr (s : inflate_state) : Z := is_nlen s + is_ndist s - is_have s.

Lemma while_fuel : forall k k' w, CLI (w_s w) -> is_mode (w_s w) = CODELENS -> msr (w_s w) < Z.of_nat k ->
  msr (w_s w) < Z.of_nat k' -> codelens_while k w = codelens_while k' w.
Proof.
  induction k as [|k IH]; intros k' w C Hm L L'.
  - exfalso. destruct C as (_ & _ & Hv & _). unfold msr in L. cbn [Z.of_nat] in L. lia.
  - destruct k' as [|k'].
    + exfalso. destruct C as (_ & _ & Hv & _). unfold msr in L'. cbn [Z.of_nat] in L'. lia.
    + cbn [codelens_while]. rewrite !gs_bind. cbv beta.
      destruct (is_have (w_s w) <? is_nlen (w_s w) + is_ndist (w_s w)) eqn:Lt; cbv iota; [| reflexivity].
      rewrite !abind_run. destruct (codelens_body w) as [c w1 | w1 | rc w1] eqn:Eb; try reflexivity.
      destruct c; cbv beta iota; [| reflexivity].
      destruct (CLI_body w true w1 C Hm ltac:(apply Z.ltb_lt; exact Lt) Eb) as (F & T & _).
      destruct (T eq_refl) as (Hm1 & C1 & Hh1). destruct F as (_ & _ & _ & _ & _ & _ & Fn & Fd & _).
      apply IH; [exact C1 | exact Hm1 | |]; unfold msr in *; rewrite Fn, Fd; rewrite Nat2Z.inj_succ in L, L'; lia.
Qed.

Lemma while_restart : forall k dI dO Ws W V', More dI dO Ws W -> PCB Ws -> CLI (w_s Ws) ->
  is_mode (w_s Ws) = CODELENS -> msr (w_s Ws) < Z.of_nat k -> codelens_while k Ws = ALeave V' ->
  is_mode (w_s V') = CODELENS /\ CLI (w_s V') /\
  (forall k', msr (w_s V') < Z.of_nat k' -> codelens_while k' (partner dI dO W V') = codelens_while k W).
Proof.
  induction k as [|k IH]; intros dI dO Ws W V' M PB C Hm L E.
  - cbn [codelens_while] in E. discriminate E.
  - pose proof (mo_s _ _ _ _ M) as Hs.
    assert (CW : CLI (w_s W)) by (rewrite Hs; exact C).
    assert (HmW : is_mode (w_s W) = CODELENS) by (rewrite Hs; exact Hm).
    cbn [codelens_while] in E. rewrite gs_bind in E. cbv beta in E.
    destruct (is_have (w_s Ws) <? is_nlen (w_s Ws) + is_ndist (w_s Ws)) eqn:Lt; cbv iota in E; [| discriminate E].
    pose proof Lt as Lt'. apply Z.ltb_lt in Lt'.
    apply bind_leave in E. destruct E as [EB | (c & Ws1 & EB & E2)].
    + (* the leave is in this item *)
      destruct (body_restart dI dO Ws W V' M PB EB) as (Sv & BR).
      split; [rewrite Sv; exact Hm|]. split; [rewrite Sv; exact C|].
      intros k' L'. destruct k' as [|k1].
      { exfalso. rewrite Sv in L'. unfold msr in L'. cbn [Z.of_nat] in L'. lia. }
      cbn [codelens_while]. rewrite !gs_bind. change (w_s (partner dI dO W V')) with (w_s V'). rewrite Sv, Hs.
      cbv beta. rewrite Lt. cbv iota. rewrite !abind_run, BR.
      destruct (codelens_body W) as [c W1 | W1 | rc W1] eqn:EW; try reflexivity.
      destruct c; cbv beta iota; [| reflexivity].
      destruct (CLI_body W true W1 CW HmW ltac:(rewrite Hs; exact Lt') EW) as (F & T & _).
      destruct (T eq_refl) as (Hm1 & C1 & Hh1). destruct F as (_ & _ & _ & _ & _ & _ & Fn & Fd & _).
      rewrite Hs in Hh1. rewrite Sv in L'.
      apply while_fuel; [exact C1 | exact Hm1 | |]; unfold msr in *; rewrite Fn, Fd, Hs;
        rewrite Nat2Z.inj_succ in L, L'; lia.
    + (* the item ran: the leave is later in the loop *)
      cbv beta in E2. destruct c; cbv iota in E2; [| discriminate E2].
      destruct (MonoA_codelens_body dI dO Ws W M) as (B1 & _ & _). destruct (B1 true Ws1 EB) as (W1 & EW1 & M1).
      destruct (CLI_body Ws true Ws1 C Hm Lt' EB) as (F & T & _). destruct (T eq_refl) as (Hm1 & C1 & Hh1).
      destruct F as (_ & _ & _ & _ & _ & _ & Fn & Fd & _).
      assert (PB1 : PCB Ws1) by exact (PCB_step Ws true Ws1 PB EB).
      assert (L1 : msr (w_s Ws1) < Z.of_nat k)
        by (unfold msr in *; rewrite Fn, Fd; rewrite Nat2Z.inj_succ in L; lia).
      destruct (IH dI dO Ws1 W1 V' M1 PB1 C1 Hm1 L1 E2) as (Hm' & C' & H').
      split; [exact Hm'|]. split; [exact C'|]. intros k' L'.
      rewrite (partner_ic6 dI dO W W1 V' (WC6_body W true W1 EW1)), (H' k' L').
      symmetry. cbn [codelens_while]. rewrite gs_bind, Hs. cbv beta. rewrite Lt. cbv iota. rewrite abind_run, EW1.
      reflexivity.
Qed.

(** ** CODELENS *)

Definition PCA (w : iw) : Prop :=
  PCB w /\ CLI (w_s w) /\ arr_len (is_codes (w_s w)) = 1444 /\ arr_len (is_work (w_s w)) = 288.

Lemma RX_CODELENS : RXP CODELENS PCA (arm_CODELENS ivar_slow NF).
Proof.
  intros dI dO Ws W V' M (PB & C & Ac & Aw) Hm E. pose proof (mo_s _ _ _ _ M) as Hs.
  pose proof PB as (Hb & Hh & _).
  assert (F321 : Z.of_nat 321 = 321) by reflexivity.
  assert (MS : forall s, CLI s -> msr s < Z.of_nat 321).
  { intros s (QN & QD & QH & _). rewrite F321. unfold msr. lia. }
  unfold arm_CODELENS in E. change (iv_flush_exits ivar_slow && (NF =? Z_TREES)) with false in E.
  apply bind_leave in E. destruct E as [EL | ([] & Ws1 & EW & E2)].
  - (* the leave is inside the loop *)
    destruct (while_restart 321 dI dO Ws W V' M PB C Hm (MS _ C) EL) as (Hm' & C' & WR).
    rewrite (disp_at _ CODELENS) by (cbn [w_s partner]; exact Hm').
    change (sel NF CODELENS) with (arm_CODELENS ivar_slow NF). unfold arm_CODELENS.
    rewrite (abind_run (codelens_while 321) _ (partner dI dO W V')), (abind_run (codelens_while 321) _ W).
    rewrite (WR 321%nat (MS _ C')). reflexivity.
  - (* the loop ran out: the tables, then LEN_ *)
    destruct (CLI_while 321 Ws Ws1 C Hm EW) as (F & HM1).
    destruct (KT_while 321 _ _ _ _ _ Ws tt Ws1 EW (TBH_self Ws Hb Hh)) as (B1 & H1 & _).
    destruct F as (_ & _ & _ & _ & Fc & Fw & Fn & Fd & _).
    cbv beta in E2. rewrite gs_bind in E2. cbv beta in E2.
    destruct (is_mode (w_s Ws1) =? BAD) eqn:Bad; cbv iota in E2; [discriminate E2|].
    destruct HM1 as [BADc | (Hm1 & C1 & HV)].
    { rewrite BADc, Z.eqb_refl in Bad. discriminate Bad. }
    assert (HV1 : is_have (w_s Ws1) = is_nlen (w_s Ws1) + is_ndist (w_s Ws1)).
    { pose proof C1 as (_ & _ & Q1 & _). pose proof C as (QN & QD & Q0 & _). rewrite F321 in HV. lia. }
    destruct (arr_get (is_lens (w_s Ws1)) 256 =? 0) eqn:L256; cbv iota in E2.
    { exfalso. eapply NL_use; [| exact E2]. noleave. }
    destruct (inflate_table LENS (is_lens (w_s Ws1)) 0 (is_nlen (w_s Ws1)) (is_codes (w_s Ws1)) 0 9 (is_work (w_s Ws1)))
      as [[[[ret1 tbl1] next1] lb1] work1] eqn:IT1.
    cbv iota in E2.
    destruct (leave_noleave _ _ _ _ E2 ltac:(noleave)) as ([] & Ws2 & Eu1 & E3).
    destruct (leave_noleave _ _ _ _ E3 ltac:(noleave)) as ([] & Ws3 & Er1 & E4).
    cbv beta in E4. destruct (negb (ret1 =? 0)) eqn:R1; cbv iota in E4.
    { exfalso. eapply NL_use; [| exact E4]. noleave. }
    rewrite gs_bind in E4. cbv beta in E4.
    destruct (inflate_table DISTS (is_lens (w_s Ws3)) (is_nlen (w_s Ws3)) (is_ndist (w_s Ws3)) (is_codes (w_s Ws3))
                (is_next (w_s Ws3)) 6 (is_work (w_s Ws3))) as [[[[ret2 tbl2] next2] db2] work2] eqn:IT2.
    cbv iota in E4.
    destruct (leave_noleave _ _ _ _ E4 ltac:(noleave)) as ([] & Ws4 & Eu2 & E5).
    destruct (leave_noleave _ _ _ _ E5 ltac:(noleave)) as ([] & Ws5 & Er2 & E6).
    cbv beta in E6. destruct (negb (ret2 =? 0)) eqn:R2; cbv iota in E6.
    { exfalso. eapply NL_use; [| exact E6]. noleave. }
    unfold arm_CODELENS. change (iv_flush_exits ivar_slow && (NF =? Z_TREES)) with false.
    apply (RXP_peel (codelens_while 321) _ dI dO Ws W V' tt Ws1);
      [apply MonoA_codelens_while | apply WC6_while | exact M | exact EW | intros W1 M1].
    cbv beta. apply (RXP_peel (gs (fun s => s)) _ dI dO Ws1 W1 V' (w_s Ws1) Ws1);
      [monoa | wc6 | exact M1 | reflexivity | intros W2 M2].
    cbv beta. rewrite Bad. cbv iota. rewrite L256. cbv iota. rewrite IT1. cbv iota.
    apply (RXP_peel _ _ dI dO Ws1 W2 V' tt Ws2); [monoa | wc6 | exact M2 | exact Eu1 | intros W3 M3].
    cbv beta. apply (RXP_peel _ _ dI dO Ws2 W3 V' tt Ws3); [monoa | wc6 | exact M3 | exact Er1 | intros W4 M4].
    cbv beta. rewrite R1. cbv iota.
    apply (RXP_peel (gs (fun s => s)) _ dI dO Ws3 W4 V' (w_s Ws3) Ws3); [monoa | wc6 | exact M4 | reflexivity | intros W5 M5].
    cbv beta. rewrite IT2. cbv iota.
    apply (RXP_peel _ _ dI dO Ws3 W5 V' tt Ws4); [monoa | wc6 | exact M5 | exact Eu2 | intros W6 M6].
    cbv beta. apply (RXP_peel _ _ dI dO Ws4 W6 V' tt Ws5); [monoa | wc6 | exact M6 | exact Er2 | intros W7 M7].
    cbv beta. rewrite R2. cbv iota.
    apply (RXP_last LEN_ PL (arm_LEN_ ivar_slow) dI dO Ws5 W7 V' RX_LEN_ M7); [| exact E6].
    (* PL at the LEN_ entry, from the two table builds *)
    rewrite negb_false_iff, Z.eqb_eq in R1, R2.
    pose proof Eu1 as Q1. unfold us in Q1. injection Q1 as Q1.
    pose proof Er1 as Q2. unfold ur in Q2. injection Q2 as Q2.
    pose proof Eu2 as Q3. unfold us in Q3. injection Q3 as Q3.
    pose proof Er2 as Q4. unfold ur in Q4. injection Q4 as Q4.
    assert (P3 : is_lens (w_s Ws3) = is_lens (w_s Ws1) /\ is_nlen (w_s Ws3) = is_nlen (w_s Ws1)
                 /\ is_ndist (w_s Ws3) = is_ndist (w_s Ws1) /\ is_codes (w_s Ws3) = tbl1 /\ is_next (w_s Ws3) = next1
                 /\ is_work (w_s Ws3) = work1) by (subst; repeat split).
    destruct P3 as (P3a & P3b & P3c & P3d & P3e & P3f). rewrite P3a, P3b, P3c, P3d, P3e, P3f in IT2.
    destruct (cl_tables (w_s Ws1) ret1 tbl1 next1 lb1 work1 ret2 tbl2 next2 db2 work2 C1 HV1 ltac:(lia) ltac:(lia)
                IT1 R1 IT2 R2) as (T1 & T2).
    assert (P5 : is_codes (w_s Ws5) = tbl2 /\ is_distcode (w_s Ws5) = CDyn next1 /\ is_distbits (w_s Ws5) = db2
                 /\ is_lencode (w_s Ws5) = CDyn 0 /\ is_lenbits (w_s Ws5) = lb1
                 /\ ir_bits (w_r Ws5) = ir_bits (w_r Ws1) /\ ir_hold (w_r Ws5) = ir_hold (w_r Ws1))
      by (subst; repeat split).
    destruct P5 as (P5a & P5b & P5c & P5d & P5e & P5f & P5g).
    unfold PL, PD, BitsOK. cbn [w_s w_r wset_s].
    change (is_codes (iset_mode (w_s Ws5) LEN_)) with (is_codes (w_s Ws5)).
    change (is_distcode (iset_mode (w_s Ws5) LEN_)) with (is_distcode (w_s Ws5)).
    change (is_distbits (iset_mode (w_s Ws5) LEN_)) with (is_distbits (w_s Ws5)).
    change (is_lencode (iset_mode (w_s Ws5) LEN_)) with (is_lencode (w_s Ws5)).
    change (is_lenbits (iset_mode (w_s Ws5) LEN_)) with (is_lenbits (w_s Ws5)).
    rewrite P5a, P5b, P5c, P5d, P5e, P5f, P5g.
    split; [split; [exact B1 | split; [exact H1 | exists (next2 - next1); exact T2]] | exists next1; exact T1].
Qed.

End RtBudS.
