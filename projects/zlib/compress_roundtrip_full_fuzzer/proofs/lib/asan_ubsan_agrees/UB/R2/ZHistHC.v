(* U twin of              (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.ZHistHC — layer 2 after CHECK's accounting (pc-inflate,           ; Z1's S2)

    CHECK folds the call's output into out / total / total_out / check. Before it, the run with the history in its
    window ([y]) is [b] bytes behind on those four ([RelH]). After it, they agree ([RelHC]); every other field is as
    in [RelH], except the window history: [RelHC] has no rc_whave / rc_win (        LockHC's arms never read the
    window, and a call that ran CHECK copies 0 bytes into the window at its leave,               ).
    [LockHC] is [LockH] at [RelHC]; LENGTH, DONE, BAD, MEM and SYNC run in lockstep under it. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMono.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHist.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistC.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope am_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Record RelHC (a b : Z) (y u : iw) : Prop := mkRelHC {
  rc_s : w_s y = patch (w_s u) (w_s y);
  rc_next : ir_next (w_r y) = ir_next (w_r u) - a;
  rc_have : ir_have (w_r y) = ir_have (w_r u);
  rc_put : ir_put (w_r y) = ir_put (w_r u) - b;
  rc_left : ir_left (w_r y) = ir_left (w_r u);
  rc_hold : ir_hold (w_r y) = ir_hold (w_r u);
  rc_bits : ir_bits (w_r y) = ir_bits (w_r u);
  rc_in : ir_in (w_r y) = ir_in (w_r u) - a;
  rc_out : ir_out (w_r y) = ir_out (w_r u);
  rc_ret : ir_ret (w_r y) = ir_ret (w_r u);
  rc_input : forall i, 0 <= i < ir_next (w_r y) + ir_have (w_r y) ->
               arr_get (ic_input (w_c y)) i = arr_get (ic_input (w_c u)) (i + a);
  rc_outbuf : forall j, 0 <= j -> arr_get (ic_outbuf (w_c y)) j = arr_get (ic_outbuf (w_c u)) (j + b);
  rc_olen : arr_len (ic_outbuf (w_c y)) = arr_len (ic_outbuf (w_c u)) - b;
  rc_msg : ic_msg (w_c y) = ic_msg (w_c u);
  rc_check : is_check (w_s y) = is_check (w_s u);
  rc_total : is_total (w_s y) = is_total (w_s u);
  rc_tout : wrap64 (ic_total_out (w_c y)) = wrap64 (ic_total_out (w_c u));
  rc_a : 0 <= a;
  rc_b : 0 <= b <= ir_put (w_r u);
  rc_nh : 0 <= ir_next (w_r y) /\ 0 <= ir_have (w_r y) < rt_bud /\ 0 <= ir_left (w_r y)
}.

Definition LockHC {A} (P : Z -> Z -> iw -> Prop) (m : AM A) : Prop := forall a b y u, RelHC a b y u -> P a b y ->
  (forall x y1, m y = ARun x y1 -> exists u1, m u = ARun x u1 /\ RelHC a b y1 u1)
  /\ (forall rc y1, m y = ARet rc y1 -> exists u1, m u = ARet rc u1 /\ RelHC a b y1 u1)
  /\ (forall y1, m y = ALeave y1 -> exists u1, m u = ALeave u1 /\ RelHC a b y1 u1).

Lemma LockHC_ret : forall {A} P (x : A), LockHC P (aret x).
Proof.
  intros A P x a b y u R _. unfold aret. split; [|split].
  - intros x' y1 E. injection E as <- <-. exists u. auto.
  - intros rc y1 E. discriminate E.
  - intros y1 E. discriminate E.
Qed.

Lemma LockHC_leave : forall {A} P, LockHC P (@aleave A).
Proof.
  intros A P a b y u R _. unfold aleave. split; [|split].
  - intros x y1 E. discriminate E.
  - intros rc y1 E. discriminate E.
  - intros y1 E. injection E as <-. exists u. auto.
Qed.

Lemma LockHC_return : forall {A} P rc, LockHC P (@areturn A rc).
Proof.
  intros A P rc a b y u R _. unfold areturn. split; [|split].
  - intros x y1 E. discriminate E.
  - intros rc' y1 E. injection E as <- <-. exists u. auto.
  - intros y1 E. discriminate E.
Qed.

Lemma LockHC_if : forall {A} P (c : bool) (m1 m2 : AM A), LockHC P m1 -> LockHC P m2 ->
  LockHC P (if c then m1 else m2).
Proof. intros A P c m1 m2 H1 H2. destruct c; assumption. Qed.

Lemma LockHC_bindT : forall {A B} (m : AM A) (f : A -> AM B), LockHC T3 m -> (forall x, LockHC T3 (f x)) ->
  LockHC T3 (abind m f).
Proof.
  intros A B m f Hm Hf a b y u R Py. unfold abind. destruct (Hm a b y u R I) as (R1 & R2 & R3).
  split; [|split].
  - intros x2 y2 E. destruct (m y) as [x y1 | y1 | rc y1] eqn:Em; try discriminate E.
    destruct (R1 x y1 eq_refl) as (u1 & Eu & Q1). rewrite Eu.
    exact (proj1 (Hf x a b y1 u1 Q1 I) x2 y2 E).
  - intros rc y2 E. destruct (m y) as [x y1 | y1 | rc1 y1] eqn:Em; try discriminate E.
    + destruct (R1 x y1 eq_refl) as (u1 & Eu & Q1). rewrite Eu.
      exact (proj1 (proj2 (Hf x a b y1 u1 Q1 I)) rc y2 E).
    + injection E as -> ->. destruct (R2 rc y2 eq_refl) as (u1 & Eu & Q1). rewrite Eu. exists u1. auto.
  - intros y2 E. destruct (m y) as [x y1 | y1 | rc1 y1] eqn:Em; try discriminate E.
    + destruct (R1 x y1 eq_refl) as (u1 & Eu & Q1). rewrite Eu.
      exact (proj2 (proj2 (Hf x a b y1 u1 Q1 I)) y2 E).
    + injection E as ->. destruct (R3 y2 eq_refl) as (u1 & Eu & Q1). rewrite Eu. exists u1. auto.
Qed.

(** A [gs] continuation may read check and total too: they agree. *)
Lemma LockHC_gs_dep : forall {B} (k : inflate_state -> AM B),
  (forall s T, is_check T = is_check s -> is_total T = is_total s -> k (patch s T) = k s) ->
  (forall s, LockHC T3 (k s)) -> LockHC T3 (abind (gs (fun s => s)) k).
Proof.
  intros B k Hk Hks a b y u R Py. unfold abind, gs. cbv beta iota.
  rewrite (rc_s _ _ _ _ R), (Hk (w_s u) (w_s y) (rc_check _ _ _ _ R) (rc_total _ _ _ _ R)).
  exact (Hks (w_s u) a b y u R Py).
Qed.

Lemma LockHC_gr_hb : forall {B} (g : iregs -> B),
  (forall r r', ir_hold r' = ir_hold r -> ir_bits r' = ir_bits r -> g r' = g r) -> LockHC T3 (gr g).
Proof.
  intros B g Hg a b y u R Py. unfold gr. rewrite (Hg (w_r u) (w_r y) (rc_hold _ _ _ _ R) (rc_bits _ _ _ _ R)).
  split; [|split].
  - intros x y1 E. injection E as <- <-. exists u. auto.
  - intros rc y1 E. discriminate E.
  - intros y1 E. discriminate E.
Qed.

Lemma LockHC_ur_hb : forall f, hb_upd f -> LockHC T3 (ur f).
Proof.
  intros f (Hp & Hq) a b y u R Py. unfold ur. split; [|split].
  2: { intros rc y1 E. discriminate E. }
  2: { intros y1 E. discriminate E. }
  intros x y1 E. injection E as <- <-. eexists. split; [reflexivity|].
  destruct (Hp (w_r y)) as (Y1 & Y2 & Y3 & Y4 & Y5 & Y6). destruct (Hp (w_r u)) as (U1 & U2 & U3 & U4 & U5 & U6).
  destruct R as [Rs Rnx Rhv Rpt Rlf Rhd Rbt Rin Rou Rrt Rip Rob Rol Rms Rck Rtt Rto Ra Rb Rnh].
  destruct (Hq (w_r u) (w_r y) Rhd Rbt Rrt) as (Q1 & Q2 & Q3).
  constructor; cbn [w_s w_c w_r wset_r]; try assumption;
    rewrite ?Y1, ?Y2, ?Y3, ?Y4, ?Y5, ?Y6, ?U1, ?U2, ?U3, ?U4, ?U5, ?U6; assumption.
Qed.

Lemma LockHC_PULLBYTE : LockHC T3 PULLBYTE.
Proof.
  intros a b y u R Py. unfold PULLBYTE.
  destruct R as [Rs Rnx Rhv Rpt Rlf Rhd Rbt Rin Rou Rrt Rip Rob Rol Rms Rck Rtt Rto Ra Rb Rnh].
  rewrite Rhv. destruct (Z.eqb_spec (ir_have (w_r u)) 0) as [H0|H0].
  - split; [|split].
    + intros x y1 E. discriminate E.
    + intros rc y1 E. discriminate E.
    + intros y1 E. injection E as <-. exists u. split; [reflexivity | constructor; assumption].
  - split; [|split].
    2: { intros rc y1 E. discriminate E. }
    2: { intros y1 E. discriminate E. }
    intros x y1 E. injection E as <- <-. eexists. split; [reflexivity|].
    assert (Eb : arr_get (ic_input (w_c y)) (ir_next (w_r y)) = arr_get (ic_input (w_c u)) (ir_next (w_r u))).
    { rewrite Rip by lia. f_equal. lia. }
    constructor; cbn [w_s w_c w_r wset_r ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret];
      first [ assumption | reflexivity | (rewrite Eb, Rhd, Rbt; reflexivity) | (rewrite Rbt; reflexivity)
            | (rewrite Rhv; reflexivity)
            | lia | (intros i Hi; apply Rip; rewrite ?wrap32_id in Hi by lia; lia)
            | (destruct Rnh as (N1 & N2 & N3); split; [lia | split; [apply wrap32_range | lia]]) ].
Qed.

Lemma LockHC_HOLD : LockHC T3 HOLD.
Proof. unfold HOLD. apply LockHC_gr_hb. intros r r' Hh Hb. exact Hh. Qed.
Lemma LockHC_bits : LockHC T3 (gr ir_bits).
Proof. apply LockHC_gr_hb. intros r r' Hh Hb. exact Hb. Qed.
Lemma LockHC_INITBITS : LockHC T3 INITBITS.
Proof. unfold INITBITS. apply LockHC_ur_hb, hb_initbits. Qed.
Lemma LockHC_set_ret : forall v, LockHC T3 (ur (fun r => irset_ret r v)).
Proof. intros v. apply LockHC_ur_hb, hb_set_ret. Qed.

Lemma LockHC_NEEDBITS_k : forall k n, LockHC T3 (NEEDBITS_k k n).
Proof.
  induction k as [|k IH]; intros n; cbn [NEEDBITS_k]; [apply LockHC_ret|].
  apply LockHC_bindT; [apply LockHC_bits | intros b0]. apply LockHC_if; [|apply LockHC_ret].
  apply LockHC_bindT; [apply LockHC_PULLBYTE | intros _; apply IH].
Qed.

Lemma LockHC_NEEDBITS : forall n, LockHC T3 (NEEDBITS n).
Proof. intros n. apply LockHC_NEEDBITS_k. Qed.

Lemma LockHC_set_msg : forall m, LockHC T3 (set_msg m).
Proof.
  intros m a b y u R _. unfold set_msg, uc. split; [|split].
  2: { intros rc y1 E. discriminate E. }
  2: { intros y1 E. discriminate E. }
  intros x y1 E. injection E as <- <-. eexists. split; [reflexivity|].
  destruct R as [Rs Rnx Rhv Rpt Rlf Rhd Rbt Rin Rou Rrt Rip Rob Rol Rms Rck Rtt Rto Ra Rb Rnh].
  constructor; cbn [w_s w_c w_r wset_c ic_input ic_outbuf ic_msg ic_total_out icset_msg]; try assumption; reflexivity.
Qed.

Lemma LockHC_us : forall f, UsOk f -> LockHC T3 (us f).
Proof.
  intros f Hf a b y u R Py. pose proof Hf as (H1 & H2 & H3 & H4). unfold us. split; [|split].
  2: { intros rc y1 E. discriminate E. }
  2: { intros y1 E. discriminate E. }
  intros x y1 E. injection E as <- <-. eexists. split; [reflexivity|].
  destruct (usok_fields f Hf (w_s y)) as (Y1 & Y2 & Y3 & Y4 & Y5 & Y6).
  destruct (usok_fields f Hf (w_s u)) as (U1 & U2 & U3 & U4 & U5 & U6).
  destruct R as [Rs Rnx Rhv Rpt Rlf Rhd Rbt Rin Rou Rrt Rip Rob Rol Rms Rck Rtt Rto Ra Rb Rnh].
  constructor; cbn [w_s w_c w_r wset_s]; try assumption.
  - rewrite Rs. apply H1.
  - rewrite Y5, U5. exact Rck.
  - rewrite Y6, U6. exact Rtt.
Qed.

Lemma LockHC_set_mode : forall m, LockHC T3 (set_mode m).
Proof. intros m. unfold set_mode. apply LockHC_us. usok_tac. Qed.

Lemma LockHC_go_bad : forall m, LockHC T3 (go_bad m).
Proof. intros m. unfold go_bad. apply LockHC_bindT; [apply LockHC_set_msg | intros _; apply LockHC_set_mode]. Qed.

Lemma pt_total : forall s T, is_total (patch s T) = is_total T. Proof. reflexivity. Qed.
Lemma pt_check : forall s T, is_check (patch s T) = is_check T. Proof. reflexivity. Qed.

Lemma LockHC_DONE : LockHC T3 arm_DONE.
Proof. unfold arm_DONE. apply LockHC_bindT; [apply LockHC_set_ret | intros _; apply LockHC_leave]. Qed.

Lemma LockHC_BAD : LockHC T3 arm_BAD.
Proof. unfold arm_BAD. apply LockHC_bindT; [apply LockHC_set_ret | intros _; apply LockHC_leave]. Qed.

Lemma LockHC_MEM : LockHC T3 arm_MEM.
Proof. unfold arm_MEM. apply LockHC_return. Qed.

Lemma LockHC_SYNC : LockHC T3 arm_SYNC.
Proof. unfold arm_SYNC. apply LockHC_return. Qed.

Lemma LockHC_LENGTH : LockHC T3 arm_LENGTH.
Proof.
  unfold arm_LENGTH. apply LockHC_gs_dep; [intros s T E1 E2; reflexivity | intros s].
  apply LockHC_bindT; [| intros st].
  - apply LockHC_if; [| apply LockHC_ret].
    apply LockHC_bindT; [apply LockHC_NEEDBITS | intros _]. apply LockHC_bindT; [apply LockHC_HOLD | intros hold].
    apply LockHC_gs_dep.
    + intros s0 T E1 E2. cbv beta. rewrite pt_total, E2. reflexivity.
    + intros s0. apply LockHC_if.
      * apply LockHC_bindT; [apply LockHC_go_bad | intros _; apply LockHC_ret].
      * apply LockHC_bindT; [apply LockHC_INITBITS | intros _; apply LockHC_ret].
  - apply LockHC_if; [| apply LockHC_ret].
    apply LockHC_bindT; [apply LockHC_set_mode | intros _; apply LockHC_DONE].
Qed.

End RtBudS.
