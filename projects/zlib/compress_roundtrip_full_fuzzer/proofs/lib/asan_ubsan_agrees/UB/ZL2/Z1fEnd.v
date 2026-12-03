(* U twin of              (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * ZL2.Z1fEnd — the end of the stream at every format (pc-inflate,           ;       , Z1 at zlib / raw / auto
      handles, step 2). NEW.

    The S2 chain carries, from each call's big twin end [yf] to the one call's end [zf], [RelHC A B yf zf]: both runs
    did CHECK's accounting (out := left), so check / total / out agree. A raw stream (wrap 0) does no accounting at
    CHECK: its twin ends stay [RelH]-related, with out <> left. [REnd] keeps RelHC at wrap <> 0 and, at wrap 0, only
    [RMin], the fields RelH and RelHC share (no out / check / total / window): every fact the chain reads at the end
    (R2W/ZS2i.end_out: put, next, the output bytes, ret, mode) is an RMin field, and RMin composes by arithmetic.
    - [twin_composez]: R2W/ZS2d.twin_compose with [REnd] and ZL2/UB.ZL2.Z1fTravP.PHz. *)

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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHist.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistHC.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistCK.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistComp.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fTravP.
Import ListNotations.
Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Record RMin (a b : Z) (y u : iw) : Prop := mkRMin {
  rm_s : w_s y = patch (w_s u) (w_s y);
  rm_next : ir_next (w_r y) = ir_next (w_r u) - a;
  rm_have : ir_have (w_r y) = ir_have (w_r u);
  rm_put : ir_put (w_r y) = ir_put (w_r u) - b;
  rm_left : ir_left (w_r y) = ir_left (w_r u);
  rm_hold : ir_hold (w_r y) = ir_hold (w_r u);
  rm_bits : ir_bits (w_r y) = ir_bits (w_r u);
  rm_in : ir_in (w_r y) = ir_in (w_r u) - a;
  rm_ret : ir_ret (w_r y) = ir_ret (w_r u);
  rm_input : forall i, 0 <= i < ir_next (w_r y) + ir_have (w_r y) ->
               arr_get (ic_input (w_c y)) i = arr_get (ic_input (w_c u)) (i + a);
  rm_outbuf : forall j, 0 <= j -> arr_get (ic_outbuf (w_c y)) j = arr_get (ic_outbuf (w_c u)) (j + b);
  rm_olen : arr_len (ic_outbuf (w_c y)) = arr_len (ic_outbuf (w_c u)) - b;
  rm_msg : ic_msg (w_c y) = ic_msg (w_c u);
  rm_a : 0 <= a;
  rm_b : 0 <= b <= ir_put (w_r u);
  rm_nh : 0 <= ir_next (w_r y) /\ 0 <= ir_have (w_r y) < rt_bud /\ 0 <= ir_left (w_r y)
}.

Lemma RMin_of_RelH : forall a b y u, RelH a b y u -> RMin a b y u.
Proof.
  intros a b y u R.
  destruct R as [Rs Rnx Rhv Rpt Rlf Rhd Rbt Rin Rou Rrt Rip Rob Rol Rms Rwh Rwi Rck Rtt Rto Ra Rb Rnh].
  constructor; assumption.
Qed.

Lemma RMin_of_RelHC : forall a b y u, RelHC a b y u -> RMin a b y u.
Proof.
  intros a b y u R.
  destruct R as [Rs Rnx Rhv Rpt Rlf Rhd Rbt Rin Rou Rrt Rip Rob Rol Rms Rck Rtt Rto Ra Rb Rnh].
  constructor; assumption.
Qed.

Lemma RMin_of_RX : forall a b y u, UB.R2.ZHistCK.RX a b y u -> RMin a b y u.
Proof. intros a b y u [R | R]; [exact (RMin_of_RelH _ _ _ _ R) | exact (RMin_of_RelHC _ _ _ _ R)]. Qed.

Theorem rmin_trans : forall a1 b1 a2 b2 y u v, RMin a1 b1 y u -> RMin a2 b2 u v -> RMin (a1 + a2) (b1 + b2) y v.
Proof.
  intros a1 b1 a2 b2 y u v R1 R2.
  destruct R1 as [Rs Rnx Rhv Rpt Rlf Rhd Rbt Rin Rrt Rip Rob Rol Rms Ra Rb Rnh].
  destruct R2 as [Ss Snx Shv Spt Slf Shd Sbt Sin Srt Sip Sob Sol Sms Sa Sb Snh].
  constructor.
  - transitivity (patch (w_s u) (w_s y)); [exact Rs|]. rewrite Ss. apply patch_patch.
  - lia.
  - congruence.
  - lia.
  - congruence.
  - congruence.
  - congruence.
  - lia.
  - congruence.
  - intros i Hi. rewrite (Rip i Hi). replace (i + (a1 + a2)) with (i + a1 + a2) by lia. apply Sip. lia.
  - intros j Hj. rewrite (Rob j Hj). replace (j + (b1 + b2)) with (j + b1 + b2) by lia. apply Sob. lia.
  - lia.
  - congruence.
  - lia.
  - lia.
  - exact Rnh.
Qed.

(** The end relation: RelHC, or at wrap 0 the shared fields. *)
Definition REnd (A B : Z) (yf zf : iw) : Prop :=
  RelHC A B yf zf \/ (is_wrap (w_s zf) = 0 /\ RMin A B yf zf).

Lemma REnd_RMin : forall A B yf zf, REnd A B yf zf -> RMin A B yf zf.
Proof. intros A B yf zf [R | (_ & R)]; [exact (RMin_of_RelHC _ _ _ _ R) | exact R]. Qed.

Lemma REnd_of_RelHC : forall A B yf zf, RelHC A B yf zf -> REnd A B yf zf.
Proof. intros A B yf zf R. left. exact R. Qed.

Lemma wrap_RMin : forall a b y u, RMin a b y u -> is_wrap (w_s y) = is_wrap (w_s u).
Proof. intros a b y u R. rewrite (rm_s _ _ _ _ R). reflexivity. Qed.

(** R2W/ZS2d.twin_compose at every format. *)
Theorem twin_composez : forall a b A B y1f yf zf, UB.R2.ZHistCK.RX a b y1f yf -> REnd A B yf zf ->
  is_mode (w_s yf) = DONE -> PHz y1f -> PHz yf -> 0 <= is_total (w_s yf) < 2 ^ 64 ->
  (is_whave (w_s zf) + B <= is_wsize (w_s yf) \/ is_wsize (w_s y1f) <= is_wsize (w_s yf)) ->
  REnd (a + A) (b + B) y1f zf.
Proof.
  intros a b A B y1f yf zf RX RE Hd P1 P0 Ht W.
  pose proof (wrap_RMin _ _ _ _ (RMin_of_RX _ _ _ _ RX)) as W1.
  pose proof (wrap_RMin _ _ _ _ (REnd_RMin _ _ _ _ RE)) as W2.
  destruct (Z.eq_dec (is_wrap (w_s zf)) 0) as [W0 | W0].
  - right. split; [exact W0|]. exact (rmin_trans _ _ _ _ _ _ _ (RMin_of_RX _ _ _ _ RX) (REnd_RMin _ _ _ _ RE)).
  - destruct RE as [RE | (W0' & _)]; [| contradiction].
    left. destruct RX as [R | R].
    + assert (Hd1 : is_mode (w_s y1f) = DONE) by (rewrite (rh_s _ _ _ _ R); exact Hd).
      assert (O1 : ir_out (w_r y1f) = ir_left (w_r y1f)) by (apply (proj2 P1); [right; exact Hd1 | congruence]).
      assert (O0 : ir_out (w_r yf) = ir_left (w_r yf)) by (apply (proj2 P0); [right; exact Hd | congruence]).
      destruct (relh_hc_acct a b y1f yf R O1 O0 Ht) as (_ & Rc).
      exact (relhc_trans a b A B y1f yf zf Rc RE W).
    + exact (relhc_trans a b A B y1f yf zf R RE W).
Qed.

End RtBudS.
