(* U twin of             (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.ZHistB — layer 2's primitives: [gs], [us], the bit buffer, PULLBYTE (pc-inflate,           ; Z1's S2) *)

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
Import ListNotations.
Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma LockH_gs_dep : forall {B} P (k : inflate_state -> AM B), (forall s T, k (patch s T) = k s) ->
  (forall s, LockH P (k s)) -> LockH P (abind (gs (fun s => s)) k).
Proof.
  intros B P k Hk Hks a b y u R Py. unfold abind, gs. cbv beta iota.
  rewrite (rh_s _ _ _ _ R), Hk. exact (Hks (w_s u) a b y u R Py).
Qed.

Lemma LockH_gs : forall {B} P (g : inflate_state -> B), (forall s T, g (patch s T) = g s) -> LockH P (gs g).
Proof.
  intros B P g Hg a b y u R Py. unfold gs. rewrite (rh_s _ _ _ _ R), Hg. split; [|split].
  - intros x y1 E. injection E as <- <-. exists u. auto.
  - intros rc y1 E. discriminate E.
  - intros y1 E. discriminate E.
Qed.

Lemma patch_fields : forall s t,
  is_window (patch s t) = is_window t /\ is_window_blk (patch s t) = is_window_blk t /\ is_wsize (patch s t) = is_wsize t
  /\ is_whave (patch s t) = is_whave t /\ is_wnext (patch s t) = is_wnext t /\ is_check (patch s t) = is_check t
  /\ is_total (patch s t) = is_total t /\ is_hold (patch s t) = is_hold t /\ is_bits (patch s t) = is_bits t.
Proof. intros s t. repeat split. Qed.

(** A state update that keeps the nine patch fields, the wrap and the flags. *)
Definition UsOk (f : inflate_state -> inflate_state) : Prop :=
  (forall s T, f (patch s T) = patch (f s) (f (patch s T))) /\ (forall s, patch s (f s) = s)
  /\ (forall s, is_wrap (f s) = is_wrap s) /\ (forall s, is_flags (f s) = is_flags s).

Lemma usok_fields : forall f, UsOk f -> forall s,
  is_window (f s) = is_window s /\ is_wsize (f s) = is_wsize s /\ is_whave (f s) = is_whave s
  /\ is_wnext (f s) = is_wnext s /\ is_check (f s) = is_check s /\ is_total (f s) = is_total s.
Proof.
  intros f (_ & H2 & _ & _) s. pose proof (H2 s) as E.
  repeat split; [ apply (f_equal is_window) in E | apply (f_equal is_wsize) in E | apply (f_equal is_whave) in E
                | apply (f_equal is_wnext) in E | apply (f_equal is_check) in E | apply (f_equal is_total) in E ];
    exact E.
Qed.

Lemma winbyte_ext : forall s s' d, is_window s' = is_window s -> is_wsize s' = is_wsize s -> is_wnext s' = is_wnext s ->
  winbyte s' d = winbyte s d.
Proof. intros s s' d E1 E2 E3. unfold winbyte. rewrite E1, E2, E3. reflexivity. Qed.

Lemma LockH_us : forall P f, UsOk f -> LockH P (us f).
Proof.
  intros P f Hf a b y u R Py. pose proof Hf as (H1 & H2 & H3 & H4). unfold us. split; [|split].
  2: { intros rc y1 E. discriminate E. }
  2: { intros y1 E. discriminate E. }
  intros x y1 E. injection E as <- <-. eexists. split; [reflexivity|].
  destruct (usok_fields f Hf (w_s y)) as (Y1 & Y2 & Y3 & Y4 & Y5 & Y6).
  destruct (usok_fields f Hf (w_s u)) as (U1 & U2 & U3 & U4 & U5 & U6).
  destruct R as [Rs Rnx Rhv Rpt Rlf Rhd Rbt Rin Rou Rrt Rip Rob Rol Rms Rwh Rwi Rck Rtt Rto Ra Rb Rnh].
  constructor; cbn [w_s w_c w_r wset_s]; try assumption.
  - rewrite Rs. apply H1.
  - rewrite Y2, Y3, U3. exact Rwh.
  - intros d Hd. rewrite Y3 in Hd. rewrite (winbyte_ext (w_s y) (f (w_s y)) d Y1 Y2 Y4). rewrite Rwi by exact Hd.
    unfold hbyte. cbn [w_c w_s wset_s]. rewrite (winbyte_ext (w_s u) (f (w_s u)) (d - b) U1 U2 U4). reflexivity.
  - rewrite Y5, U5, H3. unfold UPDATE_CHECK_bytes. rewrite H4. exact Rck.
  - rewrite Y6, U6. exact Rtt.
Qed.

(** The side conditions close by computation on a concrete update. *)
Lemma usok_mode : forall m, UsOk (fun s => iset_mode s m).
Proof.
  intros m. repeat split; intros; first [reflexivity | match goal with s : inflate_state |- _ => destruct s; reflexivity end].
Qed.

Lemma LockH_gr_hb : forall {B} P (g : iregs -> B),
  (forall r r', ir_hold r' = ir_hold r -> ir_bits r' = ir_bits r -> g r' = g r) -> LockH P (gr g).
Proof.
  intros B P g Hg a b y u R Py. unfold gr. rewrite (Hg (w_r u) (w_r y) (rh_hold _ _ _ _ R) (rh_bits _ _ _ _ R)).
  split; [|split].
  - intros x y1 E. injection E as <- <-. exists u. auto.
  - intros rc y1 E. discriminate E.
  - intros y1 E. discriminate E.
Qed.

Lemma LockH_ur_hb : forall P f, hb_upd f -> LockH P (ur f).
Proof.
  intros P f (Hp & Hq) a b y u R Py. unfold ur. split; [|split].
  2: { intros rc y1 E. discriminate E. }
  2: { intros y1 E. discriminate E. }
  intros x y1 E. injection E as <- <-. eexists. split; [reflexivity|].
  destruct (Hp (w_r y)) as (Y1 & Y2 & Y3 & Y4 & Y5 & Y6). destruct (Hp (w_r u)) as (U1 & U2 & U3 & U4 & U5 & U6).
  destruct R as [Rs Rnx Rhv Rpt Rlf Rhd Rbt Rin Rou Rrt Rip Rob Rol Rms Rwh Rwi Rck Rtt Rto Ra Rb Rnh].
  destruct (Hq (w_r u) (w_r y) Rhd Rbt Rrt) as (Q1 & Q2 & Q3).
  constructor; cbn [w_s w_c w_r wset_r]; try assumption;
    rewrite ?Y1, ?Y2, ?Y3, ?Y4, ?Y5, ?Y6, ?U1, ?U2, ?U3, ?U4, ?U5, ?U6; assumption.
Qed.

Lemma LockH_PULLBYTE : forall P, LockH P PULLBYTE.
Proof.
  intros P a b y u R Py. unfold PULLBYTE.
  destruct R as [Rs Rnx Rhv Rpt Rlf Rhd Rbt Rin Rou Rrt Rip Rob Rol Rms Rwh Rwi Rck Rtt Rto Ra Rb Rnh].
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

End RtBudS.
