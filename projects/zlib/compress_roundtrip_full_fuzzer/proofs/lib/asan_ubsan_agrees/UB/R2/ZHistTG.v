(* U twin of              (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.ZHistTG — layer 2: a MATCH trip, any outcome, any room (pc-inflate,           ; Z1's S2) *)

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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsE.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHist.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistC.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMatchFull.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMatchG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistRG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistU.
Import ListNotations.
Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition GOk (a b : Z) (y u : iw) : Prop :=
  let s := w_s y in let r := w_r y in
  is_mode s = MATCH /\ 1 <= is_offset s < 2 ^ 32
  /\ (is_offset s <= is_wsize s \/ (b = 0 /\ is_whave (w_s u) <= is_wsize s)) /\ is_sane s <> 0
  /\ 1 <= is_length s < 2 ^ 32 /\ 0 <= ir_left r
  /\ ir_out r - ir_left r = ir_put r /\ 0 <= ir_put r /\ ir_out r < 2 ^ 64
  /\ 0 <= is_wnext s < 2 ^ 32 /\ 0 <= is_whave s < 2 ^ 32
  /\ ir_put r + ir_left r <= arr_len (ic_outbuf (w_c y))
  /\ ir_out (w_r u) < 2 ^ 64 /\ 0 <= is_wnext (w_s u) < 2 ^ 32 /\ 0 <= is_whave (w_s u) < 2 ^ 32
  /\ ir_put (w_r u) < 2 ^ 64.

Theorem rel2_match_any_g : forall fl a b y u y1, RelH a b y u -> GOk a b y u ->
  dispatch ivar_slow fl y = ARun tt y1 -> exists u1, dispatch ivar_slow fl u = ARun tt u1 /\ Rel2 fl a b y1 u1.
Proof.
  intros fl a b y u y1 R Hk Ey.
  destruct Hk as (Hm & Ho & Hw & Hsn & HL & Hl & Hc & Hp & Hout & Hwn & Hwh & Hlen & Hou & Hwnu & Hwhu & Hpu).
  pose proof R as R'.
  destruct R' as [Rs Rnx Rhv Rpt Rlf Rhd Rbt Rin Rou Rrt Rip Rob Rol Rms Rwh Rwi Rck Rtt Rto Ra Rb Rnh].
  assert (Hmu : is_mode (w_s u) = MATCH) by (rewrite <- Hm, Rs; reflexivity).
  assert (Ecy : (ir_out (w_r y) - ir_left (w_r y)) = ir_put (w_r y)) by (rewrite Hc; try apply wrap32_id; lia).
  assert (Ecu : (ir_out (w_r u) - ir_left (w_r u)) = ir_put (w_r u)).
  { rewrite ?(wrap32_id (ir_out (w_r u) - ir_left (w_r u))) by lia. lia. }
  assert (L0y : ir_left (w_r y) <> 0).
  { intros E0. rewrite dispatch_MATCH in Ey by exact Hm. rewrite (arm_MATCH_leave ivar_slow y E0) in Ey.
    discriminate Ey. }
  assert (L0u : ir_left (w_r u) <> 0) by lia.
  destruct (match_fc ivar_slow (w_s y) (ir_put (w_r y)) (ir_put (w_r y))) as [[from cp]|] eqn:Efc.
  - assert (Py : GPre y).
    { unfold GPre. repeat split; try lia.
      unfold match_fc in Efc. cbv zeta in Efc.
      destruct (Z.ltb_spec (ir_put (w_r y)) (is_offset (w_s y))) as [Lt|Ge]; [|lia]. cbv beta iota in Efc.
      rewrite ?(wrap32_id (is_offset (w_s y) - ir_put (w_r y))) in Efc by lia.
      destruct (Z.ltb_spec (is_whave (w_s y)) (is_offset (w_s y) - ir_put (w_r y))) as [W|W]; [|lia].
      cbn [iv_aux ivar_slow andb] in Efc. destruct (Z.eqb_spec (is_sane (w_s y)) 0); [contradiction|].
      cbn [negb] in Efc. discriminate Efc. }
    assert (Pu : GPre u) by (apply (gpre_rel a b y u R Py); lia).
    exact (rel2_match_g fl a b y u y1 R Py Pu Ey).
  - assert (Efu : match_fc ivar_slow (w_s u) (ir_put (w_r u)) (ir_put (w_r u)) = None).
    { apply (match_fc_none_rel ivar_slow a b y u R); try lia; first [exact Efc | exact Hw]. }
    rewrite dispatch_MATCH in Ey by exact Hm. rewrite dispatch_MATCH by exact Hmu.
    rewrite (arm_MATCH_bad ivar_slow y L0y) in Ey by (rewrite Ecy; exact Efc). injection Ey as <-.
    rewrite (arm_MATCH_bad ivar_slow u L0u) by (rewrite Ecu; exact Efu).
    eexists. split; [reflexivity|]. apply Rel2_of.
    destruct (LockH_go_bad MSG_invalid_distance_too_far_back a b y u R I) as (G1 & _ & _).
    destruct (G1 tt (bad_res y) eq_refl) as (u1 & Eu & R1).
    assert (Eb : go_bad MSG_invalid_distance_too_far_back u = ARun tt (bad_res u)) by reflexivity.
    rewrite Eb in Eu. injection Eu as <-. exact R1.
Qed.


(** With room, MATCH always runs (a copy or BAD). *)
(* U twin: the length's 2^32 bound joins the premise (left may pass 2^32; the copy is below the length) *)
Lemma match_runs : forall w, ir_left (w_r w) <> 0 -> 0 <= ir_left (w_r w) < 2 ^ 64 -> 0 <= is_length (w_s w) < 2 ^ 32 ->
  exists w1, arm_MATCH ivar_slow w = ARun tt w1.
Proof.
  intros w L0 Hl HL.
  destruct (match_fc ivar_slow (w_s w) ((ir_out (w_r w) - ir_left (w_r w))) (ir_put (w_r w)))
    as [[from cp]|] eqn:E.
  - pose proof (match_fc_cp ivar_slow (w_s w) _ _ from cp (proj1 HL) E) as Hcp.
    eexists. apply (arm_MATCH_run ivar_slow w from cp L0 E). lia.
  - eexists. apply (arm_MATCH_bad ivar_slow w L0 E).
Qed.

(** MATCH at [GOk]: a leave (no room) is matched too. *)
Lemma LockR_MATCH_g : forall fl, LockR GOk fl (arm_MATCH ivar_slow).
Proof.
  intros fl a b y u R Hk. pose proof Hk as Hk'.
  destruct Hk' as (Hm & _ & _ & _ & HL & Hl & Hc & Hp & Hout & _).
  assert (Hmu : is_mode (w_s u) = MATCH) by (rewrite <- Hm, (rh_s _ _ _ _ R); reflexivity).
  split; [|split].
  - intros y1 E. rewrite <- (dispatch_MATCH ivar_slow fl y Hm) in E.
    destruct (rel2_match_any_g fl a b y u y1 R Hk E) as (u1 & Eu & R1).
    exists u1. rewrite (dispatch_MATCH ivar_slow fl u Hmu) in Eu. split; [exact Eu | exact R1].
  - intros rc y1 E. exfalso.
    destruct (Z.eq_dec (ir_left (w_r y)) 0) as [E0|E0].
    + rewrite (arm_MATCH_leave ivar_slow y E0) in E. discriminate E.
    + destruct (match_runs y E0 ltac:(lia) ltac:(lia)) as (y0 & Ey0). rewrite Ey0 in E. discriminate E.
  - intros y1 E. destruct (Z.eq_dec (ir_left (w_r y)) 0) as [E0|E0].
    + rewrite (arm_MATCH_leave ivar_slow y E0) in E. injection E as <-.
      assert (E0u : ir_left (w_r u) = 0) by (rewrite <- (rh_left _ _ _ _ R); exact E0).
      exists u. split; [apply (arm_MATCH_leave ivar_slow u E0u) | exact R].
    + exfalso. destruct (match_runs y E0 ltac:(lia) ltac:(lia)) as (y0 & Ey0). rewrite Ey0 in E. discriminate E.
Qed.

End RtBudS.
