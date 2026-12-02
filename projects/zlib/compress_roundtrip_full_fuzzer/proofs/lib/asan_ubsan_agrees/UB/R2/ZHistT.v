(* U twin of             (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.ZHistT — layer 2: a MATCH trip, whatever its outcome (pc-inflate,           ; Z1's S2) *)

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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMatchRun.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistN.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistS.
Import ListNotations.
Local Open Scope Z_scope.

(** The facts a MATCH trip needs on the two sides (all from        's invariant on each run). *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition MOk (a b : Z) (y u : iw) : Prop :=
  let s := w_s y in let r := w_r y in
  is_mode s = MATCH /\ 1 <= is_offset s < 2 ^ 32
  /\ (is_offset s <= is_wsize s \/ (b = 0 /\ is_whave (w_s u) <= is_wsize s)) /\ is_sane s <> 0
  /\ 1 <= is_length s <= ir_left r /\ is_length s < 2 ^ 32
  /\ ir_out r - ir_left r = ir_put r /\ 0 <= ir_put r /\ ir_out r < 2 ^ 64
  /\ 0 <= is_wnext s < 2 ^ 32 /\ 0 <= is_whave s < 2 ^ 32
  /\ ir_put r + is_length s <= arr_len (ic_outbuf (w_c y))
  /\ ir_out (w_r u) < 2 ^ 64 /\ 0 <= is_wnext (w_s u) < 2 ^ 32 /\ 0 <= is_whave (w_s u) < 2 ^ 32
  /\ ir_put (w_r u) < 2 ^ 64.

Theorem rel2_match_any : forall fl a b y u y1, RelH a b y u -> MOk a b y u ->
  dispatch ivar_slow fl y = ARun tt y1 -> exists u1, dispatch ivar_slow fl u = ARun tt u1 /\ Rel2 fl a b y1 u1.
Proof.
  intros fl a b y u y1 R Hk Ey.
  destruct Hk as (Hm & Ho & Hw & Hsn & HL & HL2 & Hc & Hp & Hout & Hwn & Hwh & Hlen & Hou & Hwnu & Hwhu & Hpu).
  pose proof R as R'.
  destruct R' as [Rs Rnx Rhv Rpt Rlf Rhd Rbt Rin Rou Rrt Rip Rob Rol Rms Rwh Rwi Rck Rtt Rto Ra Rb Rnh].
  assert (Hmu : is_mode (w_s u) = MATCH) by (rewrite <- Hm, Rs; reflexivity).
  assert (Ecy : (ir_out (w_r y) - ir_left (w_r y)) = ir_put (w_r y)) by (rewrite Hc; try apply wrap32_id; lia).
  assert (Ecu : (ir_out (w_r u) - ir_left (w_r u)) = ir_put (w_r u)).
  { rewrite ?(wrap32_id (ir_out (w_r u) - ir_left (w_r u))) by lia. lia. }
  assert (L0y : ir_left (w_r y) <> 0) by lia.
  assert (L0u : ir_left (w_r u) <> 0) by lia.
  destruct (match_fc ivar_slow (w_s y) (ir_put (w_r y)) (ir_put (w_r y))) as [[from cp]|] eqn:Efc.
  - (* the copy runs: the whole match on both sides *)
    assert (Py : MPre y).
    { unfold MPre. repeat split; try lia.
      unfold match_fc in Efc. cbv zeta in Efc.
      destruct (Z.ltb_spec (ir_put (w_r y)) (is_offset (w_s y))) as [Lt|Ge]; [|lia]. cbv beta iota in Efc.
      rewrite ?(wrap32_id (is_offset (w_s y) - ir_put (w_r y))) in Efc by lia.
      destruct (Z.ltb_spec (is_whave (w_s y)) (is_offset (w_s y) - ir_put (w_r y))) as [W|W]; [|lia].
      cbn [iv_aux ivar_slow andb] in Efc. destruct (Z.eqb_spec (is_sane (w_s y)) 0); [contradiction|].
      cbn [negb] in Efc. discriminate Efc. }
    assert (Pu : MPre u) by (apply (mpre_rel a b y u R Py); lia).
    exact (rel2_match fl a b y u y1 R Py Pu Ey).
  - (* too far back on both sides: both go BAD *)
    assert (Efu : match_fc ivar_slow (w_s u) (ir_put (w_r u)) (ir_put (w_r u)) = None).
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

End RtBudS.
