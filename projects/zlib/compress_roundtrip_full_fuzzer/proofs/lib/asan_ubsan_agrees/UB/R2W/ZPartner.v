(* U twin of                (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* R2W twin of               (md5                                 ), pc-inflate           , I4a; module paths only *)
(** * R2.ZPartner — Z1 piece (1d): the partner of a starved leave keeps pinv at the big sizes (       ,           ;
                Z1 split, pc-inflate's        text (amendment 2), word for word)

    The leave state V' of a trip from the small run's Vm has apost's leave facts (UB.spec.zmodel.InflateInvLoop.dispatch_ok) and
    the traversal's leave facts (R2/ZTrav: PT_dispatch for xinv's third clause, a mode below MEM and a [next] that only
    moved up; OF_dispatch for "nothing written"). The partner takes the big call's arrays and counters from W, so
    its CINV comes from W's pinv, and its registers are V''s shifted by More's dI / dO. NEW. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inftrees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvKit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2W Require Import ZS2Defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZTrav.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMore.
Import ListNotations.
Local Open Scope Z_scope.

(** (1d) pc-inflate's        text (amendment 2), word for word. *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Theorem pinv_partner : forall NIs NOs WN TOT0 NIb NOb dI dO Vm W V',
  0 <= NIs < rt_bud -> 0 <= NOs < 2 ^ 64 -> 0 <= NIb < rt_bud -> 0 <= NOb < 2 ^ 64 ->
  pinv NIs NOs WN TOT0 Vm -> More dI dO Vm W -> pinv NIb NOb WN TOT0 W ->
  dispatch ivar_slow Z_NO_FLUSH Vm = ALeave V' -> ir_ret (w_r V') = Z_OK ->
  pinv NIb NOb WN TOT0 (partner dI dO W V').
Proof.
  intros NIs NOs WN TOT0 NIb NOb dI dO Vm W V' HIs HOs HIb HOb PV M PW E Hret.
  (* apost's leave facts at V' *)
  assert (AP : apost NIs NOs WN TOT0 Vm (dispatch ivar_slow Z_NO_FLUSH Vm)).
  { edestruct dispatch_ok as [_ X]; [ .. | exact X ]; eassumption. }
  rewrite E in AP. cbn [apost] in AP. destruct AP as (LR' & SI' & BI' & CK' & WX').
  (* the traversal's leave facts *)
  destruct (PT_dispatch _ _ _ _ _ PV V' E) as (X3 & MM & NX).
  pose proof PV as PV0. destruct PV0 as (_ & LRV0 & _).
  destruct Vm as [sv cv rv]. apply LRNGq_iff in LRV0. destruct LRV0 as (SRV & _ & RRV & _ & _).
  assert (HlenV : 0 <= is_length sv).
  { destruct SRV as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & LEN & _). lia. }
  destruct RRV as (_ & HhV & _ & _ & HlV & _).
  destruct (OF_dispatch (mkW sv cv rv) HhV HlV HlenV) as [_ OL]. destruct (OL V' E) as [Ept Eob].
  (* open everything *)
  destruct W as [sw cw rw], V' as [s' c' r']. cbn [w_s w_c w_r] in *.
  more_open M. cbn [w_s w_c w_r] in *.
  destruct PV as (_ & LRV & _ & XIV & _ & CIV & _).
  destruct PW as (_ & LRW & _ & XIW & _ & CIW & _).
  apply LRNGq_iff in LRV, LRW, LR'.
  destruct LRV as (_ & CV & RV & _ & _). destruct LRW as (_ & CW & RW & _ & _).
  destruct LR' as (S' & C' & R' & W' & CR').
  destruct RV as (RV1 & RV2 & RV3 & RV4 & RV5 & RV6 & _).
  destruct RW as (RW1 & RW2 & RW3 & RW4 & RW5 & RW6 & _).
  destruct R' as (N1 & N2 & N3 & N4 & N5 & N6 & N7 & N8 & N9 & N10 & N11).
  destruct CW as (W1 & W2 & W3 & W4 & W5 & W6 & W7 & W8 & W9 & W10 & _).
  destruct C' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & V11 & V12 & V13 & V14).
  assert (EI : NIb = NIs + dI) by (clear - rtbud_ge__ RV3 RW3 Hnx Hhv; lia).
  assert (EO : NOb = NOs + dO) by (clear - rtbud_ge__ RV6 RW6 Hpt Hlf; lia).
  unfold xinv in XIW. cbv zeta in XIW. cbn [w_s w_c w_r] in XIW. destruct XIW as (_ & XW2 & _).
  unfold cinv in CIW. cbv zeta in CIW. cbn [w_s w_c w_r] in CIW. destruct CIW as (_ & _ & _ & _ & CW5 & _).
  unfold partner. cbn [w_s w_c w_r ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in
    ic_total_out ic_adler ic_data_type ic_msg ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret].
  split; [exact (conj HIb HOb)|].
  split.
  { apply LRNGq_mk; [exact S' | | | exact W' | ].
    - unfold CINV. exact (conj W1 (conj W2 (conj W3 (conj W4 (conj W5 (conj W6 (conj W7 (conj W8 (conj W9
        (conj W10 (conj V11 (conj V12 (conj V13 V14))))))))))))).
    - unfold RINV. cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret].
      split; [exact N1|]. split; [clear - rtbud_ge__ N2 HdI; lia|]. split; [clear - rtbud_ge__ N3 EI; lia|].
      split; [exact N4|]. split; [clear - rtbud_ge__ N5 HdO; lia|]. split; [clear - rtbud_ge__ N6 EO; lia|].
      split; [clear - rtbud_ge__ N7 EI; lia|]. split; [clear - rtbud_ge__ N8 EO; lia|]. split; [clear - rtbud_ge__ N9; lia|].
      split; [exact N10 | exact N11].
    - unfold CROSS in *. cbn [ic_total_out ir_out ir_left ir_put] in *.
      replace (ir_out r' + dO - (ir_left r' + dO)) with (ir_out r' - ir_left r') by (clear; lia). exact CR'. }
  split; [exact SI'|].
  split.
  { unfold xinv. cbv zeta. cbn [w_s w_c w_r ic_next_out ir_ret ir_put ir_out ir_left].
    split; [left; exact Hret|]. split; [clear - rtbud_ge__ XW2 Hpt Ept; lia|].
    unfold XI3 in X3. cbn [w_s w_r] in X3.
    destruct X3 as [X3|[X3 X4]]; [left; clear - rtbud_ge__ X3; lia | right; split; [clear - rtbud_ge__ X3; lia | exact X4]]. }
  split.
  { unfold binv in *. cbn [w_s w_r ir_hold ir_bits] in *. exact BI'. }
  split.
  { unfold cinv. cbv zeta. cbn [w_s w_c w_r ic_next_out ic_avail_in ic_avail_out ir_put ir_out ir_left ir_hold ir_bits
      ir_have].
    unfold WCLX in WX'. cbn [w_s w_r] in WX'. destruct WX' as [_ WX2].
    split; [exact CK'|].
    split; [intros HD; rewrite (WX2 HD); reflexivity|].
    split; [intros HM; exfalso; clear - rtbud_ge__ MM HM; lia|].
    split; [intros _ _ _; exact I|].
    cbn [w_r ir_next] in NX.
    split; [clear - rtbud_ge__ CW5 RW3 W5 Hnx NX N3 EI; lia | clear - rtbud_ge__ XW2 Hpt Ept W8 N6 EO; lia]. }
  unfold WCLX in WX'. exact (proj1 WX').
Qed.

(** pc-inflate's T_partner (R2/ZS2n), word for word: the four ranges come from the two pinvs. *)
Theorem pinv_partner_T : forall NIs NOs WN TOT0 NIb NOb dI dO Vm W V',
  pinv NIs NOs WN TOT0 Vm -> More dI dO Vm W -> pinv NIb NOb WN TOT0 W ->
  dispatch ivar_slow Z_NO_FLUSH Vm = ALeave V' -> ir_ret (w_r V') = Z_OK ->
  pinv NIb NOb WN TOT0 (partner dI dO W V').
Proof.
  intros NIs NOs WN TOT0 NIb NOb dI dO Vm W V' PV M PW E R.
  pose proof PV as ((A1 & A2) & _). pose proof PW as ((B1 & B2) & _).
  exact (pinv_partner NIs NOs WN TOT0 NIb NOb dI dO Vm W V' A1 A2 B1 B2 PV M PW E R).
Qed.

End RtBudS.
