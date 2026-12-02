(* U twin of              (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.ZArmsB2 — COPY's chunk-relaxed property (pc-inflate,           ; Z1's S2)

    - [dispatch_COPY]: at mode COPY, a trip is COPY.
    - [more_copy_res]: [More] survives a copy of the same size on both sides.
    - [MonoC_COPY]: from a state at mode COPY, COPY on the bigger state either does what it does on the smaller one,
      or copies more; then a state related to the smaller result reaches the bigger result in one more trip. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMono.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsB.
Import ListNotations.
Local Open Scope Z_scope.

Lemma dispatch_COPY : forall iv fl w, is_mode (w_s w) = COPY -> dispatch iv fl w = arm_COPY w.
Proof. intros iv fl w H. unfold dispatch. cbv [abind gs]. rewrite H. reflexivity. Qed.

Lemma more_copy_res : forall dI dO V u c, More dI dO V u -> 0 <= c ->
  c <= ir_have (w_r V) -> c <= ir_left (w_r V) ->
  More dI dO (copy_res V c) (copy_res u c).
Proof.
  intros dI dO V u c M H0 Hh Hl. pose proof M as M'. more_open M'.
  unfold copy_res.
  constructor; cbn [w_s w_c w_r ic_input ic_outbuf ic_total_in ic_total_out ic_adler ic_data_type ic_msg icset_outbuf
                    ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret
                    irset_put irset_left irset_next irset_have];
    rewrite ?Hs, ?Hnx, ?Hpt, ?Hhd, ?Hbt, ?Hrt, ?Hti, ?Hto, ?Had, ?Hdt, ?Hms;
    first [ reflexivity
          | assumption
          | (rewrite ?Hhv, ?Hlf, ?Hin, ?Hou; rewrite ?wrap32_id by lia; lia)
          | (intros i Hi; apply Hip; rewrite ?wrap32_id in Hi by lia; lia)
          | (intros i; rewrite !arr_get_blit;
             destruct (Z.leb_spec (ir_put (w_r V)) i); destruct (Z.ltb_spec i (ir_put (w_r V) + Z.max 0 c));
             cbn [andb]; unfold arr_inb;
             [ rewrite (proj2 (Z.leb_le 0 i)) by lia;
               rewrite (proj2 (Z.ltb_lt i (arr_len (ic_outbuf (w_c u))))) by lia;
               rewrite (proj2 (Z.ltb_lt i (arr_len (ic_outbuf (w_c V))))) by lia; cbn [andb];
               apply Hip; lia
             | apply Hob | apply Hob | apply Hob ])
          | (rewrite arr_len_blit; rewrite ?Hlf; rewrite ?wrap32_id by lia; lia)
          | apply wrap32_range
          | lia ].
Qed.

Lemma copy_res_mode : forall w c, is_mode (w_s (copy_res w c)) = is_mode (w_s w).
Proof. intros w c. reflexivity. Qed.

Lemma copy_res_len : forall w c, is_length (w_s (copy_res w c)) = wrap32 (is_length (w_s w) - c).
Proof. intros w c. reflexivity. Qed.

Lemma copy_res_have : forall w c, ir_have (w_r (copy_res w c)) = (ir_have (w_r w) - c).
Proof. intros w c. reflexivity. Qed.

Lemma copy_res_left : forall w c, ir_left (w_r (copy_res w c)) = (ir_left (w_r w) - c).
Proof. intros w c. reflexivity. Qed.

Theorem MonoC_COPY : forall iv fl dI dO V u, is_mode (w_s V) = COPY -> More dI dO V u ->
  0 <= is_length (w_s V) < 2 ^ 32 ->
  (forall V1, arm_COPY V = ARun tt V1 -> exists u1', arm_COPY u = ARun tt u1'
     /\ exists u1, More dI dO V1 u1 /\ (u1 = u1' \/ dispatch iv fl u1 = ARun tt u1'))
  /\ (forall rc V1, arm_COPY V <> ARet rc V1)
  /\ (forall V1, arm_COPY V = ALeave V1 -> Starved V1).
Proof.
  intros iv fl dI dO V u HmV M Hn. pose proof M as M'. more_open M'.
  assert (Hnu : is_length (w_s u) = is_length (w_s V)) by (rewrite Hs; reflexivity).
  destruct (Z.eqb_spec (is_length (w_s V)) 0) as [L0|L0].
  { rewrite (arm_COPY_done V L0), (arm_COPY_done u ltac:(lia)).
    split; [|split].
    - intros V1 E. injection E as <-. eexists. split; [reflexivity|].
      eexists. split; [|left; reflexivity]. rewrite Hs. apply more_set_s. exact M.
    - intros rc V1 E. discriminate E.
    - intros V1 E. discriminate E. }
  pose proof (copy_amt_min V) as CV. pose proof (copy_amt_min u) as CU.
  rewrite Hhv, Hlf, Hnu in CU.
  destruct (Z.eqb_spec (copy_amt V) 0) as [C0|C0].
  { rewrite (arm_COPY_leave V L0 C0). split; [|split].
    - intros V1 E. discriminate E.
    - intros rc V1 E. discriminate E.
    - intros V1 E. injection E as <-. unfold Starved. lia. }
  assert (Cu0 : copy_amt u <> 0) by lia.
  rewrite (arm_COPY_run V L0 C0), (arm_COPY_run u ltac:(lia) Cu0).
  split; [|split].
  - intros V1 E. injection E as <-. eexists. split; [reflexivity|].
    exists (copy_res u (copy_amt V)). split; [apply more_copy_res; [exact M | lia | lia | lia]|].
    destruct (Z.eq_dec (copy_amt u) (copy_amt V)) as [Eq|Ne]; [left; rewrite Eq; reflexivity | right].
    set (u1 := copy_res u (copy_amt V)).
    assert (Hm1 : is_mode (w_s u1) = COPY) by (unfold u1; rewrite copy_res_mode, Hs; exact HmV).
    rewrite (dispatch_COPY iv fl u1 Hm1).
    assert (Hl1 : is_length (w_s u1) <> 0)
      by (unfold u1; rewrite copy_res_len, Hnu, ?wrap32_id by lia; lia).
    assert (Ca1 : copy_amt u1 = copy_amt u - copy_amt V).
    { rewrite copy_amt_min. unfold u1. rewrite copy_res_len, copy_res_have, copy_res_left, Hnu, Hhv, Hlf.
      rewrite ?wrap32_id by lia. lia. }
    assert (Ca1' : copy_amt u1 <> 0) by lia.
    rewrite (arm_COPY_run u1 Hl1 Ca1'). f_equal. rewrite Ca1. unfold u1.
    rewrite copy_res_add by (rewrite ?Hhv, ?Hlf, ?Hnu; lia).
    f_equal. lia.
  - intros rc V1 E. discriminate E.
  - intros V1 E. discriminate E.
Qed.
