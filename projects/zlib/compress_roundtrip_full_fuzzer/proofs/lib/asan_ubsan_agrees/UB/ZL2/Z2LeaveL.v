(* U twin of                (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * ZL2.Z2LeaveL — IH3 step 1, the loop (pc-inflate,           , DRAFT r0): from a pinv state the arm loop never
    runs out of fuel, and when it leaves, the leave satisfies Z2Leave.LVW (at any flush). *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inftrees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvKit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvLoop.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z2Leave.
Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Section Loop.
Variables (iv : ivariant) (fl NI NO WN TOT0 : Z).
Hypothesis NI32 : 0 <= NI < rt_bud.
Hypothesis NO32 : 0 <= NO < 2 ^ 64.

Lemma pinv_HR : forall w, pinv NI NO WN TOT0 w -> HR w.
Proof.
  intros [s c r] (_ & LR & _). unfold LRNGq in LR. cbn in LR.
  destruct LR as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hn & Hh & Hs & _).
  unfold HR. cbn. lia.
Qed.

Definition lstep (w : iw) : iw + (istop * iw) :=
  match dispatch iv fl w with
  | ARun _ w' => inl w'
  | ALeave w' => inr (SLeave, w')
  | ARet rc w' => inr (SRet rc, w')
  end.

Lemma loop_lvw_nat : forall k w w', pinv NI NO WN TOT0 w -> PHI w < Z.of_nat k ->
  iterZ (Z.of_nat k) lstep (fun w => (SLeave, w)) w = (SLeave, w') -> LVW fl w'.
Proof.
  induction k as [|k IH]; intros w w' P H E.
  - assert (N : 0 <= PHI w) by (eapply PHI_nonneg; eauto). lia.
  - rewrite iterZ_step in E by lia.
    assert (A : apost NI NO WN TOT0 w (dispatch iv fl w)) by (eapply dispatch_ok; eauto; lia).
    pose proof (dispatch_lvw iv fl w (pinv_HR w P)) as L.
    unfold lstep in E. destruct (dispatch iv fl w) as [u w1|w1|rc w1]; cbn in A, L.
    + destruct A as [P1 D]. replace (Z.of_nat (S k) - 1) with (Z.of_nat k) in E by lia.
      apply (IH w1 w'); [exact P1 | lia | exact E].
    + injection E as <-. exact L.
    + discriminate E.
Qed.

Theorem inf_loop_lvw : forall w w', pinv NI NO WN TOT0 w -> inf_loop iv fl w = (SLeave, w') -> LVW fl w'.
Proof.
  intros w w' P E. unfold inf_loop in E.
  assert (F : PHI w < 64 * (ic_avail_in (w_c w) + ic_avail_out (w_c w) + 64)) by (eapply PHI_fuel; eauto).
  assert (N : 0 <= PHI w) by (eapply PHI_nonneg; eauto).
  set (n := 64 * (ic_avail_in (w_c w) + ic_avail_out (w_c w) + 64)) in *.
  rewrite <- (Z2Nat.id n) in E by lia.
  apply (loop_lvw_nat (Z.to_nat n) w w' P); [rewrite Z2Nat.id by lia; exact F | exact E].
Qed.

(** Both ways out of the loop: a leave satisfies LVW, a direct return is neither Z_OK nor Z_BUF_ERROR. *)
Definition lres (p : istop * iw) : Prop :=
  match fst p with SLeave => LRNGq NI NO WN TOT0 (snd p) /\ LVW fl (snd p) | SRet rc => RCX rc end.

Lemma loop_res_nat : forall k w, pinv NI NO WN TOT0 w -> PHI w < Z.of_nat k ->
  lres (iterZ (Z.of_nat k) lstep (fun w => (SLeave, w)) w).
Proof.
  induction k as [|k IH]; intros w P H.
  - assert (N : 0 <= PHI w) by (eapply PHI_nonneg; eauto). lia.
  - rewrite iterZ_step by lia.
    assert (A : apost NI NO WN TOT0 w (dispatch iv fl w)) by (eapply dispatch_ok; eauto; lia).
    pose proof (dispatch_lvw iv fl w (pinv_HR w P)) as L.
    unfold lstep. destruct (dispatch iv fl w) as [u w1|w1|rc w1]; cbn in A, L.
    + destruct A as [P1 D]. replace (Z.of_nat (S k) - 1) with (Z.of_nat k) by lia. apply IH; [exact P1 | lia].
    + cbn. split; [exact (proj1 A) | exact L].
    + exact L.
Qed.

Theorem inf_loop_res : forall w, pinv NI NO WN TOT0 w -> lres (inf_loop iv fl w).
Proof.
  intros w P. unfold inf_loop.
  assert (F : PHI w < 64 * (ic_avail_in (w_c w) + ic_avail_out (w_c w) + 64)) by (eapply PHI_fuel; eauto).
  assert (N : 0 <= PHI w) by (eapply PHI_nonneg; eauto).
  set (n := 64 * (ic_avail_in (w_c w) + ic_avail_out (w_c w) + 64)) in *.
  rewrite <- (Z2Nat.id n) by lia.
  apply (loop_res_nat (Z.to_nat n) w P). rewrite Z2Nat.id by lia. exact F.
Qed.

End Loop.

End RtBudS.
