(* U twin of                (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * ZL2.Z2StallL — IH3, the precise stall, sweep 1 at the dispatch and the loop (pc-inflate,           , DRAFT r0):
    from a pinv state, when the arm loop leaves with no input left, room left, a live return code (Z2StallA.RLIVE) and a flush
    other than BLOCK / TREES, the leave state satisfies Z2Stall.SCN (and sinv). *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Import Z2Stall.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z2StallA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z2StallD.
Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma disp_SAs : forall fl (a : inflate_state) M (m : AM unit), (is_mode a =? M) = true ->
  SAs fl (fun s => is_mode s = M) m -> SAsX fl (fun s => True /\ s = a) m.
Proof.
  intros fl a M m E H. apply SAsX_of_SAs. intros w [_ Ha]. apply H. rewrite Ha. apply Z.eqb_eq. exact E.
Qed.

Lemma disp_SAX : forall fl (a : inflate_state) M (m : AM unit), (is_mode a =? M) = true ->
  SAsX fl (fun s => is_mode s = M) m -> SAsX fl (fun s => True /\ s = a) m.
Proof.
  intros fl a M m E H w [_ Ha]. apply H. rewrite Ha. apply Z.eqb_eq. exact E.
Qed.

Section Disp.
Variable iv : ivariant.
Variable fl : Z.

Ltac darm M L :=
  let E := fresh "E" in
  match goal with |- context [is_mode ?a =? M] => destruct (is_mode a =? M) eqn:E end;
  [ first [ (apply (disp_SAs fl _ M _ E); apply L) | (apply (disp_SAX fl _ M _ E); apply L) ] | ].

Theorem SAX_dispatch : SAsX fl (fun _ => True) (dispatch iv fl).
Proof.
  unfold dispatch. apply SAsX_gs_then. intros a. cbv beta zeta.
  darm HEAD SA_HEAD. darm FLAGS SA_FLAGS. darm TIME SA_TIME. darm OS SA_OS. darm EXLEN SA_EXLEN.
  darm EXTRA SA_EXTRA. darm NAME SA_NAME. darm COMMENT SA_COMMENT. darm HCRC SA_HCRC. darm DICTID SA_DICTID.
  darm DICT SA_DICT. darm TYPE SA_TYPE.
  match goal with |- context [is_mode ?a =? TYPEDO] => destruct (is_mode a =? TYPEDO) eqn:ETD end;
  [ apply (disp_SAs fl _ TYPEDO _ ETD); apply (SAs_weaken fl _ (fun s => is_mode s = TYPE \/ is_mode s = TYPEDO));
    [intros s H; right; exact H | apply SA_TYPEDO] | ].
  darm STORED SA_STORED. darm COPY_ SA_COPY_. darm COPY SA_COPY. darm TABLE SAX_TABLE. darm LENLENS SAX_LENLENS.
  darm CODELENS SAX_CODELENS. darm LEN_ SAX_LEN_. darm LEN SAX_LEN. darm LENEXT SAX_LENEXT. darm DIST SAX_DIST.
  darm DISTEXT SA_DISTEXT. darm MATCH SA_MATCH. darm LIT SA_LIT. darm CHECK SA_CHECK. darm LENGTH SA_LENGTH.
  darm DONE SA_DONE. darm BAD SA_BAD. darm MEM SA_MEM.
  intros w _. exact I.
Qed.
End Disp.

Section Loop.
Variables (iv : ivariant) (fl NI NO WN TOT0 : Z).
Hypothesis NI32 : 0 <= NI < rt_bud.
Hypothesis NO32 : 0 <= NO < 2 ^ 64.

Definition lstepS (w : iw) : iw + (istop * iw) :=
  match dispatch iv fl w with
  | ARun _ w' => inl w'
  | ALeave w' => inr (SLeave, w')
  | ARet rc w' => inr (SRet rc, w')
  end.

(** The loop's leave: sinv there, and the stall when the leave has no input, room, a live code and a non BLOCK / TREES flush. *)
Definition lresS (p : istop * iw) : Prop :=
  match fst p with SLeave => sinv (w_s (snd p)) /\ SL fl (snd p) | SRet _ => True end.

Lemma loop_sl_nat : forall k w, pinv NI NO WN TOT0 w -> PHI w < Z.of_nat k ->
  lresS (iterZ (Z.of_nat k) lstepS (fun w => (SLeave, w)) w).
Proof.
  induction k as [|k IH]; intros w P H.
  - assert (N : 0 <= PHI w) by (eapply PHI_nonneg; eauto). lia.
  - rewrite iterZ_step by lia.
    assert (A : apost NI NO WN TOT0 w (dispatch iv fl w)) by (eapply dispatch_ok; eauto; lia).
    pose proof (SAX_dispatch iv fl w I) as L.
    unfold lstepS. destruct (dispatch iv fl w) as [u w1|w1|rc w1]; cbn in A, L.
    + destruct A as [P1 D]. replace (Z.of_nat (S k) - 1) with (Z.of_nat k) by lia. apply IH; [exact P1 | lia].
    + cbn. destruct A as (_ & Hs & _). split; [exact Hs | exact (L Hs)].
    + cbn. exact I.
Qed.

Theorem inf_loop_stall : forall w, pinv NI NO WN TOT0 w -> lresS (inf_loop iv fl w).
Proof.
  intros w P. unfold inf_loop.
  assert (F : PHI w < 64 * (ic_avail_in (w_c w) + ic_avail_out (w_c w) + 64)) by (eapply PHI_fuel; eauto).
  assert (N : 0 <= PHI w) by (eapply PHI_nonneg; eauto).
  set (n := 64 * (ic_avail_in (w_c w) + ic_avail_out (w_c w) + 64)) in *.
  rewrite <- (Z2Nat.id n) by lia.
  apply (loop_sl_nat (Z.to_nat n) w P). rewrite Z2Nat.id by lia. exact F.
Qed.

(** The consumer form: a leave with no input, room left, a live code and a flush other than BLOCK / TREES is a stall. *)
Corollary inf_loop_scn : forall w w', pinv NI NO WN TOT0 w -> inf_loop iv fl w = (SLeave, w') ->
  ir_have (w_r w') = 0 -> ir_left (w_r w') <> 0 -> RLIVE (ir_ret (w_r w')) -> fl <> Z_BLOCK -> fl <> Z_TREES ->
  SCN (w_s w') (ir_hold (w_r w')) (ir_bits (w_r w')).
Proof.
  intros w w' P E H0 HL HR HB HT. pose proof (inf_loop_stall w P) as S. rewrite E in S. cbn in S.
  destruct S as [_ S]. exact (S H0 HL HR HB HT).
Qed.

End Loop.

End RtBudS.
