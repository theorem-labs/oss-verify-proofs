(* U twin of             (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.ZArmsI — the gzip header arms (pc-inflate,           ; Z1's S2)

    - [scan_ind] / [scan_agree]: NAME / COMMENT's zero scan stops at the first zero; two inputs that agree up to it
      stop at the same place.
    - [name_like_more]: [name_like] is not [MonoA] (the smaller side may run out before the zero and say [false]
      while the bigger one finds it), but its [false] always leaves the smaller side starved.
    - [MonoA_NAME], [MonoA_COMMENT], [MonoA_EXTRA]: by hand; the rest of the header compose. *)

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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsF.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsH.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope am_scope.

Definition scan_step (input : arr) (next have : Z) : Z * Z -> bool * (Z * Z) :=
  fun cl : Z * Z => let '(copy, _) := cl in
    let len := arr_get input (next + copy) in
    let copy := (copy + 1) in
    (negb (len =? 0) && (copy <? have), (copy, len)).

Lemma scan_zero_eq : forall input next have, scan_zero input next have = loopZ have (scan_step input next have) (0, 0).
Proof. reflexivity. Qed.

Lemma scan_ind : forall input next have m k x, 0 < have -> Z.of_nat m = have - k -> 0 <= k < have ->
  (forall i, 0 <= i < k -> arr_get input (next + i) <> 0) ->
  let r := loopZ (Z.of_nat m) (scan_step input next have) (k, x) in
  k < fst r <= have /\ snd r = arr_get input (next + fst r - 1)
  /\ (forall i, 0 <= i < fst r - 1 -> arr_get input (next + i) <> 0) /\ (snd r = 0 \/ fst r = have).
Proof.
  intros input next have m. induction m as [|m IH]; intros k x Hh Hm Hk Hnz; [lia|].
  cbv zeta. rewrite Nat2Z.inj_succ in Hm |- *. rewrite loopZ_step by lia.
  assert (Est : scan_step input next have (k, x)
                = (negb (arr_get input (next + k) =? 0) && ((k + 1) <? have),
                   ((k + 1), arr_get input (next + k)))) by reflexivity.
  rewrite Est. cbv beta iota zeta.
  rewrite ?(wrap32_id (k + 1)) by lia.
  destruct (Z.eqb_spec (arr_get input (next + k)) 0) as [Z0|Z0]; cbn [negb andb].
  - cbn [fst snd]. split; [lia|]. split; [f_equal; lia|]. split; [|left; exact Z0].
    intros i Hi. apply Hnz. lia.
  - destruct (Z.ltb_spec (k + 1) have) as [Lt|Ge].
    + replace (Z.succ (Z.of_nat m) - 1) with (Z.of_nat m) by lia.
      assert (Hnz' : forall i, 0 <= i < k + 1 -> arr_get input (next + i) <> 0).
      { intros i Hi. destruct (Z.eq_dec i k) as [->|Ne]; [exact Z0 | apply Hnz; lia]. }
      specialize (IH (k + 1) (arr_get input (next + k)) Hh ltac:(lia) ltac:(lia) Hnz'). cbv zeta in IH.
      destruct IH as (I1 & I2 & I3 & I4). split; [lia | auto].
    + cbn [fst snd]. split; [lia|]. split; [f_equal; lia|]. split; [|right; lia].
      intros i Hi. apply Hnz. lia.
Qed.

Lemma scan_facts : forall input next have, 0 < have ->
  let r := scan_zero input next have in
  0 < fst r <= have /\ snd r = arr_get input (next + fst r - 1)
  /\ (forall i, 0 <= i < fst r - 1 -> arr_get input (next + i) <> 0) /\ (snd r = 0 \/ fst r = have).
Proof.
  intros input next have Hh. cbv zeta. rewrite scan_zero_eq.
  pose proof (scan_ind input next have (Z.to_nat have) 0 0 Hh ltac:(lia) ltac:(lia) ltac:(intros; lia)) as S.
  cbv zeta in S. rewrite Z2Nat.id in S by lia. exact S.
Qed.

Lemma scan_agree : forall in1 in2 next h1 h2, 0 < h1 <= h2 -> 0 <= h2 ->
  snd (scan_zero in1 next h1) = 0 ->
  (forall i, next <= i < next + fst (scan_zero in1 next h1) -> arr_get in2 i = arr_get in1 i) ->
  scan_zero in2 next h2 = scan_zero in1 next h1.
Proof.
  intros in1 in2 next h1 h2 Hh Hh2 L0 Ag.
  pose proof (scan_facts in1 next h1 ltac:(lia)) as (A1 & A2 & A3 & A4). cbv zeta in *.
  pose proof (scan_facts in2 next h2 ltac:(lia)) as (B1 & B2 & B3 & B4). cbv zeta in *.
  destruct (scan_zero in1 next h1) as [c1 l1]. destruct (scan_zero in2 next h2) as [c2 l2].
  cbn [fst snd] in *. subst l1.
  assert (c2 = c1).
  { destruct (Z.lt_total c2 c1) as [Lt | [Eq | Gt]]; [| exact Eq |].
    - exfalso. destruct B4 as [B4 | B4]; [| lia].
      rewrite B4 in B2. rewrite Ag in B2 by lia. apply (A3 (c2 - 1)); [lia|].
      replace (next + (c2 - 1)) with (next + c2 - 1) by lia. symmetry. exact B2.
    - exfalso. apply (B3 (c1 - 1)); [lia|]. rewrite Ag by lia.
      replace (next + (c1 - 1)) with (next + c1 - 1) by lia. symmetry. exact A2. }
  subst c2. f_equal. rewrite B2, Ag by lia. symmetry. exact A2.
Qed.

Lemma arr_slice_nat_agree : forall {A} (a b : parr A) n p, (forall i, p <= i < p + Z.of_nat n -> arr_get a i = arr_get b i) ->
  arr_slice_nat a p n = arr_slice_nat b p n.
Proof.
  intros A a b n. induction n as [|n IH]; intros p H; cbn [arr_slice_nat]; [reflexivity|].
  rewrite H by lia. rewrite IH; [reflexivity|]. intros i Hi. apply H. lia.
Qed.

Lemma arr_slice_agree : forall {A} (a b : parr A) p n, 0 <= n -> (forall i, p <= i < p + n -> arr_get a i = arr_get b i) ->
  arr_slice a p n = arr_slice b p n.
Proof. intros A a b p n Hn H. unfold arr_slice. apply arr_slice_nat_agree. intros i Hi. apply H. lia. Qed.

(** ** NAME / COMMENT *)

Lemma name_like_more : forall flag dI dO V u, More dI dO V u ->
  (forall V1, name_like flag V = ARun true V1 -> exists u1, name_like flag u = ARun true u1 /\ More dI dO V1 u1)
  /\ (forall V1, name_like flag V = ARun false V1 -> Starved V1)
  /\ (forall V1, name_like flag V <> ALeave V1) /\ (forall rc V1, name_like flag V <> ARet rc V1).
Proof.
  intros flag dI dO V u M. pose proof M as M'. more_open M'.
  unfold name_like. cbv [abind gs gr aget aret crc_input ur]. rewrite Hs.
  destruct (negb (Z.land (is_flags (w_s V)) flag =? 0)).
  2: { split; [|split; [|split]].
       - intros V1 E. injection E as <-. exists u. split; [reflexivity | exact M].
       - intros V1 E. discriminate E.
       - intros V1 E. discriminate E.
       - intros rc V1 E. discriminate E. }
  destruct (Z.eqb_spec (ir_have (w_r V)) 0) as [H0|H0].
  { split; [|split; [|split]].
    - intros V1 E. discriminate E.
    - intros V1 E. injection E as <-. left. exact H0.
    - intros V1 E. discriminate E.
    - intros rc V1 E. discriminate E. }
  assert (Hu0 : ir_have (w_r u) <> 0) by lia.
  rewrite (proj2 (Z.eqb_neq _ 0) Hu0).
  pose proof (scan_facts (ic_input (w_c V)) (ir_next (w_r V)) (ir_have (w_r V)) ltac:(lia)) as F.
  cbv zeta in F. destruct (scan_zero (ic_input (w_c V)) (ir_next (w_r V)) (ir_have (w_r V))) as [c len] eqn:Esc.
  cbn [fst snd] in F. destruct F as (F1 & F2 & F3 & F4).
  destruct (Z.eqb_spec len 0) as [L0|L0].
  - assert (Eu : scan_zero (ic_input (w_c u)) (ir_next (w_r u)) (ir_have (w_r u)) = (c, len)).
    { rewrite Hnx, Hhv, <- Esc. apply scan_agree; [lia | lia | rewrite Esc; exact L0 |].
      rewrite Esc. intros i Hi. cbn [fst] in Hi. apply Hip. lia. }
    rewrite Eu.
    assert (Esl : arr_slice (ic_input (w_c u)) (ir_next (w_r u)) c = arr_slice (ic_input (w_c V)) (ir_next (w_r V)) c).
    { rewrite Hnx. apply arr_slice_agree; [lia|]. intros i Hi. apply Hip. lia. }
    destruct (hcrc_on (w_s V)); cbv beta iota; cbn [w_s w_c w_r wset_s wset_r];
      rewrite ?Esl, ?Hs, ?Hnx, ?Hhv, ?L0; cbn [negb Z.eqb];
      ((split; [|split; [|split]]);
      [ intros V1 E; injection E as <-; eexists; split; [reflexivity|];
        constructor; cbn [w_s w_c w_r wset_s wset_r ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret
                          irset_next irset_have];
        first [ reflexivity | assumption
              | (rewrite ?Hs, ?Hnx, ?Hhv, ?Hpt, ?Hlf, ?Hhd, ?Hbt, ?Hin, ?Hou, ?Hrt; rewrite ?wrap32_id by lia;
                 first [reflexivity | lia])
              | (intros i Hi; apply Hip; rewrite ?wrap32_id in Hi by lia; lia)
              | apply wrap32_range | (rewrite ?wrap32_id by lia; lia) ]
      | intros V1 E; discriminate E
      | intros V1 E; discriminate E
      | intros rc V1 E; discriminate E ]).
  - assert (Cc : c = ir_have (w_r V)) by (destruct F4; [contradiction | exact H]).
    destruct (hcrc_on (w_s V)); cbv beta iota;
      (destruct (negb (len =? 0)) eqn:El; [|apply negb_false_iff, Z.eqb_eq in El; contradiction]);
      ((split; [|split; [|split]]);
      [ intros V1 E; discriminate E
      | intros V1 E; injection E as <-; left; cbn [w_r wset_r wset_s ir_have irset_next irset_have];
        rewrite Cc, Z.sub_diag; reflexivity
      | intros V1 E; discriminate E
      | intros rc V1 E; discriminate E ]).
Qed.

Lemma MonoA_HCRC : MonoA arm_HCRC.
Proof. unfold arm_HCRC. monoa. Qed.

Lemma MonoA_name_arm : forall flag (k : AM unit), MonoA k ->
  MonoA (do ok <- name_like flag ; if ok then k else aleave).
Proof.
  intros flag k Hk dI dO V u M. destruct (name_like_more flag dI dO V u M) as (N1 & N2 & N3 & N4).
  unfold abind. destruct (name_like flag V) as [[|] V1 | V1 | rc V1] eqn:E.
  - destruct (N1 V1 eq_refl) as (u1 & Eu & M1). rewrite Eu. exact (Hk dI dO V1 u1 M1).
  - split; [|split].
    + intros a V2 F. discriminate F.
    + intros rc V2 F. discriminate F.
    + intros V2 F. injection F as <-. right. exact (N2 V1 eq_refl).
  - exfalso. exact (N3 V1 eq_refl).
  - exfalso. exact (N4 rc V1 eq_refl).
Qed.

Lemma MonoA_COMMENT : MonoA arm_COMMENT.
Proof.
  unfold arm_COMMENT. apply MonoA_name_arm. apply MonoA_bind; [apply MonoA_set_mode | intros _]. apply MonoA_HCRC.
Qed.

Lemma MonoA_NAME : MonoA arm_NAME.
Proof.
  unfold arm_NAME. apply MonoA_name_arm.
  apply MonoA_bind; [apply MonoA_us | intros _]. apply MonoA_bind; [apply MonoA_set_mode | intros _].
  apply MonoA_COMMENT.
Qed.
