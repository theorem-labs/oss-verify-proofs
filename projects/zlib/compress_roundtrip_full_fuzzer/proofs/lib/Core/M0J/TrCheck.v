(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* unit-d           , M0 inflate / route (A) phase (b): CHECK, the one arm whose two texts are not the same
   function. spec/zmodel's iadler32_upd is the C's adler32_z, Z/'s reduces first; they agree on a canonical check
   and bytes (spec/zmodel InflAdlerExact.iadler32_upd_canon). So CHECK commutes at every state where the check is
   crc (flags <> 0) or canonical with byte output [chk_ok]; the invariant that gives chk_ok at CHECK is separate. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.Tr Core.M0J.TrAM Core.M0J.TrCk
  Core.M0J.TrLoop Core.M0J.TrArms0 Core.M0J.TrArms1 Core.M0J.TrArmsB Core.M0J.TrArmsC Core.M0J.TrArmsD.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.AdlerModel
  Core.ZlibSpec.zmodel.InflAdlerExact.
Open Scope Z_scope.
Local Opaque ubsan_halts.Z.InflateState.icrc32_upd ubsan_halts.ZlibSpec.zmodel.InflateState.icrc32_upd
  ubsan_halts.Z.ZChecksum.crc32_model ubsan_halts.ZlibSpec.zmodel.ZChecksum.crc32_model.

Local Notation idu := (fun x : unit => x).
Local Notation idb := (fun x : bool => x).

Lemma tr_iadler : forall a bs, ubsan_halts.ZlibSpec.zmodel.AdlerModel.adler_canon a -> Forall (fun x => 0 <= x < 256) bs
  ->
  ubsan_halts.ZlibSpec.zmodel.InflateState.iadler32_upd a bs = ubsan_halts.Z.InflateState.iadler32_upd a bs.
Proof.
  intros a bs Ha Hb. rewrite (InflAdlerExact.iadler32_upd_canon a bs Ha Hb). unfold
    ubsan_halts.Z.InflateState.iadler32_upd. symmetry.
  apply tr_adler32_model.
Qed.

Lemma tr_UPDATE : forall s ck bs,
  (ubsan_halts.Z.InflateState.is_flags s <> 0 \/ (ubsan_halts.ZlibSpec.zmodel.AdlerModel.adler_canon ck /\ Forall (fun x
    => 0 <= x < 256) bs)) ->
  ubsan_halts.ZlibSpec.zmodel.InflateArms.UPDATE_CHECK_bytes (trIS s) ck bs =
    ubsan_halts.Z.InflateArms.UPDATE_CHECK_bytes s ck bs.
Proof.
  intros s ck bs H. unfold ubsan_halts.ZlibSpec.zmodel.InflateArms.UPDATE_CHECK_bytes,
    ubsan_halts.Z.InflateArms.UPDATE_CHECK_bytes. rewrite tr_is_flags.
  destruct (Z.eqb_spec (ubsan_halts.Z.InflateState.is_flags s) 0) as [E|E]; cbn [negb].
  - destruct H as [H|[Hc Hb]]; [contradiction|]. apply tr_iadler; assumption.
  - symmetry. apply tr_icrc32_upd.
Qed.

(** pointwise tools: a bind at one state, keeping what the first step did *)
Lemma amr_at : forall {A A'} (f : A -> A') (m : ubsan_halts.Z.InflateState.AM A) (m' :
  ubsan_halts.ZlibSpec.zmodel.InflateState.AM A') w, AMR f m m' -> trAR f (m w) = m' (trW w).
Proof. intros A A' f m m' w H. exact (H w). Qed.

Lemma pt_bind : forall {A A' B B'} (f : A -> A') (g : B -> B') (m : ubsan_halts.Z.InflateState.AM A) (m' :
  ubsan_halts.ZlibSpec.zmodel.InflateState.AM A') k k' w,
  trAR f (m w) = m' (trW w) ->
  (forall a w1, m w = ubsan_halts.Z.InflateState.ARun a w1 -> trAR g (k a w1) = k' (f a) (trW w1)) ->
  trAR g (ubsan_halts.Z.InflateState.abind m k w) = ubsan_halts.ZlibSpec.zmodel.InflateState.abind m' k' (trW w).
Proof.
  intros A A' B B' f g m m' k k' w H K. unfold ubsan_halts.Z.InflateState.abind,
    ubsan_halts.ZlibSpec.zmodel.InflateState.abind. rewrite <- H.
  destruct (m w) as [a w1|w1|rc w1] eqn:E; cbn [trAR]; [exact (K a w1 eq_refl)| reflexivity| reflexivity].
Qed.

(** what NEEDBITS leaves alone *)
Definition keepw (w w' : ubsan_halts.Z.InflateState.iw) : Prop :=
  ubsan_halts.Z.InflateState.w_s w' = ubsan_halts.Z.InflateState.w_s w /\ ubsan_halts.Z.InflateState.w_c w' =
    ubsan_halts.Z.InflateState.w_c w /\ ubsan_halts.Z.InflateState.ir_put (ubsan_halts.Z.InflateState.w_r w') =
    ubsan_halts.Z.InflateState.ir_put (ubsan_halts.Z.InflateState.w_r w)
  /\ ubsan_halts.Z.InflateState.ir_out (ubsan_halts.Z.InflateState.w_r w') = ubsan_halts.Z.InflateState.ir_out
    (ubsan_halts.Z.InflateState.w_r w) /\ ubsan_halts.Z.InflateState.ir_left (ubsan_halts.Z.InflateState.w_r w') =
    ubsan_halts.Z.InflateState.ir_left (ubsan_halts.Z.InflateState.w_r w).

Lemma keepw_refl : forall w, keepw w w.
Proof. intros w. unfold keepw. repeat split; reflexivity. Qed.

Lemma pull_keep : forall w a w', ubsan_halts.Z.InflateArms.PULLBYTE w = ubsan_halts.Z.InflateState.ARun a w' -> keepw w
  w'.
Proof.
  intros [s c r] a w' H. unfold ubsan_halts.Z.InflateArms.PULLBYTE in H. cbn [ubsan_halts.Z.InflateState.w_r
    ubsan_halts.Z.InflateState.w_c ubsan_halts.Z.InflateState.w_s] in H.
  destruct (ubsan_halts.Z.InflateState.ir_have r =? 0); [discriminate H|]. injection H as Ha Hw. subst w'.
  unfold keepw. cbn. repeat split; reflexivity.
Qed.

Lemma needbits_keep : forall k n w a w', ubsan_halts.Z.InflateArms.NEEDBITS_k k n w = ubsan_halts.Z.InflateState.ARun a
  w' -> keepw w w'.
Proof.
  induction k as [|k IH]; intros n w a w' H; cbn [ubsan_halts.Z.InflateArms.NEEDBITS_k] in H.
  - unfold ubsan_halts.Z.InflateState.aret in H. injection H as Ha Hw. subst w'. apply keepw_refl.
  - unfold ubsan_halts.Z.InflateState.abind, ubsan_halts.Z.InflateState.gr in H. cbv beta iota in H.
    destruct (ubsan_halts.Z.InflateState.ir_bits (ubsan_halts.Z.InflateState.w_r w) <? n).
    + unfold ubsan_halts.Z.InflateState.abind in H. destruct (ubsan_halts.Z.InflateArms.PULLBYTE w) as [u w1|w1|rc w1]
      eqn:E; try discriminate H.
      pose proof (pull_keep w u w1 E) as (A1 & B1 & C1 & D1 & E1). pose proof (IH n w1 a w' H) as (A2 & B2 & C2 & D2 & E2).
      unfold keepw. rewrite A2, B2, C2, D2, E2. auto.
    + unfold ubsan_halts.Z.InflateState.aret in H. injection H as Ha Hw. subst w'. apply keepw_refl.
Qed.

(** the bytes CHECK feeds the check, and the condition under which the two updates agree *)
Definition chk_slice (w : ubsan_halts.Z.InflateState.iw) : list Z :=
  let r := ubsan_halts.Z.InflateState.w_r w in let out := ubsan_halts.Z.ZIface.wrap32 (ubsan_halts.Z.InflateState.ir_out
    r - ubsan_halts.Z.InflateState.ir_left r) in
  ubsan_halts.Z.ZIface.arr_slice (ubsan_halts.Z.InflateState.ic_outbuf (ubsan_halts.Z.InflateState.w_c w))
    (ubsan_halts.Z.InflateState.ir_put r - out) out.
Definition chk_ok (w : ubsan_halts.Z.InflateState.iw) : Prop :=
  ubsan_halts.Z.InflateState.is_flags (ubsan_halts.Z.InflateState.w_s w) <> 0
  \/ (ubsan_halts.ZlibSpec.zmodel.AdlerModel.adler_canon (ubsan_halts.Z.InflateState.is_check
    (ubsan_halts.Z.InflateState.w_s w)) /\ Forall (fun x => 0 <= x < 256) (chk_slice w)).

Lemma tr_arm_CHECK_c : forall w, chk_ok w -> trAR idu (ubsan_halts.Z.InflateArms.arm_CHECK w) =
  ubsan_halts.ZlibSpec.zmodel.InflateArms.arm_CHECK (trW w).
Proof.
  intros w HP. unfold ubsan_halts.Z.InflateArms.arm_CHECK, ubsan_halts.ZlibSpec.zmodel.InflateArms.arm_CHECK.
  apply (pt_bind trIS); [apply amr_at; apply AMR_gs; lf|].
  intros s w1 E. unfold ubsan_halts.Z.InflateState.gs in E. injection E as Es Ew. subst s w1. cbv beta.
  apply (pt_bind idb).
  2:{ intros ok w2 _. apply amr_at. amr. }
  rewrite tr_is_wrap. destruct (negb (ubsan_halts.Z.InflateState.is_wrap (ubsan_halts.Z.InflateState.w_s w) =? 0)); [|
    apply amr_at; apply AMR_ret; reflexivity].
  apply (pt_bind idu); [apply amr_at; apply tr_NEEDBITS|].
  intros u w2 E2. pose proof (needbits_keep 8 32 w u w2 E2) as (Ks & Kc & Kp & Ko & Kl). clear E2 u.
  apply (pt_bind trIR); [apply amr_at; apply AMR_gr; lf|].
  intros r2 w3 E3. unfold ubsan_halts.Z.InflateState.gr in E3. injection E3 as Er Ew. subst r2 w3. cbv beta zeta.
  apply (pt_bind idu); [apply amr_at; apply AMR_ur; lf|].
  intros u3 w4 E4. unfold ubsan_halts.Z.InflateState.ur in E4. injection E4 as Eu Ew. subst w4. clear Eu u3.
  apply (pt_bind idu); [apply amr_at; apply AMR_uc; lf|].
  intros u4 w5 E5. unfold ubsan_halts.Z.InflateState.uc in E5. injection E5 as Eu Ew. subst w5. clear Eu u4.
  apply (pt_bind idu); [apply amr_at; apply AMR_us; lf|].
  intros u5 w6 E6. unfold ubsan_halts.Z.InflateState.us in E6. injection E6 as Eu Ew. subst w6. clear Eu u5.
  apply (pt_bind trIS); [apply amr_at; apply AMR_gs; lf|].
  intros s6 w7 E7. unfold ubsan_halts.Z.InflateState.gs in E7. injection E7 as Es Ew. subst s6 w7. cbv beta.
  apply (pt_bind idu).
  2:{ intros u w8 _. apply amr_at. amr. }
  autorewrite with tr.
  destruct (negb (Z.land _ 4 =? 0) && negb (_ =? 0)); [| apply amr_at; apply AMR_ret; reflexivity].
  apply (pt_bind (fun l : list Z => l)).
  { cbn [trAR]. autorewrite with tr. reflexivity. }
  intros bytes w9 E9. injection E9 as Eb Ew. subst bytes w9. cbv beta.
  lazymatch goal with |- context [ubsan_halts.Z.InflateArms.UPDATE_CHECK_bytes ?S0 ?ck0 ?bs0] =>
    lazymatch goal with |- context [ubsan_halts.ZlibSpec.zmodel.InflateArms.UPDATE_CHECK_bytes ?S ?ck ?bs] =>
      replace (ubsan_halts.ZlibSpec.zmodel.InflateArms.UPDATE_CHECK_bytes S ck bs) with
        (ubsan_halts.ZlibSpec.zmodel.InflateArms.UPDATE_CHECK_bytes (trIS S0) ck0 bs0) by reflexivity;
      rewrite (tr_UPDATE S0 ck0 bs0) end end.
  { apply amr_at. apply tr_set_adler_check. }
  cbn [ubsan_halts.Z.InflateState.wset_s ubsan_halts.Z.InflateState.wset_c ubsan_halts.Z.InflateState.wset_r
    ubsan_halts.Z.InflateState.w_s ubsan_halts.Z.InflateState.w_c ubsan_halts.Z.InflateState.w_r
    ubsan_halts.Z.InflateState.iset_total ubsan_halts.Z.InflateState.is_flags ubsan_halts.Z.InflateState.is_check
    ubsan_halts.Z.InflateState.icset_total_out
       ubsan_halts.Z.InflateState.ic_outbuf ubsan_halts.Z.InflateState.irset_out ubsan_halts.Z.InflateState.ir_put].
  rewrite Ks, Kc, Kp, Ko, Kl.
  exact HP.
Qed.
