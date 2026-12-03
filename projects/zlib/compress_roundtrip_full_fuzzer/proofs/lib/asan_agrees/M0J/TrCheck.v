(* unit-d           , M0 inflate / route (A) phase (b): CHECK, the one arm whose two texts are not the same
   function. spec/zmodel's iadler32_upd is the C's adler32_z, Z/'s reduces first; they agree on a canonical check
   and bytes (spec/zmodel InflAdlerExact.iadler32_upd_canon). So CHECK commutes at every state where the check is
   crc (flags <> 0) or canonical with byte output [chk_ok]; the invariant that gives chk_ok at CHECK is separate. *)

From Stdlib Require Import ZArith List Bool Lia.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.Tr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.TrAM
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.TrCk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.TrLoop
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.TrArms0 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.TrArms1
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.TrArmsB OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.TrArmsC
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.TrArmsD.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.AdlerModel OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflAdlerExact.
Module SAd := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.AdlerModel.
(* kitfix4 alias stage: Module SIx := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflAdlerExact expanded *)
Open Scope Z_scope.
Local Opaque ZS.icrc32_upd SS.icrc32_upd ZC.crc32_model SC.crc32_model.

Local Notation idu := (fun x : unit => x).
Local Notation idb := (fun x : bool => x).

Lemma tr_iadler : forall a bs, SAd.adler_canon a -> Forall (fun x => 0 <= x < 256) bs ->
  SS.iadler32_upd a bs = ZS.iadler32_upd a bs.
Proof.
  intros a bs Ha Hb. rewrite (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflAdlerExact.iadler32_upd_canon a bs Ha Hb). unfold ZS.iadler32_upd. symmetry.
  apply tr_adler32_model.
Qed.

Lemma tr_UPDATE : forall s ck bs,
  (ZS.is_flags s <> 0 \/ (SAd.adler_canon ck /\ Forall (fun x => 0 <= x < 256) bs)) ->
  SA.UPDATE_CHECK_bytes (trIS s) ck bs = ZA.UPDATE_CHECK_bytes s ck bs.
Proof.
  intros s ck bs H. unfold SA.UPDATE_CHECK_bytes, ZA.UPDATE_CHECK_bytes. rewrite tr_is_flags.
  destruct (Z.eqb_spec (ZS.is_flags s) 0) as [E|E]; cbn [negb].
  - destruct H as [H|[Hc Hb]]; [contradiction|]. apply tr_iadler; assumption.
  - symmetry. apply tr_icrc32_upd.
Qed.

(** pointwise tools: a bind at one state, keeping what the first step did *)
Lemma amr_at : forall {A A'} (f : A -> A') (m : ZS.AM A) (m' : SS.AM A') w, AMR f m m' -> trAR f (m w) = m' (trW w).
Proof. intros A A' f m m' w H. exact (H w). Qed.

Lemma pt_bind : forall {A A' B B'} (f : A -> A') (g : B -> B') (m : ZS.AM A) (m' : SS.AM A') k k' w,
  trAR f (m w) = m' (trW w) ->
  (forall a w1, m w = ZS.ARun a w1 -> trAR g (k a w1) = k' (f a) (trW w1)) ->
  trAR g (ZS.abind m k w) = SS.abind m' k' (trW w).
Proof.
  intros A A' B B' f g m m' k k' w H K. unfold ZS.abind, SS.abind. rewrite <- H.
  destruct (m w) as [a w1|w1|rc w1] eqn:E; cbn [trAR]; [exact (K a w1 eq_refl)| reflexivity| reflexivity].
Qed.

(** what NEEDBITS leaves alone *)
Definition keepw (w w' : ZS.iw) : Prop :=
  ZS.w_s w' = ZS.w_s w /\ ZS.w_c w' = ZS.w_c w /\ ZS.ir_put (ZS.w_r w') = ZS.ir_put (ZS.w_r w)
  /\ ZS.ir_out (ZS.w_r w') = ZS.ir_out (ZS.w_r w) /\ ZS.ir_left (ZS.w_r w') = ZS.ir_left (ZS.w_r w).

Lemma keepw_refl : forall w, keepw w w.
Proof. intros w. unfold keepw. repeat split; reflexivity. Qed.

Lemma pull_keep : forall w a w', ZA.PULLBYTE w = ZS.ARun a w' -> keepw w w'.
Proof.
  intros [s c r] a w' H. unfold ZA.PULLBYTE in H. cbn [ZS.w_r ZS.w_c ZS.w_s] in H.
  destruct (ZS.ir_have r =? 0); [discriminate H|]. injection H as Ha Hw. subst w'.
  unfold keepw. cbn. repeat split; reflexivity.
Qed.

Lemma needbits_keep : forall k n w a w', ZA.NEEDBITS_k k n w = ZS.ARun a w' -> keepw w w'.
Proof.
  induction k as [|k IH]; intros n w a w' H; cbn [ZA.NEEDBITS_k] in H.
  - unfold ZS.aret in H. injection H as Ha Hw. subst w'. apply keepw_refl.
  - unfold ZS.abind, ZS.gr in H. cbv beta iota in H.
    destruct (ZS.ir_bits (ZS.w_r w) <? n).
    + unfold ZS.abind in H. destruct (ZA.PULLBYTE w) as [u w1|w1|rc w1] eqn:E; try discriminate H.
      pose proof (pull_keep w u w1 E) as (A1 & B1 & C1 & D1 & E1). pose proof (IH n w1 a w' H) as (A2 & B2 & C2 & D2 & E2).
      unfold keepw. rewrite A2, B2, C2, D2, E2. auto.
    + unfold ZS.aret in H. injection H as Ha Hw. subst w'. apply keepw_refl.
Qed.

(** the bytes CHECK feeds the check, and the condition under which the two updates agree *)
Definition chk_slice (w : ZS.iw) : list Z :=
  let r := ZS.w_r w in let out := ZI.wrap32 (ZS.ir_out r - ZS.ir_left r) in
  ZI.arr_slice (ZS.ic_outbuf (ZS.w_c w)) (ZS.ir_put r - out) out.
Definition chk_ok (w : ZS.iw) : Prop :=
  ZS.is_flags (ZS.w_s w) <> 0
  \/ (SAd.adler_canon (ZS.is_check (ZS.w_s w)) /\ Forall (fun x => 0 <= x < 256) (chk_slice w)).

Lemma tr_arm_CHECK_c : forall w, chk_ok w -> trAR idu (ZA.arm_CHECK w) = SA.arm_CHECK (trW w).
Proof.
  intros w HP. unfold ZA.arm_CHECK, SA.arm_CHECK.
  apply (pt_bind trIS); [apply amr_at; apply AMR_gs; lf|].
  intros s w1 E. unfold ZS.gs in E. injection E as Es Ew. subst s w1. cbv beta.
  apply (pt_bind idb).
  2:{ intros ok w2 _. apply amr_at. amr. }
  rewrite tr_is_wrap. destruct (negb (ZS.is_wrap (ZS.w_s w) =? 0)); [| apply amr_at; apply AMR_ret; reflexivity].
  apply (pt_bind idu); [apply amr_at; apply tr_NEEDBITS|].
  intros u w2 E2. pose proof (needbits_keep 8 32 w u w2 E2) as (Ks & Kc & Kp & Ko & Kl). clear E2 u.
  apply (pt_bind trIR); [apply amr_at; apply AMR_gr; lf|].
  intros r2 w3 E3. unfold ZS.gr in E3. injection E3 as Er Ew. subst r2 w3. cbv beta zeta.
  apply (pt_bind idu); [apply amr_at; apply AMR_ur; lf|].
  intros u3 w4 E4. unfold ZS.ur in E4. injection E4 as Eu Ew. subst w4. clear Eu u3.
  apply (pt_bind idu); [apply amr_at; apply AMR_uc; lf|].
  intros u4 w5 E5. unfold ZS.uc in E5. injection E5 as Eu Ew. subst w5. clear Eu u4.
  apply (pt_bind idu); [apply amr_at; apply AMR_us; lf|].
  intros u5 w6 E6. unfold ZS.us in E6. injection E6 as Eu Ew. subst w6. clear Eu u5.
  apply (pt_bind trIS); [apply amr_at; apply AMR_gs; lf|].
  intros s6 w7 E7. unfold ZS.gs in E7. injection E7 as Es Ew. subst s6 w7. cbv beta.
  apply (pt_bind idu).
  2:{ intros u w8 _. apply amr_at. amr. }
  autorewrite with tr.
  destruct (negb (Z.land _ 4 =? 0) && negb (_ =? 0)); [| apply amr_at; apply AMR_ret; reflexivity].
  apply (pt_bind (fun l : list Z => l)).
  { cbn [trAR]. autorewrite with tr. reflexivity. }
  intros bytes w9 E9. injection E9 as Eb Ew. subst bytes w9. cbv beta.
  lazymatch goal with |- context [ZA.UPDATE_CHECK_bytes ?S0 ?ck0 ?bs0] =>
    lazymatch goal with |- context [SA.UPDATE_CHECK_bytes ?S ?ck ?bs] =>
      replace (SA.UPDATE_CHECK_bytes S ck bs) with (SA.UPDATE_CHECK_bytes (trIS S0) ck0 bs0) by reflexivity;
      rewrite (tr_UPDATE S0 ck0 bs0) end end.
  { apply amr_at. apply tr_set_adler_check. }
  cbn [ZS.wset_s ZS.wset_c ZS.wset_r ZS.w_s ZS.w_c ZS.w_r ZS.iset_total ZS.is_flags ZS.is_check ZS.icset_total_out
       ZS.ic_outbuf ZS.irset_out ZS.ir_put].
  rewrite Ks, Kc, Kp, Ko, Kl.
  exact HP.
Qed.
