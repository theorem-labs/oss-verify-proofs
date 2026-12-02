(* U twin of              (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.ZHistHD — layer 2: the gzip header arms, where call k has written nothing (pc-inflate,           ; Z1's S2)

    In a header mode no output exists yet, so [b = 0] ([B0]): the two checks agree, and the header arms may update
    check, flags and the adler field on both runs alike. The header reads input bytes (CRC of the header, the NAME /
    COMMENT scan) at the shifted index; [scan_shift] and the bounded slice shift carry them. DICTID / DICT are not
    covered (layer 1 excludes them too: a gzip-only stream never reaches them). *)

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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsI.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHist.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistC.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistHC.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistCK.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope am_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition B0 : Z -> Z -> iw -> Prop := fun _ b _ => b = 0.

Lemma B0_of_T3 : forall {A} (m : AM A), LockH T3 m -> LockH B0 m.
Proof. intros A m H. apply (LockH_weak T3 B0 m); [intros; exact I | exact H]. Qed.

Lemma LockH_bind2 : forall {A B} (P P' : Z -> Z -> iw -> Prop) (m : AM A) (f : A -> AM B), LockH P m ->
  (forall a b y x y1, P a b y -> m y = ARun x y1 -> P' a b y1) ->
  (forall x, LockH P' (f x)) -> LockH P (abind m f).
Proof.
  intros A B P P' m f Hm HP Hf a b y u R Py. unfold abind. destruct (Hm a b y u R Py) as (R1 & R2 & R3).
  split; [|split].
  - intros x2 y2 E. destruct (m y) as [x y1 | y1 | rc y1] eqn:Em; try discriminate E.
    destruct (R1 x y1 eq_refl) as (u1 & Eu & Q1). rewrite Eu.
    exact (proj1 (Hf x a b y1 u1 Q1 (HP a b y x y1 Py Em)) x2 y2 E).
  - intros rc y2 E. destruct (m y) as [x y1 | y1 | rc1 y1] eqn:Em; try discriminate E.
    + destruct (R1 x y1 eq_refl) as (u1 & Eu & Q1). rewrite Eu.
      exact (proj1 (proj2 (Hf x a b y1 u1 Q1 (HP a b y x y1 Py Em))) rc y2 E).
    + injection E as -> ->. destruct (R2 rc y2 eq_refl) as (u1 & Eu & Q1). rewrite Eu. exists u1. auto.
  - intros y2 E. destruct (m y) as [x y1 | y1 | rc1 y1] eqn:Em; try discriminate E.
    + destruct (R1 x y1 eq_refl) as (u1 & Eu & Q1). rewrite Eu.
      exact (proj2 (proj2 (Hf x a b y1 u1 Q1 (HP a b y x y1 Py Em))) y2 E).
    + injection E as ->. destruct (R3 y2 eq_refl) as (u1 & Eu & Q1). rewrite Eu. exists u1. auto.
Qed.

Lemma LockH_bind0 : forall {A B} (m : AM A) (f : A -> AM B), LockH B0 m -> (forall x, LockH B0 (f x)) ->
  LockH B0 (abind m f).
Proof. intros A B m f H1 H2. apply LockH_bind; [exact H1 | intros a b y x y1 Hb _; exact Hb | exact H2]. Qed.

Lemma LockH_preH : forall {A} (P : Z -> Z -> iw -> Prop) (m : AM A) (Q : Prop),
  (forall a b y u, RelH a b y u -> P a b y -> Q) -> (Q -> LockH P m) -> LockH P m.
Proof. intros A P m Q H1 H2 a b y u R Py. exact (H2 (H1 a b y u R Py) a b y u R Py). Qed.

Lemma rck0 : forall a y u, RelH a 0 y u -> is_check (w_s y) = is_check (w_s u).
Proof. intros a y u R. rewrite (rh_check _ _ _ _ R). change (negb (0 =? 0)) with false. rewrite andb_false_r. reflexivity. Qed.

Lemma LockH_gs_dep0P : forall {B} (P : Z -> Z -> iw -> Prop) (k : inflate_state -> AM B),
  (forall a b y, P a b y -> b = 0) ->
  (forall s T, is_check T = is_check s -> k (patch s T) = k s) ->
  (forall s, LockH (fun a b y => P a b y /\ w_s y = patch s (w_s y)) (k s)) -> LockH P (abind (gs (fun s => s)) k).
Proof.
  intros B P k HB Hk Hks a b y u R Py. pose proof (HB a b y Py) as Hb. subst b. unfold abind, gs. cbv beta iota.
  rewrite (rh_s _ _ _ _ R), (Hk (w_s u) (w_s y) (rck0 _ _ _ R)).
  exact (Hks (w_s u) a 0 y u R (conj Py (rh_s _ _ _ _ R))).
Qed.

Lemma LockH_gs_dep0 : forall {B} (k : inflate_state -> AM B), (forall s T, is_check T = is_check s -> k (patch s T) = k s) ->
  (forall s, LockH B0 (k s)) -> LockH B0 (abind (gs (fun s => s)) k).
Proof.
  intros B k Hk Hks. apply LockH_gs_dep0P; [intros a b y H; exact H | exact Hk |].
  intros s. apply (LockH_weak B0); [intros a b y (H & _); exact H | apply Hks].
Qed.

Lemma LockH_gr_have : forall {B} (P : Z -> Z -> iw -> Prop) (k : iregs -> AM B),
  (forall r r', ir_have r' = ir_have r -> k r' = k r) ->
  (forall r, LockH (fun a b y => P a b y /\ ir_have (w_r y) = ir_have r /\ 0 <= ir_have r) (k r)) ->
  LockH P (abind (gr (fun r => r)) k).
Proof.
  intros B P k Hk Hks a b y u R Py. unfold abind, gr. cbv beta iota.
  rewrite (Hk (w_r y) (w_r u) (eq_sym (rh_have _ _ _ _ R))).
  destruct (rh_nh _ _ _ _ R) as (_ & Hh & _).
  exact (Hks (w_r y) a b y u R (conj Py (conj eq_refl (proj1 Hh)))).
Qed.

(** ** State updates that may touch check and flags *)

Definition UsOk0 (f : inflate_state -> inflate_state) : Prop :=
  (forall s T, f (patch s T) = patch (f s) (f (patch s T)))
  /\ (forall s, is_window (f s) = is_window s /\ is_wsize (f s) = is_wsize s /\ is_whave (f s) = is_whave s
              /\ is_wnext (f s) = is_wnext s /\ is_total (f s) = is_total s)
  /\ (forall s T, is_check T = is_check s -> is_check (f (patch s T)) = is_check (f s)).

Lemma LockH_us0 : forall f, UsOk0 f -> LockH B0 (us f).
Proof.
  intros f (H1 & H2 & H3) a b y u R Py. unfold B0 in Py. subst b. unfold us. split; [|split].
  2: { intros rc y1 E. discriminate E. }
  2: { intros y1 E. discriminate E. }
  intros x y1 E. injection E as <- <-. eexists. split; [reflexivity|].
  pose proof (rck0 _ _ _ R) as Ck.
  destruct (H2 (w_s y)) as (Y1 & Y2 & Y3 & Y4 & Y6).
  destruct (H2 (w_s u)) as (U1 & U2 & U3 & U4 & U6).
  destruct R as [Rs Rnx Rhv Rpt Rlf Rhd Rbt Rin Rou Rrt Rip Rob Rol Rms Rwh Rwi Rck Rtt Rto Ra Rb Rnh].
  constructor; cbn [w_s w_c w_r wset_s]; try assumption.
  - rewrite Rs. apply H1.
  - rewrite Y2, Y3, U3. exact Rwh.
  - intros d Hd. rewrite Y3 in Hd. rewrite (winbyte_ext (w_s y) (f (w_s y)) d Y1 Y2 Y4). rewrite Rwi by exact Hd.
    unfold hbyte. cbn [w_c w_s wset_s]. rewrite (winbyte_ext (w_s u) (f (w_s u)) (d - 0) U1 U2 U4). reflexivity.
  - change (negb (0 =? 0)) with false. rewrite andb_false_r. rewrite Rs. apply H3. exact Ck.
  - rewrite Y6, U6. exact Rtt.
Qed.

Lemma pt_check' : forall s T, is_check (patch s T) = is_check T. Proof. reflexivity. Qed.
Lemma ifl_check : forall s v, is_check (iset_flags s v) = is_check s. Proof. reflexivity. Qed.

Lemma usok0_crc : forall bytes, UsOk0 (fun s => iset_check s (icrc32_upd (is_check s) bytes)).
Proof.
  intros bytes. split; [| split].
  - intros s T. destruct s, T. reflexivity.
  - intros s. destruct s. repeat split.
  - intros s T E. cbv beta. rewrite !ic_check_set, pt_check', E. reflexivity.
Qed.

Lemma usok0_check_const : forall v, UsOk0 (fun s => iset_check s v).
Proof.
  intros v. split; [| split].
  - intros s T. destruct s, T. reflexivity.
  - intros s. destruct s. repeat split.
  - intros s T E. reflexivity.
Qed.

Lemma usok0_flags : forall v, UsOk0 (fun s => iset_flags s v).
Proof.
  intros v. split; [| split].
  - intros s T. destruct s, T. reflexivity.
  - intros s. destruct s. repeat split.
  - intros s T E. cbv beta. rewrite !ifl_check, pt_check', E. reflexivity.
Qed.

Lemma LockH_uc_adler : forall v, LockH T3 (uc (fun c => icset_adler c v)).
Proof.
  intros v a b y u R _. unfold uc. split; [|split].
  2: { intros rc y1 E. discriminate E. }
  2: { intros y1 E. discriminate E. }
  intros x y1 E. injection E as <- <-. eexists. split; [reflexivity|].
  destruct R as [Rs Rnx Rhv Rpt Rlf Rhd Rbt Rin Rou Rrt Rip Rob Rol Rms Rwh Rwi Rck Rtt Rto Ra Rb Rnh].
  constructor; cbn [w_s w_c w_r wset_c ic_input ic_outbuf ic_msg ic_total_out icset_adler]; try assumption; reflexivity.
Qed.

Lemma LockH_set_adler_check0 : forall v, LockH B0 (set_adler_check v).
Proof.
  intros v. unfold set_adler_check. apply LockH_bind0; [apply LockH_us0, usok0_check_const | intros _].
  apply B0_of_T3, LockH_uc_adler.
Qed.

Lemma LockH_CRC2_0 : forall w, LockH B0 (CRC2 w).
Proof. intros w. unfold CRC2. apply LockH_us0, usok0_crc. Qed.
Lemma LockH_CRC4_0 : forall w, LockH B0 (CRC4 w).
Proof. intros w. unfold CRC4. apply LockH_us0, usok0_crc. Qed.

End RtBudS.
Ltac gsd0_side := let s := fresh "s" in let T := fresh "T" in let E := fresh "E" in
  intros s T E; cbv beta; rewrite ?pt_check', ?E; reflexivity.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

End RtBudS.
Ltac lockh0_step :=
  match goal with
  | |- LockH B0 (NEEDBITS _) => apply B0_of_T3, LockH_NEEDBITS
  | |- LockH B0 (BITS _) => apply B0_of_T3, LockH_BITS
  | |- LockH B0 (DROPBITS _) => apply B0_of_T3, LockH_DROPBITS
  | |- LockH B0 INITBITS => apply B0_of_T3, LockH_INITBITS
  | |- LockH B0 HOLD => apply B0_of_T3, LockH_HOLD
  | |- LockH B0 (set_mode _) => apply B0_of_T3, LockH_set_mode
  | |- LockH B0 (go_bad _) => apply B0_of_T3, LockH_go_bad
  | |- LockH B0 (ur (fun r => irset_ret r _)) => apply B0_of_T3, LockH_set_ret
  | |- LockH B0 (aret _) => apply LockH_ret
  | |- LockH B0 aleave => apply LockH_leave
  | |- LockH B0 (areturn _) => apply LockH_return
  | |- LockH B0 (set_adler_check _) => apply LockH_set_adler_check0
  | |- LockH B0 (CRC2 _) => apply LockH_CRC2_0
  | |- LockH B0 (CRC4 _) => apply LockH_CRC4_0
  | |- LockH B0 (abind (gs (fun s => s)) _) => apply LockH_gs_dep0; [gsd0_side | intros ?]
  | |- LockH B0 (us _) =>
      first [ apply LockH_us0, usok0_crc | apply LockH_us0, usok0_check_const | apply LockH_us0, usok0_flags
            | (apply B0_of_T3; apply LockH_us; usok_tac) ]
  | |- LockH B0 (if _ then _ else _) => apply LockH_if
  | |- LockH B0 (match ?x with pair _ _ => _ end) => destruct x
  | |- LockH B0 (abind _ _) => apply LockH_bind0; [| intros ?]
  | |- LockH B0 (aux _ _) => unfold aux
  | |- LockH B0 (let _ := _ in _) => cbv zeta
  end.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Ltac lockh0 := repeat lockh0_step.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

(** ** HCRC *)

Lemma LockH_HCRC0 : LockH B0 arm_HCRC.
Proof. unfold arm_HCRC. lockh0. Qed.

(** ** Reading the input at the shifted index *)

Lemma slice_nat_shift_rng : forall {A} (a b : parr A) d n p,
  (forall i, p <= i < p + Z.of_nat n -> arr_get a i = arr_get b (i + d)) ->
  arr_slice_nat a p n = arr_slice_nat b (p + d) n.
Proof.
  intros A a b d n. induction n as [|n IH]; intros p H; cbn [arr_slice_nat]; [reflexivity|].
  rewrite (H p) by lia. rewrite (IH (p + 1)); [| intros i Hi; apply H; lia].
  replace (p + 1 + d) with (p + d + 1) by lia. reflexivity.
Qed.

Lemma slice_shift_rng : forall {A} (a b : parr A) d p n, 0 <= n ->
  (forall i, p <= i < p + n -> arr_get a i = arr_get b (i + d)) -> arr_slice a p n = arr_slice b (p + d) n.
Proof. intros A a b d p n Hn H. unfold arr_slice. apply slice_nat_shift_rng. intros i Hi. apply H. lia. Qed.

Lemma scan_shift : forall in1 in2 n1 n2 h, 0 <= h < rt_bud ->
  (forall c, 0 <= c < h -> arr_get in1 (n1 + c) = arr_get in2 (n2 + c)) ->
  scan_zero in1 n1 h = scan_zero in2 n2 h.
Proof.
  intros in1 in2 n1 n2 h Hh H. rewrite !scan_zero_eq.
  assert (G : forall m k x, 0 <= k < h ->
             loopZ (Z.of_nat m) (scan_step in1 n1 h) (k, x) = loopZ (Z.of_nat m) (scan_step in2 n2 h) (k, x)).
  { induction m as [|m IH]; intros k x Hk.
    - rewrite !loopZ_le0 by lia. reflexivity.
    - rewrite !loopZ_step by lia.
      assert (Es : scan_step in1 n1 h (k, x) = scan_step in2 n2 h (k, x)).
      { unfold scan_step. rewrite H by lia. reflexivity. }
      rewrite Es.
      destruct (scan_step in2 n2 h (k, x)) as [c [k' x']] eqn:ES.
      destruct c; [| reflexivity].
      unfold scan_step in ES. injection ES as Ec Ek _.
      apply andb_true_iff in Ec. destruct Ec as (_ & Ec). apply Z.ltb_lt in Ec. rewrite Ek in Ec.
      pose proof (wrap32_range (k + 1)) as W.
      replace (Z.of_nat (S m) - 1) with (Z.of_nat m) by lia.
      apply IH. rewrite <- Ek. lia. }
  destruct (Z.eq_dec h 0) as [H0|H0].
  - rewrite !loopZ_le0 by lia. reflexivity.
  - pose proof (G (Z.to_nat h) 0 0 ltac:(lia)) as G0. rewrite Z2Nat.id in G0 by lia. exact G0.
Qed.

Lemma patch_c_gen : forall su sy c1 c2, iset_check (patch su sy) c1 = patch (iset_check su c2) (iset_check sy c1).
Proof. intros su sy c1 c2. destruct su, sy. reflexivity. Qed.

Lemma LockH_crc_input0 : forall copy, LockH (fun a b y => b = 0 /\ 0 <= copy <= ir_have (w_r y)) (crc_input copy).
Proof.
  intros copy a b y u R (Hb & Hc). subst b. pose proof (rck0 _ _ _ R) as Ck. unfold crc_input. split; [|split].
  2: { intros rc y1 E. discriminate E. }
  2: { intros y1 E. discriminate E. }
  intros x y1 E. injection E as <- <-. eexists. split; [reflexivity|].
  assert (Bs : arr_slice (ic_input (w_c y)) (ir_next (w_r y)) copy
               = arr_slice (ic_input (w_c u)) (ir_next (w_r u)) copy).
  { rewrite (slice_shift_rng _ _ a) by (try lia; intros i Hi; apply (rh_input _ _ _ _ R);
                                         destruct (rh_nh _ _ _ _ R) as (N1 & _); lia).
    f_equal. rewrite (rh_next _ _ _ _ R). lia. }
  destruct R as [Rs Rnx Rhv Rpt Rlf Rhd Rbt Rin Rou Rrt Rip Rob Rol Rms Rwh Rwi Rck Rtt Rto Ra Rb Rnh].
  constructor; cbn [w_s w_c w_r wset_s]; try assumption.
  - rewrite Rs at 1. apply patch_c_gen.
  - change (negb (0 =? 0)) with false. rewrite andb_false_r, !ic_check_set, Ck, Bs. reflexivity.
Qed.

Lemma LockH_ur_adv : forall copy, LockH (fun a b y => 0 <= copy <= ir_have (w_r y))
  (ur (fun r => irset_next (irset_have r ((ir_have r - copy))) (ir_next r + copy))).
Proof.
  intros copy a b y u R Hc. unfold ur. split; [|split].
  2: { intros rc y1 E. discriminate E. }
  2: { intros y1 E. discriminate E. }
  intros x y1 E. injection E as <- <-. eexists. split; [reflexivity|].
  destruct R as [Rs Rnx Rhv Rpt Rlf Rhd Rbt Rin Rou Rrt Rip Rob Rol Rms Rwh Rwi Rck Rtt Rto Ra Rb Rnh].
  assert (W : (ir_have (w_r y) - copy) = ir_have (w_r y) - copy)
    by (try apply wrap32_id; destruct Rnh as (_ & N2 & _); lia).
  constructor; cbn [w_s w_c w_r wset_r ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret
                    irset_next irset_have]; try assumption.
  - lia.
  - rewrite Rhv. reflexivity.
  - intros i Hi. apply Rip. try rewrite W in Hi. lia.
  - destruct Rnh as (N1 & N2 & N3). split; [lia | split; [first [apply wrap32_range | lia] | exact N3]].
Qed.

Definition NREST (s : inflate_state) (copy len : Z) : AM bool :=
  (if hcrc_on s then crc_input copy else aret tt) ;;
  ur (fun r => irset_next (irset_have r ((ir_have r - copy))) (ir_next r + copy)) ;;
  if negb (len =? 0) then aret false else aret true.

Lemma LockH_NREST : forall s copy len, LockH (fun a b y => b = 0 /\ 0 <= copy <= ir_have (w_r y)) (NREST s copy len).
Proof.
  intros s copy len. unfold NREST.
  apply (LockH_bind2 _ (fun a b y => b = 0 /\ 0 <= copy <= ir_have (w_r y))).
  - apply LockH_if; [apply LockH_crc_input0 | apply LockH_ret].
  - intros a b y x y1 (Hb & Hc) E. destruct (hcrc_on s); [unfold crc_input in E | unfold aret in E];
      injection E as _ <-; split; [exact Hb | exact Hc | exact Hb | exact Hc].
  - intros _. apply (LockH_bind2 _ B0).
    + apply (LockH_weak (fun a b y => 0 <= copy <= ir_have (w_r y))); [intros a b y (Hb & Hc); exact Hc |].
      apply LockH_ur_adv.
    + intros a b y x y1 (Hb & Hc) E. exact Hb.
    + intros _. apply LockH_if; apply LockH_ret.
Qed.

Lemma name_like_run : forall flag w, name_like flag w =
  if negb (Z.land (is_flags (w_s w)) flag =? 0) then
    (if ir_have (w_r w) =? 0 then ARun false w
     else let '(copy, len) := scan_zero (ic_input (w_c w)) (ir_next (w_r w)) (ir_have (w_r w)) in
          NREST (w_s w) copy len w)
  else ARun true w.
Proof.
  intros flag w. cbv [name_like abind gs gr aget aret].
  destruct (negb _); [| reflexivity]. destruct (_ =? 0); [reflexivity |].
  destruct (scan_zero _ _ _). reflexivity.
Qed.

Lemma NREST_hc : forall s s' c l, hcrc_on s = hcrc_on s' -> NREST s c l = NREST s' c l.
Proof. intros s s' c l E. unfold NREST. rewrite E. reflexivity. Qed.

Lemma LockH_name_like : forall flag, LockH B0 (name_like flag).
Proof.
  intros flag a b y u R Hb. unfold B0 in Hb. subst b.
  rewrite !name_like_run.
  assert (Fl : is_flags (w_s y) = is_flags (w_s u)) by (rewrite (rh_s _ _ _ _ R); reflexivity).
  assert (Hc : hcrc_on (w_s y) = hcrc_on (w_s u)) by (rewrite (rh_s _ _ _ _ R); reflexivity).
  rewrite Fl, (rh_have _ _ _ _ R).
  destruct (negb (Z.land (is_flags (w_s u)) flag =? 0)).
  2: { split; [| split]; [intros x y1 E; injection E as <- <-; exists u; split; [reflexivity | exact R]
                         | intros rc y1 E; discriminate E | intros y1 E; discriminate E]. }
  destruct (Z.eqb_spec (ir_have (w_r u)) 0) as [H0|H0].
  { split; [| split]; [intros x y1 E; injection E as <- <-; exists u; split; [reflexivity | exact R]
                      | intros rc y1 E; discriminate E | intros y1 E; discriminate E]. }
  destruct (rh_nh _ _ _ _ R) as (N1 & N2 & _). rewrite (rh_have _ _ _ _ R) in N2.
  rewrite (scan_shift (ic_input (w_c y)) (ic_input (w_c u)) (ir_next (w_r y)) (ir_next (w_r u)) (ir_have (w_r u))).
  2: { exact N2. }
  2: { intros c Hc'. rewrite (rh_input _ _ _ _ R) by (rewrite (rh_have _ _ _ _ R); lia). f_equal.
       rewrite (rh_next _ _ _ _ R). lia. }
  pose proof (scan_facts (ic_input (w_c u)) (ir_next (w_r u)) (ir_have (w_r u)) ltac:(lia)) as SF. cbv zeta in SF.
  destruct (scan_zero (ic_input (w_c u)) (ir_next (w_r u)) (ir_have (w_r u))) as [copy len] eqn:ES.
  cbn [fst snd] in SF. destruct SF as (C1 & _).
  cbv beta iota. rewrite (NREST_hc _ _ _ _ Hc).
  assert (Cc : 0 <= copy <= ir_have (w_r y)) by (rewrite (rh_have _ _ _ _ R); lia).
  destruct (LockH_NREST (w_s u) copy len a 0 y u R (conj eq_refl Cc)) as (M1 & M2 & M3).
  exact (conj M1 (conj M2 M3)).
Qed.

Lemma LockH_COMMENT0 : LockH B0 arm_COMMENT.
Proof.
  unfold arm_COMMENT. apply LockH_bind0; [apply LockH_name_like | intros ok].
  apply LockH_if; [| apply LockH_leave]. apply LockH_bind0; [lockh0 | intros _; apply LockH_HCRC0].
Qed.

Lemma LockH_NAME0 : LockH B0 arm_NAME.
Proof.
  unfold arm_NAME. apply LockH_bind0; [apply LockH_name_like | intros ok].
  apply LockH_if; [| apply LockH_leave]. apply LockH_bind0; [lockh0 | intros _].
  apply LockH_bind0; [lockh0 | intros _; apply LockH_COMMENT0].
Qed.

(** ** EXTRA: the length it copies is in range when FEXTRA is set *)

Definition PE (a b : Z) (y : iw) : Prop :=
  b = 0 /\ (Z.land (is_flags (w_s y)) 1024 <> 0 -> 0 <= is_length (w_s y)).

Lemma LockH_EXTRA0 : LockH PE arm_EXTRA.
Proof.
  unfold arm_EXTRA.
  apply LockH_gs_dep0P; [intros a b y (Hb & _); exact Hb | intros s T E; reflexivity | intros s].
  apply (LockH_bind2 _ B0).
  2: { intros a b y x y1 ((Hb & _) & _) _. exact Hb. }
  2: { intros ok. apply LockH_if; [| apply LockH_leave]. apply LockH_bind0; [lockh0 | intros _].
       apply LockH_bind0; [lockh0 | intros _; apply LockH_NAME0]. }
  destruct (Z.eqb_spec (Z.land (is_flags s) 1024) 0) as [F0|F0]; cbn [negb]; [apply LockH_ret|].
  apply (LockH_preH _ _ (0 <= is_length s)).
  { intros a b y u R ((_ & HL) & Hs). rewrite Hs in HL. exact (HL F0). }
  intros HL0.
  apply LockH_gr_have; [intros r r' E; cbv zeta; rewrite E; reflexivity | intros r].
  cbv zeta.
  apply (LockH_preH _ _ (0 <= ir_have r)); [intros a b y u R (_ & _ & H); exact H | intros Hr].
  set (copy := if ir_have r <? is_length s then ir_have r else is_length s).
  assert (Cr : 0 <= copy <= ir_have r) by (unfold copy; destruct (Z.ltb_spec (ir_have r) (is_length s)); lia).
  apply (LockH_bind2 _ B0).
  2: { intros a b y x y1 (((Hb & _) & _) & _) _. exact Hb. }
  2: { intros _. lockh0. }
  destruct (copy =? 0); cbn [negb]; [apply LockH_ret|].
  apply (LockH_bind2 _ (fun a b y => b = 0 /\ 0 <= copy <= ir_have (w_r y))).
  - apply LockH_if; [| apply LockH_ret].
    apply (LockH_weak (fun a b y => b = 0 /\ 0 <= copy <= ir_have (w_r y))); [| apply LockH_crc_input0].
    intros a b y (((Hb & _) & _) & Hh & _). split; [exact Hb | rewrite Hh; exact Cr].
  - intros a b y x y1 (((Hb & _) & _) & Hh & _) E. destruct (hcrc_on s); [unfold crc_input in E | unfold aret in E];
      injection E as _ <-; cbn [w_r wset_s]; (split; [exact Hb | rewrite Hh; exact Cr]).
  - intros _. apply (LockH_bind2 _ B0).
    + apply (LockH_weak (fun a b y => 0 <= copy <= ir_have (w_r y))); [intros a b y (Hb & Hc); exact Hc |].
      apply LockH_ur_adv.
    + intros a b y x y1 (Hb & Hc) E. exact Hb.
    + intros _. lockh0.
Qed.

Lemma bind_arun0 : forall {A B} (m : AM A) (f : A -> AM B) w c w',
  abind m f w = ARun c w' -> exists x w1, m w = ARun x w1 /\ f x w1 = ARun c w'.
Proof.
  intros A B m f w c w' E. unfold abind in E. destruct (m w) as [x w1 | w1 | rc w1]; try discriminate E.
  exists x, w1. split; [reflexivity | exact E].
Qed.

Lemma LockH_EXLEN0 : LockH B0 arm_EXLEN.
Proof.
  unfold arm_EXLEN.
  apply LockH_gs_dep0P; [intros a b y H; exact H | intros s T E; reflexivity | intros s].
  apply (LockH_bind2 _ PE).
  - apply (LockH_weak B0); [intros a b y (H & _); exact H | lockh0].
  - intros a b y x y1 (Hb & Hs) E. split; [exact Hb|].
    destruct (Z.eqb_spec (Z.land (is_flags s) 1024) 0) as [F0|F0]; cbn [negb] in E.
    + unfold aret in E. injection E as _ <-. intros F. exfalso. apply F. rewrite Hs. exact F0.
    + apply bind_arun0 in E. destruct E as (x1 & w1 & E1 & E). unfold NEEDBITS in E1.
      destruct (needbits_frame _ _ _ _ _ E1) as (S1 & _). clear E1.
      cbv [abind HOLD gr us] in E.
      destruct (hcrc_on s); cbv [CRC2 us aret INITBITS ur abind] in E; injection E as _ <-; intros _;
        exact (proj1 (wrap32_range _)).
  - intros _. apply (LockH_bind2 _ PE).
    + apply (LockH_weak T3); [intros; exact I | apply LockH_set_mode].
    + intros a b y x y1 (Hb & HL) E. unfold set_mode, us in E. injection E as _ <-. split; [exact Hb | exact HL].
    + intros _. apply LockH_EXTRA0.
Qed.

Lemma LockH_OS0 : LockH B0 arm_OS.
Proof. unfold arm_OS. lockh0. all: apply LockH_EXLEN0. Qed.

Lemma LockH_TIME0 : LockH B0 arm_TIME.
Proof. unfold arm_TIME. lockh0. all: apply LockH_OS0. Qed.

Lemma LockH_FLAGS0 : LockH B0 arm_FLAGS.
Proof. unfold arm_FLAGS. lockh0. all: apply LockH_TIME0. Qed.

Lemma LockH_HEAD0 : forall iv, LockH B0 (arm_HEAD iv).
Proof. intros iv. unfold arm_HEAD. lockh0. Qed.

End RtBudS.
