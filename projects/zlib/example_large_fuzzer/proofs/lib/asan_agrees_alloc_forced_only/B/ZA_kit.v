(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.B Require Import Layout RT_iface.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Record art_xfacts (RT : rt_sig) : Prop := mkAXF {
  xf_live_pos : forall Σ m p n, ART RT Σ m -> In (p, n) (rt_live RT Σ) -> 0 < n;
  xf_live_nodup : forall Σ m l1 p n l2, ART RT Σ m -> rt_live RT Σ = l1 ++ (p, n) :: l2 -> ~ In p (map fst (l1 ++ l2));
  xf_live_hi : forall Σ m p n, ART RT Σ m -> In (p, n) (rt_live RT Σ) -> p + n <= K_LOW_SHADOW_lo \/ K_HIGH_SHADOW_hi <= p
}.

Lemma live_remove_cons : forall p e l, live_remove p (e :: l) = if fst e =? p then live_remove p l else e :: live_remove p l.
Proof. intros p e l. unfold live_remove. cbn. destruct (fst e =? p); cbn; reflexivity. Qed.

Lemma live_remove_id : forall p l, ~ In p (map fst l) -> live_remove p l = l.
Proof.
  induction l as [|[q k] l IH]; intros H; [reflexivity|]. rewrite live_remove_cons. cbn [fst] in *.
  destruct (Z.eqb_spec q p) as [E|E]; [exfalso; apply H; left; exact E|]. rewrite IH; [reflexivity|]. intros Hin. apply H. right. exact Hin.
Qed.

Lemma live_remove_mid : forall p n l1 l2, ~ In p (map fst (l1 ++ l2)) -> live_remove p (l1 ++ (p, n) :: l2) = l1 ++ l2.
Proof.
  intros p n l1 l2 H. induction l1 as [|[q k] l1 IH].
  - cbn [app] in *. rewrite live_remove_cons. cbn [fst]. rewrite Z.eqb_refl. apply live_remove_id. exact H.
  - cbn [app map fst] in *. rewrite live_remove_cons. cbn [fst]. destruct (Z.eqb_spec q p) as [E|E]; [exfalso; apply H; left; exact E|].
    rewrite IH; [reflexivity|]. intros Hin. apply H. right. exact Hin.
Qed.
Lemma live_remove_hd : forall p n l, ~ In p (map fst l) -> live_remove p ((p, n) :: l) = l.
Proof. intros p n l H. exact (live_remove_mid p n [] l H). Qed.

Lemma in_live_app_l : forall l1 l2 a, in_live l1 a -> in_live (l1 ++ l2) a.
Proof. intros l1 l2 a (p & n & H & R). exists p, n. split; [apply in_or_app; left; exact H | exact R]. Qed.

Lemma in_live_app_r : forall l1 l2 a, in_live l2 a -> in_live (l1 ++ l2) a.
Proof. intros l1 l2 a (p & n & H & R). exists p, n. split; [apply in_or_app; right; exact H | exact R]. Qed.

Lemma in_live_of : forall p n l a, In (p, n) l -> p <= a < p + n -> in_live l a.
Proof. intros p n l a Hin H. exists p, n. exact (conj Hin H). Qed.

Lemma outside_dec : forall (W : list ivl) x, outside W x \/ exists lo hi, In (lo, hi) W /\ lo <= x < hi.
Proof.
  induction W as [|[lo hi] W IH]; intros x; [left; exact I|]. cbn [outside].
  destruct (Z.le_gt_cases lo x); [destruct (Z.lt_ge_cases x hi)|].
  - right. exists lo, hi. split; [left; reflexivity| lia].
  - destruct (IH x) as [O|(lo' & hi' & Hin & R)]; [left; split; [lia| exact O]| right; exists lo', hi'; split; [right; exact Hin| exact R]].
  - destruct (IH x) as [O|(lo' & hi' & Hin & R)]; [left; split; [lia| exact O]| right; exists lo', hi'; split; [right; exact Hin| exact R]].
Qed.

Definition wclient (W : list ivl) (live : list (Z * Z)) (frames : list (Z * nat)) (sp : Z) : Prop :=
  forall lo hi x, In (lo, hi) W -> lo <= x < hi -> aclient live frames sp x.

Lemma wclient_cons : forall lo hi W live frames sp,
  (forall x, lo <= x < hi -> aclient live frames sp x) -> wclient W live frames sp -> wclient ((lo, hi) :: W) live frames sp.
Proof.
  intros lo hi W live frames sp H HW lo' hi' x [E|Hin] Hx; [injection E as <- <-; apply H; exact Hx| exact (HW lo' hi' x Hin Hx)].
Qed.
Lemma wclient_nil : forall live frames sp, wclient [] live frames sp.
Proof. intros live frames sp lo hi x []. Qed.

Section RT.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma ART_of_munch : forall Σ (m m' : mem) W lo,
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> munch W m m' -> wmono bsegs m m' ->
  wclient W (rt_live RT Σ) (rt_frames RT Σ) lo -> ART RT Σ m'.
Proof using AF.
  intros Σ m m' W lo HA LO MU WM WC. apply (af_frame RT AF Σ m m' lo HA LO); [| exact WM].
  intros a Ha. apply MU. destruct (outside_dec W (bv_unsigned a)) as [O|(lo' & hi' & Hin & R)]; [exact O|].
  exfalso. apply Ha. exact (WC lo' hi' _ Hin R).
Qed.

Lemma fs_size_nonneg : forall k, 0 <= fs_size k.
Proof. intros k. unfold fs_size. apply Z.shiftl_nonneg. lia. Qed.

Lemma aclient_low : forall Σ (m : mem) usp lo a, ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  aclient (rt_live RT Σ) (rt_frames RT Σ) usp a -> usp <= a \/ a < lo.
Proof using AF.
  intros Σ m usp lo a ART0 LOW H. pose proof (af_sp0_range RT AF Σ m ART0) as SP0R. pose proof (af_sp0_win RT AF Σ m ART0) as SP0W.
  destruct H as [H|[H|[H|[H|H]]]].
  - left. lia.
  - right. destruct H as ((l & h & Hin & Hx) & _). unfold CLIENT_STATIC in Hin. cbn [In] in Hin.
    unfold SEGTOP_A, STACK_WIN, USTACK_TOP in *.
    destruct Hin as [E|[E|[E|[E|[]]]]]; injection E as <- <-; lia.
  - right. destruct H as (p & n & Hin & Hx). pose proof (af_live_range RT AF Σ m p n ART0 Hin) as (_ & H1 & _). lia.
  - right. destruct H as (f & k & Hin & Hx). pose proof (af_frames_range RT AF Σ m f k ART0 Hin) as (_ & H1 & _).
    pose proof (fs_size_nonneg k). lia.
  - right. destruct H as (f & k & Hin & Hx). pose proof (af_frames_range RT AF Σ m f k ART0 Hin) as (H0 & H1 & _).
    pose proof (fs_size_nonneg k). unfold shad, SHB in Hx. unfold STACK_WIN, SEGTOP_A, USTACK_TOP in *. Z.div_mod_to_equations. lia.
Qed.

Lemma aclient_low' : forall Σ (m : mem) live frames usp lo a, ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  (forall e, In e live -> In e (rt_live RT Σ)) -> (forall e, In e frames -> In e (rt_frames RT Σ)) ->
  aclient live frames usp a -> usp <= a \/ a < lo.
Proof using AF.
  intros Σ m live frames usp lo a ART0 LOW HL HF H. apply (aclient_low Σ m usp lo a ART0 LOW).
  destruct H as [H|[H|[H|[H|H]]]].
  - left. exact H.
  - right; left. exact H.
  - right; right; left. destruct H as (p & n & Hin & Hp). exists p, n. split; [apply HL; exact Hin| exact Hp].
  - right; right; right; left. destruct H as (f & k & Hin & Hf). exists f, k. split; [apply HF; exact Hin| exact Hf].
  - right; right; right; right. destruct H as (f & k & Hin & Hf). exists f, k. split; [apply HF; exact Hin| exact Hf].
Qed.

Lemma shz_live : forall Σ (m : mem) p n E, ART RT Σ m -> In (p, n) (rt_live RT Σ) -> p mod 8 = 0 -> n mod 8 = 0 ->
  p <= E < p + n -> bytes_at bsegs m (shad E) [z8].
Proof using AF.
  intros Σ m p n E HA Hin Hp Hn HE.
  pose proof (proj2 (af_acc_live RT AF Σ m p n HA Hin)) as ACC.
  assert (G : E / 8 * 8 + 8 <= p + n) by (Z.div_mod_to_equations; lia).
  assert (G0 : p <= E / 8 * 8) by (Z.div_mod_to_equations; lia).
  pose proof (acc_sub bsegs m p n (E / 8 * 8) 8 ACC G0 G) as A8.
  replace (shad E) with (shad (E / 8 * 8)) by (unfold shad; Z.div_mod_to_equations; lia).
  destruct (A8 7 ltac:(lia)) as (b & HB & OK).
  replace (shad (E / 8 * 8 + 7)) with (shad (E / 8 * 8)) in HB by (unfold shad; Z.div_mod_to_equations; lia).
  assert (Eb : b = z8).
  { apply bv_eq. unfold z8. rewrite Z_to_bv_unsigned. change (bv_wrap 8 0) with 0. destruct OK as [H0|(H1 & H2)]; [exact H0|].
    replace ((E / 8 * 8 + 7) mod 8) with 7 in H2 by (Z.div_mod_to_equations; lia). lia. }
  subst b. exact HB.
Qed.

Lemma shz_rd : forall Σ (m : mem) p n E (a : word), ART RT Σ m -> In (p, n) (rt_live RT Σ) -> p mod 8 = 0 -> n mod 8 = 0 ->
  p <= E < p + n -> a = wz (Z.shiftr E 3 + SHB) -> ov_read_bytes bsegs m a 1 = Some [Z_to_bv 8 0].
Proof using AF.
  intros Σ m p n E a HA Hin Hp Hn HE ->. change (Z_to_bv 8 0) with z8.
  pose proof (af_live_range RT AF Σ m p n HA Hin) as (P0 & _).
  apply (u8ro_read bsegs m (shad E) [z8] 0 z8); [exact (shz_live Σ m p n E HA Hin Hp Hn HE)| reflexivity| lia|].
  unfold wa, shad. rewrite Z.shiftr_div_pow2 by lia. f_equal. change (2 ^ 3) with 8. lia.
Qed.
End RT.

Definition zsh (segs : list Segment) (m : mem) (S : Z) (k : nat) : Prop := bytes_at segs m (shad S) (repeat z8 k).

Lemma shz_rdS : forall segs (m : mem) S k E (a : word), zsh segs m S k -> S mod 8 = 0 -> 0 <= S ->
  S <= E < S + 8 * Z.of_nat k -> a = wz (Z.shiftr E 3 + SHB) -> ov_read_bytes segs m a 1 = Some [Z_to_bv 8 0].
Proof.
  intros segs m S k E a ZS HS S0 HE ->. change (Z_to_bv 8 0) with z8. unfold zsh, shad in ZS. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  apply (u8ro_read segs m (S / 8 + SHB) (repeat z8 k) (E / 8 - S / 8) z8); [exact ZS| | Z.div_mod_to_equations; lia| unfold wa; f_equal; lia].
  apply nth_error_repeat. Z.div_mod_to_equations; lia.
Qed.

Lemma shad_mono : forall a b, a <= b -> shad a <= shad b.
Proof. intros a b H. unfold shad. Z.div_mod_to_equations. lia. Qed.
Lemma shad_add8 : forall S k, S mod 8 = 0 -> shad (S + 8 * k) = shad S + k.
Proof. intros S k H. unfold shad. Z.div_mod_to_equations. lia. Qed.

Lemma shad_range : forall S, 0 <= S < 2^47 -> SHB <= shad S < K_HIGH_SHADOW_hi.
Proof. intros S HS. unfold shad, SHB, K_HIGH_SHADOW_hi. Z.div_mod_to_equations. lia. Qed.

Lemma zsh_of_acc : forall (m : mem) B (k : nat), B mod 8 = 0 -> 0 <= B -> B + 8 * Z.of_nat k < 2^63 -> acc bsegs m B (8 * Z.of_nat k) -> zsh bsegs m B k.
Proof.
  intros m B k. unfold zsh. revert m B. induction k as [|k IH]; intros m B HS S0 SB ACC.
  - cbn [repeat]. split; [unfold shad, SHB; Z.div_mod_to_equations; lia|]. split; [cbn; unfold shad, SHB; Z.div_mod_to_equations; lia|]. intros i Hi. cbn in Hi. lia.
  - change (repeat z8 (S k)) with ([z8] ++ repeat z8 k). apply bytes_at_app. split.
    + destruct (ACC 7 ltac:(lia)) as (b & HB & OK).
      replace (shad (B + 7)) with (shad B) in HB by (unfold shad; Z.div_mod_to_equations; lia).
      assert (Eb : b = z8).
      { apply bv_eq. unfold z8. rewrite Z_to_bv_unsigned. change (bv_wrap 8 0) with 0. destruct OK as [H0|(H1 & H2)]; [exact H0|].
        replace ((B + 7) mod 8) with 7 in H2 by (Z.div_mod_to_equations; lia). lia. }
      subst b. exact HB.
    + cbn [length]. change (Z.of_nat 1) with 1. replace (shad B + 1) with (shad (B + 8)) by (unfold shad; Z.div_mod_to_equations; lia).
      apply IH; [Z.div_mod_to_equations; lia| lia| lia|]. apply (acc_sub bsegs m B (8 * Z.of_nat (S k))); [exact ACC| lia| lia].
Qed.

Lemma acc_of_zsh : forall (m : mem) S (k : nat), S mod 8 = 0 -> 0 <= S -> zsh bsegs m S k -> acc bsegs m S (8 * Z.of_nat k).
Proof. intros m S k HS S0 ZS. exact (acc_zero_run bsegs m S k HS S0 ZS). Qed.

Lemma zsh_frame_n : forall segs (m : mem) S k (a : Z) bs (n : Z),
  Z.of_nat (length bs) = n -> 0 <= a -> a + n <= 2^64 -> zsh segs m S k -> shad S + Z.of_nat k <= a \/ a + n <= shad S ->
  zsh segs (write_to_mem m (wa a) bs) S k.
Proof.
  intros segs m S k a bs n <- Ha Hl ZS D. unfold zsh in *. apply bytes_at_write_other; [exact ZS| exact Ha| exact Hl|].
  rewrite repeat_length. exact D.
Qed.
Lemma zsh_munch : forall segs W (m m' : mem) S k, zsh segs m S k -> munch W m m' -> disjoint_from W (shad S) (Z.of_nat k) -> zsh segs m' S k.
Proof. intros segs W m m' S k ZS MU D. unfold zsh in *. eapply bytes_at_transport; [exact ZS| exact MU|]. rewrite repeat_length. exact D. Qed.
Lemma zsh_agree : forall segs (m m' : mem) S k, zsh segs m S k -> (forall a, shad S <= a < shad S + Z.of_nat k -> m' (wa a) = m (wa a)) -> zsh segs m' S k.
Proof.
  intros segs m m' S k (H1 & H2 & H) AG. unfold zsh. rewrite repeat_length in H2. split; [exact H1|]. split; [rewrite repeat_length; exact H2|].
  intros i Hi. rewrite <- (H i Hi). unfold mrd. rewrite repeat_length in Hi. rewrite (AG (shad S + Z.of_nat i) ltac:(lia)). reflexivity.
Qed.

Ltac zsh_transport_store m a bs n Hn Ha Hl :=
  repeat match goal with
  | ZS : zsh ?segs m ?S ?k |- _ =>
      first [ apply (zsh_frame_n segs m S k a bs n Hn Ha Hl) in ZS; [| tslia ]
            | idtac "note: dropping zsh hypothesis (not provably disjoint from store):" ZS; clear ZS ]
  end.
Ltac zsh_transport_call segs W m m' MU WM :=
  repeat match goal with
  | ZS : zsh segs m ?S ?k |- _ =>
      first [ apply (zsh_munch segs W m m' S k) in ZS; [| exact MU| disjoint_goal ]
            | idtac "note: dropping zsh hypothesis (not provably disjoint from callee footprint):" ZS; clear ZS ]
  end.

Ltac shz_sc := first [ reflexivity | lia ].
Ltac solve_load_shz :=
  match goal with
  | |- context [ov_read_bytes bsegs ?m (Z_to_bv 64 (Z.shiftr ?E 3 + SHB)) 1] =>
      first
      [ match goal with
        | ZS : zsh bsegs m ?S ?k |- _ =>
            rewrite (shz_rdS bsegs m S k E (Z_to_bv 64 (Z.shiftr E 3 + SHB)) ZS) by shz_sc
        end
      | match goal with
        | AF : art_facts ?RT, AM : forall m', munch ?W ?m0 m' -> wmono bsegs ?m0 m' -> ART ?RT ?Σ m', MU : munch ?W ?m0 m, WM : wmono bsegs ?m0 m,
          IN : In (?p, ?n) (rt_live ?RT ?Σ) |- _ =>
            rewrite (shz_rd RT AF Σ m p n E (Z_to_bv 64 (Z.shiftr E 3 + SHB)) (AM m MU WM) IN) by shz_sc
        | AF : art_facts ?RT, HA : ART ?RT ?Σ m, IN : In (?p, ?n) (rt_live ?RT ?Σ) |- _ =>
            rewrite (shz_rd RT AF Σ m p n E (Z_to_bv 64 (Z.shiftr E 3 + SHB)) HA IN) by shz_sc
        end ]
  end; fold_lit_load; load_post.

Ltac solve_load_shlit :=
  match goal with
  | |- context [ov_read_bytes bsegs ?m (Z_to_bv 64 (?c + SHB)) 1] =>
      match goal with
      | ZS : zsh bsegs m ?S ?k |- _ =>
          rewrite (shz_rdS bsegs m S k (c * 8) (Z_to_bv 64 (c + SHB)) ZS) by (first [ reflexivity | lia ])
      end
  end; fold_lit_load; load_post.

Lemma unwind_ok_low : forall (ra s0 sp : word), In (bv_unsigned ra) ALLOC_RAS -> bv_unsigned s0 < bv_unsigned sp -> unwind_ok ra s0 sp.
Proof. intros ra s0 sp H1 H2. split; [exact H1| left; exact H2]. Qed.
