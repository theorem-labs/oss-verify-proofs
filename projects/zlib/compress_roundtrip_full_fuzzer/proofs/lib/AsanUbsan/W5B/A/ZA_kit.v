(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): W5B/A/ZA_kit.v from live W5A/A/ZA_kit.v, md5                                  *)
(* w5a-carry (            ): A/ZA_kit.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
Local Notation asegs := RtImageB.rtb_psegs.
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
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> munch W m m' -> wmono asegs m m' ->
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
  p <= E < p + n -> bytes_at asegs m (shad E) [z8].
Proof using AF.
  intros Σ m p n E HA Hin Hp Hn HE.
  pose proof (proj2 (af_acc_live RT AF Σ m p n HA Hin)) as ACC.
  assert (G : E / 8 * 8 + 8 <= p + n) by (Z.div_mod_to_equations; lia).
  assert (G0 : p <= E / 8 * 8) by (Z.div_mod_to_equations; lia).
  pose proof (acc_sub asegs m p n (E / 8 * 8) 8 ACC G0 G) as A8.
  replace (shad E) with (shad (E / 8 * 8)) by (unfold shad; Z.div_mod_to_equations; lia).
  destruct (A8 7 ltac:(lia)) as (b & HB & OK).
  replace (shad (E / 8 * 8 + 7)) with (shad (E / 8 * 8)) in HB by (unfold shad; Z.div_mod_to_equations; lia).
  assert (Eb : b = z8).
  { apply bv_eq. unfold z8. rewrite Z_to_bv_unsigned. change (bv_wrap 8 0) with 0. destruct OK as [H0|(H1 & H2)]; [exact H0|].
    replace ((E / 8 * 8 + 7) mod 8) with 7 in H2 by (Z.div_mod_to_equations; lia). lia. }
  subst b. exact HB.
Qed.

Lemma shz_rd : forall Σ (m : mem) p n E (a : word), ART RT Σ m -> In (p, n) (rt_live RT Σ) -> p mod 8 = 0 -> n mod 8 = 0 ->
  p <= E < p + n -> a = wz (Z.shiftr E 3 + SHB) -> ov_read_bytes asegs m a 1 = Some [Z_to_bv 8 0].
Proof using AF.
  intros Σ m p n E a HA Hin Hp Hn HE ->. change (Z_to_bv 8 0) with z8.
  pose proof (af_live_range RT AF Σ m p n HA Hin) as (P0 & _).
  apply (u8ro_read asegs m (shad E) [z8] 0 z8); [exact (shz_live Σ m p n E HA Hin Hp Hn HE)| reflexivity| lia|].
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

Lemma zsh_of_acc : forall (m : mem) B (k : nat), B mod 8 = 0 -> 0 <= B -> B + 8 * Z.of_nat k < 2^63 -> acc asegs m B (8 * Z.of_nat k) -> zsh asegs m B k.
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
      apply IH; [Z.div_mod_to_equations; lia| lia| lia|]. apply (acc_sub asegs m B (8 * Z.of_nat (S k))); [exact ACC| lia| lia].
Qed.

Lemma acc_of_zsh : forall (m : mem) S (k : nat), S mod 8 = 0 -> 0 <= S -> zsh asegs m S k -> acc asegs m S (8 * Z.of_nat k).
Proof. intros m S k HS S0 ZS. exact (acc_zero_run asegs m S k HS S0 ZS). Qed.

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
  | |- context [ov_read_bytes asegs ?m (Z_to_bv 64 (Z.shiftr ?E 3 + SHB)) 1] =>
      first
      [ match goal with
        | ZS : zsh asegs m ?S ?k |- _ =>
            rewrite (shz_rdS asegs m S k E (Z_to_bv 64 (Z.shiftr E 3 + SHB)) ZS) by shz_sc
        end
      | match goal with
        | AF : art_facts ?RT, AM : forall m', munch ?W ?m0 m' -> wmono asegs ?m0 m' -> ART ?RT ?Σ m', MU : munch ?W ?m0 m, WM : wmono asegs ?m0 m,
          IN : In (?p, ?n) (rt_live ?RT ?Σ) |- _ =>
            rewrite (shz_rd RT AF Σ m p n E (Z_to_bv 64 (Z.shiftr E 3 + SHB)) (AM m MU WM) IN) by shz_sc
        | AF : art_facts ?RT, HA : ART ?RT ?Σ m, IN : In (?p, ?n) (rt_live ?RT ?Σ) |- _ =>
            rewrite (shz_rd RT AF Σ m p n E (Z_to_bv 64 (Z.shiftr E 3 + SHB)) HA IN) by shz_sc
        end ]
  end; fold_lit_load; load_post.

Ltac solve_load_shlit :=
  match goal with
  | |- context [ov_read_bytes asegs ?m (Z_to_bv 64 (?c + SHB)) 1] =>
      match goal with
      | ZS : zsh asegs m ?S ?k |- _ =>
          rewrite (shz_rdS asegs m S k (c * 8) (Z_to_bv 64 (c + SHB)) ZS) by (first [ reflexivity | lia ])
      end
  end; fold_lit_load; load_post.

Lemma unwind_ok_low : forall (ra s0 sp : word), In (bv_unsigned ra) ALLOC_RAS -> bv_unsigned s0 < bv_unsigned sp -> unwind_ok ra s0 sp.
Proof. intros ra s0 sp H1 H2. split; [exact H1| left; exact H2]. Qed.

(** * The z_stream's home (dict-halts-scope's denvA pass; team            ): appended to A/ZA_kit.v by the pass.

    Tier 1's ASan deflate env ([ZA_env.denvA]) and its kits put the z_stream in an ASan fake frame (compress's
    z_stream is a local).  gzio's z_stream is a member of the gz_state, which gz_open mallocs: it lies in a live
    chunk.  [shome live frames ex S] says either; [ex] lists the chunks the stream's chunk is not (the deflate
    state's).  The pack gives what the frame gave:
    - [shome_aclient]: the stream's 112 bytes are client memory;
    - [shome_range]: they lie below the stack window;
    - [shome_apart]: they are apart from every chunk of [ex];
    - [shome_shadow_apart]: their shadow is apart from every live chunk of [ex] (a live chunk's shadow holds no
      client byte, [live_shadow_not_live]: else a client store there would break [acc] of a live chunk);
    - [shome_zsh_keep]: the stream's 14 shadow bytes stay zero across a callee: through the callee's preservation of
      the frame's shadow (frame), or from [ART] (chunk);
    - [shome_rng]: the stream's bytes are in a runtime class ([rng_class]). *)

Definition shome (live : list (Z * Z)) (frames : list (Z * nat)) (ex : list (Z * Z)) (S : Z) : Prop :=
  (exists f k, In (f, k) frames /\ f <= S /\ S + 112 <= f + fs_size k - 8)
  \/ (exists p n, In (p, n) live /\ ~ In (p, n) ex /\ p <= S /\ S + 112 <= p + n /\ p mod 8 = 0 /\ n mod 8 = 0).

Lemma shome_mono : forall live frames ex S live' frames',
  shome live frames ex S -> (forall e, In e live -> In e live') -> (forall e, In e frames -> In e frames') ->
  shome live' frames' ex S.
Proof.
  intros live frames ex S live' frames' [(f & k & IN & H1 & H2)|(p & n & IN & NE & H1 & H2 & H3 & H4)] HL HF.
  - left. exists f, k. split; [apply HF; exact IN| split; [exact H1| exact H2]].
  - right. exists p, n. split; [apply HL; exact IN| split; [exact NE| split; [exact H1| split; [exact H2| split; [exact H3| exact H4]]]]].
Qed.

Lemma shome_aclient : forall live frames ex S sp x live' frames',
  shome live frames ex S -> (forall e, In e live -> In e live') -> (forall e, In e frames -> In e frames') ->
  S <= x < S + 112 -> aclient live' frames' sp x.
Proof.
  intros live frames ex S sp x live' frames' [(f & k & IN & H1 & H2)|(p & n & IN & NE & H1 & H2 & H3 & H4)] HL HF Hx.
  - right; right; right; left. exists f, k. split; [apply HF; exact IN| lia].
  - right; right; left. exists p, n. split; [apply HL; exact IN| lia].
Qed.

Lemma shome_rng : forall (RT : rt_sig) (Σ : rts RT) ex S s n,
  shome (rt_live RT Σ) (rt_frames RT Σ) ex S -> S <= s -> s + n <= S + 112 -> rng_class RT Σ s n.
Proof.
  intros RT Σ ex S s n [(f & k & IN & H1 & H2)|(p & q & IN & NE & H1 & H2 & H3 & H4)] Hs Hn.
  - right; left. exists f, k. split; [exact IN| lia].
  - left. exists p, q. split; [exact IN| lia].
Qed.

Section Home.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma shome_range : forall Σ (m : mem) ex S, ART RT Σ m -> shome (rt_live RT Σ) (rt_frames RT Σ) ex S ->
  0 < S /\ S + 112 <= rt_sp0 RT Σ - STACK_WIN.
Proof using AF.
  intros Σ m ex S HA [(f & k & IN & H1 & H2)|(p & n & IN & NE & H1 & H2 & H3 & H4)].
  - pose proof (af_frames_range RT AF Σ m f k HA IN) as (F0 & F1 & _). pose proof (fs_size_nonneg k). lia.
  - pose proof (af_live_range RT AF Σ m p n HA IN) as (P0 & P1 & _). lia.
Qed.

Lemma shome_apart : forall Σ (m : mem) ex S q nq, ART RT Σ m -> shome (rt_live RT Σ) (rt_frames RT Σ) ex S ->
  In (q, nq) ex -> In (q, nq) (rt_live RT Σ) -> S + 112 <= q \/ q + nq <= S.
Proof using AF.
  intros Σ m ex S q nq HA [(f & k & IN & H1 & H2)|(p & n & IN & NE & H1 & H2 & H3 & H4)] INx INq.
  - pose proof (af_frames_range RT AF Σ m f k HA IN) as (_ & _ & _ & FL). pose proof (FL q nq INq). pose proof (fs_size_nonneg k). lia.
  - destruct (in_split (p, n) (rt_live RT Σ) IN) as (l1 & l2 & E).
    assert (INq' : In (q, nq) (l1 ++ l2)).
    { rewrite E in INq. apply in_app_or in INq. apply in_or_app. destruct INq as [H|[H|H]]; [left; exact H| | right; exact H].
      exfalso. apply NE. rewrite H. exact INx. }
    pose proof (af_live_disj RT AF Σ m p n q nq l1 l2 HA E INq'). lia.
Qed.

(** A live chunk's shadow holds no byte of a live chunk: writing a bad shadow byte there would be a client store
    ([af_frame] keeps [ART]) after which [af_acc_live] could not hold. *)
Lemma live_shadow_not_live : forall Σ (m : mem) p n x, ART RT Σ m -> In (p, n) (rt_live RT Σ) -> p mod 8 = 0 ->
  shad p <= x < shad (p + n) -> ~ in_live (rt_live RT Σ) x.
Proof using AF.
  intros Σ m p n x HA IN P8 Hx (q & nq & INq & Hq).
  pose proof (af_live_range RT AF Σ m q nq HA INq) as (Q0 & Q1 & _).
  pose proof (af_sp0_range RT AF Σ m HA) as SPR. unfold STACK_WIN, USTACK_TOP in *.
  destruct (af_acc_live RT AF Σ m q nq HA INq) as (WRq & _).
  set (bad := Z_to_bv 8 255 : byte).
  set (m' := write_to_mem m (wa x) [bad]).
  assert (RD : m' (wa x) = Some bad).
  { subst m'. rewrite write_to_mem_spec by (cbn [length]; lia). rewrite wa_unsigned by lia.
    replace ((x <=? x) && (x <? x + Z.of_nat (length [bad])))%bool with true by (cbn [length]; symmetry; apply andb_true_intro; split; [apply Z.leb_le| apply Z.ltb_lt]; lia).
    rewrite Z.sub_diag. reflexivity. }
  assert (ART' : ART RT Σ m').
  { apply (af_frame RT AF Σ m m' (rt_sp0 RT Σ - STACK_WIN) HA ltac:(lia)).
    - intros a Ha. subst m'. rewrite write_to_mem_spec by (cbn [length]; lia).
      destruct (Z.leb_spec0 x (bv_unsigned a)); destruct (Z.ltb_spec0 (bv_unsigned a) (x + Z.of_nat (length [bad]))); cbn [andb length] in *; try reflexivity.
      exfalso. apply Ha. right; right; left. exists q, nq. split; [exact INq| lia].
    - intros y Hy. subst m'. apply (wview_write_mono asegs m (wa x) [bad] y Hy). }
  destruct (af_acc_live RT AF Σ m' p n ART' IN) as (_ & ACC).
  set (j := x - shad p).
  assert (Ej : shad (p + 8 * j) = x).
  { unfold j, shad in *. Z.div_mod_to_equations. lia. }
  assert (Rj : 0 <= 8 * j < n) by (unfold j, shad in *; Z.div_mod_to_equations; lia).
  destruct (ACC (8 * j) Rj) as (b & (B0 & B1 & B2) & OK).
  specialize (B2 0%nat ltac:(cbn; lia)). cbn [nth_error] in B2. rewrite Ej, Z.add_0_r in B2.
  unfold mrd in B2. rewrite RD in B2. injection B2 as <-.
  unfold sh_ok in OK. subst bad. replace (bv_unsigned (Z_to_bv 8 255)) with 255 in OK by reflexivity. lia.
Qed.

Lemma shome_shadow_apart : forall Σ (m : mem) ex S q nq, ART RT Σ m -> shome (rt_live RT Σ) (rt_frames RT Σ) ex S ->
  S mod 8 = 0 -> In (q, nq) (rt_live RT Σ) -> 0 < nq -> q + nq <= shad S \/ shad (S + 112) <= q.
Proof using AF.
  intros Σ m ex S q nq HA [(f & k & IN & H1 & H2)|(p & n & IN & NE & H1 & H2 & H3 & H4)] S8 INq NQ.
  - pose proof (proj1 (af_fshadow_apart RT AF Σ m f k HA IN) q nq INq) as D.
    pose proof (shad_mono f S H1). pose proof (shad_mono (S + 112) (f + fs_size k) ltac:(pose proof (fs_size_nonneg k); lia)). lia.
  - destruct (Z_le_gt_dec (q + nq) (shad S)) as [L1|L1]; [left; exact L1|].
    destruct (Z_le_gt_dec (shad (S + 112)) q) as [L2|L2]; [right; exact L2|].
    exfalso. pose proof (shad_mono p S H1) as M1. pose proof (shad_mono (S + 112) (p + n) H2) as M2.
    pose proof (shad_add8 S 14 S8) as M3. change (8 * 14) with 112 in M3.
    destruct (Z_le_gt_dec q (shad S)) as [L3|L3].
    + apply (live_shadow_not_live Σ m p n (shad S) HA IN H3); [lia|]. exists q, nq. split; [exact INq| lia].
    + apply (live_shadow_not_live Σ m p n q HA IN H3); [lia|]. exists q, nq. split; [exact INq| lia].
Qed.

Lemma shome_zsh_keep : forall Σ' (m m' : mem) live frames ex S,
  shome live frames ex S -> S mod 8 = 0 -> zsh asegs m S 14 -> ART RT Σ' m' ->
  (forall e, In e live -> In e (rt_live RT Σ')) ->
  (forall a, shad S <= a < shad S + 14 -> in_fframe_shadow frames a -> m' (wa a) = m (wa a)) ->
  zsh asegs m' S 14.
Proof using AF.
  intros Σ' m m' live frames ex S [(f & k & IN & H1 & H2)|(p & n & IN & NE & H1 & H2 & H3 & H4)] S8 ZS HA HL HK.
  - apply (zsh_agree asegs m m' S 14 ZS). intros a Ha. change (Z.of_nat 14) with 14 in Ha. apply HK; [exact Ha|].
    exists f, k. split; [exact IN|].
    pose proof (shad_mono f S H1). pose proof (shad_mono (S + 8 * 14) (f + fs_size k) ltac:(lia)) as M2.
    rewrite (shad_add8 S 14 S8) in M2. lia.
  - pose proof (af_live_range RT AF Σ' m' p n HA (HL _ IN)) as (P0 & P1 & _).
    pose proof (af_sp0_range RT AF Σ' m' HA) as SPR. unfold STACK_WIN, USTACK_TOP in *.
    destruct (af_acc_live RT AF Σ' m' p n HA (HL _ IN)) as (_ & ACC).
    apply (zsh_of_acc m' S 14 S8); [lia| cbn; lia|]. change (8 * Z.of_nat 14) with 112.
    intros i Hi. destruct (ACC (S - p + i) ltac:(lia)) as (b & Hb & Ok). exists b. replace (S + i) with (p + (S - p + i)) by lia. split; [exact Hb| exact Ok].
Qed.
End Home.

(** [aclient] of the stream's bytes, from a home in context: the live / frame lists of the goal reached from the
    home's by the equations in context. *)
Ltac home_mem He :=
  first [ exact He
        | match goal with |- In _ (_ ++ _) => apply in_or_app; right; home_mem He end
        | match goal with |- In _ (_ :: _) => right; home_mem He end
        | match goal with H : rt_live ?R ?X = _ |- In _ (rt_live ?R ?X) => rewrite H; home_mem He end
        | match goal with H : rt_frames ?R ?X = _ |- In _ (rt_frames ?R ?X) => rewrite H; home_mem He end ].
Ltac home_incl := let e := fresh "e" in let He := fresh "He" in intros e He; home_mem He.
Ltac home_ac :=
  match goal with
  | HOME : shome ?L0 ?F0 ?ex ?S |- aclient ?L ?F ?sp ?x =>
      apply (shome_aclient L0 F0 ex S sp x L F HOME); [home_incl| home_incl| lia]
  end.
