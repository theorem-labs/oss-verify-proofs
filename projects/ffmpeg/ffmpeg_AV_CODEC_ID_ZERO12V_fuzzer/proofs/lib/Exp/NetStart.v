(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Trevor Hansen, 2026-11: the allocator invariant of the net harness contract at the first harness call.
   The cpath lemmas below (KB_malloc_y, KB_free_y, malloc_y_res, free_y_keep, free_EMP_y, ub_len_*_y) are copies of
   Bal7i.KB_malloc_thm, Bal7b.KB_free_thm, ResA.malloc_cpath_res/free_cpath_keep, Bal5c.free_EMP and
   Bal6b.ub_len_malloc/ub_len_free with cpath replaced by yields (every answer the kernel may give), since the driver
   theorem asks for RI at every leaf of the driver's tree (leaves), not only on the canonical paths.
   start_RK: every leaf of driver_tree data is in RK hmax Lm 2 _ 0 (WF, EMP, KB hmax Lm, at most 2 live blocks), for
   any hmax Lm sb meeting the numeric side conditions with N = 2 ^ 28 (the driver's largest request); net_driver_RI
   instantiates hmax = 8000, Lm = (2 ^ 28 + 8192), sb = 6. *)
From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK15 YM06 YM02 YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import
YO0i YO0f YO0g YO0h YO0w YO0s YO11 YO15 YO12 YO0z YO14 YO0u YO0q YO0v YO0t YO0y YO0x YO0e.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import
YO0d YO05 YO02 YO03 YO0p YO0j YO0m YO0l YO0n YO0k YO0o.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ResA Bal2 Bal3 Bal4b Bal5a Bal5b Bal5c Bal6b Bal7a Bal7b Bal7c Bal7e Bal7h Bal7i DrvBRes.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.
Local Open Scope mm_scope.
Section a. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.
Lemma leaves_yields {A} : forall (P : A -> Prop) (t : itree astate A) tr a, leaves P t -> yields t tr a -> P a.
Proof.
induction t as [a' | q s k IH | e]; intros [|[q' z] tr] a Hl H; cbn in *; try contradiction.
- subst a'. exact Hl.
- destruct H as (-> & Hc & H). eapply IH; [apply Hl; exact Hc | exact H].
Qed.
Lemma leaves_of_yields {A} : forall (P : A -> Prop) (t : itree astate A), (forall tr a, yields t tr a -> P a) -> leaves P t.
Proof.
induction t as [a' | q s k IH | e]; intros H; cbn in *; [apply (H []); reflexivity | | exact I].
intros z Hz. apply IH. intros tr a Hy. apply (H ((q, z) :: tr)). cbn. auto.
Qed.
Lemma EMP_malloc_y A n tr r A' : EMP A -> yields (malloc n A) tr (r, A') -> EMP A'.
Proof. intros HE Hp. eapply EMP_Mono; [exact HE | exact (leaves_yields _ _ _ _ (E_malloc n A) Hp)]. Qed.
Lemma malloc_y_res s b n tr r s' : WF s -> res_ok s b -> room b n ->
yields (malloc n s) tr (r, s') -> res_ok s' (rb_malloc b n).
Proof.
intros HW HR HRm Hp. pose proof (room_size n b HRm) as [Ho Hn].
pose proof (OK4_malloc n s (malloc_reqs_ok s n HW ltac:(lia)) (proj1 HR) ltac:(lia) (res_room s b n HR HRm)) as [_ HL].
pose proof (leaves_yields _ _ _ _ HL Hp) as HP. unfold MPost in HP. cbn [snd] in HP.
destruct HR as (_ & B1 & B2 & B3 & B4). destruct HP as (II' & P1 & P2 & P3 & P4 & P5).
unfold res_ok, rb_malloc. cbn. repeat split; try exact II'; try lia. all: apply II'.
Qed.
Lemma free_y_keep s b p n tr u s' : WF s -> In (p, n) (user_blocks s) -> res_ok s b ->
yields (free (Some p) s) tr (u, s') -> res_ok s' b.
Proof.
intros HW Hin HR Hp. pose proof (free_reqs_ok s p n HW Hin) as RQ.
pose proof (OK4_free (Some p) s RQ (proj1 HR)) as [_ HL].
pose proof (leaves_yields _ _ _ _ HL Hp) as HP. unfold FPost in HP. cbn [snd] in HP.
destruct HR as (_ & B1 & B2 & B3 & B4). destruct HP as (II' & P1 & P2 & P3 & P4 & P5 & _).
unfold res_ok. repeat split; try exact II'; try lia. all: apply II'.
Qed.
Lemma ub_len_malloc_y A n tr r A' : WF A -> 0 <= n -> yields (malloc n A) tr (r, A') ->
  (length (user_blocks A') <= S (length (user_blocks A)))%nat.
Proof.
intros HW Hn Hp. pose proof (malloc_blocks A n tr r A' HW Hn Hp) as H.
destruct r as [q|].
- destruct H as (l1 & l2 & E1 & E2 & _). rewrite E1, E2, !length_app. cbn [length]. lia.
- rewrite H. lia.
Qed.
Lemma ub_len_free_y A p n tr u A' : WF A -> In (p, n) (user_blocks A) -> yields (free (Some p) A) tr (u, A') ->
  (length (user_blocks A') <= length (user_blocks A))%nat.
Proof.
intros HW Hin Hp. destruct u. destruct (free_blocks A p n tr A' HW Hin Hp) as (l1 & l2 & E1 & E2).
rewrite E1, E2, !length_app. cbn [length]. lia.
Qed.
End a.
Section f. Context {fx : PropExec.FPState}.
Theorem free_EMP_y A p n tr u A' : WF A -> In (p, n) (user_blocks A) -> EMP A ->
  yields (free (Some p) A) tr (u, A') -> WF A' -> EMP A'.
Proof.
intros HW Hin HE Hp _. destruct (user_blocks_frame A p n HW Hin) as (g & am & idx & fr & Hu & Hi & Hfr & Hk & _ & ->).
pose proof (free_RelX U0 A g am idx fr (fun r => RelX [] A (snd r)) HW U0_nonneg Hu Hi Hfr Hk (fun s' _ _ _ R => R)) as T.
apply (RelX_EMP A); [exact HE|]. exact (leaves_yields _ _ _ _ (itok_leaves _ _ T) Hp).
Qed.
End f.
Section b. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.
Theorem KB_free_y hmax Lm : forall A p n tr u A', WF A -> In (p, n) (user_blocks A) -> EMP A -> KB hmax Lm A ->
  yields (free (Some p) A) tr (u, A') -> WF A' -> KB hmax Lm A'.
Proof.
intros A p n tr u A' HW Hin HE (HII & Hh & HHK & HNR & HG & HM & HR) Hp HW'.
assert (HR0 : res_ok A (RB (map_bytes A) (map_count A) (hand A) (brk_bytes A))) by (split; [exact HII | cbn; lia]).
pose proof (free_y_keep A _ p n tr u A' HW Hin HR0 Hp) as (HII' & _ & _ & Hh' & _). cbn in Hh'.
pose proof (leaves_yields _ _ _ _ (L_free p A (proj1 (inv_keys HW))) Hp) as Rel. cbn [snd] in Rel.
destruct Rel as ((EK & EA & EC & ER & EB) & ELR & EF).
split; [exact HII'|]. split; [lia|]. split; [unfold HK in *; rewrite EK; lia|].
split; [intros q Hq; exact (HNR q (ER q Hq))|]. split; [|split].
- intros g a' i Hu Hi (fr & Hfr & Hk). apply usedX_nil_MT in Hu.
  destruct (EB g a' Hu) as (a & Ma & Ga & Fa). pose proof (Fa i fr Hfr) as Hfra.
  assert (Hia : 0 <= i <= am_last a) by (destruct Ga as (_&_&_&E&_); lia).
  assert (Ua : usedX [] A g a) by (apply usedX_nil_MT; exact Ma).
  destruct (HG g a i Ua Hia (ex_intro _ fr (conj Hfra Hk))) as (c & ac & Uc & Mlc & Mc). apply usedX_nil_MT in Uc.
  destruct (MT A' c) as [[| |ac']|] eqn:Ec'.
  1,2,4: (assert (Fr : freed A A' c ac) by (split; [exact Uc | intros a2 E; rewrite Ec' in E; discriminate E]));
    (destruct (EF c ac Fr) as [(_ & q & a2 & i2 & fr2 & Q1 & Q2 & Q3 & Q4 & Q5 & Q6) | (M0 & _)]; [|contradiction]);
    exfalso;
    (assert (U2 : usedX [] A q a2) by (apply usedX_nil_MT; exact Q1));
    (pose proof (inv_groups HW q a2 U2) as ((_ & _ & Hlen2 & _) & _));
    (destruct (fgroup_frame [] None U0 A HW g a i fr Ua Hia Hfra Hk) as [_ Hoff]);
    (assert (Ep : frame_ptr a i fr = frame_ptr a2 i2 fr2) by (rewrite Q5, Mc; unfold frame_ptr; rewrite Hoff, Z.mul_0_r; apply padd_0));
    (destruct (frame_ptrs_distinct [] None U0 A HW g a i fr q a2 i2 fr2 Ua U2 Hia ltac:(lia) Hfra Q2 Ep) as [<- <-]);
    (specialize (Q6 a' Hu); congruence).
  destruct (EB c ac' Ec') as (ac0 & M0 & G0 & _). rewrite Uc in M0. injection M0 as <-.
  exists c, ac'. split; [apply usedX_nil_MT; exact Ec'|]. destruct G0 as (E1 & E2 & _).
  split; [lia|]. rewrite E1, Mc. symmetry. apply slot_start_geq. exact Ga.
- intros k rg Hr Hl Hkd. pose proof (ELR k rg Hr Hl) as Hr0.
  destruct (HM k rg Hr0 Hl Hkd) as (g & a & Ug & Hml & Hpr). apply usedX_nil_MT in Ug.
  destruct (MT A' g) as [[| |a']|] eqn:Eg.
  1,2,4: (assert (Fr : freed A A' g a) by (split; [exact Ug | intros a2 E; rewrite Eg in E; discriminate E]));
    (destruct (EF g a Fr) as [(M0 & _) | (_ & [[]|D])]; [lia|]);
    rewrite Hpr in D; specialize (D rg Hr); congruence.
  destruct (EB g a' Eg) as (a0 & M0 & G0 & _). rewrite Ug in M0. injection M0 as <-. destruct G0 as (E1 & E2 & _).
  exists g, a'. split; [apply usedX_nil_MT; exact Eg|]. split; [lia | congruence].
- intros k rg Hr Hl Hkd. exact (HR k rg (ELR k rg Hr Hl) Hl Hkd).
Qed.
Section m.
Variables (hmax Lm sb : Z) (M : nat) (N : Z).
Hypothesis HLm : 2 ^ 20 <= Lm.
Hypothesis HLN : page_round (N + IB + UNIT) <= Lm.
Hypothesis Hsb : 0 <= sb.
Hypothesis Hsbh : hmax < 101 * (2 ^ (sb + 1) - 2 - sb).
Hypothesis Hhmax : Z.of_nat (64 * (S M + 48) + 130) <= hmax.
Hypothesis ROOMK : room (bnd M hmax Lm sb) N.

Theorem KB_malloc_y : forall A n tr r A', 0 <= n <= N -> WF A -> EMP A -> KB hmax Lm A ->
  (length (user_blocks A) <= M)%nat -> yields (malloc n A) tr (r, A') -> WF A' -> KB hmax Lm A'.
Proof.
intros A n tr r A' Hn HW HE HK Hub Hp HW'.
assert (HNR0 : NRX [] A) by (intros q Hq; destruct HK as (_ & _ & _ & HNR & _); exfalso; exact (HNR q Hq)).
assert (Lnb : MMAP_THRESHOLD <= n -> page_round (n + IB + UNIT) <= Lm).
{ intros _. pose proof (page_round_mono (n + IB + UNIT) (N + IB + UNIT) ltac:(lia)). lia. }
pose proof (itok_leaves _ _ (malloc_spec7 Lm U0 A n (malloc_post7 Lm U0 A n) HLm Lnb HW HNR0 (proj1 Hn) (fun r H => H))) as HL.
destruct (leaves_yields _ _ _ _ HL Hp) as [_ HREL]. cbn [snd] in HREL.
pose proof (KB_REL_struct hmax Lm 130 Lm A A' ltac:(lia) HW HK HREL) as (HK' & HNR' & HG' & HM' & HR').
pose proof (struct_res hmax Lm sb M A Hsb Hsbh ltac:(lia) HW HE HK Hub) as HRes.
pose proof (malloc_y_res A _ n tr r A' HW HRes (room_mono _ _ n N (rb_le_refl _) Hn ROOMK) Hp) as (HII' & _).
pose proof (ub_len_malloc_y A n tr r A' HW (proj1 Hn) Hp) as Hub'.
pose proof (EMP_malloc_y A n tr r A' HE Hp) as HE'.
split; [exact HII'|]. split; [|split; [exact HK' | split; [exact HNR' | split; [exact HG' | split; [exact HM' | exact HR']]]]].
destruct HREL as (_ & _ & _ & _ & _ & L & HLc & _ & Hgrow).
destruct Hgrow as [Hle|Hall]; [destruct HK as (_ & Hh & _); lia|].
pose proof (hand_used_bound A' L HK' (proj1 (inv_keys HW')) (fun q Hq => match Hall q Hq with or_introl F => match F with end | or_intror H => H end)) as Hb.
pose proof (used_bound A' (S M) HW' HE' HG' ltac:(lia)) as Hu. lia.
Qed.
End m.
End b.
