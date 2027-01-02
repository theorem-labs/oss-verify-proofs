(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5B.A.RT_smfree — F1 (              ,           ): a fake-frame push that costs no credit, at RTA.
    W5B carry (              ,           ,           s1): A/RT_smfree.v (md5         ) with the W5B tier's
    imports (                       ); the proofs are A's, unchanged.  The base of W5B/A/RT_ifaceF's proofs.

    Under F1 the class's hint word is a ghost in ART (R_fs_defs.fs_hint is an existential over the cell's value), so a
    push needs to change neither Σ's hint nor its credit. [fs_push0] is that push. [push0_reset] gets it from RTA's
    existing push ([RT_stackmalloc.fs_push], which advances the ghost hint and charges one credit): the two states
    differ only in fields ART's representation does not read (the ghost hint) or that Σ's own invariant already bounds
    (the credit and the hint bound). [push0_post] is [RT_stackmalloc.push_post] at the slot the walk took, with no
    charge. NEW forms only. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Mem ubsan_halts.Lib.Frame
  ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr Asan.Lib.ImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface
  AsanUbsan.W5B.A.R_fs_defs AsanUbsan.W5B.A.RT_state AsanUbsan.W5B.A.RT_rep AsanUbsan.W5B.A.RT_sep
  AsanUbsan.W5B.A.RT_release AsanUbsan.W5B.A.RT_stackmalloc.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
Local Notation asegs := RtImageB.rtb_psegs.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Definition fs_push0 (Σ : rtsA) (k : nat) (fl : list Z) (f : Z) : rtsA :=
  let g := mkFs (fss_hint (fs_of Σ k)) fl in
  mkRtsA (lay Σ) (pr Σ) (ca Σ) (ca_init Σ) (sec Σ) (sec_nres Σ) (aw Σ) (ql Σ) (qg Σ) (dep Σ)
    (match k with 0%nat => g | _ => fs0 Σ end) (match k with 2%nat => g | _ => fs2 Σ end)
    (match k with 0%nat | 2%nat => fs4 Σ | _ => g end) (ia_init Σ) (credit Σ) (live Σ) ((f, k) :: frames Σ).

(** RTA's push, with the ghost hint put back and the credit given back *)
Lemma push0_reset : forall Σ k hg fl f (m' : mem), (k = 0 \/ k = 2 \/ k = 1)%nat -> rt_wf Σ ->
  ART_A (fs_push Σ k (mkFs hg fl) f) m' -> ART_A (fs_push0 Σ k fl f) m'.
Proof.
  intros Σ k hg fl f m' Hk WS (W1 & REST).
  destruct Hk as [ -> | [ -> | -> ] ]; (split; [| exact REST]);
  destruct WS as (L0 & R0 & V0 & S0 & Q0 & F0 & B0 & D0 & N0 & T0 & I0 & C0);
  destruct W1 as (L1 & R1 & V1 & S1 & Q1 & F1 & B1 & D1 & N1 & T1 & I1 & C1);
  (split; [exact L0|]); (split; [exact R0|]); (split; [exact V0|]); (split; [exact S0|]); (split; [exact Q0|]);
  (split; [| split; [exact B0 | split; [exact D0 | split; [exact N0 | split; [exact T0 | split; [exact I0 | exact C0]]]]]]);
  destruct F0 as (G0 & G2 & G4 & FA0 & ND0 & LN0 & CN0 & HB0);
  destruct F1 as (H0 & H2 & H4 & FA1 & ND1 & LN1 & CN1 & HB1).
  - split; [destruct H0 as (OK & _ & NB); destruct G0 as (_ & HH & _); exact (conj OK (conj HH NB))|].
    split; [exact G2|]. split; [exact G4|].
    split; [eapply Forall_impl; [| exact FA1]; intros [f1 c1] (Hc & p & Hp & Hf & Hn); split; [exact Hc|];
            exists p; split; [exact Hp|]; split; [exact Hf|]; cbn [snd] in *;
            destruct Hc as [E|[E|E]]; subst c1; exact Hn|].
    split; [exact ND1|]. split; [exact LN1|].
    split; [intros k' Hk'; destruct Hk' as [ -> | [ -> | -> ] ]; [exact (CN1 0%nat (or_introl eq_refl))
            | exact (CN1 2%nat (or_intror (or_introl eq_refl))) | exact (CN1 1%nat (or_intror (or_intror eq_refl)))]|].
    intros k' Hk'; destruct Hk' as [ -> | [ -> | -> ] ]; [exact (HB0 0%nat (or_introl eq_refl))
      | exact (HB0 2%nat (or_intror (or_introl eq_refl))) | exact (HB0 1%nat (or_intror (or_intror eq_refl)))].
  - split; [exact G0|].
    split; [destruct H2 as (OK & _ & NB); destruct G2 as (_ & HH & _); exact (conj OK (conj HH NB))|].
    split; [exact G4|].
    split; [eapply Forall_impl; [| exact FA1]; intros [f1 c1] (Hc & p & Hp & Hf & Hn); split; [exact Hc|];
            exists p; split; [exact Hp|]; split; [exact Hf|]; cbn [snd] in *;
            destruct Hc as [E|[E|E]]; subst c1; exact Hn|].
    split; [exact ND1|]. split; [exact LN1|].
    split; [intros k' Hk'; destruct Hk' as [ -> | [ -> | -> ] ]; [exact (CN1 0%nat (or_introl eq_refl))
            | exact (CN1 2%nat (or_intror (or_introl eq_refl))) | exact (CN1 1%nat (or_intror (or_intror eq_refl)))]|].
    intros k' Hk'; destruct Hk' as [ -> | [ -> | -> ] ]; [exact (HB0 0%nat (or_introl eq_refl))
      | exact (HB0 2%nat (or_intror (or_introl eq_refl))) | exact (HB0 1%nat (or_intror (or_intror eq_refl)))].
  - split; [exact G0|]. split; [exact G2|].
    split; [destruct H4 as (OK & _ & NB); destruct G4 as (_ & HH & _); exact (conj OK (conj HH NB))|].
    split; [eapply Forall_impl; [| exact FA1]; intros [f1 c1] (Hc & p & Hp & Hf & Hn); split; [exact Hc|];
            exists p; split; [exact Hp|]; split; [exact Hf|]; cbn [snd] in *;
            destruct Hc as [E|[E|E]]; subst c1; exact Hn|].
    split; [exact ND1|]. split; [exact LN1|].
    split; [intros k' Hk'; destruct Hk' as [ -> | [ -> | -> ] ]; [exact (CN1 0%nat (or_introl eq_refl))
            | exact (CN1 2%nat (or_intror (or_introl eq_refl))) | exact (CN1 1%nat (or_intror (or_intror eq_refl)))]|].
    intros k' Hk'; destruct Hk' as [ -> | [ -> | -> ] ]; [exact (HB0 0%nat (or_introl eq_refl))
      | exact (HB0 2%nat (or_intror (or_introl eq_refl))) | exact (HB0 1%nat (or_intror (or_intror eq_refl)))].
Qed.

(** [push_post] at the slot [pos] the walk took, with no charge *)
Lemma push0_post : forall (Σ : rtsA) (m m' : mem) (k : nat) (pos usp lo : Z),
  ART_A Σ m -> (k = 0 \/ k = 2 \/ k = 1)%nat -> 0 <= pos < NF (Z.of_nat k) ->
  nth (Z.to_nat pos) (fss_flags (fs_of Σ k)) 1 = 0 -> 1 <= credit Σ -> (length (frames Σ) < FRAMES_MAX)%nat ->
  l_ACEIL (lay Σ) <= lo -> lo + 208 <= usp -> usp <= USTACK_TOP ->
  munch (sm_W (Z.of_nat k) (l_FSB (lay Σ)) pos usp) m m' -> wmono asegs m m' ->
  fs_hint (l_FSB (lay Σ)) (Z.of_nat k) m' 0 -> fs_const (l_FSB (lay Σ)) m' ->
  fs_flags (l_FSB (lay Σ)) (Z.of_nat k) m' (upd (fss_flags (fs_of Σ k)) (Z.to_nat pos) 1) ->
  wr_at asegs m' (frame_addr (l_FSB (lay Σ)) (Z.of_nat k) pos) (fsz (Z.of_nat k)) ->
  rw_cells asegs m' (frame_addr (l_FSB (lay Σ)) (Z.of_nat k) pos + fsz (Z.of_nat k) - 8)
    [C8 (Z_to_bv 64 (fl_base (l_FSB (lay Σ)) (Z.of_nat k) + pos))] ->
  wr_at asegs m' (shad (frame_addr (l_FSB (lay Σ)) (Z.of_nat k) pos)) (fsz (Z.of_nat k) / 8) ->
  fs_free_frames (l_FSB (lay Σ)) (Z.of_nat k) m' (upd (fss_flags (fs_of Σ k)) (Z.to_nat pos) 1) ->
  ART_A (fs_push0 Σ k (upd (fss_flags (fs_of Σ k)) (Z.to_nat pos) 1) (frame_addr (l_FSB (lay Σ)) (Z.of_nat k) pos)) m'
  /\ rt_pres (live Σ) (frames Σ) usp m m'
  /\ wr_at asegs m' (frame_addr (l_FSB (lay Σ)) (Z.of_nat k) pos) (fs_size k - 8)
  /\ wr_at asegs m' (shad (frame_addr (l_FSB (lay Σ)) (Z.of_nat k) pos)) (fs_size k / 8).
Proof.
  intros Σ m m' k pos usp lo HA Hk Hpos Hfree Hcr Hlen Hlo Husp Husp2 MU WM Ph Pc Pf Pw Pl Ps Pr.
  assert (NFp : 0 < NF (Z.of_nat k)) by (unfold NF; apply Z.pow_pos_nonneg; lia).
  set (j := (pos - fss_hint (fs_of Σ k)) mod NF (Z.of_nat k)).
  assert (Hj : 0 <= j < NF (Z.of_nat k)) by (apply Z.mod_pos_bound; exact NFp).
  assert (EP : (fss_hint (fs_of Σ k) + j) mod NF (Z.of_nat k) = pos).
  { unfold j. rewrite Zplus_mod_idemp_r. replace (fss_hint (fs_of Σ k) + (pos - fss_hint (fs_of Σ k))) with pos by lia.
    apply Z.mod_small; exact Hpos. }
  pose proof (push_post Σ m m' k j usp lo HA Hk Hj ltac:(rewrite EP; exact Hfree) Hcr Hlen Hlo Husp Husp2
                ltac:(rewrite EP; exact MU) WM Ph Pc ltac:(rewrite EP; exact Pf) ltac:(rewrite EP; exact Pw)
                ltac:(rewrite EP; exact Pl) ltac:(rewrite EP; exact Ps) ltac:(rewrite EP; exact Pr)) as X.
  rewrite EP in X. destruct X as (ART' & PRES & W1 & W2).
  split; [| split; [exact PRES | split; [exact W1 | exact W2]]].
  destruct HA as (WS & _).
  exact (push0_reset Σ k _ _ _ m' Hk WS ART').
Qed.

(** The credit-free push's invariant, by hand from Σ's (RTA's [push_wf] charges a credit, so it is not used). *)
Ltac p0_class_wf LEN FAk HBk NB' CNk FL Hlen :=
  split; [split; [rewrite upd_length; exact LEN | apply Forall_upd; [exact FAk | right; reflexivity]]|];
  split; [exact HBk | rewrite NB'; lia].

Lemma push0_wf : forall Σ k pos, (k = 0 \/ k = 2 \/ k = 1)%nat -> rt_wf Σ ->
  0 <= pos < NF (Z.of_nat k) -> nth (Z.to_nat pos) (fss_flags (fs_of Σ k)) 1 = 0 ->
  (length (frames Σ) < FRAMES_MAX)%nat ->
  rt_wf (fs_push0 Σ k (upd (fss_flags (fs_of Σ k)) (Z.to_nat pos) 1) (frame_addr (l_FSB (lay Σ)) (Z.of_nat k) pos)).
Proof.
  intros Σ k pos Hk WS Hpos Hfree Hlen.
  destruct WS as (L0 & R0 & V0 & S0 & Q0 & F0 & B0 & D0 & N0 & T0 & I0 & C0).
  destruct F0 as (G0 & G2 & G4 & FA & ND & LN & CN & HB).
  assert (OKk : flags_ok (Z.of_nat k) (fss_flags (fs_of Σ k)) /\ 0 <= fss_hint (fs_of Σ k) < 2 ^ 61
                /\ Z.of_nat (nbusy (fss_flags (fs_of Σ k))) <= 16)
    by (destruct Hk as [ E | [ E | E ] ]; subst k; assumption).
  destruct OKk as ((LEN & FAk) & HBk & NBk).
  assert (Hpl : (Z.to_nat pos < length (fss_flags (fs_of Σ k)))%nat) by lia.
  assert (NB' : nbusy (upd (fss_flags (fs_of Σ k)) (Z.to_nat pos) 1) = S (nbusy (fss_flags (fs_of Σ k))))
    by (apply nbusy_upd0to1; [exact Hpl | exact Hfree]).
  pose proof (CN k Hk) as CNk.
  pose proof (filter_len_le (fun fk : Z * nat => Nat.eqb (snd fk) k) (frames Σ)) as FL.
  unfold FRAMES_MAX in Hlen.
  assert (NIN : ~ In (frame_addr (l_FSB (lay Σ)) (Z.of_nat k) pos, k) (frames Σ)).
  { intros IN. rewrite Forall_forall in FA. destruct (FA _ IN) as (_ & p & Hp & Hf & Hn). cbn [fst snd] in Hp, Hf, Hn.
    apply frame_addr_inj in Hf; [| destruct Hk as [ E | [ E | E ] ]; subst k; cbn; lia]. subst p.
    rewrite (nth_indep_Z _ _ 0 1 Hpl) in Hn. congruence. }
  assert (OTH : forall p, nth (Z.to_nat p) (fss_flags (fs_of Σ k)) 0 = 1 ->
                nth (Z.to_nat p) (upd (fss_flags (fs_of Σ k)) (Z.to_nat pos) 1) 0 = 1).
  { intros p Hn. rewrite nth_upd_other; [exact Hn|]. intros E'. rewrite <- E' in Hn.
    rewrite (nth_indep_Z _ _ 0 1 Hpl) in Hn. congruence. }
  assert (NEW : nth (Z.to_nat pos) (upd (fss_flags (fs_of Σ k)) (Z.to_nat pos) 1) 0 = 1)
    by (apply nth_upd_same; exact Hpl).
  assert (ND' : NoDup ((frame_addr (l_FSB (lay Σ)) (Z.of_nat k) pos, k) :: frames Σ)).
  { apply NoDup_ListNoDup. constructor; [exact NIN | apply NoDup_ListNoDup; exact ND]. }
  destruct Hk as [ E | [ E | E ] ]; subst k;
  (split; [exact L0|]); (split; [exact R0|]); (split; [exact V0|]); (split; [exact S0|]); (split; [exact Q0|]);
  (split; [| split; [exact B0 | split; [exact D0 | split; [exact N0 | split; [exact T0 | split; [exact I0 | exact C0]]]]]]).
  - split; [p0_class_wf LEN FAk HBk NB' CNk FL Hlen|]. split; [exact G2|]. split; [exact G4|].
    split; [constructor; [split; [left; reflexivity | exists pos; split; [exact Hpos | split; [reflexivity | exact NEW]]]
            | eapply Forall_impl; [| exact FA]; intros [f1 c1] (Hc & p & Hp & Hf & Hn); split; [exact Hc|];
              exists p; split; [exact Hp|]; split; [exact Hf|]; cbn [snd fst] in *;
              destruct Hc as [ E | [ E | E ] ]; subst c1; [exact (OTH p Hn) | exact Hn | exact Hn]]|].
    split; [exact ND'|]. split; [unfold fs_push0; cbn [frames length]; lia|].
    split; [intros k' Hk'; unfold fs_push0; cbn [frames]; rewrite filter_cons_class; destruct Hk' as [ E | [ E | E ] ]; subst k'; cbn [Nat.eqb length];
            [rewrite NB'; pose proof (CN 0%nat (or_introl eq_refl)) as C; lia
            | exact (CN 2%nat (or_intror (or_introl eq_refl))) | exact (CN 1%nat (or_intror (or_intror eq_refl)))]|].
    intros k' Hk'; destruct Hk' as [ E | [ E | E ] ]; subst k';
      [exact (HB 0%nat (or_introl eq_refl)) | exact (HB 2%nat (or_intror (or_introl eq_refl)))
      | exact (HB 1%nat (or_intror (or_intror eq_refl)))].
  - split; [exact G0|]. split; [p0_class_wf LEN FAk HBk NB' CNk FL Hlen|]. split; [exact G4|].
    split; [constructor; [split; [right; left; reflexivity | exists pos; split; [exact Hpos | split; [reflexivity | exact NEW]]]
            | eapply Forall_impl; [| exact FA]; intros [f1 c1] (Hc & p & Hp & Hf & Hn); split; [exact Hc|];
              exists p; split; [exact Hp|]; split; [exact Hf|]; cbn [snd fst] in *;
              destruct Hc as [ E | [ E | E ] ]; subst c1; [exact Hn | exact (OTH p Hn) | exact Hn]]|].
    split; [exact ND'|]. split; [unfold fs_push0; cbn [frames length]; lia|].
    split; [intros k' Hk'; unfold fs_push0; cbn [frames]; rewrite filter_cons_class; destruct Hk' as [ E | [ E | E ] ]; subst k'; cbn [Nat.eqb length];
            [exact (CN 0%nat (or_introl eq_refl))
            | rewrite NB'; pose proof (CN 2%nat (or_intror (or_introl eq_refl))) as C; lia
            | exact (CN 1%nat (or_intror (or_intror eq_refl)))]|].
    intros k' Hk'; destruct Hk' as [ E | [ E | E ] ]; subst k';
      [exact (HB 0%nat (or_introl eq_refl)) | exact (HB 2%nat (or_intror (or_introl eq_refl)))
      | exact (HB 1%nat (or_intror (or_intror eq_refl)))].
  - split; [exact G0|]. split; [exact G2|]. split; [p0_class_wf LEN FAk HBk NB' CNk FL Hlen|].
    split; [constructor; [split; [right; right; reflexivity | exists pos; split; [exact Hpos | split; [reflexivity | exact NEW]]]
            | eapply Forall_impl; [| exact FA]; intros [f1 c1] (Hc & p & Hp & Hf & Hn); split; [exact Hc|];
              exists p; split; [exact Hp|]; split; [exact Hf|]; cbn [snd fst] in *;
              destruct Hc as [ E | [ E | E ] ]; subst c1; [exact Hn | exact Hn | exact (OTH p Hn)]]|].
    split; [exact ND'|]. split; [unfold fs_push0; cbn [frames length]; lia|].
    split; [intros k' Hk'; unfold fs_push0; cbn [frames]; rewrite filter_cons_class; destruct Hk' as [ E | [ E | E ] ]; subst k'; cbn [Nat.eqb length];
            [exact (CN 0%nat (or_introl eq_refl)) | exact (CN 2%nat (or_intror (or_introl eq_refl)))
            | rewrite NB'; pose proof (CN 1%nat (or_intror (or_intror eq_refl))) as C; lia]|].
    intros k' Hk'; destruct Hk' as [ E | [ E | E ] ]; subst k';
      [exact (HB 0%nat (or_introl eq_refl)) | exact (HB 2%nat (or_intror (or_introl eq_refl)))
      | exact (HB 1%nat (or_intror (or_intror eq_refl)))].
Qed.

(** [push0_post] with NO credit premise: the representation from RTA's [push_fs_rep] (which takes no credit), the
    rest of ART carried across the push's change set, and the invariant from [push0_wf]. *)
Lemma push0_art : forall (Σ : rtsA) (m m' : mem) (k : nat) (pos usp lo : Z),
  ART_A Σ m -> (k = 0 \/ k = 2 \/ k = 1)%nat -> 0 <= pos < NF (Z.of_nat k) ->
  nth (Z.to_nat pos) (fss_flags (fs_of Σ k)) 1 = 0 -> (length (frames Σ) < FRAMES_MAX)%nat ->
  l_ACEIL (lay Σ) <= lo -> lo + 208 <= usp -> usp <= USTACK_TOP ->
  munch (sm_W (Z.of_nat k) (l_FSB (lay Σ)) pos usp) m m' -> wmono asegs m m' ->
  fs_hint (l_FSB (lay Σ)) (Z.of_nat k) m' 0 -> fs_const (l_FSB (lay Σ)) m' ->
  fs_flags (l_FSB (lay Σ)) (Z.of_nat k) m' (upd (fss_flags (fs_of Σ k)) (Z.to_nat pos) 1) ->
  wr_at asegs m' (frame_addr (l_FSB (lay Σ)) (Z.of_nat k) pos) (fsz (Z.of_nat k)) ->
  rw_cells asegs m' (frame_addr (l_FSB (lay Σ)) (Z.of_nat k) pos + fsz (Z.of_nat k) - 8)
    [C8 (Z_to_bv 64 (fl_base (l_FSB (lay Σ)) (Z.of_nat k) + pos))] ->
  wr_at asegs m' (shad (frame_addr (l_FSB (lay Σ)) (Z.of_nat k) pos)) (fsz (Z.of_nat k) / 8) ->
  fs_free_frames (l_FSB (lay Σ)) (Z.of_nat k) m' (upd (fss_flags (fs_of Σ k)) (Z.to_nat pos) 1) ->
  ART_A (fs_push0 Σ k (upd (fss_flags (fs_of Σ k)) (Z.to_nat pos) 1) (frame_addr (l_FSB (lay Σ)) (Z.of_nat k) pos)) m'.
Proof.
  intros Σ m m' k pos usp lo HA Hk Hpos Hfree Hlen Hlo Husp Husp2 MU WM Ph Pc Pf Pw Pl Ps Pr.
  assert (NFp : 0 < NF (Z.of_nat k)) by (unfold NF; apply Z.pow_pos_nonneg; lia).
  set (j := (pos - fss_hint (fs_of Σ k)) mod NF (Z.of_nat k)).
  assert (Hj : 0 <= j < NF (Z.of_nat k)) by (apply Z.mod_pos_bound; exact NFp).
  assert (EP : (fss_hint (fs_of Σ k) + j) mod NF (Z.of_nat k) = pos).
  { unfold j. rewrite Zplus_mod_idemp_r. replace (fss_hint (fs_of Σ k) + (pos - fss_hint (fs_of Σ k))) with pos by lia.
    apply Z.mod_small; exact Hpos. }
  assert (FR : fs_rep (fs_push Σ k (mkFs (fss_hint (fs_of Σ k) + j + 1)
                 (upd (fss_flags (fs_of Σ k)) (Z.to_nat ((fss_hint (fs_of Σ k) + j) mod NF (Z.of_nat k))) 1))
                 (frame_addr (l_FSB (lay Σ)) (Z.of_nat k) ((fss_hint (fs_of Σ k) + j) mod NF (Z.of_nat k)))) m').
  { apply (push_fs_rep Σ m m' k j usp lo HA Hk Hj); first [rewrite EP; assumption | assumption]. }
  rewrite EP in FR.
  assert (BF : ART_but_fs Σ m').
  { eapply ART_transport_but_fs; [exact HA | | exact WM | ].
    - apply (push_munch Σ m m' k j usp lo HA Hk Hj); first [rewrite EP; assumption | assumption].
    - apply art_avoid_but_fs_app; [exact (fsb_avoid Σ m HA) |].
      apply art_avoid_but_fs_app; [exact (fshad_avoid Σ m HA) | exact (stack_avoid Σ m HA)]. }
  pose proof (push0_wf Σ k pos Hk (proj1 HA) Hpos Hfree Hlen) as WF.
  destruct Hk as [ E | [ E | E ] ]; subst k; exact (ART_of_but_fs _ m' WF BF FR).
Qed.
