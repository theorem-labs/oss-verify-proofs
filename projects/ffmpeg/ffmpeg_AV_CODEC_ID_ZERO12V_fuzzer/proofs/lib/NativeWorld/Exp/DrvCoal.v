From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
(* Soundness of the frame coalescing (DrvDefs.coalesce): DrvSound's COAL. *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YP0m YP09.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvDefs.
Import ListNotations.
Open Scope Z_scope.
Section c.
Variable segs : list Segment.
Variable E : env.
Variable m : word -> option byte.

Lemma regions_wf_Forall : forall rs, regions_wf rs = true <-> Forall (fun r => region_wf r = true) rs.
Proof.
induction rs as [|r rs IH]; cbn; [split; auto|]. rewrite andb_true_iff, IH.
split; [intros [H1 H2]; constructor; assumption | intros H; inversion H; auto].
Qed.
Lemma all_disjoint_Forall : forall r rs, all_disjoint E r rs <-> Forall (extent_disjoint E r) rs.
Proof.
induction rs as [|x rs IH]; cbn; [split; auto|]. rewrite IH.
split; [intros [H1 H2]; constructor; assumption | intros H; inversion H; auto].
Qed.
Lemma Forall_perm {T} (P : T -> Prop) : forall l l', Permutation l l' -> Forall P l -> Forall P l'.
Proof. intros l l' Hp H. apply Forall_forall. intros x Hx. apply (proj1 (Forall_forall P l) H). eapply Permutation_in; [symmetry; exact Hp | exact Hx]. Qed.
Lemma ext_sym : forall a b, extent_disjoint E a b -> extent_disjoint E b a.
Proof. unfold extent_disjoint. intros a b [H|H]; [right|left]; exact H. Qed.
Lemma pairwise_perm : forall l l', Permutation l l' -> pairwise_disjoint E l -> pairwise_disjoint E l'.
Proof.
intros l l' Hp. induction Hp as [|x l l' Hp IH|x y l|l l' l'' H1 IH1 H2 IH2]; cbn; auto.
- intros [Ha Hl]. split; [| apply IH; exact Hl].
  apply all_disjoint_Forall. apply (Forall_perm _ l); [exact Hp|]. apply all_disjoint_Forall. exact Ha.
- intros [[Hyx Hy] [Hx Hl]]. split; [split; [apply ext_sym; exact Hyx | exact Hx] | split; assumption].
Qed.
Lemma mem_ok_perm : forall rs rs', Permutation rs rs' -> mem_ok segs E m rs -> mem_ok segs E m rs'.
Proof.
intros rs rs' Hp (Hw & Hok & Hpd). split; [| split].
- apply regions_wf_Forall. apply (Forall_perm _ rs); [exact Hp|]. apply regions_wf_Forall. exact Hw.
- apply (Forall_perm _ rs); assumption.
- apply (pairwise_perm rs); assumption.
Qed.

Lemma perm_filter {T} (f : T -> bool) : forall l, Permutation l (List.filter f l ++ List.filter (fun x => negb (f x)) l).
Proof.
induction l as [|x l IH]; cbn; [constructor|]. destruct (f x); cbn.
- constructor. exact IH.
- eapply perm_trans; [apply perm_skip; exact IH|]. apply Permutation_middle.
Qed.
Lemma perm_ins : forall r l, Permutation (r :: l) (ins_lo r l).
Proof.
intros r l. induction l as [|x l IH]; cbn; [constructor; constructor|].
destruct (r_lo r <=? r_lo x); [reflexivity|]. eapply perm_trans; [apply perm_swap | apply perm_skip; exact IH].
Qed.
Lemma perm_sort : forall l, Permutation l (sort_lo l).
Proof. induction l as [|x l IH]; cbn; [constructor|]. eapply perm_trans; [apply perm_skip; exact IH | apply perm_ins]. Qed.

Definition adj (r1 r2 : region) : Prop :=
r_base r1 = r_base r2 /\ r_hi r1 = r_lo r2 /\ r_wlo r1 = r_lo r1 /\ r_whi r1 = r_hi r1 /\
r_wlo r2 = r_lo r2 /\ r_whi r2 = r_hi r2 /\ r_lo r1 < r_hi r1 /\ r_lo r2 < r_hi r2.
Lemma ext_merge : forall r0 r1 r2, adj r1 r2 -> r_lo r0 < r_hi r0 ->
extent_disjoint E r0 r1 -> extent_disjoint E r0 r2 -> extent_disjoint E r0 (merge2 r1 r2).
Proof.
intros r0 r1 r2 (Hb & Hh & _ & _ & _ & _ & H1 & H2) H0 D1 D2. unfold extent_disjoint, merge2 in *.
cbn [r_base r_lo r_hi] in *. rewrite Hb in D1 |- *. lia.
Qed.
Lemma all_disjoint_merge : forall r1 r2 t, adj r1 r2 -> forallb nonempty t = true ->
all_disjoint E r1 t -> all_disjoint E r2 t -> all_disjoint E (merge2 r1 r2) t.
Proof.
intros r1 r2 t Ha. induction t as [|x t IH]; cbn; [auto|]. intros Hn [D1 T1] [D2 T2].
apply andb_true_iff in Hn as [Hx Hn]. unfold nonempty in Hx. apply Z.ltb_lt in Hx.
split; [| apply IH; assumption]. apply ext_sym. apply ext_merge; [exact Ha | exact Hx | apply ext_sym; exact D1 | apply ext_sym; exact D2].
Qed.
Lemma mem_ok_merge2 : forall r1 r2 t, adj r1 r2 -> forallb nonempty t = true ->
mem_ok segs E m (r1 :: r2 :: t) -> mem_ok segs E m (merge2 r1 r2 :: t).
Proof.
intros r1 r2 t Ha Hn (Hw & Hok & Hpd). pose proof Ha as (Hb & Hh & W1 & W2 & W3 & W4 & L1 & L2).
cbn [regions_wf] in Hw. apply andb_true_iff in Hw as [Hw1 Hw]. apply andb_true_iff in Hw as [Hw2 Hw].
inversion Hok as [|x l O1 Hok']; subst. inversion Hok' as [|x l O2 Hok'']; subst.
destruct Hpd as [[_ A1] [A2 Hpd]].
split; [| split].
- cbn [regions_wf]. rewrite Hw, andb_true_r. unfold region_wf, merge2 in *; cbn [r_lo r_hi r_wlo r_whi r_chunks] in *.
  apply andb_true_iff in Hw1 as [_ C1]. apply andb_true_iff in Hw2 as [_ C2].
  apply andb_true_iff. split; [apply andb_true_iff; split; [apply Z.leb_le; lia | apply orb_true_iff; right; apply andb_true_iff; split; apply Z.leb_le; lia]|].
  rewrite forallb_app. apply andb_true_iff. split.
  + apply forallb_forall. intros c Hc.
    pose proof (proj1 (forallb_forall _ _) C1 c Hc) as Hc1. unfold chunk_inside in *; cbn [r_lo r_hi] in *.
    repeat rewrite andb_true_iff in *. destruct Hc1 as ((X1 & X2) & X3). apply Z.leb_le in X1. apply Z.leb_le in X2.
    split; [split; apply Z.leb_le; lia | exact X3].
  + apply forallb_forall. intros c Hc.
    pose proof (proj1 (forallb_forall _ _) C2 c Hc) as Hc1. unfold chunk_inside in *; cbn [r_lo r_hi] in *.
    repeat rewrite andb_true_iff in *. destruct Hc1 as ((X1 & X2) & X3). apply Z.leb_le in X1. apply Z.leb_le in X2.
    split; [split; apply Z.leb_le; lia | exact X3].
- constructor; [| exact Hok''].
  destruct O1 as (P1 & P2 & P3 & P4). destruct O2 as (Q1 & Q2 & Q3 & Q4).
  unfold region_ok, merge2; cbn [r_base r_lo r_hi r_wlo r_whi r_chunks]. rewrite <- Hb in Q1, Q2, Q3, Q4.
  split; [lia|]. split; [lia|]. split.
  + intros o Ho. destruct (Z_lt_dec o (r_hi r1)); [apply P3; lia | apply Q3; lia].
  + apply Forall_app. split; assumption.
- split; [| exact Hpd]. apply all_disjoint_merge; assumption.
Qed.

Definition full0P (r : region) : Prop := full0 r = true.
Lemma full0_merge : forall r1 r2, full0 r1 = true -> full0 r2 = true -> r_hi r1 = r_lo r2 -> full0 (merge2 r1 r2) = true /\ adj r1 r2.
Proof.
intros r1 r2 H1 H2 Hh. unfold full0, merge2 in *. repeat rewrite andb_true_iff in *. cbn [r_base r_lo r_hi r_wlo r_whi].
destruct H1 as (((B1 & X1) & Y1) & Z1). destruct H2 as (((B2 & X2) & Y2) & Z2).
apply Z.eqb_eq in X1, Y1, X2, Y2. apply Z.ltb_lt in Z1, Z2.
assert (Eb : r_base r1 = r_base r2).
{ destruct (r_base r1) as [a|], (r_base r2) as [b|]; cbn in B1, B2; try discriminate.
  apply Nat.eqb_eq in B1, B2. subst. reflexivity. }
split; [split; [split; [split; [exact B1 | apply Z.eqb_refl] | apply Z.eqb_refl] | apply Z.ltb_lt; lia] |].
unfold adj. repeat split; first [exact Eb | lia].
Qed.

(* merging inside a list whose other regions are nonempty; the result is still disjoint from what the input was *)
Lemma merge_adj_ok : forall fuel F R, Forall full0P F -> forallb nonempty (F ++ R) = true ->
mem_ok segs E m (F ++ R) ->
mem_ok segs E m (merge_adj fuel F ++ R) /\ Forall full0P (merge_adj fuel F) /\ forallb nonempty (merge_adj fuel F ++ R) = true /\
(forall r0, r_lo r0 < r_hi r0 -> all_disjoint E r0 (F ++ R) -> all_disjoint E r0 (merge_adj fuel F ++ R)).
Proof.
induction fuel as [|f IH]; intros F R HF Hn HM; cbn [merge_adj]; [auto|].
destruct F as [|r1 [|r2 t]]; [auto | auto|].
inversion HF as [|x l F1 HF']; subst. inversion HF' as [|x l F2 Ht]; subst.
destruct (r_hi r1 =? r_lo r2) eqn:Hh.
- apply Z.eqb_eq in Hh. destruct (full0_merge r1 r2 F1 F2 Hh) as (Fm & Ha).
  cbn [app] in Hn, HM |- *. cbn [forallb] in Hn. apply andb_true_iff in Hn as [N1 Hn]. apply andb_true_iff in Hn as [N2 Hn].
  assert (HM' : mem_ok segs E m (merge2 r1 r2 :: t ++ R)) by (apply mem_ok_merge2; assumption).
  assert (Hn' : forallb nonempty ((merge2 r1 r2 :: t) ++ R) = true).
  { cbn [app forallb]. rewrite Hn, andb_true_r. unfold nonempty, merge2. cbn. apply Z.ltb_lt.
    unfold full0 in Fm. repeat rewrite andb_true_iff in Fm. destruct Fm as (_ & Z3). apply Z.ltb_lt in Z3. exact Z3. }
  destruct (IH (merge2 r1 r2 :: t) R (@Forall_cons _ full0P _ _ Fm Ht) Hn' HM') as (M1 & M2 & M3 & M4).
  split; [exact M1|]. split; [exact M2|]. split; [exact M3|].
  intros r0 H0 [D1 [D2 D]]. apply M4; [exact H0|]. split; [| exact D]. apply ext_merge; assumption.
- cbn [app] in Hn, HM |- *.
  assert (HMt : mem_ok segs E m ((r2 :: t) ++ R)).
  { destruct HM as (Hw & Hok & Hpd). cbn [regions_wf] in Hw. apply andb_true_iff in Hw as [_ Hw].
    inversion Hok; subst. destruct Hpd as [_ Hpd]. split; [exact Hw | split; assumption]. }
  cbn [forallb] in Hn. apply andb_true_iff in Hn as [N1 Hn].
  destruct (IH (r2 :: t) R HF' Hn HMt) as (M1 & M2 & M3 & M4).
  split; [| split; [constructor; assumption | split]].
  + destruct HM as (Hw & Hok & Hpd). destruct M1 as (Hw' & Hok' & Hpd'). cbn [regions_wf] in Hw. apply andb_true_iff in Hw as [Hw1 _].
    inversion Hok; subst. destruct Hpd as [Hall _].
    split; [cbn [regions_wf]; rewrite Hw1; exact Hw' | split; [constructor; assumption |]].
    split; [| exact Hpd']. apply M4; [unfold nonempty in N1; apply Z.ltb_lt; exact N1 | exact Hall].
  + cbn [app forallb]. rewrite N1. exact M3.
  + intros r0 H0 [D1 D]. split; [exact D1 | apply M4; assumption].
Qed.

Theorem mem_ok_coalesce : forall rs, mem_ok segs E m rs -> mem_ok segs E m (coalesce rs).
Proof.
intros rs HM. unfold coalesce. destruct (forallb nonempty rs) eqn:Hn; [|exact HM].
set (F := sort_lo (List.filter full0 rs)). set (R := List.filter (fun r => negb (full0 r)) rs).
assert (HP : Permutation rs (F ++ R)).
{ eapply perm_trans; [apply perm_filter with (f := full0)|]. apply Permutation_app_tail. apply perm_sort. }
assert (HF : Forall full0P F).
{ apply (Forall_perm _ (List.filter full0 rs)); [apply perm_sort|]. apply Forall_forall. intros x Hx.
  apply filter_In in Hx as [_ Hx]. exact Hx. }
assert (Hn' : forallb nonempty (F ++ R) = true).
{ apply forallb_forall. intros x Hx. apply (proj1 (forallb_forall _ _) Hn). eapply Permutation_in; [symmetry; exact HP | exact Hx]. }
exact (proj1 (merge_adj_ok (length rs) F R HF Hn' (mem_ok_perm rs _ HP HM))).
Qed.
End c.
Print Assumptions mem_ok_coalesce.

End NativeWorldImage.
