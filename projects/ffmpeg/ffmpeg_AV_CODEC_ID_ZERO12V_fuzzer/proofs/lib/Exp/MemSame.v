(* A symbolic run that rewrites bytes with the values they already had leaves them as they were: a checker on the
   memory descriptions before and after, and its soundness. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YP0m YP09.
Import ListNotations.
Open Scope Z_scope.
Definition cval_eqb (a b : cval) : bool :=
match a, b with
| CVal w x, CVal w' y => N.eqb w w' && sv_eqb x y
| CZero n, CZero n' => Z.eqb n n'
| _, _ => false
end.
Lemma cval_eqb_eq : forall a b, cval_eqb a b = true -> a = b.
Proof.
intros [w x| n | n | d s n] [w' y| n' | n' | d' s' n']; cbn; try discriminate.
- intros H. apply andb_prop in H as [H1 H2]. apply N.eqb_eq in H1. apply sv_eqb_eq in H2. subst. reflexivity.
- intros H. apply Z.eqb_eq in H. subst. reflexivity.
Qed.
Definition chunk_in (cs : list chunk) (c : chunk) : bool :=
existsb (fun c0 => (c_off c0 =? c_off c) && cval_eqb (c_val c0) (c_val c)) cs.
Definition covers (cs : list chunk) (o : Z) : bool :=
existsb (fun c => (c_off c <=? o) && (o <? c_off c + c_len c)) cs.
Fixpoint offs (lo : Z) (n : nat) : list Z := match n with O => [] | S n' => lo :: offs (lo + 1) n' end.
Lemma In_offs : forall n lo o, lo <= o < lo + Z.of_nat n -> In o (offs lo n).
Proof.
induction n as [|n IH]; intros lo o H; cbn; [lia|].
destruct (Z.eq_dec lo o) as [->|Hne]; [left; reflexivity | right; apply IH; lia].
Qed.
Definition region_same (r r' : region) : bool :=
forallb (chunk_in (r_chunks r)) (r_chunks r') &&
forallb (covers (r_chunks r')) (offs (r_wlo r') (Z.to_nat (r_whi r' - r_wlo r'))).
Fixpoint mem_same (rs rs' : smem) : bool :=
match rs, rs' with
| [], [] => true
| r :: t, r' :: t' => region_same r r' && mem_same t t'
| _, _ => false
end.
Section s. Context {fx : FPState}.
Variable segs : list Segment.
Lemma region_same_sound : forall E m m' r r' o,
  region_ok segs E m r -> region_ok segs E m' r' -> skel r' = skel r -> region_same r r' = true ->
  r_wlo r <= o < r_whi r ->
  mbyte segs m' (base_val E (r_base r) + o) = mbyte segs m (base_val E (r_base r) + o).
Proof.
intros E m m' r r' o Hr Hr' Hsk Hs Ho.
unfold skel in Hsk. injection Hsk as Eb Elo Ehi Ewlo Ewhi.
apply andb_prop in Hs as [Hin Hcov].
rewrite forallb_forall in Hin, Hcov.
assert (Hc : covers (r_chunks r') o = true) by (apply Hcov, In_offs; lia).
unfold covers in Hc. apply existsb_exists in Hc as (c' & Hc'in & Hc'o).
apply andb_prop in Hc'o as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2.
pose proof (Hin c' Hc'in) as Hm. unfold chunk_in in Hm. apply existsb_exists in Hm as (c0 & Hc0in & Hc0).
apply andb_prop in Hc0 as [E1 E2]. apply Z.eqb_eq in E1. apply cval_eqb_eq in E2.
destruct Hr as (_ & _ & _ & Hch). destruct Hr' as (_ & _ & _ & Hch').
rewrite Forall_forall in Hch, Hch'.
pose proof (Hch' c' Hc'in (o - c_off c') ltac:(lia)) as (b' & Hb'1 & Hb'2).
assert (Hl : c_len c0 = c_len c') by (unfold c_len; rewrite E2; reflexivity).
pose proof (Hch c0 Hc0in (o - c_off c') ltac:(rewrite Hl; lia)) as (b & Hb1 & Hb2).
rewrite Eb in Hb'1, Hb'2. rewrite E1, E2 in Hb1. rewrite E1 in Hb2.
rewrite Hb1 in Hb'1. injection Hb'1 as <-.
replace (base_val E (r_base r) + o) with (base_val E (r_base r) + c_off c' + (o - c_off c')) by lia.
rewrite Hb'2, Hb2. reflexivity.
Qed.
Theorem mem_same_sound : forall E m m' rs rs',
  Forall (region_ok segs E m) rs -> Forall (region_ok segs E m') rs' ->
  skeleton rs' = skeleton rs -> mem_same rs rs' = true ->
  forall a, in_wrange E rs a -> mbyte segs m' a = mbyte segs m a.
Proof.
induction rs as [|r t IH]; intros [|r' t'] Hr Hr' Hsk Hs a Ha; cbn in Hs; try discriminate.
- destruct Ha as (x & [] & _).
- pose proof (Forall_inv Hr) as Hr1. pose proof (Forall_inv_tail Hr) as Hrt.
  pose proof (Forall_inv Hr') as Hr1'. pose proof (Forall_inv_tail Hr') as Hrt'.
  assert (Hsk1 : skel r' = skel r) by (cbn [skeleton map] in Hsk; injection Hsk; intros; unfold skel; congruence).
  assert (Hskt : skeleton t' = skeleton t) by (cbn [skeleton map] in Hsk; injection Hsk; intros; assumption).
  apply andb_prop in Hs as [Hs1 Hst].
  destruct Ha as (x & [<- | Hx] & Hxa).
  + replace a with (base_val E (r_base r) + (a - base_val E (r_base r))) by lia.
    apply (region_same_sound E m m' r r'); [exact Hr1 | exact Hr1' | exact Hsk1 | exact Hs1 | lia].
  + apply (IH t'); auto. exists x. auto.
Qed.
Lemma in_wrange_dec : forall E rs a, {in_wrange E rs a} + {~ in_wrange E rs a}.
Proof.
intros E rs a. induction rs as [|r t IH].
- right. intros (x & [] & _).
- destruct (Z_le_dec (base_val E (r_base r) + r_wlo r) a) as [H1|H1];
  [destruct (Z_lt_dec a (base_val E (r_base r) + r_whi r)) as [H2|H2]|].
  + left. exists r. split; [left; reflexivity | lia].
  + destruct IH as [IH|IH]; [left; destruct IH as (x & Hx & Hxa); exists x; split; [right; exact Hx | exact Hxa]|].
    right. intros (x & [<- | Hx] & Hxa); [lia | apply IH; exists x; auto].
  + destruct IH as [IH|IH]; [left; destruct IH as (x & Hx & Hxa); exists x; split; [right; exact Hx | exact Hxa]|].
    right. intros (x & [<- | Hx] & Hxa); [lia | apply IH; exists x; auto].
Qed.
Lemma wrange_writable : forall E m' rs rs' a,
  Forall (region_ok segs E m') rs' -> skeleton rs' = skeleton rs -> in_wrange E rs a -> writable_at segs m' a.
Proof.
induction rs as [|r t IH]; intros [|r' t'] a Hr' Hsk Ha; try discriminate.
- destruct Ha as (x & [] & _).
- assert (Hs1 : skel r' = skel r) by (cbn [skeleton map] in Hsk; injection Hsk; intros; unfold skel; congruence).
  assert (Hst : skeleton t' = skeleton t) by (cbn [skeleton map] in Hsk; injection Hsk; intros; assumption).
  destruct Ha as (x & [<- | Hx] & Hxa).
  + pose proof (Forall_inv Hr') as (_ & _ & Hw & _). unfold skel in Hs1. injection Hs1 as Eb _ _ Ewlo Ewhi.
    replace a with (base_val E (r_base r') + (a - base_val E (r_base r'))) by lia.
    apply Hw. rewrite Eb, Ewlo, Ewhi. lia.
  + apply (IH t' a (Forall_inv_tail Hr') Hst). exists x. auto.
Qed.
End s.
