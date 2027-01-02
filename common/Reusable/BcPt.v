(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-12: made from projects/omx-clap-core/fuzz_state/proofs/lib/Reusable/YK0d.v at
   a8cc535bbc1c7a8e3dd54171328c87334bfc5f9a, SHA-256 b58bfab1d444e77c43bc21d7bc2764abe322a0a3ecd927ebb2d9df4d7fd7a3d3;
   its module paths are those of the shared proof library. *)
(* Modified by Theorem Labs, 2026-12: made from common/Reusable/YK0d.v,
   SHA-256 ddc584ad61aabe8429f06bb4742910ec4d5540710a7e15a8d9f53d9b7a177183;
   common/Reusable/YK0e.v,
   SHA-256 c3a8de92a23ce7583de3f1a715e340f676ce26e237a07e7bf613e26c8e040952;
   common/Reusable/YK0c.v,
   SHA-256 3da33fda381236f409a4305ed74635ea9928d498c1649477568015c0e195e2dd.
   The tactic [bpt] and most proofs follow YK0d.v, the proofs on ranges that are apart also YK0e.v, and two proofs on
   sums YK0c.v; the statements are point by point here, not on functions. *)
(* The indexed range functions of YK0d.v (...B, over [mkbc]) equal the plain ones of YK0c.v,
   point by point, for an index built from the facts of the knowledge only.

   WHY: YK0d.v proves these equalities as equalities of functions (its lemmas ..._eqf), with
   functional extensionality, and for an index over the whole knowledge.  A certificate that is
   computed with the indexed functions and stated with the plain ones needs them without that
   axiom.  The lemma [x_pt] here follows [xB_eqf] and [xB_eqf0] there, and the tactic [bpt]
   follows [beq_crush]. *)
From OSSVerify.Common.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Common.Reusable Require Import YK11 YK0c YK0d.
From OSSVerify.Common.Reusable Require Import ApartTab.
Import ListNotations.
Import AX2. Import AX2B.
Open Scope Z_scope.
Local Ltac bpt := repeat (first [ reflexivity | progress (autorewrite with bcp) | progress (cbv zeta)
| lazymatch goal with
| |- ?L = _ => lazymatch L with
| (if ?c then _ else _) => destruct c
| (match ?x with _ => _ end) => destruct x
end end ]).
Section Pt.
Variables (bc : bctx) (k : list kentry).
Hypothesis Hri : forall e, find_rangeI (bc_ri bc) e = find_range (facts_of k) e.
Hypothesis Hffk : bc_ffk bc = facts_of k.
#[local] Hint Rewrite Hri Hffk : bcp.
Lemma erange_f_pt : forall fuel e, erange_fB fuel bc e = erange_f fuel (facts_of k) e.
Proof.
intros fuel. induction fuel as [|f IH]; intros e; [reflexivity|]. cbn [erange_fB erange_f]. rewrite Hri.
rewrite (lin_range_ext (erange_fB f bc) (erange_f f (facts_of k)) _ _ IH).
destruct e as [z|n|op a b|op a b|op a b|op a b|sx lo n a|sx n i w]; try destruct op; rewrite ?IH; reflexivity.
Qed.
#[local] Hint Rewrite erange_f_pt : bcp.
Lemma erange0_pt : forall e, erange0B bc e = erange0 k e. Proof. intros. apply erange_f_pt. Qed.
#[local] Hint Rewrite erange0_pt : bcp.
Lemma erange_pt : forall e, erangeB bc e = erange k e.
Proof. intros. unfold erangeB, erange. rewrite erange0_pt. destruct (deand e) as [e' s]. rewrite erange0_pt.
reflexivity. Qed.
#[local] Hint Rewrite erange_pt : bcp.
Lemma lrange_pt : forall c ts, lin_range (erangeB bc) c ts = lin_range (erange k) c ts. Proof. intros.
apply lin_range_ext. exact erange_pt. Qed.
#[local] Hint Rewrite lrange_pt : bcp.
Lemma base_range_pt : forall e, base_rangeB bc e = base_range k e.
Proof. intros. unfold base_rangeB, base_range. destruct e; autorewrite with bcp; reflexivity. Qed.
#[local] Hint Rewrite base_range_pt : bcp.
Lemma ealign_pt : forall e, ealignB bc e = ealign k e. Proof. intros. unfold ealignB, ealign. autorewrite with bcp.
reflexivity. Qed.
#[local] Hint Rewrite ealign_pt : bcp.
Lemma lin_nowrap_pt : forall e, lin_nowrapB bc e = lin_nowrap k e. Proof. intros. unfold lin_nowrapB, lin_nowrap. bpt.
Qed.
#[local] Hint Rewrite lin_nowrap_pt : bcp.
Lemma srl_expand_pt : forall ts, srl_expandB bc ts = srl_expand k ts.
Proof.
intros ts. induction ts as [|[q a] rest IH]; [reflexivity|]. cbn [srl_expandB srl_expand]. rewrite IH.
destruct (srl_expand k rest) as [c ts']. destruct a as [z|n|op a b|op a b|op a b|op a b|sx lo n a|sx n i w]; try
reflexivity.
destruct op; try reflexivity; destruct b; autorewrite with bcp; reflexivity.
Qed.
#[local] Hint Rewrite srl_expand_pt : bcp.
Lemma fact_nowrap_pt : forall e hi, fact_nowrapB bc e hi = fact_nowrap k e hi. Proof. intros.
unfold fact_nowrapB, fact_nowrap. bpt. Qed.
#[local] Hint Rewrite fact_nowrap_pt : bcp.
Lemma sum_fact_x_pt : forall ts lo hi, sum_fact_xB bc ts lo hi = sum_fact_x k ts lo hi. Proof. intros.
unfold sum_fact_xB, sum_fact_x. bpt. Qed.
#[local] Hint Rewrite sum_fact_x_pt : bcp.
Lemma sum_facts_pt : forall kn, sum_factsB bc kn = sum_facts k kn.
Proof.
intros kn. induction kn as [|K rest IH]; [reflexivity|]. cbn [sum_factsB sum_facts]. rewrite IH.
destruct K as [[kb kk] w' v|[kb kk] len|[kb kk] len bk|lo hi|e' m'|e lo hi|[eb ek] en|c1 m1 c2 m2|[kb kk] len fc|[kb kk]
len]; try reflexivity.
destruct e; try reflexivity; destruct (lin_of _) as [c ts]; destruct ts as [|t1 [|t2 ts]]; try reflexivity; rewrite
fact_nowrap_pt, sum_fact_x_pt; reflexivity.
Qed.
Hypothesis Hfs : bc_fs bc = sum_facts k k.
#[local] Hint Rewrite Hfs : bcp.
Lemma lin_test_rel_pt : forall c ts t, lin_test_relB bc c ts t = lin_test_rel k c ts t.
Proof. intros. unfold lin_test_relB, lin_test_rel. rewrite Hfs. destruct (sum_facts k k); [reflexivity|].
destruct (sum_subst _ ts 0 0 false) as [[ts' [lo0 hi0]] []]; [|reflexivity]. rewrite lrange_pt. reflexivity. Qed.
#[local] Hint Rewrite lin_test_rel_pt : bcp.
Lemma lin_test_pt : forall c ts t, lin_testB bc c ts t = lin_test k c ts t. Proof. intros. unfold lin_testB, lin_test.
autorewrite with bcp. reflexivity. Qed.
#[local] Hint Rewrite lin_test_pt : bcp.
Lemma lin_srange_pt : forall e, lin_srangeB bc e = lin_srange k e.
Proof.
intros. unfold lin_srangeB, lin_srange. cbv zeta. match goal with |- (if ?x then _ else _) = _ => destruct x;
[|reflexivity] end.
rewrite srl_expand_pt. destruct (srl_expand k _) as [c2 t2]. rewrite srl_expand_pt.
destruct (if has_srl t2 then _ else _) as [c3 t3]. rewrite lrange_pt. reflexivity.
Qed.
#[local] Hint Rewrite lin_srange_pt : bcp.
Lemma lin_nowrapR_pt : forall e, lin_nowrapRB bc e = lin_nowrapR k e.
Proof. intros. unfold lin_nowrapRB, lin_nowrapR. cbv zeta. rewrite srl_expand_pt. destruct (srl_expand k _) as [c2 t2].
rewrite lin_test_pt, lin_srange_pt. reflexivity. Qed.
#[local] Hint Rewrite lin_nowrapR_pt : bcp.
Lemma lin_apart_pt : forall b1 k1 n1 b2 k2 n2, lin_apartB bc b1 k1 n1 b2 k2 n2 = lin_apart k b1 k1 n1 b2 k2 n2.
Proof. intros. unfold lin_apartB, lin_apart, lin_apart0B, lin_apart0. autorewrite with bcp. reflexivity. Qed.
#[local] Hint Rewrite lin_apart_pt : bcp.
Lemma lin_brange_pt : forall e, lin_brangeB bc e = lin_brange k e.
Proof. intros. unfold lin_brangeB, lin_brange. cbv zeta. rewrite Hfs. destruct (sum_facts k k); [reflexivity|].
destruct (sum_subst _ _ 0 0 false) as [[ts' [lo0 hi0]] []]; [|reflexivity]. rewrite lrange_pt. reflexivity. Qed.
#[local] Hint Rewrite lin_brange_pt : bcp.
Lemma xlo_pt : forall e, xloB bc e = xlo k e. Proof. intros. unfold xloB, xlo. autorewrite with bcp. reflexivity. Qed.
Lemma xhi_pt : forall e, xhiB bc e = xhi k e. Proof. intros. unfold xhiB, xhi. autorewrite with bcp. reflexivity. Qed.
#[local] Hint Rewrite xlo_pt xhi_pt : bcp.
Lemma xt_nowrap_pt : forall ts, xt_nowrapB bc ts = xt_nowrap k ts.
Proof. intros ts. induction ts as [|[e q] r IH]; [reflexivity|]. cbn [xt_nowrapB xt_nowrap]. rewrite IH, lin_nowrapR_pt.
reflexivity. Qed.
#[local] Hint Rewrite xt_nowrap_pt : bcp.
Lemma lin_ge0_scaled_pt : forall c ts, lin_ge0_scaledB bc c ts = lin_ge0_scaled k c ts.
Proof.
intros. unfold lin_ge0_scaledB, lin_ge0_scaled. cbv zeta. match goal with |- (if ?x then _ else _) = _ => destruct x;
[|reflexivity] end.
rewrite srl_expand_pt. destruct (srl_expand k _) as [c2 t2]. rewrite srl_expand_pt.
destruct (if has_srl t2 then _ else _) as [c3 t3]. apply lin_test_pt.
Qed.
#[local] Hint Rewrite lin_ge0_scaled_pt : bcp.
Lemma lin_ge0_pt : forall p n, lin_ge0B bc p n = lin_ge0 k p n.
Proof.
intros. unfold lin_ge0B, lin_ge0. rewrite !xt_nowrap_pt, lin_test_pt, srl_expand_pt.
destruct (srl_expand k _) as [c2 t2].
rewrite lin_test_pt, srl_expand_pt. destruct (srl_expand k t2) as [c3 t3]. rewrite lin_test_pt, lin_ge0_scaled_pt.
reflexivity.
Qed.
#[local] Hint Rewrite lin_ge0_pt : bcp.
Lemma xinside_pt : forall b1 k1 n1 b2 k2 n2, xinsideB bc b1 k1 n1 b2 k2 n2 = xinside k b1 k1 n1 b2 k2 n2.
Proof. intros. unfold xinsideB, xinside, xinside0B, xinside0, xinside_numB, xinside_num. autorewrite with bcp.
reflexivity. Qed.
#[local] Hint Rewrite xinside_pt : bcp.
Lemma sub_itv_pt : forall b q n c m, sub_itvB bc b q n c m = sub_itv k b q n c m. Proof. intros.
unfold sub_itvB, sub_itv. autorewrite with bcp. reflexivity. Qed.
Lemma sub_itv_x_pt : forall b q n c m, sub_itv_xB bc b q n c m = sub_itv_x k b q n c m. Proof. intros.
unfold sub_itv_xB, sub_itv_x. autorewrite with bcp. reflexivity. Qed.
#[local] Hint Rewrite sub_itv_pt sub_itv_x_pt : bcp.
(* the walks over the knowledge meet only facts *)
Lemma find_range_facts : forall kn e, find_range (List.filter is_factb kn) e = find_range kn e.
Proof. intros kn e. induction kn as [|K r IH]; [reflexivity|].
destruct K; cbn [List.filter is_factb find_range]; rewrite ?IH; reflexivity. Qed.
Lemma kdisj_apart_pt : forall b1 k1 n1 b2 k2 n2 kn, kdisj_apartB bc (List.filter is_factb kn) b1 k1 n1 b2 k2 n2 =
kdisj_apart k kn b1 k1 n1 b2 k2 n2.
Proof. intros. induction kn as [|K r IH]; [reflexivity|]. destruct K; cbn
[List.filter is_factb kdisj_apartB kdisj_apart]; rewrite ?IH; autorewrite with bcp; reflexivity. Qed.
Lemma kdisj_apart_x_pt : forall b1 k1 n1 b2 k2 n2 kn, kdisj_apart_xB bc (List.filter is_factb kn) b1 k1 n1 b2 k2 n2 =
kdisj_apart_x k kn b1 k1 n1 b2 k2 n2.
Proof. intros. induction kn as [|K r IH]; [reflexivity|]. destruct K; cbn
[List.filter is_factb kdisj_apart_xB kdisj_apart_x]; rewrite ?IH; autorewrite with bcp; reflexivity. Qed.
Lemma disj_sides_pt : forall b1 k1 n1 kn, disj_sidesB bc (List.filter is_factb kn) b1 k1 n1 = disj_sides k kn b1 k1 n1.
Proof. intros. induction kn as [|K r IH]; [reflexivity|]. destruct K; cbn [List.filter is_factb disj_sidesB disj_sides];
rewrite ?IH; autorewrite with bcp; reflexivity. Qed.
Lemma disj_sides_x_pt : forall b1 k1 n1 kn, disj_sides_xB bc (List.filter is_factb kn) b1 k1 n1 = disj_sides_x k kn b1
k1 n1.
Proof. intros. induction kn as [|K r IH]; [reflexivity|]. destruct K; cbn
[List.filter is_factb disj_sides_xB disj_sides_x]; rewrite ?IH; autorewrite with bcp; reflexivity. Qed.
Hypothesis Hfk : bc_fk bc = List.filter is_factb k.
Lemma end_hi_pt : forall b q n lo hi h, end_hiB bc b q n lo hi h = end_hi k b q n lo hi h.
Proof. intros. unfold end_hiB, end_hi. rewrite !Hri. rewrite ?facts_of_filter, ?find_range_facts. reflexivity. Qed.
Lemma ranges_apart_pt : forall b1 k1 n1 b2 k2 n2, ranges_apartB bc b1 k1 n1 b2 k2 n2 = ranges_apart k b1 k1 n1 b2 k2 n2.
Proof. intros. unfold ranges_apartB, ranges_apart. rewrite Hfk, kdisj_apart_pt. autorewrite with bcp. reflexivity. Qed.
Lemma ranges_apart_x_pt : forall b1 k1 n1 b2 k2 n2, ranges_apart_xB bc b1 k1 n1 b2 k2 n2 = ranges_apart_x k b1 k1 n1 b2
k2 n2.
Proof.
intros. unfold ranges_apart_xB, ranges_apart_x. rewrite Hfk, kdisj_apart_x_pt, !base_range_pt, !xhi_pt, !lin_ge0_pt.
assert (E : forall z1 z2, ranges_apartB bc b1 k1 (zlit64 z1) b2 k2 (zlit64 z2) = ranges_apart k b1 k1 (zlit64 z1) b2 k2
(zlit64 z2)) by (intros; apply ranges_apart_pt).
destruct (base_range k b1) as [[lo1 hi1]|]; destruct (base_range k b2) as [[lo2 hi2]|]; destruct (xhi k n1); destruct
(xhi k n2); rewrite ?end_hi_pt;
destruct n1; try reflexivity; destruct n2; try reflexivity; apply E.
Qed.
Lemma in_sides_pt : forall D b2 k2 n2, in_sidesB bc D b2 k2 n2 = in_sides k D b2 k2 n2.
Proof. intros D b2 k2 n2. induction D as [|[c m] r IH]; [reflexivity|]. cbn [in_sidesB in_sides].
rewrite IH, sub_itv_pt. reflexivity. Qed.
Lemma in_sides_x_pt : forall D b2 k2 n2, in_sides_xB bc D b2 k2 n2 = in_sides_x k D b2 k2 n2.
Proof. intros D b2 k2 n2. induction D as [|[c m] r IH]; [reflexivity|]. cbn [in_sides_xB in_sides_x].
rewrite IH, sub_itv_x_pt. reflexivity. Qed.
Lemma mk_sprep_pt : forall b1 k1 n1, mk_sprepB bc b1 k1 n1 = mk_sprep k b1 k1 n1.
Proof. intros. unfold mk_sprepB, mk_sprep. rewrite Hfk, disj_sides_x_pt, base_range_pt, xhi_pt.
destruct n1; rewrite ?disj_sides_pt; reflexivity. Qed.
Lemma ranges_apart_p_pt : forall sp b1 k1 n1 b2 k2 n2, ranges_apart_pB bc sp b1 k1 n1 b2 k2 n2 = ranges_apart_p k sp b1
k1 n1 b2 k2 n2.
Proof.
intros. unfold ranges_apart_pB, ranges_apart_p. rewrite in_sides_x_pt, !base_range_pt, !xhi_pt, !lin_ge0_pt.
destruct (sp_rng sp) as [[lo1 hi1]|]; destruct (base_range k b2) as [[lo2 hi2]|]; destruct (sp_h1 sp); destruct
(xhi k n2); rewrite ?end_hi_pt;
destruct n1; try reflexivity; destruct n2; try reflexivity; cbv zeta; rewrite in_sides_pt, lin_apart_pt; reflexivity.
Qed.
End Pt.
Lemma filter_facts_idem : forall k, List.filter is_factb (List.filter is_factb k) = List.filter is_factb k.
Proof. intros k. induction k as [|K r IH]; [reflexivity|]. cbn [List.filter].
destruct (is_factb K) eqn:E; [cbn [List.filter]; rewrite E, IH; reflexivity|exact IH]. Qed.
Lemma facts_idem : forall k, facts_of (facts_of k) = facts_of k.
Proof. intros k. rewrite !facts_of_filter. apply filter_facts_idem. Qed.
Lemma bcf_ri : forall k fs e, find_rangeI (bc_ri (mkbc0 (facts_of k) fs)) e = find_range (facts_of k) e.
Proof. intros. cbn [mkbc0 bc_ri]. rewrite find_rangeI_eq, facts_idem. reflexivity. Qed.
Lemma bcf_ffk : forall k fs, bc_ffk (mkbc0 (facts_of k) fs) = facts_of k. Proof. intros. apply facts_idem. Qed.
Lemma sum_facts_facts : forall k kn, sum_facts k (List.filter is_factb kn) = sum_facts k kn.
Proof. intros k kn. induction kn as [|K r IH]; [reflexivity|].
destruct K; cbn [List.filter is_factb sum_facts]; rewrite ?IH; reflexivity. Qed.
Lemma bcf_fs : forall k, bc_fs (bcf k) = sum_facts k k.
Proof.
intros k. unfold bcf, mkbc. cbn [bc_fs mkbc0]. rewrite (sum_facts_pt (mkbc0 (facts_of k) []) k (bcf_ri k [])
(bcf_ffk k [])).
rewrite facts_of_filter. apply sum_facts_facts.
Qed.
Lemma bcf_fk : forall k, bc_fk (bcf k) = List.filter is_factb k. Proof. intros. apply facts_of_filter. Qed.
Section Inst.
Variable k : list kentry.
Let R := bcf_ri k (sum_factsB (mkbc0 (facts_of k) []) (facts_of k)).
Let F := bcf_ffk k (sum_factsB (mkbc0 (facts_of k) []) (facts_of k)).
Lemma base_rangeF : forall e, base_rangeB (bcf k) e = base_range k e. Proof. exact (base_range_pt (bcf k) k R). Qed.
Lemma xloF : forall e, xloB (bcf k) e = xlo k e. Proof. exact (xlo_pt (bcf k) k R F (bcf_fs k)). Qed.
Lemma xhiF : forall e, xhiB (bcf k) e = xhi k e. Proof. exact (xhi_pt (bcf k) k R F (bcf_fs k)). Qed.
Lemma ealignF : forall e, ealignB (bcf k) e = ealign k e. Proof. exact (ealign_pt (bcf k) k F). Qed.
Lemma lin_ge0F : forall p n, lin_ge0B (bcf k) p n = lin_ge0 k p n. Proof. exact (lin_ge0_pt (bcf k) k R F (bcf_fs k)).
Qed.
Lemma xinsideF : forall b1 k1 n1 b2 k2 n2, xinsideB (bcf k) b1 k1 n1 b2 k2 n2 = xinside k b1 k1 n1 b2 k2 n2. Proof.
exact (xinside_pt (bcf k) k R F (bcf_fs k)). Qed.
Lemma ranges_apart_xF : forall b1 k1 n1 b2 k2 n2, ranges_apart_xB (bcf k) b1 k1 n1 b2 k2 n2 = ranges_apart_x k b1 k1 n1
b2 k2 n2.
Proof. exact (ranges_apart_x_pt (bcf k) k R F (bcf_fs k) (bcf_fk k)). Qed.
Lemma mk_sprepF : forall b1 k1 n1, mk_sprepB (bcf k) b1 k1 n1 = mk_sprep k b1 k1 n1. Proof.
exact (mk_sprep_pt (bcf k) k R F (bcf_fs k) (bcf_fk k)). Qed.
Lemma ranges_apart_pF : forall sp b1 k1 n1 b2 k2 n2, ranges_apart_pB (bcf k) sp b1 k1 n1 b2 k2 n2 = ranges_apart_p k sp
b1 k1 n1 b2 k2 n2.
Proof. exact (ranges_apart_p_pt (bcf k) k R F (bcf_fs k)). Qed.
End Inst.
