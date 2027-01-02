(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* A load from the knowledge by EngineF.v's [know_lookupF] is YK0d.v's [know_lookupABI], and the
   store check of LogIdx.v ([storeokF]) is YK0d.v's [storeok_scB].

   WHY: LogIdx.v drops the entries that cannot answer the load before YK0d.v's walk; the walk
   gives the same answer without them. *)
From OSSVerify.Common.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Common.Reusable Require Import YK11 YK0c YK0d YK09 YA01 YA0c.
From OSSVerify.Common.Reusable Require Import NatKey ApartTab ApartSel StoreTab LogIdx EngineF.
Import ListNotations.
Import AX2. Import AX2B. Import APG.
Open Scope Z_scope.
Lemma narrow_live : forall g K, narrow_in g K = true -> klive K = true.
Proof.
intros g K H. unfold narrow_in in H. destruct (lit0_extent K) as [[s e]|] eqn:E; [|discriminate].
unfold lit0_extent in E. destruct K; try reflexivity; match goal with x : saddr |- _ => destruct x as [kb kk] end;
destruct kb; try discriminate E; reflexivity.
Qed.
Theorem know_lookupA0F_eq : forall bc kn segs rb rk n sx hints acc,
know_lookupA0F bc (mk_kxf (mk_kix kn)) segs rb rk n sx hints acc = know_lookupA0B bc segs kn rb rk n sx hints acc.
Proof.
intros bc kn segs rb rk n sx hints acc. unfold know_lookupA0F. cbn [kf_kx mk_kxf kf_gran kf_w0].
destruct hints as [|h hs]; [|apply know_lookupA0I_eq]. destruct n as [|n]; [apply know_lookupA0I_eq|].
destruct (is_lit0 rb) eqn:L; [|apply know_lookupA0I_eq]. apply is_lit0_true in L. subst rb. cbv zeta.
unfold mk_kix. destruct (kx_build kn 1%positive) as [[w0 gr] wf] eqn:Hb. cbn [kx_gran kx_w0 kx_wf fst snd].
destruct (kx_build_spec kn 1%positive w0 gr wf Hb) as (A & B & _).
assert (EB : bkt (pt_map (map ann) gr) (kx_gkey (gran rk)) = map ann (kx_bucket gr (gran rk))).
{ unfold bkt, kx_bucket. rewrite pt_get_map. match goal with |- context [@pt_get ?T ?b ?x] => destruct (@pt_get T b x)
end; reflexivity. }
rewrite EB, !xsel_ann, B, A, !filter2. set (h := khit rk (rk + Z.of_nat (S n))).
rewrite (kx_merge_filters (fun K => (narrow_in (gran rk) K && h K)%bool)
(fun K => (kx_wide0 K && (klive K && h K))%bool) kn 1%positive).
- rewrite (filter_ext _ (fun K => (kx_cand0 (gran rk) K && klive K && h K)%bool)).
+ rewrite <- (filter2 _ h (fun K => (kx_cand0 (gran rk) K && klive K)%bool)). unfold h. rewrite know_filter.
rewrite <- (filter2 _ klive (kx_cand0 (gran rk))), live_filter. apply know_lookupA0B_filter0.
+ intros K. rewrite kx_cand0_split. pose proof (narrow_live (gran rk) K) as NL.
destruct (narrow_in (gran rk) K), (kx_wide0 K), (h K); cbn [andb orb]; rewrite ?NL by reflexivity; try reflexivity;
destruct (klive K); reflexivity.
- intros K H. apply andb_prop in H as [H _]. rewrite (narrow_not_wide _ _ H). reflexivity.
Qed.
Theorem know_lookupF_eq : forall bc kn segs rb rk n sx hints acc,
know_lookupF bc (mk_kxf (mk_kix kn)) segs kn rb rk n sx hints acc = know_lookupABI bc (mk_kix kn) segs kn rb rk n sx
hints acc.
Proof. intros. unfold know_lookupF, know_lookupABI. rewrite know_lookupA0F_eq, know_lookupA0I_eq. reflexivity. Qed.
Lemma wr_covered_any : forall bc a n fk, wr_coveredB bc fk a n = existsb (fun p => wr_coveredB bc [snd p] a n)
(mk_wrix fk).
Proof.
intros bc a n fk. induction fk as [|K r IH]; [reflexivity|]. destruct K; try exact IH.
change (mk_wrix (KWr a0 n0 :: r)) with ((dkey (a_base a0), KWr a0 n0) :: mk_wrix r). cbn [existsb snd]. rewrite <- IH.
destruct a0 as [kb kk]. cbn [wr_coveredB].
repeat match goal with |- context [if ?x then _ else _] => destruct x end; reflexivity.
Qed.
Lemma storeokF_eq : forall bc a n, storeokF bc (mk_wrix (bc_fk bc)) a n = storeok_scB bc a n.
Proof.
intros bc a n. unfold storeokF, storeok_scB. cbv zeta. rewrite wr_covered_any. set (q := dkey (a_base a)). clearbody q.
match goal with |- (if ?x then _ else _) = (if ?y then _ else _) => assert (E : x = y); [|rewrite E; reflexivity] end.
unfold wr_any. induction (mk_wrix (bc_fk bc)) as [|p r IH]; [reflexivity|]. cbn [existsb]. rewrite <- IH.
destruct (Pos.eqb (fst p) q); cbn [Bool.eqb]; destruct (wr_coveredB bc [snd p] a n); cbn [orb]; try reflexivity.
destruct (existsb _ r); reflexivity.
Qed.
