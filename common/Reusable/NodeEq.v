(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* The node steps of EngineF.v are the old ones: the entries that a write to a range leaves
   ([kn_havocF_eq], YK09.v), the granted mmap ([node_mmap2gF_eq], YA01.v), the guarded fill of a
   shadow range ([spad_fillzF_eq], YA01.v) and the summary nodes ([node_xF_eq], YA0c.v).

   WHY: the old forms test each entry against each map and each range by walking the whole
   knowledge, and compute every test of an "or" even when the first one says yes.  The new
   forms read an index of the facts (BcPt.v) and stop at the first yes. *)
From OSSVerify.Common.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Common.Reusable Require Import YK11 YK0c YK0d YK09 YA01 YA0c.
From OSSVerify.Common.Reusable Require Import NatKey ApartTab ApartSel BcPt EngineG EngineF VarEq.
Import ListNotations.
Import AX2. Import AX2B. Import APG.
Open Scope Z_scope.
Lemma kn_havocF_eq : forall k ub uk un, kn_havocF k ub uk un = kn_havocM k ub uk un.
Proof.
intros. unfold kn_havocF, kn_havocM, kn_havocB. cbv zeta. rewrite bc_fk_mkbc.
unfold mk_rdo. destruct un; try reflexivity. destruct (Z.eqb_spec (zlit64 z) z) as [HZ|]; [|reflexivity].
apply kfl_eq; [exact HZ| | |].
- intros K H. unfold havoc1pB. rewrite H. reflexivity.
- intros K H. unfold havoc1pB. rewrite H, orb_true_r. reflexivity.
- intros q b p H. unfold bkt in H. rewrite pt_get_leaf in H. destruct H.
Qed.
Lemma orb_if : forall a b, (a || b)%bool = if a then true else b. Proof. intros [] []; reflexivity. Qed.
Section N.
Variable A : atable.
Lemma inside_mapsF_eq : forall k ms b off len, inside_mapsF (bcf k) ms b off len = inside_maps k ms b off len.
Proof. intros. induction ms as [|m r IH]; [reflexivity|]. cbn [inside_mapsF inside_maps]. rewrite orb_if, IH, xinsideF.
destruct (is_fog m); reflexivity. Qed.
Lemma safe_range_gF_eq : forall k ms b off len, safe_range_gF A (bcf k) ms b off len = safe_range_g A k ms b off len.
Proof.
intros. unfold safe_range_gF, safe_range_g. rewrite !orb_if, inside_mapsF_eq, xhiF, base_rangeF.
destruct (Z.leb STACK_LO off); destruct (expr_eqb b e_sp0); reflexivity.
Qed.
Lemma grant_keep_gF_eq : forall k ms K, grant_keep_gF A (bcf k) ms K = grant_keep_g A k ms K.
Proof.
intros. destruct K as [[b o] w v|[b o] l|[b o] l bk|lo hi|e m|e lo hi|[b o] n|a1 n1 a2 n2|[b o] l c|[b o] l]; cbn
[grant_keep_gF grant_keep_g]; rewrite ?safe_range_gF_eq; try reflexivity.
Qed.
Lemma keep_lendF_eq : forall k ms K, keep_lendF (bcf k) ms K = keep_lend k ms K.
Proof.
intros. destruct K as [[b o] w v|[b o] l|[b o] l bk|lo hi|e m|e lo hi|[b o] n|a1 n1 a2 n2|[b o] l c|[b o] l]; try
reflexivity;
cbn [keep_lendF keep_lend]; unfold lend_inside_maps; rewrite base_rangeF; reflexivity.
Qed.
Lemma kentry_apart_bpF : forall k sp ub uk un K, kentry_apart_bpB (bcf k) sp ub uk un K = kentry_apart_bp k sp ub uk un
K.
Proof.
intros. destruct K as [[b o] w v|[b o] l|[b o] l bk|lo hi|e m|e lo hi|[b o] n|a1 n1 a2 n2|[b o] l c|[b o] l]; try
reflexivity;
cbn [kentry_apart_bpB kentry_apart_bp]; rewrite ranges_apart_pF; reflexivity.
Qed.
Lemma kn_grant_filter_g2F_eq : forall kctx k ms nb ne, kn_grant_filter_g2F A kctx k ms nb ne = kn_grant_filter_g2 A kctx
k ms nb ne.
Proof.
intros. unfold kn_grant_filter_g2F, kn_grant_filter_g2. cbv zeta. f_equal. apply filter_ext. intros K.
rewrite !orb_if, grant_keep_gF_eq, kap_F_eq, kentry_apart_bpF, mk_sprepF, keep_lendF_eq.
destruct (grant_keep_g A k ms K); [reflexivity|]. reflexivity.
Qed.
Lemma flat_xF : forall k b off n, flat_xB (bcf k) b off n = flat_x k b off n.
Proof. intros. unfold flat_xB, flat_x. rewrite base_rangeF, xloF, xhiF. reflexivity. Qed.
Lemma vis_okF_eq : forall k ms mL mG mH db dk ne p, vis_okF A (bcf k) (mk_rdo (bcf k) db dk ne) ms mL mG mH db dk ne p =
(pair_eqb stack_side p || (let '(pb, pk) := split_lit (fst p) in
flat_x k pb pk (snd p) && ranges_apart_x k pb pk (snd p) db dk ne
&& (inside_nonband k ms mL mG mH pb pk (snd p) || sh_below A k p db dk)))%bool.
Proof.
intros. unfold vis_okF. destruct (pair_eqb stack_side p); [reflexivity|]. cbn [orb].
destruct (split_lit (fst p)) as [pb pk].
rewrite apart_rF_eq, ranges_apart_xF. unfold flat_x. rewrite !base_rangeF, !xloF, !xhiF.
match goal with |- (if ?x then _ else _) = _ => destruct x; [|reflexivity] end. cbn [andb].
destruct (ranges_apart_x k pb pk (snd p) db dk ne); [|reflexivity]. cbn [andb].
unfold sh_below. rewrite orb_comm. match goal with |- (if ?x then _ else _) = _ => destruct x; [reflexivity|] end.
cbn [orb].
unfold inside_nonband. induction ms as [|m r IH]; [reflexivity|]. cbn [existsb]. rewrite IH, xinsideF.
destruct (negb (is_fog m) && negb (amap_eqb m mL) && negb (amap_eqb m mG) && negb (amap_eqb m mH))%bool; reflexivity.
Qed.
Lemma forallb_pt : forall (T : Type) (f g : T -> bool) l, (forall x, f x = g x) -> forallb f l = forallb g l.
Proof. intros T f g l H. induction l as [|x r IH]; [reflexivity|]. cbn [forallb]. rewrite H, IH. reflexivity. Qed.
Lemma spad_condzF_eq : forall cs db dk ne cb ck cn mL mG mH hb hl plo phi nhi nlo,
spad_condzF A (bcf (kn cs)) cs db dk ne cb ck cn mL mG mH hb hl plo phi nhi nlo = spad_condz A cs db dk ne cb ck cn mL
mG mH hb hl plo phi nhi nlo.
Proof.
intros. unfold spad_condzF, spad_condz. cbv zeta. rewrite !flat_xF, ealignF, !lin_ge0F.
rewrite (forallb_pt _ _ _ (a_vis cs) (vis_okF_eq (kn cs) (a_maps cs) mL mG mH db dk ne)).
rewrite (forallb_pt _ (ghost_okF (bcf (kn cs)) (mk_rdo (bcf (kn cs)) db dk ne) db dk ne)
(fun q => let '(qb, qk) := split_lit (fst q) in
(flat_x (kn cs) qb qk (snd q) && ranges_apart_x (kn cs) qb qk (snd q) db dk ne)%bool) (a_ghost cs)); [reflexivity|].
intros q. unfold ghost_okF. destruct (split_lit (fst q)) as [qb qk]. rewrite flat_xF, apart_rF_eq, ranges_apart_xF.
reflexivity.
Qed.
Variable nx0 : nat.
Lemma spad_fillzF_eq : forall cs entry cmax, spad_fillzF A nx0 cs entry cmax = spad_fillz A nx0 cs entry cmax.
Proof.
intros. unfold spad_fillzF, spad_fillz. cbv zeta. rewrite base_rangeF, xhiF, xloF.
destruct (negb (pc cs =? entry)); [reflexivity|]. destruct (ret_lit cs); [|reflexivity].
destruct (reg_lit cs 11); [|reflexivity].
destruct (spad_parse A (a_maps cs)) as [[[[[hb hl] mL] mG] mH]|]; [|reflexivity].
destruct (split_lit (reg cs 10)) as [db dk].
destruct (negb _); [reflexivity|]. destruct (shadow_of A (kn cs) (fst stack_side) (snd stack_side)) as [[cb ck] cn].
destruct (base_range (kn cs) P0b) as [[plo phi]|]; [|reflexivity]. destruct (xhi (kn cs) (reg cs 12)); [|reflexivity].
destruct (xlo (kn cs) (reg cs 12)); [|reflexivity].
rewrite spad_condzF_eq, after_callF_eq. reflexivity.
Qed.
End N.
Lemma node_mmap2gF_eq : forall A nx0 LIMIT cs, node_mmap2gF A nx0 LIMIT cs = node_mmap2g A nx0 LIMIT cs.
Proof.
intros. change (node_mmap2g A nx0 LIMIT cs) with (node_mmap2gG kn_grant_filter_g2 A nx0 LIMIT cs).
unfold node_mmap2gF, node_mmap2gG.
destruct (mmap_len cs) as [[[ne nlo] nhi]|]; [|reflexivity]. rewrite kn_grant_filter_g2F_eq. reflexivity.
Qed.
Lemma summary_fillF_eq : forall A nx0 cs entry cmax, summary_fillF A nx0 cs entry cmax = summary_fill A nx0 cs entry
cmax.
Proof.
intros. change (summary_fill A nx0 cs entry cmax) with (summary_fillG kn_havocM after_call A nx0 cs entry cmax).
unfold summary_fillF, summary_fillG. cbv zeta.
destruct (split_lit (reg cs 10)) as [db dk].
repeat match goal with |- match ?x with _ => _ end = _ => destruct x; try reflexivity end; rewrite ?kn_havocF_eq,
?after_callF_eq; reflexivity.
Qed.
Lemma summary_copyF_eq : forall segs A nx0 cs entry, summary_copyF segs A nx0 cs entry = summary_copy segs A nx0 cs
entry.
Proof.
intros. change (summary_copy segs A nx0 cs entry) with (summary_copyG kn_havocM after_call segs A nx0 cs entry).
unfold summary_copyF, summary_copyG. cbv zeta.
destruct (negb (pc cs =? entry)); [reflexivity|]. destruct (ret_lit cs); [|reflexivity].
destruct (split_lit (reg cs 10)) as [db dk]. destruct (split_lit (reg cs 11)) as [sb sk].
do 4 (match goal with |- match ?x with _ => _ end = _ => destruct x; [|reflexivity] end).
do 2 (match goal with |- (if ?x then _ else _) = _ => destruct x; rewrite ?after_callF_eq; try reflexivity end).
match goal with |- match ?x with _ => _ end = _ => destruct x; [|reflexivity] end.
match goal with |- (if ?x then _ else _) = _ => destruct x; [|reflexivity] end. rewrite kn_havocF_eq, !after_callF_eq.
repeat match goal with |- match ?x with _ => _ end = _ => destruct x; rewrite ?after_callF_eq; try reflexivity end;
reflexivity.
Qed.
Lemma node_xF_eq : forall segs A nx0 rz x args cs, node_xF segs A nx0 rz x args cs = node_x segs A nx0 rz x args cs.
Proof. intros. destruct x; try reflexivity; cbn [node_xF node_x]; rewrite ?spad_fillzF_eq, ?summary_fillF_eq,
?summary_copyF_eq; reflexivity. Qed.
