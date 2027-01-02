(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Tables that tell when two address ranges are apart, for the block run of the symbolic
   checker (YK0d.v, YK09.v).

   WHY: YK0d.v's [ranges_apartB] and [ranges_apart_pcB] walk every disjointness fact of the
   state for each pair of ranges, and a block of n stores asks them n times per knowledge
   entry.  Here the facts are read once for each pair of BASES: the answer is a small table of
   offsets ([pdesc]), and a pair of ranges is then decided by a few comparisons of numbers.
   A "yes" of a table implies the "yes" of the old test ([PDOK]); on a "no" the callers ask the
   old test, so their results are the old ones. *)
From OSSVerify.Common.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Common.Reusable Require Import YK11 YK0c YK0d YK09 YA01.
From OSSVerify.Common.Reusable Require Import NatKey.
Import ListNotations.
Import AX2. Import AX2B. Import APC.
Open Scope Z_scope.
(* the range functions' index over the facts of a knowledge *)
Definition bcf (k : list kentry) : bctx := mkbc (facts_of k).
(* ---- the disjointness facts, by the first variable of a side's base ---- *)
Definition dkey (b : expr) : positive := match first_var b with Some n => xI (vk16 n 1) | None => xH end.
Definition oside : Type := (positive * saddr * expr)%type.
Definition dent : Type := (saddr * expr * list oside)%type.
Definition dctx : Type := ptree (list dent).
Fixpoint dent_add (c : saddr) (m : expr) (o : oside) (l : list dent) : list dent :=
match l with
| [] => [(c, m, [o])]
| (c', m', os) :: r =>
if (if Z.eqb (a_off c) (a_off c') then (if expr_eqb (a_base c) (a_base c') then expr_eqb m m' else false) else false)
then (c', m', o :: os) :: r else (c', m', os) :: dent_add c m o r
end.
Definition dadd (k1 : positive) (c1 : saddr) (m1 : expr) (o : oside) (d : dctx) : dctx := pt_set k1
(dent_add c1 m1 o (bkt d k1)) d.
Fixpoint mk_dctx (fk : list kentry) : dctx :=
match fk with
| [] => PTLeaf
| KDisj c1 m1 c2 m2 :: r =>
let k1 := dkey (a_base c1) in let k2 := dkey (a_base c2) in
dadd k1 c1 m1 (k2, c2, m2) (dadd k2 c2 m2 (k1, c1, m1) (mk_dctx r))
| _ :: r => mk_dctx r
end.
Definition dbucket1 (d : dctx) (k : positive) : list dent := match k with xH => bkt d xH | _ => bkt d k ++ bkt d xH end.
(* ---- where a range with base [b] lies inside the side (c, m): offsets from lo to hi ---- *)
Definition lin_lo (bc : bctx) (ts : list (Z * expr)) : option Z :=
match lin_range (erangeB bc) 0 ts with Some (lo, _) => Some lo | None => None end.
Definition cls_share (bc : bctx) (b : expr) (c : saddr) (m : expr) : option (Z * Z) :=
let cb := a_base c in
if (lin_nowrapRB bc b && lin_nowrapRB bc cb && lin_nowrapRB bc m)%bool then
match lin_lo bc (lsub_e (xt_lin [(b, 0)]) (xt_lin [(cb, 0)])), lin_lo bc
(lsub_e (xt_lin [(cb, 0); (m, 0)]) (xt_lin [(b, 0)])) with
| Some A1, Some A2 =>
let c1 := fst (lin_of b) in let c2 := fst (lin_of cb) in
Some (c2 + a_off c - c1 - A1, c2 + a_off c + fst (lin_of m) - c1 + A2)
| _, _ => None
end
else None.
Definition cls_num (bc : bctx) (br : option (Z * Z)) (c : saddr) (m : expr) : option (Z * Z) :=
match br, xloB bc (a_base c), xhiB bc (a_base c), xloB bc m with
| Some (lo1, hi1), Some lo2, Some hi2, Some l2 => if Z.eqb lo2 hi2 then Some
(lo2 + a_off c - lo1, lo2 + a_off c + l2 - hi1) else None
| _, _, _, _ => None
end.
Definition clsx (bc : bctx) (b : expr) (br : option (Z * Z)) (c : saddr) (m : expr) : option (Z * Z) :=
if shares_var b (a_base c) then cls_share bc b c m
else if novars (a_base c) then cls_num bc br c m else None.
Definition cls (bc : bctx) (b : expr) (br : option (Z * Z)) (c : saddr) (m : expr) : option (Z * Z) :=
if expr_eqb b (a_base c) then match xloB bc m with Some ml => Some (a_off c, a_off c + ml) | None => None end
else clsx bc b br c m.
(* the sides that ranges of a base can lie in, each with the other sides of its facts *)
Definition fsides : Type := list (Z * Z * list oside).
Definition mk_fsides (f : saddr -> expr -> option (Z * Z)) (l : list dent) : fsides :=
flat_map (fun e => match f (fst (fst e)) (snd (fst e)) with Some (lo, hi) => [(lo, hi, snd e)] | None => [] end) l.
Definition fs_of (bc : bctx) (d : dctx) (b : expr) (kb : positive) (br : option (Z * Z)) : fsides := mk_fsides
(cls bc b br) (dbucket1 d kb).
Definition fsx_of (bc : bctx) (d : dctx) (b : expr) (kb : positive) (br : option (Z * Z)) : fsides := mk_fsides
(clsx bc b br) (dbucket1 d kb).
(* ---- when [k1, k1+n1) at base b1 and [k2, k2+n2) at base b2 are apart ---- *)
Record pdesc := PD { pd_r : option (Z * Z); pd_f : list (Z * Z * (Z * Z)); pd_l : option (Z * Z) }.
Definition mk_pdesc (bc : bctx) (fs : fsides) (b1 : expr) (kb1 : positive) (br1 : option (Z * Z)) (b2 : expr)
(kb2 : positive) (br2 : option (Z * Z)) : pdesc :=
PD (match br1, br2 with Some (lo1, hi1), Some (lo2, hi2) => Some (lo2 - hi1, lo1 - hi2) | _, _ => None end)
(flat_map (fun q => let '(tlo, thi, os) := q in
flat_map (fun o => let '(k, c, m) := o in
if match k with xH => true | _ => Pos.eqb k kb2 end then match cls bc b2 br2 c m with Some t2 => [(tlo, thi, t2)] | None
=> [] end else []) os) fs)
(if (if Pos.eqb kb1 kb2 then (shares_var b1 b2 && lin_nowrapRB bc b1 && lin_nowrapRB bc b2)%bool else false) then
lin_range (erangeB bc) (fst (lin_of b2) - fst (lin_of b1)) (lsub_e (snd (lin_of b2)) (snd (lin_of b1)))
else None).
(* the same table when b1's facts are sorted by the key of their other side *)
Definition fidx : Type := ptree (list (Z * Z * saddr * expr)).
Definition fi_add (tlo thi : Z) (o : oside) (t : fidx) : fidx := let '(k, c, m) := o in pt_set k
((tlo, thi, c, m) :: bkt t k) t.
Definition mk_fidx (fs : fsides) : fidx := fold_right (fun q t => let '(tlo, thi, os) := q in fold_right
(fi_add tlo thi) t os) PTLeaf fs.
(* where b2 lies in each side of its bucket, read once for all bases b1 *)
Definition ctab : Type := list (saddr * expr * option (Z * Z)).
Definition mk_ctab (bc : bctx) (b2 : expr) (br2 : option (Z * Z)) (l : list dent) : ctab := map
(fun e => let '(c, m, _) := e in (c, m, cls bc b2 br2 c m)) l.
Fixpoint ct_find (l : ctab) (c : saddr) (m : expr) : option (Z * Z) :=
match l with
| [] => None
| (c', m', r) :: t => if (if Z.eqb (a_off c) (a_off c') then
(if expr_eqb (a_base c) (a_base c') then expr_eqb m m' else false) else false) then r else ct_find t c m
end.
Definition fi_cls (ct : ctab) (q : Z * Z * saddr * expr) : list (Z * Z * (Z * Z)) :=
let '(tlo, thi, c, m) := q in match ct_find ct c m with Some t2 => [(tlo, thi, t2)] | None => [] end.
Definition mk_pdescI (bc : bctx) (fi : fidx) (b1 : expr) (kb1 : positive) (br1 : option (Z * Z)) (ctk ctl : ctab)
(b2 : expr) (kb2 : positive) (br2 : option (Z * Z)) : pdesc :=
PD (match br1, br2 with Some (lo1, hi1), Some (lo2, hi2) => Some (lo2 - hi1, lo1 - hi2) | _, _ => None end)
(flat_map (fi_cls ctk) (bkt fi kb2) ++ match kb2 with xH => [] | _ => flat_map (fi_cls ctl) (bkt fi xH) end)
(if (if Pos.eqb kb1 kb2 then (shares_var b1 b2 && lin_nowrapRB bc b1 && lin_nowrapRB bc b2)%bool else false) then
lin_range (erangeB bc) (fst (lin_of b2) - fst (lin_of b1)) (lsub_e (snd (lin_of b2)) (snd (lin_of b1)))
else None).
Definition infact (k1 e1 k2 e2 : Z) (q : Z * Z * (Z * Z)) : bool :=
let '(tlo, thi, (ulo, uhi)) := q in
if Z.leb tlo k1 then if Z.leb e1 thi then if Z.leb ulo k2 then Z.leb e2 uhi else false else false else false.
Definition fast (pd : pdesc) (k1 n1 k2 n2 : Z) : bool :=
let e1 := k1 + n1 in let e2 := k2 + n2 in
if match pd_r pd with Some (a, b) => if Z.leb e1 (a + k2) then true else Z.leb e2 (b + k1) | None => false end then true
else if (if Z.ltb n1 two63z then if Z.ltb n2 two63z then existsb (infact k1 e1 k2 e2) (pd_f pd) else false else false)
then true
else match pd_l pd with Some (L, H) => if Z.leb e1 (k2 + L) then true else Z.leb (e2 + H) k1 | None => false end.
(* [k1, k1+n1) at base b1, n1 a number, and an entry of symbolic length: offsets that are apart *)
Definition xivs : Type := list (option Z * option Z).
Definition mk_xivs (bc : bctx) (fsx : fsides) (br1 : option (Z * Z)) (kb : expr) (kk : Z) (len : expr)
(br2 : option (Z * Z)) : xivs :=
(match br1, br2, xhiB bc len with
| Some (lo1, hi1), Some (lo2, hi2), Some h2 => [(None, Some (lo2 + kk - hi1)); (Some (hi2 + kk + h2 - lo1), None)]
| _, _, _ => [] end) ++
flat_map (fun q => let '(tlo, thi, os) := q in
if existsb (fun o => let '(_, c, m) := o in xinsideB bc kb kk len (a_base c) (a_off c) m) os then [(Some tlo, Some thi)]
else []) fsx.
Definition ivin (k e : Z) (iv : option Z * option Z) : bool :=
if match fst iv with Some a => Z.leb a k | None => true end then match snd iv with Some b => Z.leb e b | None => true
end else false.
(* ==== soundness ==== *)
Lemma zlit64_id : forall z, 0 <= z < two64 -> zlit64 z = z.
Proof.
intros z H. unfold zlit64. replace (0 <=? z) with true by (symmetry; apply Z.leb_le; lia).
replace (z <? two64) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
Qed.
Lemma zlit64_bound : forall z, 0 <= zlit64 z < two64.
Proof.
intros z. unfold zlit64. destruct (0 <=? z) eqn:E; cbn [andb]; [destruct (z <? two64) eqn:F|].
- apply Z.leb_le in E. apply Z.ltb_lt in F. lia.
- apply Z.mod_pos_bound. reflexivity.
- apply Z.mod_pos_bound. reflexivity.
Qed.
Lemma zlit64_mod : forall z, zlit64 z = z mod two64.
Proof.
intros z. unfold zlit64. destruct (0 <=? z) eqn:E; cbn [andb]; [destruct (z <? two64) eqn:F|]; try reflexivity.
apply Z.leb_le in E. apply Z.ltb_lt in F. rewrite Z.mod_small by lia. reflexivity.
Qed.
Lemma lin_range_shift : forall rng ts c d,
lin_range rng (c + d) ts = match lin_range rng c ts with Some (lo, hi) => Some (lo + d, hi + d) | None => None end.
Proof.
intros rng ts. induction ts as [|[k a] r IH]; intros c d; [reflexivity|].
cbn [lin_range]. rewrite IH. destruct (rng a) as [[al ah]|]; [|reflexivity].
destruct (lin_range rng c r) as [[lo hi]|]; [|reflexivity]. destruct (Z.leb 0 k); apply (f_equal Some); apply f_equal2;
lia.
Qed.
Lemma lin_testB_of_range : forall bc c ts test lo hi,
lin_range (erangeB bc) c ts = Some (lo, hi) -> test lo hi = true -> lin_testB bc c ts test = true.
Proof. intros bc c ts test lo hi H T. unfold lin_testB. rewrite H, T. reflexivity. Qed.
Lemma snorm_small : forall z, 0 <= z < two63z -> snorm z = z.
Proof.
intros z H. unfold snorm, mtwo63z, two63z in *.
replace (- 2 ^ 63 <=? z) with true by (symmetry; apply Z.leb_le; lia).
replace (z <? 2 ^ 63) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
Qed.
Lemma lin_nowrap_lit : forall bc z, 0 <= z < two63z -> lin_nowrapRB bc (ELit z) = true.
Proof.
intros bc z H. unfold lin_nowrapRB. cbn [lin_of fst snd srl_expandB]. rewrite (snorm_small z H).
match goal with |- (if ?x then _ else _) = _ => assert (E : x = true) end; [|rewrite E; reflexivity].
apply (lin_testB_of_range bc _ _ _ (z + 0) (z + 0)); [reflexivity|].
apply andb_true_intro. unfold two63z, two64 in *. split; [apply Z.leb_le|apply Z.ltb_lt]; lia.
Qed.
Lemma lin_lo_ge0 : forall bc c ts A, lin_lo bc ts = Some A -> 0 <= c + A -> lin_testB bc c ts (fun lo _ => Z.leb 0 lo) =
true.
Proof.
intros bc c ts A H L. unfold lin_lo in H. destruct (lin_range (erangeB bc) 0 ts) as [[lo hi]|] eqn:E; [|discriminate].
injection H as ->. replace c with (0 + c) by lia.
apply (lin_testB_of_range bc _ _ _ (A + c) (hi + c)); [rewrite lin_range_shift, E; reflexivity|]. apply Z.leb_le. lia.
Qed.
Lemma lin_ge0B_intro : forall bc p n, xt_nowrapB bc p = true -> xt_nowrapB bc n = true ->
lin_testB bc (xt_const p - xt_const n) (lsub_e (xt_lin p) (xt_lin n)) (fun lo _ => Z.leb 0 lo) = true -> lin_ge0B bc p n
= true.
Proof. intros bc p n H1 H2 H3. unfold lin_ge0B. rewrite H1, H2, H3. reflexivity. Qed.
(* inside a side, for a length that is a number below 2^63 *)
Lemma clsx_ok : forall bc b br c m lo hi k z,
clsx bc b br c m = Some (lo, hi) -> br = base_rangeB bc b -> 0 <= z < two63z -> lo <= k -> k + z <= hi ->
xinsideB bc b k (ELit z) (a_base c) (a_off c) m = true.
Proof.
intros bc b br c m lo hi k z H Hbr Hz Hl Hh. unfold clsx in H. unfold xinsideB.
destruct (shares_var b (a_base c)).
- unfold cls_share in H. destruct (lin_nowrapRB bc b && lin_nowrapRB bc (a_base c) && lin_nowrapRB bc m)%bool eqn:NW;
[|discriminate].
apply andb_prop in NW as [NW N3]. apply andb_prop in NW as [N1 N2].
lazymatch type of H with match ?x with _ => _ end = _ => destruct x as [A1|] eqn:E1; [|discriminate] end.
lazymatch type of H with match ?x with _ => _ end = _ => destruct x as [A2|] eqn:E2; [|discriminate] end.
injection H as <- <-. unfold xinside0B.
rewrite (lin_ge0B_intro bc [(b, k)] [(a_base c, a_off c)]).
+ apply lin_ge0B_intro.
* cbn [xt_nowrapB]. rewrite N2, N3. reflexivity.
* cbn [xt_nowrapB]. rewrite N1, (lin_nowrap_lit bc z Hz). reflexivity.
* change (xt_lin [(a_base c, a_off c); (m, 0)]) with (xt_lin [(a_base c, 0); (m, 0)]).
change (xt_lin [(b, k); (ELit z, 0)]) with (xt_lin [(b, 0)]).
apply (lin_lo_ge0 _ _ _ _ E2). cbn [xt_const lin_of fst]. rewrite (snorm_small z Hz). lia.
+ cbn [xt_nowrapB]. rewrite N1. reflexivity.
+ cbn [xt_nowrapB]. rewrite N2. reflexivity.
+ change (xt_lin [(b, k)]) with (xt_lin [(b, 0)]). change (xt_lin [(a_base c, a_off c)]) with (xt_lin [(a_base c, 0)]).
apply (lin_lo_ge0 _ _ _ _ E1). cbn [xt_const]. lia.
- destruct (novars (a_base c)); [|discriminate]. unfold cls_num in H. unfold xinside_numB. subst br.
destruct (base_rangeB bc b) as [[lo1 hi1]|]; [|discriminate].
destruct (xloB bc (a_base c)) as [lo2|]; [|discriminate]. destruct (xhiB bc (a_base c)) as [hi2|]; [|discriminate].
destruct (xloB bc m) as [l2|]; [|discriminate]. destruct (Z.eqb lo2 hi2); [|discriminate]. injection H as <- <-.
cbn [xhiB]. unfold zlit64. replace (0 <=? z) with true by (symmetry; apply Z.leb_le; lia).
replace (z <? two64) with true by (symmetry; apply Z.ltb_lt; unfold two63z, two64 in *; lia).
cbn [andb]. apply andb_true_intro. split; apply Z.leb_le; lia.
Qed.
Lemma cls_ok : forall bc b br c m lo hi k n,
cls bc b br c m = Some (lo, hi) -> br = base_rangeB bc b -> 0 <= n < two63z -> lo <= k -> k + n <= hi ->
sub_itvB bc b k n c m = true.
Proof.
intros bc b br c m lo hi k n H Hbr Hn Hl Hh. unfold cls in H. unfold sub_itvB.
destruct (expr_eqb b (a_base c)) eqn:E.
- destruct (xloB bc m) as [ml|] eqn:Em; [|discriminate]. injection H as <- <-.
replace (Z.leb (a_off c) k) with true by (symmetry; apply Z.leb_le; lia). cbn [andb].
replace (Z.leb (k + n) (a_off c + ml)) with true by (symmetry; apply Z.leb_le; lia). reflexivity.
- cbn [andb]. replace (Z.leb 0 n) with true by (symmetry; apply Z.leb_le; lia).
replace (Z.ltb n two64) with true by (symmetry; apply Z.ltb_lt; unfold two63z, two64 in *; lia). cbn [andb].
exact (clsx_ok _ _ _ _ _ _ _ _ _ H Hbr Hn Hl Hh).
Qed.
(* the facts behind a table entry *)
Definition DIN (fk : list kentry) (c : saddr) (m : expr) (o : oside) : Prop :=
let '(_, c2, m2) := o in In (KDisj c m c2 m2) fk \/ In (KDisj c2 m2 c m) fk.
Definition DOK (fk : list kentry) (d : dctx) : Prop :=
forall k c m os o, In (c, m, os) (bkt d k) -> In o os -> DIN fk c m o.
Lemma dent_add_in : forall c m o l c' m' os o', In (c', m', os) (dent_add c m o l) -> In o' os ->
(c' = c /\ m' = m /\ o' = o) \/ (exists os', In (c', m', os') l /\ In o' os').
Proof.
intros c m o l. induction l as [|[[c1 m1] os1] r IH]; intros c' m' os o' H Ho; cbn [dent_add] in H.
- destruct H as [H|[]]. injection H as <- <- <-. destruct Ho as [<-|[]]. left. repeat split.
- destruct (if Z.eqb (a_off c) (a_off c1) then (if expr_eqb (a_base c) (a_base c1) then expr_eqb m m1 else false) else
false) eqn:E.
+ destruct (Z.eqb (a_off c) (a_off c1)) eqn:E1; [|discriminate].
destruct (expr_eqb (a_base c) (a_base c1)) eqn:E2; [|discriminate].
apply Z.eqb_eq in E1. apply p_expr_eqb_eq in E2. apply p_expr_eqb_eq in E.
destruct H as [H|H].
* injection H as <- <- <-. destruct Ho as [<-|Ho].
-- left. destruct c, c1. cbn in E1, E2. subst. repeat split.
-- right. exists os1. split; [left; reflexivity|exact Ho].
* right. exists os. split; [right; exact H|exact Ho].
+ destruct H as [H|H].
* right. exists os. split; [left; exact H|exact Ho].
* destruct (IH _ _ _ _ H Ho) as [A|(os' & A & B)]; [left; exact A|]. right. exists os'. split; [right; exact A|exact B].
Qed.
Lemma DOK_dadd : forall fk d k c m o, DOK fk d -> DIN fk c m o -> DOK fk (dadd k c m o d).
Proof.
intros fk d k c m o Hd Ho k' c' m' os o' H Hi. unfold dadd in H. unfold bkt at 1 in H.
destruct (Pos.eq_dec k' k) as [->|Hne].
- rewrite pt_gss in H. destruct (dent_add_in _ _ _ _ _ _ _ _ H Hi) as [(-> & -> & ->)|(os' & A & B)]; [exact Ho|].
exact (Hd _ _ _ _ _ A B).
- rewrite pt_gso in H by exact Hne. exact (Hd _ _ _ _ _ H Hi).
Qed.
Lemma DOK_mono : forall K fk d, DOK fk d -> DOK (K :: fk) d.
Proof.
intros K fk d H k c m os [[k2 c2] m2] H1 H2. destruct (H _ _ _ _ _ H1 H2) as [A|A]; [left|right]; right; exact A.
Qed.
Lemma mk_dctx_ok : forall fk, DOK fk (mk_dctx fk).
Proof.
induction fk as [|K r IH]; [intros k c m os o H _; unfold bkt in H; cbn [mk_dctx] in H; rewrite pt_get_leaf in H;
destruct H|].
pose proof (DOK_mono K r _ IH) as IH'.
destruct K; cbn [mk_dctx]; try exact IH'.
apply DOK_dadd; [apply DOK_dadd; [exact IH'|]|]; [right|left]; left; reflexivity.
Qed.
Lemma dbucket1_in : forall d k e, In e (dbucket1 d k) -> In e (bkt d k) \/ In e (bkt d xH).
Proof. intros d k e H. unfold dbucket1 in H. destruct k; [apply in_app_or in H; exact H|apply in_app_or in H; exact
H|left; exact H]. Qed.
(* each entry of a list of sides: ranges between its offsets lie in the side (c, m) *)
Definition FSOK (bc : bctx) (f : saddr -> expr -> option (Z * Z)) (fs : fsides) : Prop :=
forall lo hi os, In (lo, hi, os) fs -> exists c m, f c m = Some (lo, hi) /\ forall o, In o os -> DIN (bc_fk bc) c m o.
Lemma mk_fsides_ok : forall bc d f k, DOK (bc_fk bc) d -> FSOK bc f (mk_fsides f (dbucket1 d k)).
Proof.
intros bc d f k Hd lo hi os H. unfold mk_fsides in H. apply in_flat_map in H as ([[c m] os'] & HI & H).
cbn [fst snd] in H.
destruct (f c m) as [[lo' hi']|] eqn:E; [|destruct H]. destruct H as [H|[]]. injection H as <- <- <-.
exists c, m. split; [exact E|]. intros o Ho. destruct (dbucket1_in _ _ _ HI) as [A|A]; exact (Hd _ _ _ _ _ A Ho).
Qed.
(* the old tests, from a fact *)
Definition FACT2 (bc : bctx) (b1 : expr) (k1 n1 : Z) (b2 : expr) (k2 n2 : Z) : Prop :=
exists c1 m1 c2 m2, (In (KDisj c1 m1 c2 m2) (bc_fk bc) \/ In (KDisj c2 m2 c1 m1) (bc_fk bc))
/\ sub_itvB bc b1 k1 n1 c1 m1 = true /\ sub_itvB bc b2 k2 n2 c2 m2 = true.
Lemma in_sidesB_in : forall bc D b2 k2 n2 c m, In (c, m) D -> sub_itvB bc b2 k2 n2 c m = true -> in_sidesB bc D b2 k2 n2
= true.
Proof.
intros bc D b2 k2 n2 c m. induction D as [|[c' m'] r IH]; intros H S; [destruct H|]. cbn [in_sidesB].
destruct H as [H|H]; [injection H as -> ->; rewrite S; reflexivity|]. rewrite (IH H S).
destruct (sub_itvB bc b2 k2 n2 c' m'); reflexivity.
Qed.
Lemma disj_sidesB_in : forall bc kn b1 k1 n1 c1 m1 c2 m2,
In (KDisj c1 m1 c2 m2) kn \/ In (KDisj c2 m2 c1 m1) kn -> sub_itvB bc b1 k1 n1 c1 m1 = true -> In (c2, m2)
(disj_sidesB bc kn b1 k1 n1).
Proof.
intros bc kn b1 k1 n1 c1 m1 c2 m2. induction kn as [|K r IH]; intros H S; [destruct H as [[]|[]]|].
assert (G : (K = KDisj c1 m1 c2 m2 \/ K = KDisj c2 m2 c1 m1) \/ (In (KDisj c1 m1 c2 m2) r \/ In (KDisj c2 m2 c1 m1) r)).
{ destruct H as [[H|H]|[H|H]]; tauto. }
clear H. destruct G as [[->| ->]|G].
- cbn [disj_sidesB]. rewrite S. left. reflexivity.
- cbn [disj_sidesB]. rewrite S. destruct (sub_itvB bc b1 k1 n1 c2 m2); [right|]; left; reflexivity.
- specialize (IH G S). destruct K; cbn [disj_sidesB]; try exact IH.
repeat match goal with |- context [if ?x then _ else _] => destruct x end; repeat right; exact IH.
Qed.
Lemma kdisj_apartB_in : forall bc kn b1 k1 n1 b2 k2 n2 c1 m1 c2 m2,
In (KDisj c1 m1 c2 m2) kn \/ In (KDisj c2 m2 c1 m1) kn -> sub_itvB bc b1 k1 n1 c1 m1 = true -> sub_itvB bc b2 k2 n2 c2
m2 = true ->
kdisj_apartB bc kn b1 k1 n1 b2 k2 n2 = true.
Proof.
intros bc kn b1 k1 n1 b2 k2 n2 c1 m1 c2 m2. induction kn as [|K r IH]; intros H S1 S2; [destruct H as [[]|[]]|].
assert (G : (K = KDisj c1 m1 c2 m2 \/ K = KDisj c2 m2 c1 m1) \/ (In (KDisj c1 m1 c2 m2) r \/ In (KDisj c2 m2 c1 m1) r)).
{ destruct H as [[H|H]|[H|H]]; tauto. }
clear H. destruct G as [[->| ->]|G].
- cbn [kdisj_apartB]. rewrite S1, S2. reflexivity.
- cbn [kdisj_apartB]. rewrite S1, S2. repeat match goal with |- context [if ?x then _ else _] => destruct x end;
reflexivity.
- specialize (IH G S1 S2). destruct K; cbn [kdisj_apartB]; try exact IH. rewrite IH.
repeat match goal with |- context [if ?x then _ else _] => destruct x end; reflexivity.
Qed.
(* what a "yes" of a table says: one of the three old tests says yes *)
Definition RNG2 (bc : bctx) (b1 : expr) (k1 n1 : Z) (b2 : expr) (k2 n2 : Z) : Prop :=
exists lo1 hi1 lo2 hi2, base_rangeB bc b1 = Some (lo1, hi1) /\ base_rangeB bc b2 = Some (lo2, hi2)
/\ (hi1 + k1 + n1 <= lo2 + k2 \/ hi2 + k2 + n2 <= lo1 + k1).
Definition APART3 (bc : bctx) (b1 : expr) (k1 n1 : Z) (b2 : expr) (k2 n2 : Z) : Prop :=
RNG2 bc b1 k1 n1 b2 k2 n2 \/ FACT2 bc b1 k1 n1 b2 k2 n2 \/ lin_apartB bc b1 k1 n1 b2 k2 n2 = true.
Definition PDOK (bc : bctx) (b1 b2 : expr) (pd : pdesc) : Prop :=
forall k1 n1 k2 n2, 0 <= n1 -> 0 <= n2 -> fast pd k1 n1 k2 n2 = true -> APART3 bc b1 k1 n1 b2 k2 n2.
Definition FTOK (bc : bctx) (b1 b2 : expr) (l : list (Z * Z * (Z * Z))) : Prop :=
forall tlo thi ulo uhi, In (tlo, thi, (ulo, uhi)) l -> exists c1 m1 c2 m2 k,
cls bc b1 (base_rangeB bc b1) c1 m1 = Some (tlo, thi) /\ DIN (bc_fk bc) c1 m1 (k, c2, m2) /\ cls bc b2
(base_rangeB bc b2) c2 m2 = Some (ulo, uhi).
Lemma mk_pdesc_ft : forall bc fs b1 kb1 br1 b2 kb2, FSOK bc (cls bc b1 (base_rangeB bc b1)) fs ->
FTOK bc b1 b2 (pd_f (mk_pdesc bc fs b1 kb1 br1 b2 kb2 (base_rangeB bc b2))).
Proof.
intros bc fs b1 kb1 br1 b2 kb2 HF tlo thi ulo uhi HI. unfold mk_pdesc in HI. cbn [pd_f] in HI.
apply in_flat_map in HI as ([[tlo' thi'] os] & HI & HO). apply in_flat_map in HO as ([[k c2] m2] & HO & HX).
destruct (match k with xH => true | _ => Pos.eqb k kb2 end); [|destruct HX].
destruct (cls bc b2 (base_rangeB bc b2) c2 m2) as [[u v]|] eqn:C2; [|destruct HX]. destruct HX as [HX|[]].
injection HX as -> -> -> ->.
destruct (HF _ _ _ HI) as (c1 & m1 & C1 & HD). specialize (HD _ HO). exists c1, m1, c2, m2, k. split; [exact C1|].
split; [exact HD|exact C2].
Qed.
Definition FIOK (bc : bctx) (f : saddr -> expr -> option (Z * Z)) (fi : fidx) : Prop :=
forall k tlo thi c m, In (tlo, thi, c, m) (bkt fi k) -> exists c1 m1, f c1 m1 = Some (tlo, thi) /\ DIN (bc_fk bc) c1 m1
(k, c, m).
Lemma mk_fidx_ok : forall bc f fs, FSOK bc f fs -> FIOK bc f (mk_fidx fs).
Proof.
intros bc f fs. induction fs as [|[[tlo thi] os] r IH]; intros HF.
{ intros k tlo thi c m H. unfold bkt in H. cbn [mk_fidx fold_right] in H. rewrite pt_get_leaf in H. destruct H. }
assert (HR : FIOK bc f (mk_fidx r)) by (apply IH; intros lo hi os' H; apply HF; right; exact H).
destruct (HF tlo thi os (or_introl eq_refl)) as (c1 & m1 & C1 & HD). clear HF IH. unfold mk_fidx in *. cbn [fold_right].
match type of HR with FIOK _ _ ?x => set (t0 := x) in *; clearbody t0 end.
induction os as [|[[k0 c0] m0] os IH]; [exact HR|].
cbn [fold_right]. intros k tlo' thi' c m H. unfold fi_add at 1 in H. unfold bkt at 1 in H.
destruct (Pos.eq_dec k k0) as [->|NE].
- rewrite pt_gss in H. destruct H as [H|H].
+ injection H as <- <- <- <-. exists c1, m1. split; [exact C1|]. apply HD. left. reflexivity.
+ apply IH; [intros o Ho; apply HD; right; exact Ho|exact H].
- rewrite pt_gso in H by exact NE. apply IH; [intros o Ho; apply HD; right; exact Ho|exact H].
Qed.
Lemma ct_find_ok : forall bc b2 br2 l c m t, ct_find (mk_ctab bc b2 br2 l) c m = Some t -> cls bc b2 br2 c m = Some t.
Proof.
intros bc b2 br2 l c m t. induction l as [|[[c' m'] os] r IH]; [discriminate|]. cbn [mk_ctab map ct_find].
fold (mk_ctab bc b2 br2 r).
destruct (Z.eqb_spec (a_off c) (a_off c')) as [E1|]; [|exact IH].
destruct (expr_eqb (a_base c) (a_base c')) eqn:E2; [|exact IH].
destruct (expr_eqb m m') eqn:E3; [|exact IH]. apply p_expr_eqb_eq in E2. apply p_expr_eqb_eq in E3. intros H.
rewrite <- H.
destruct c as [cb co]. destruct c' as [cb' co']. cbn [a_base a_off] in *. subst. reflexivity.
Qed.
Lemma mk_pdescI_ft : forall bc fi b1 kb1 br1 l1 l2 b2 kb2, FIOK bc (cls bc b1 (base_rangeB bc b1)) fi ->
FTOK bc b1 b2 (pd_f (mk_pdescI bc fi b1 kb1 br1 (mk_ctab bc b2 (base_rangeB bc b2) l1)
(mk_ctab bc b2 (base_rangeB bc b2) l2) b2 kb2 (base_rangeB bc b2))).
Proof.
intros bc fi b1 kb1 br1 l1 l2 b2 kb2 HF tlo thi ulo uhi HI. unfold mk_pdescI in HI. cbn [pd_f] in HI.
assert (G : exists k l, In (tlo, thi, (ulo, uhi)) (flat_map (fi_cls (mk_ctab bc b2 (base_rangeB bc b2) l)) (bkt fi k))).
{ apply in_app_or in HI as [HI|HI]; [exists kb2, l1; exact HI|]. exists xH, l2. destruct kb2;
[exact HI|exact HI|destruct HI]. }
destruct G as (k & l & G). apply in_flat_map in G as ([[[tlo' thi'] c2] m2] & HO & HX). unfold fi_cls in HX.
destruct (ct_find _ c2 m2) as [[u v]|] eqn:C2; [|destruct HX]. apply ct_find_ok in C2. destruct HX as [HX|[]].
injection HX as -> -> -> ->.
destruct (HF _ _ _ _ _ HO) as (c1 & m1 & C1 & HD). exists c1, m1, c2, m2, k. split; [exact C1|].
split; [exact HD|exact C2].
Qed.
Lemma pdesc_ok : forall bc b1 kb1 b2 kb2 l, FTOK bc b1 b2 l ->
PDOK bc b1 b2 (PD (match base_rangeB bc b1, base_rangeB bc b2 with Some (lo1, hi1), Some (lo2, hi2) => Some
(lo2 - hi1, lo1 - hi2) | _, _ => None end) l
(if (if Pos.eqb kb1 kb2 then (shares_var b1 b2 && lin_nowrapRB bc b1 && lin_nowrapRB bc b2)%bool else false) then
lin_range (erangeB bc) (fst (lin_of b2) - fst (lin_of b1)) (lsub_e (snd (lin_of b2)) (snd (lin_of b1)))
else None)).
Proof.
intros bc b1 kb1 b2 kb2 l HF k1 n1 k2 n2 H1 H2 H. unfold fast in H. cbv zeta in H.
match type of H with (if ?x then _ else _) = _ => destruct x eqn:E1 end.
{ left. clear H. cbn [pd_r] in E1.
destruct (base_rangeB bc b1) as [[lo1 hi1]|] eqn:R1; [|discriminate].
destruct (base_rangeB bc b2) as [[lo2 hi2]|] eqn:R2; [|discriminate].
exists lo1, hi1, lo2, hi2. split; [exact R1|]. split; [exact R2|].
destruct (Z.leb_spec (k1 + n1) (lo2 - hi1 + k2)); [left; lia|]. apply Z.leb_le in E1. right. lia. }
right. match type of H with (if ?x then _ else _) = _ => destruct x eqn:E2 end.
{ left. clear H E1. destruct (Z.ltb_spec n1 two63z) as [N1|]; [|discriminate]. destruct (Z.ltb_spec n2 two63z) as [N2|];
[|discriminate].
apply existsb_exists in E2 as ([[tlo thi] [ulo uhi]] & HI & HT). cbn [pd_f] in HI.
destruct (HF _ _ _ _ HI) as (c1 & m1 & c2 & m2 & k & C1 & HD & C2). unfold infact in HT.
destruct (Z.leb_spec tlo k1); [|discriminate]. destruct (Z.leb_spec (k1 + n1) thi); [|discriminate].
destruct (Z.leb_spec ulo k2); [|discriminate]. apply Z.leb_le in HT.
exists c1, m1, c2, m2. split; [exact HD|]. split.
- eapply cls_ok; [exact C1|reflexivity|lia|lia|lia].
- eapply cls_ok; [exact C2|reflexivity|lia|lia|lia]. }
right. clear E1 E2. cbn [pd_l] in H.
destruct (Pos.eqb kb1 kb2); [|discriminate]. destruct (shares_var b1 b2 && lin_nowrapRB bc b1 && lin_nowrapRB bc
b2)%bool eqn:S; [|discriminate].
apply andb_prop in S as [S S3]. apply andb_prop in S as [S1 S2].
destruct (lin_range (erangeB bc) (fst (lin_of b2) - fst (lin_of b1)) (lsub_e (snd (lin_of b2)) (snd (lin_of b1)))) as
[[L Hh]|] eqn:R; [|discriminate].
unfold lin_apartB. rewrite S1. unfold lin_apart0B. rewrite S2, S3. cbn [andb].
replace (fst (lin_of b2) + k2 - fst (lin_of b1) - k1) with (fst (lin_of b2) - fst (lin_of b1) + (k2 - k1)) by lia.
apply (lin_testB_of_range bc _ _ _ (L + (k2 - k1)) (Hh + (k2 - k1))); [rewrite lin_range_shift, R; reflexivity|].
apply orb_true_iff. destruct (Z.leb_spec (k1 + n1) (k2 + L)); [left; apply Z.leb_le; lia|]. apply Z.leb_le in H. right.
apply Z.leb_le. lia.
Qed.
Lemma mk_pdesc_ok : forall bc fs b1 kb1 b2 kb2, FSOK bc (cls bc b1 (base_rangeB bc b1)) fs ->
PDOK bc b1 b2 (mk_pdesc bc fs b1 kb1 (base_rangeB bc b1) b2 kb2 (base_rangeB bc b2)).
Proof. intros. unfold mk_pdesc. apply pdesc_ok. exact (mk_pdesc_ft bc fs b1 kb1 None b2 kb2 H). Qed.
Lemma mk_pdescI_ok : forall bc fi b1 kb1 l1 l2 b2 kb2, FIOK bc (cls bc b1 (base_rangeB bc b1)) fi ->
PDOK bc b1 b2 (mk_pdescI bc fi b1 kb1 (base_rangeB bc b1) (mk_ctab bc b2 (base_rangeB bc b2) l1)
(mk_ctab bc b2 (base_rangeB bc b2) l2) b2 kb2 (base_rangeB bc b2)).
Proof. intros. unfold mk_pdescI. apply pdesc_ok. exact (mk_pdescI_ft bc fi b1 kb1 None l1 l2 b2 kb2 H). Qed.
(* a "yes" for a range is a "yes" for each part of it *)
Lemma fast_part : forall pd k1 n1 g h k2 n2, g <= k2 -> k2 + n2 <= h -> fast pd k1 n1 g (h - g) = true -> fast pd k1 n1
k2 n2 = true.
Proof.
intros pd k1 n1 g h k2 n2 Hg Hh H. unfold fast in *. cbv zeta in *. replace (g + (h - g)) with h in H by lia.
match type of H with (if ?x then _ else _) = _ => destruct x eqn:E1 end.
{ match goal with |- (if ?x then _ else _) = _ => assert (E : x = true) end; [|rewrite E; reflexivity].
destruct (pd_r pd) as [[a b]|]; [|discriminate]. destruct (Z.leb_spec (k1 + n1) (a + g)).
- replace (k1 + n1 <=? a + k2) with true by (symmetry; apply Z.leb_le; lia). reflexivity.
- apply Z.leb_le in E1. destruct (k1 + n1 <=? a + k2); [reflexivity|]. apply Z.leb_le. lia. }
clear E1. match goal with |- (if ?x then _ else _) = _ => destruct x; [reflexivity|] end.
match type of H with (if ?x then _ else _) = _ => destruct x eqn:E2 end.
{ match goal with |- (if ?x then _ else _) = _ => assert (E : x = true) end; [|rewrite E; reflexivity].
destruct (Z.ltb n1 two63z); [|discriminate]. destruct (Z.ltb_spec (h - g) two63z); [|discriminate].
replace (Z.ltb n2 two63z) with true by (symmetry; apply Z.ltb_lt; lia).
apply existsb_exists in E2 as (q & HI & HT). apply existsb_exists. exists q. split; [exact HI|].
destruct q as [[tlo thi] [ulo uhi]]. unfold infact in *.
destruct (Z.leb tlo k1); [|discriminate]. destruct (Z.leb (k1 + n1) thi); [|discriminate].
destruct (Z.leb_spec ulo g); [|discriminate]. apply Z.leb_le in HT.
replace (Z.leb ulo k2) with true by (symmetry; apply Z.leb_le; lia). apply Z.leb_le. lia. }
clear E2. match goal with |- (if ?x then _ else _) = _ => destruct x; [reflexivity|] end.
destruct (pd_l pd) as [[L Hl]|]; [|discriminate]. destruct (Z.leb_spec (k1 + n1) (g + L)).
- replace (k1 + n1 <=? k2 + L) with true by (symmetry; apply Z.leb_le; lia). reflexivity.
- apply Z.leb_le in H. destruct (k1 + n1 <=? k2 + L); [reflexivity|]. apply Z.leb_le. lia.
Qed.
(* the three tests of YK0d.v *)
Lemma APART3_ranges : forall bc b1 k1 n1 b2 k2 n2, APART3 bc b1 k1 n1 b2 k2 n2 -> ranges_apartB bc b1 k1 n1 b2 k2 n2 =
true.
Proof.
intros bc b1 k1 n1 b2 k2 n2 H. unfold ranges_apartB. destruct H as
[(lo1 & hi1 & lo2 & hi2 & -> & -> & H)|[(c1 & m1 & c2 & m2 & HI & S1 & S2)|H]].
- replace (Z.leb (hi1 + k1 + n1) (lo2 + k2) || Z.leb (hi2 + k2 + n2) (lo1 + k1))%bool with true; [reflexivity|].
symmetry. apply orb_true_iff. destruct H; [left|right]; apply Z.leb_le; lia.
- rewrite (kdisj_apartB_in _ _ _ _ _ _ _ _ _ _ _ _ HI S1 S2).
match goal with |- (if ?x then _ else _) = _ => destruct x end; reflexivity.
- rewrite H. repeat match goal with |- (if ?x then _ else _) = _ => destruct x end; reflexivity.
Qed.
Lemma APART3_pc : forall bc b1 k1 w b2 k2 z,
APART3 bc b1 k1 (zlit64 (Z.of_nat w)) b2 k2 (zlit64 z) ->
ranges_apart_pcB bc (mk_sprepB bc b1 k1 (elen w)) b1 k1 (elen w) (base_rangeB bc b2) b2 k2 (ELit z) = true.
Proof.
intros bc b1 k1 w b2 k2 z H. unfold ranges_apart_pcB, mk_sprepB, elen. cbn [sp_rng sp_D].
destruct H as [(lo1 & hi1 & lo2 & hi2 & -> & -> & H)|[(c1 & m1 & c2 & m2 & HI & S1 & S2)|H]].
- match goal with |- (if ?x then _ else _) = _ => replace x with true; [reflexivity|] end.
symmetry. apply orb_true_iff. destruct H; [left|right]; apply Z.leb_le; lia.
- rewrite (in_sidesB_in _ _ _ _ _ _ _ (disj_sidesB_in _ _ _ _ _ _ _ _ _ HI S1) S2).
match goal with |- (if ?x then _ else _) = _ => destruct x end; reflexivity.
- rewrite H. repeat match goal with |- (if ?x then _ else _) = _ => destruct x end; reflexivity.
Qed.
Lemma APART3_p : forall bc b1 k1 w b2 k2 z,
APART3 bc b1 k1 (zlit64 (Z.of_nat w)) b2 k2 (zlit64 z) ->
ranges_apart_pB bc (mk_sprepB bc b1 k1 (elen w)) b1 k1 (elen w) b2 k2 (ELit z) = true.
Proof. intros bc b1 k1 w b2 k2 z H. exact (APART3_pc _ _ _ _ _ _ _ H). Qed.
Lemma disj_sides_xB_in : forall bc kn b1 k1 n1 c1 m1 c2 m2,
In (KDisj c1 m1 c2 m2) kn \/ In (KDisj c2 m2 c1 m1) kn -> xinsideB bc b1 k1 n1 (a_base c1) (a_off c1) m1 = true ->
In (c2, m2) (disj_sides_xB bc kn b1 k1 n1).
Proof.
intros bc kn b1 k1 n1 c1 m1 c2 m2. induction kn as [|K r IH]; intros H S; [destruct H as [[]|[]]|].
assert (G : (K = KDisj c1 m1 c2 m2 \/ K = KDisj c2 m2 c1 m1) \/ (In (KDisj c1 m1 c2 m2) r \/ In (KDisj c2 m2 c1 m1) r)).
{ destruct H as [[H|H]|[H|H]]; tauto. }
clear H. change (sub_itv_xB bc b1 k1 n1 c1 m1 = true) in S. destruct G as [[->| ->]|G].
- cbn [disj_sides_xB]. rewrite S. left. reflexivity.
- cbn [disj_sides_xB]. rewrite S. destruct (sub_itv_xB bc b1 k1 n1 c2 m2); [right|]; left; reflexivity.
- specialize (IH G S). destruct K; cbn [disj_sides_xB]; try exact IH.
repeat match goal with |- context [if ?x then _ else _] => destruct x end; repeat right; exact IH.
Qed.
Lemma in_sides_xB_in : forall bc D b2 k2 n2 c m, In (c, m) D -> xinsideB bc b2 k2 n2 (a_base c) (a_off c) m = true ->
in_sides_xB bc D b2 k2 n2 = true.
Proof.
intros bc D b2 k2 n2 c m. induction D as [|[c' m'] r IH]; intros H S; [destruct H|]. cbn [in_sides_xB].
change (sub_itv_xB bc b2 k2 n2 c m = true) in S.
destruct H as [H|H]; [injection H as -> ->; rewrite S; reflexivity|]. rewrite (IH H S).
destruct (sub_itv_xB bc b2 k2 n2 c' m'); reflexivity.
Qed.
Lemma mk_xivs_ok : forall bc fsx b1 k1 w kb kk len,
FSOK bc (clsx bc b1 (base_rangeB bc b1)) fsx -> is_lit_b len = false -> Z.of_nat w < two63z ->
existsb (ivin k1 (k1 + Z.of_nat w)) (mk_xivs bc fsx (base_rangeB bc b1) kb kk len (base_rangeB bc kb)) = true ->
ranges_apart_pcB bc (mk_sprepB bc b1 k1 (elen w)) b1 k1 (elen w) (base_rangeB bc kb) kb kk len = true.
Proof.
intros bc fsx b1 k1 w kb kk len HF HL Hw H. apply existsb_exists in H as (iv & HI & HT).
assert (Zw : zlit64 (Z.of_nat w) = Z.of_nat w).
{ unfold zlit64. replace (0 <=? Z.of_nat w) with true by (symmetry; apply Z.leb_le; lia).
replace (Z.of_nat w <? two64) with true by (symmetry; apply Z.ltb_lt; unfold two63z, two64 in *; lia). reflexivity. }
assert (G : (exists lo1 hi1 lo2 hi2 h2, base_rangeB bc b1 = Some (lo1, hi1) /\ base_rangeB bc kb = Some (lo2, hi2) /\
xhiB bc len = Some h2
/\ (hi1 + k1 + Z.of_nat w <= lo2 + kk \/ hi2 + kk + h2 <= lo1 + k1))
\/ in_sides_xB bc (disj_sides_xB bc (bc_fk bc) b1 k1 (elen w)) kb kk len = true).
{ unfold mk_xivs in HI. apply in_app_or in HI as [HI|HI].
- left. destruct (base_rangeB bc b1) as [[lo1 hi1]|]; [|destruct HI].
destruct (base_rangeB bc kb) as [[lo2 hi2]|]; [|destruct HI].
destruct (xhiB bc len) as [h2|]; [|destruct HI]. exists lo1, hi1, lo2, hi2, h2. repeat split; try reflexivity.
destruct HI as [<-|[<-|[]]]; unfold ivin in HT; cbn [fst snd] in HT.
+ left. apply Z.leb_le in HT. lia.
+ right. destruct (Z.leb_spec (hi2 + kk + h2 - lo1) k1); [lia|discriminate].
- right. apply in_flat_map in HI as ([[tlo thi] os] & HI & HX).
destruct (existsb _ os) eqn:HE; [|destruct HX]. destruct HX as [<-|[]]. unfold ivin in HT. cbn [fst snd] in HT.
destruct (Z.leb_spec tlo k1); [|discriminate]. apply Z.leb_le in HT.
apply existsb_exists in HE as ([[k c2] m2] & HO & HX). destruct (HF _ _ _ HI) as (c1 & m1 & C1 & HD).
specialize (HD _ HO).
eapply in_sides_xB_in; [|exact HX]. eapply disj_sides_xB_in; [exact HD|].
unfold elen. eapply clsx_ok; [exact C1|reflexivity|lia|lia|lia]. }
unfold ranges_apart_pcB, elen.
assert (STEP : forall A B : bool, (forall z, len = ELit z -> A = true) -> B = true ->
match len with ELit z2 => A | _ => B end = true).
{ intros A B HA HB. destruct len; try exact HB. exact (HA _ eq_refl). }
unfold mk_sprepB. cbn [sp_rng sp_D sp_Dx sp_h1].
destruct len as [z| | | | | | |]; [discriminate HL|..];
(destruct G as [(lo1 & hi1 & lo2 & hi2 & h2 & -> & -> & -> & G)|G];
[cbn [xhiB]; rewrite Zw;
match goal with |- context [(?a || ?b)%bool] => replace (a || b)%bool with true; [reflexivity|]; symmetry; apply
orb_true_iff; destruct G; [left|right]; apply Z.leb_le; lia end
|unfold elen in G; rewrite G; match goal with |- (if ?x then _ else _) = _ => destruct x end; reflexivity]).
Qed.
