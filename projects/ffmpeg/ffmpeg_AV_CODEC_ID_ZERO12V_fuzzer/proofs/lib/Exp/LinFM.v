(* LinFM: linear relational reasoning over the facts the executor already keeps (f_atoms, f_conds), proved.

   Terms.  A linear term (lterm) is a dense coefficient vector over a variable list vs (opaque sv terms; atom n is
   the variable SOff n 0) plus a constant, denoting  sum a_j * U(vs_j) + c  over the integers.
   tr ent vs v translates an sv into an lterm equal to U E v: literals, SOff n c, 64-bit ADD/SUB, 32-bit ADDW/SUBW
   and 32-bit sign/zero extension are linear when the result does not wrap; every no-wrap side condition is a
   query to an entailment oracle ent (ent t = true -> 0 <= t).  Anything else (or a failed no-wrap check) is the
   variable v itself, when v is in vs.
   Constraints.  t <= 0.  From the facts: per variable, its box (ExtLin.vbnd meet EngBr.rngY), and per condition in
   f_conds its linear form (LTU: a + 1 <= b; GEU; EQ; signed LT/GE when both sides lie below 2^63; NE: none), plus
   the srliw rule: (a >>u s, 32-bit) <u K with 0 <= a < 2^32 gives a <= K * 2^s - 1.
   Two passes: pass 1 translates the conditions with the box oracle; pass 2 with the oracle "box, or Fourier-Motzkin
   refutes t <= -1 against pass 1's constraints" (so no-wrap facts may come from relations, e.g. p + 1 - data >= 0
   from data <= p).
   Fourier-Motzkin.  elim j combines every pair with opposite signs on variable j (capped); every derived constraint
   is a non-negative combination, so validity is kept; a constant constraint c <= 0 with c > 0 refutes.  Before
   elimination the constraint set is cut to those connected to the goal (a subset: always sound).
   Uses (all proved here):  lin_unsat G (the facts are contradictory), decideL G c a b (decides a branch), lin_le_b
   (t <= k).  Only classical-free Z reasoning. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YP0m YP0e YP09 YP02 YP0l.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import EngBr ExtLin.
Import ListNotations.
Open Scope Z_scope.

(* ---------- dense vectors ---------- *)
Definition vec := list Z.
Fixpoint vden (E : env) (vs : list sv) (v : vec) : Z :=
match vs, v with x :: vs', a :: v' => a * U E x + vden E vs' v' | _, _ => 0 end.
Fixpoint vadd (a b : vec) : vec :=
match a, b with x :: a', y :: b' => (x + y) :: vadd a' b' | [], _ => b | _, [] => a end.
Definition vscale (k : Z) (a : vec) : vec := map (Z.mul k) a.

Lemma vden_nil : forall E vs, vden E vs [] = 0.
Proof. intros E [|x vs]; reflexivity. Qed.
Lemma vden_add : forall E vs a b, vden E vs (vadd a b) = vden E vs a + vden E vs b.
Proof.
intros E vs. induction vs as [|x vs IH]; intros [|p a] [|q b]; cbn [vadd vden]; try rewrite IH; try rewrite vden_nil; lia.
Qed.
Lemma vden_scale : forall E vs k a, vden E vs (vscale k a) = k * vden E vs a.
Proof.
intros E vs k. induction vs as [|x vs IH]; intros [|p a]; cbn [vscale map vden]; try lia.
fold (vscale k a). rewrite IH. lia.
Qed.

(* ---------- linear terms and constraints (t <= 0) ---------- *)
Definition lterm := (vec * Z)%type.
Definition tden (E : env) (vs : list sv) (t : lterm) : Z := vden E vs (fst t) + snd t.
Definition tconst (c : Z) : lterm := ([], c).
Definition tadd (a b : lterm) : lterm := (vadd (fst a) (fst b), snd a + snd b).
Definition tscale (k : Z) (a : lterm) : lterm := (vscale k (fst a), k * snd a).
Definition tsub (a b : lterm) : lterm := tadd a (tscale (-1) b).
Lemma tden_const : forall E vs c, tden E vs (tconst c) = c.
Proof. intros. unfold tden, tconst. cbn [fst snd]. rewrite vden_nil. lia. Qed.
Lemma tden_add : forall E vs a b, tden E vs (tadd a b) = tden E vs a + tden E vs b.
Proof. intros. unfold tden, tadd. cbn [fst snd]. rewrite vden_add. lia. Qed.
Lemma tden_scale : forall E vs k a, tden E vs (tscale k a) = k * tden E vs a.
Proof. intros. unfold tden, tscale. cbn [fst snd]. rewrite vden_scale. lia. Qed.
Lemma tden_sub : forall E vs a b, tden E vs (tsub a b) = tden E vs a - tden E vs b.
Proof. intros. unfold tsub. rewrite tden_add, tden_scale. lia. Qed.

Definition valid (E : env) (vs : list sv) (t : lterm) : Prop := tden E vs t <= 0.

(* ---------- Fourier-Motzkin ---------- *)
Definition coef (j : nat) (t : lterm) : Z := nth j (fst t) 0.
Definition comb (j : nat) (p n : lterm) : lterm := tadd (tscale (- coef j n) p) (tscale (coef j p) n).
Lemma comb_valid : forall E vs j p n, 0 < coef j p -> coef j n < 0 -> valid E vs p -> valid E vs n ->
  valid E vs (comb j p n).
Proof.
intros E vs j p n Hp Hn Vp Vn. unfold valid, comb in *. rewrite tden_add, !tden_scale.
pose proof (Z.mul_nonneg_nonpos (- coef j n) (tden E vs p) ltac:(lia) Vp).
pose proof (Z.mul_nonneg_nonpos (coef j p) (tden E vs n) ltac:(lia) Vn). lia.
Qed.
Definition triv (t : lterm) : bool := forallb (Z.eqb 0) (fst t) && (snd t <=? 0).
Definition elim (cap : nat) (j : nat) (cs : list lterm) : list lterm :=
  let z := List.filter (fun t => coef j t =? 0) cs in
  let ps := List.filter (fun t => 0 <? coef j t) cs in
  let ns := List.filter (fun t => coef j t <? 0) cs in
  z ++ firstn cap (List.filter (fun t => negb (triv t)) (flat_map (fun p => map (comb j p) ns) ps)).
Lemma In_firstn' : forall {A} n (l : list A) x, In x (firstn n l) -> In x l.
Proof.
intros A n. induction n as [|n IH]; intros [|y l] x H; cbn in H; try contradiction.
destruct H as [<-|H]; [left; reflexivity | right; exact (IH l x H)].
Qed.
Lemma elim_valid : forall E vs cap j cs, Forall (valid E vs) cs -> Forall (valid E vs) (elim cap j cs).
Proof.
intros E vs cap j cs H. rewrite Forall_forall in H |- *. intros t Ht. unfold elim in Ht.
apply in_app_or in Ht as [Ht|Ht].
- apply filter_In in Ht as [Ht _]. exact (H t Ht).
- apply In_firstn' in Ht. apply filter_In in Ht as [Ht _]. apply in_flat_map in Ht as (p & Hp & Ht). apply in_map_iff in Ht as (n & <- & Hn).
  apply filter_In in Hp as [Hp Hcp]. apply filter_In in Hn as [Hn Hcn].
  apply Z.ltb_lt in Hcp. apply Z.ltb_lt in Hcn. apply comb_valid; auto.
Qed.
Fixpoint fm (cap : nat) (js : list nat) (cs : list lterm) : list lterm :=
match js with [] => cs | j :: js' => fm cap js' (elim cap j cs) end.
Lemma fm_valid : forall E vs cap js cs, Forall (valid E vs) cs -> Forall (valid E vs) (fm cap js cs).
Proof. intros E vs cap js. induction js as [|j js IH]; intros cs H; cbn [fm]; [exact H | apply IH, elim_valid, H]. Qed.

Definition bad (t : lterm) : bool := forallb (Z.eqb 0) (fst t) && (0 <? snd t).
Lemma vden_zero : forall E vs v, forallb (Z.eqb 0) v = true -> vden E vs v = 0.
Proof.
intros E vs. induction vs as [|x vs IH]; intros [|a v] H; cbn [vden]; try reflexivity.
cbn [forallb] in H. apply andb_prop in H as [Ha H]. apply Z.eqb_eq in Ha. subst a. rewrite IH by exact H. lia.
Qed.
Lemma bad_invalid : forall E vs t, bad t = true -> valid E vs t -> False.
Proof.
intros E vs [v c] H V. unfold bad, valid, tden in *. cbn [fst snd] in *. apply andb_prop in H as [Hz Hc].
apply Z.ltb_lt in Hc. rewrite (vden_zero E vs v Hz) in V. lia.
Qed.

(* elimination with an early exit *)
Fixpoint fmb (cap : nat) (js : list nat) (cs : list lterm) : bool :=
  existsb bad cs || match js with [] => false | j :: js' => fmb cap js' (elim cap j cs) end.
Lemma fmb_sound : forall E vs cap js cs, fmb cap js cs = true -> Forall (valid E vs) cs -> False.
Proof.
intros E vs cap js. induction js as [|j js IH]; intros cs H Hv; cbn [fmb] in H; apply orb_prop in H as [H|H];
  try discriminate; try exact (IH _ H (elim_valid E vs cap j cs Hv)).
- apply existsb_exists in H as (t & Ht & Hb). rewrite Forall_forall in Hv. exact (bad_invalid E vs t Hb (Hv t Ht)).
- apply existsb_exists in H as (t & Ht & Hb). rewrite Forall_forall in Hv. exact (bad_invalid E vs t Hb (Hv t Ht)).
Qed.

(* the variables a term uses, and the connected part of a constraint set *)
Fixpoint supp_from (i : nat) (v : vec) : list nat :=
match v with [] => [] | a :: v' => if a =? 0 then supp_from (S i) v' else i :: supp_from (S i) v' end.
Definition supp (t : lterm) : list nat := supp_from 0 (fst t).
Definition touches (R : list nat) (t : lterm) : bool := existsb (fun j => existsb (Nat.eqb j) R) (supp t).
Fixpoint grow (n : nat) (R : list nat) (cs : list lterm) : list nat :=
match n with O => R | S n' =>
  let R' := nodup Nat.eq_dec (R ++ flat_map supp (List.filter (touches R) cs)) in
  if Nat.eqb (length R') (length R) then R else grow n' R' cs
end.
Definition FMCAP : nat := 1000.
(* elimination order: the variables in the fewest constraints first (counted once, on the initial set) *)
Definition occ (cs : list lterm) (j : nat) : nat := length (List.filter (fun t => negb (coef j t =? 0)) cs).
Fixpoint ins (k : nat -> nat) (j : nat) (l : list nat) : list nat :=
  match l with [] => [j] | i :: t => if (k j <=? k i)%nat then j :: l else i :: ins k j t end.
Definition order (cs : list lterm) (js : list nat) : list nat :=
  let ks := map (fun j => (j, occ cs j)) js in
  let k := fun j => match find (fun p => Nat.eqb (fst p) j) ks with Some p => snd p | None => O end in
  fold_right (ins k) [] js.
(* the goal constraints and the part of base connected to them; eliminate every variable index *)
Definition unsat_g (nv : nat) (goal base : list lterm) : bool :=
  let R := grow 8 (nodup Nat.eq_dec (flat_map supp goal)) base in
  let cs := goal ++ List.filter (touches R) base in
  fmb FMCAP (order cs R) cs.
Lemma unsat_g_sound : forall E vs nv goal base, unsat_g nv goal base = true ->
  Forall (valid E vs) goal -> Forall (valid E vs) base -> False.
Proof.
intros E vs nv goal base H Hg Hb. unfold unsat_g in H.
assert (Hv : Forall (valid E vs) (goal ++ List.filter (touches (grow 8 (nodup Nat.eq_dec (flat_map supp goal)) base)) base)).
{ apply Forall_app. split; [exact Hg|]. rewrite Forall_forall in Hb |- *. intros x Hx. apply filter_In in Hx as [Hx _].
  exact (Hb x Hx). }
exact (fmb_sound E vs _ _ _ H Hv).
Qed.
(* the whole set *)
Definition unsat_all (nv : nat) (cs : list lterm) : bool := fmb FMCAP (order cs (seq 0 nv)) cs.
Lemma unsat_all_sound : forall E vs nv cs, unsat_all nv cs = true -> Forall (valid E vs) cs -> False.
Proof. intros E vs nv cs H Hv. exact (fmb_sound E vs _ _ _ H Hv). Qed.

(* ---------- variables ---------- *)
Fixpoint vidx (vs : list sv) (x : sv) : option nat :=
match vs with [] => None | y :: t => if sv_eqb y x then Some O else option_map S (vidx t x) end.
Fixpoint vunit (j : nat) : vec := match j with O => [1] | S j' => 0 :: vunit j' end.
Lemma vidx_den : forall E vs x j, vidx vs x = Some j -> vden E vs (vunit j) = U E x.
Proof.
intros E vs x. induction vs as [|y vs IH]; intros j H; cbn [vidx] in H; [discriminate|].
destruct (sv_eqb y x) eqn:He.
- injection H as <-. cbn [vunit vden]. rewrite vden_nil. apply sv_eqb_eq in He. subst y. lia.
- destruct (vidx vs x) as [j'|] eqn:Hj; cbn in H; [|discriminate]. injection H as <-.
  cbn [vunit vden]. rewrite (IH j' eq_refl). lia.
Qed.
Definition tvar (vs : list sv) (x : sv) : option lterm := option_map (fun j => (vunit j, 0)) (vidx vs x).
Lemma tvar_sound : forall E vs x t, tvar vs x = Some t -> tden E vs t = U E x.
Proof.
intros E vs x t H. unfold tvar in H. destruct (vidx vs x) as [j|] eqn:Hj; cbn in H; [|discriminate].
injection H as <-. unfold tden. cbn [fst snd]. rewrite (vidx_den E vs x j Hj). lia.
Qed.

(* ---------- per-variable bounds and the box oracle ---------- *)
Definition vb (G : facts) (x : sv) : Z * Z :=
  let lh := vbnd G x in
  match fst (rngY G x) with
  | Some (l, h) => (Z.max (fst lh) l, Z.min (snd lh) h)
  | None => lh
  end.
Lemma vb_sound : forall E G x, facts_ok E G -> fst (vb G x) <= U E x <= snd (vb G x).
Proof.
intros E G x HG. unfold vb. pose proof (vbnd_sound E G x HG) as H1. unfold inb in H1.
pose proof (proj1 (rngY_sound E G x HG)) as H2. change (bv_unsigned (sv_denot E x)) with (U E x) in H1.
destruct (fst (rngY G x)) as [[l h]|]; cbn in H2 |- *; [split; [apply Z.max_lub | apply Z.min_glb]|]; lia.
Qed.
(* bs: the boxes of vs, computed once (bs = map (vb G) vs) *)
Fixpoint vlb (bs : list (Z * Z)) (v : vec) : Z :=
match bs, v with
| b :: bs', a :: v' => (if a =? 0 then 0 else if 0 <? a then a * fst b else a * snd b) + vlb bs' v'
| _, _ => 0
end.
Lemma vlb_sound : forall E G vs v, facts_ok E G -> vlb (map (vb G) vs) v <= vden E vs v.
Proof.
intros E G vs. induction vs as [|x vs IH]; intros [|a v] HG; cbn [vlb vden map]; try lia.
pose proof (IH v HG). pose proof (vb_sound E G x HG) as [Hl Hh].
destruct (a =? 0) eqn:H0; [apply Z.eqb_eq in H0; subst a; lia|].
destruct (0 <? a) eqn:Ha; [apply Z.ltb_lt in Ha | apply Z.ltb_ge in Ha]; nia.
Qed.
Definition ent_box (bs : list (Z * Z)) (t : lterm) : bool := 0 <=? vlb bs (fst t) + snd t.
Lemma ent_box_sound : forall E G vs t, facts_ok E G -> ent_box (map (vb G) vs) t = true -> 0 <= tden E vs t.
Proof.
intros E G vs t HG H. unfold ent_box in H. apply Z.leb_le in H. unfold tden.
pose proof (vlb_sound E G vs (fst t) HG). lia.
Qed.
(* the box constraints: lo - x <= 0, x - hi <= 0 *)
Definition box_cs (bs : list (Z * Z)) : list lterm :=
  flat_map (fun j => let lh := nth j bs (0, 0) in
                     [tadd (vunit j, 0) (tconst (- snd lh)); tadd (tscale (-1) (vunit j, 0)) (tconst (fst lh))])
           (seq 0 (length bs)).
Lemma vunit_nth : forall E vs j, (j < length vs)%nat -> vden E vs (vunit j) = U E (nth j vs (SLit 0)).
Proof.
intros E vs. induction vs as [|x vs IH]; intros j Hj; cbn in Hj; [lia|].
destruct j as [|j]; cbn [vunit vden nth].
- rewrite vden_nil. lia.
- rewrite IH by lia. lia.
Qed.
Lemma box_cs_valid : forall E G vs, facts_ok E G -> Forall (valid E vs) (box_cs (map (vb G) vs)).
Proof.
intros E G vs HG. unfold box_cs. rewrite Forall_forall. intros t Ht. apply in_flat_map in Ht as (j & Hj & Ht).
apply in_seq in Hj. rewrite length_map in Hj.
rewrite (nth_indep _ (0, 0) (vb G (SLit 0))) in Ht by (rewrite length_map; lia). rewrite map_nth in Ht.
pose proof (vb_sound E G (nth j vs (SLit 0)) HG) as [Hl Hh].
assert (Hu : tden E vs (vunit j, 0) = U E (nth j vs (SLit 0))).
{ unfold tden. cbn [fst snd]. rewrite vunit_nth by lia. lia. }
unfold valid. cbn in Ht. destruct Ht as [<-|[<-|[]]]; rewrite tden_add, ?tden_scale, !tden_const, ?Hu; lia.
Qed.

(* ---------- translation of sv terms ---------- *)
Definition M31m1 : Z := 2 ^ 31 - 1.
Definition M32m1 : Z := 2 ^ 32 - 1.
Section tr.
Variable ent : lterm -> bool.
Variable vs : list sv.
Definition in_rng (h : Z) (t : lterm) : bool := ent t && ent (tsub (tconst h) t).
Definition arith (op : aluop) : option bool := match op with ALU_ADD => Some true | ALU_SUB => Some false | _ => None end.
Fixpoint tr (v : sv) : option lterm :=
match v with
| SLit z => Some (tconst (zcanon z))
| SOff n c =>
  match tvar vs (SOff n 0) with
  | Some t => let r := tadd t (tconst c) in if in_rng M64m1 r then Some r else tvar vs v
  | None => tvar vs v
  end
| SAlu op a b =>
  match arith op, tr a, tr b with
  | Some sg, Some ta, Some tb => let r := if sg then tadd ta tb else tsub ta tb in
      if in_rng M64m1 r then Some r else tvar vs v
  | _, _, _ => tvar vs v
  end
| SAluw op a b =>
  match arith op, tr a, tr b with
  | Some sg, Some ta, Some tb => let r := if sg then tadd ta tb else tsub ta tb in
      if in_rng M31m1 r then Some r else tvar vs v
  | _, _, _ => tvar vs v
  end
| SExt sg w a =>
  match tr a with
  | Some ta => if N.eqb w 32 && in_rng M31m1 ta then Some ta else tvar vs v
  | None => tvar vs v
  end
| _ => tvar vs v
end.
End tr.

Lemma in_rng_sound : forall E vs ent h t, (forall t, ent t = true -> 0 <= tden E vs t) ->
  in_rng ent h t = true -> 0 <= tden E vs t <= h.
Proof.
intros E vs ent h t He H. unfold in_rng in H. apply andb_prop in H as [H1 H2].
pose proof (He _ H1). pose proof (He _ H2) as H3. rewrite tden_sub, !tden_const in H3. lia.
Qed.
Lemma U_mod32 : forall E v, 0 <= U E v < 2 ^ 64.
Proof. intros E v. pose proof (U_range E v). unfold M64 in *. lia. Qed.
Lemma zcanon_small' : forall z, 0 <= z <= M64m1 -> zcanon z = z.
Proof. intros z H. apply zcanon_id. unfold M64, M64m1 in *. lia. Qed.
Lemma U_SAluw_lin : forall E (sg : bool) a b x y,
  U E a = x -> U E b = y -> 0 <= (if sg then x + y else x - y) <= M31m1 ->
  U E (SAluw (if sg then ALU_ADD else ALU_SUB) a b) = if sg then x + y else x - y.
Proof.
intros E sg a b x y Ha Hb Hr. rewrite U_of_S, S_SAluw, Ha, Hb.
assert (Hw : forall z, bv_swrap 32 z = bv_swrap 32 (bv_wrap 32 z)) by (intros; symmetry; apply swrap_wrap').
unfold M31m1 in Hr.
destruct sg; cbn [zalu_raw]; rewrite Hw; unfold bv_wrap; change (bv_modulus 32) with (2 ^ 32).
- rewrite <- Zplus_mod. rewrite (Z.mod_small (x + y)) by lia. rewrite swrap32_id by lia. apply wrap64_id. unfold M64; lia.
- rewrite <- Zminus_mod. rewrite (Z.mod_small (x - y)) by lia. rewrite swrap32_id by lia. apply wrap64_id. unfold M64; lia.
Qed.
Lemma U_SExt32_lin : forall E sg a x, U E a = x -> 0 <= x <= M31m1 -> U E (SExt sg 32 a) = x.
Proof.
intros E sg a x Ha Hr. rewrite U_SExt, Ha. unfold M31m1 in Hr. change (Z.of_N 32) with 32.
rewrite (Z.mod_small x) by lia. destruct sg; [rewrite swrap32_id by lia|]; apply zcanon_id; unfold M64; lia.
Qed.

Theorem tr_sound : forall E ent vs, (forall t, ent t = true -> 0 <= tden E vs t) ->
  forall v t, tr ent vs v = Some t -> U E v = tden E vs t.
Proof.
intros E ent vs He v. induction v as [z|n c|op a IHa b IHb|op a IHa b IHb|op a IHa b IHb|op a IHa b IHb|sg w a IHa
  |d i n|op a IHa|op a IHa b IHb|op a IHa b IHb c IHc]; intros t H; cbn [tr] in H;
  try (symmetry; exact (tvar_sound E vs _ t H)).
- injection H as <-. rewrite tden_const, U_SLit. reflexivity.
- destruct (tvar vs (SOff n 0)) as [t0|] eqn:Ht0; [|symmetry; exact (tvar_sound E vs _ t H)].
  destruct (in_rng ent M64m1 (tadd t0 (tconst c))) eqn:Hr; [|symmetry; exact (tvar_sound E vs _ t H)].
  injection H as <-. pose proof (in_rng_sound E vs ent _ _ He Hr) as R. rewrite tden_add, !tden_const in *.
  pose proof (tvar_sound E vs _ t0 Ht0) as H0. rewrite U_SOff in H0 |- *.
  pose proof (uat_range E n) as Hn. unfold uat in Hn. rewrite (zcanon_small' (bv_unsigned (ew E n) + 0)) in H0 by lia.
  rewrite zcanon_small' by lia. lia.
- destruct (arith op) as [sg|] eqn:Hop; [|symmetry; exact (tvar_sound E vs _ t H)].
  destruct (tr ent vs a) as [ta|]; [|symmetry; exact (tvar_sound E vs _ t H)].
  destruct (tr ent vs b) as [tb|]; [|symmetry; exact (tvar_sound E vs _ t H)].
  destruct (in_rng ent M64m1 _) eqn:Hr; [|symmetry; exact (tvar_sound E vs _ t H)].
  injection H as <-. pose proof (in_rng_sound E vs ent _ _ He Hr) as R.
  destruct op; try discriminate Hop; injection Hop as <-; rewrite U_SAlu; cbn [zalu_raw];
  rewrite ?tden_add, ?tden_sub in *; rewrite (IHa ta eq_refl), (IHb tb eq_refl); apply zcanon_small'; lia.
- destruct (arith op) as [sg|] eqn:Hop; [|symmetry; exact (tvar_sound E vs _ t H)].
  destruct (tr ent vs a) as [ta|]; [|symmetry; exact (tvar_sound E vs _ t H)].
  destruct (tr ent vs b) as [tb|]; [|symmetry; exact (tvar_sound E vs _ t H)].
  destruct (in_rng ent M31m1 _) eqn:Hr; [|symmetry; exact (tvar_sound E vs _ t H)].
  injection H as <-. pose proof (in_rng_sound E vs ent _ _ He Hr) as R.
  assert (Hop' : op = if sg then ALU_ADD else ALU_SUB) by (destruct op; try discriminate Hop; injection Hop as <-; reflexivity).
  subst op. destruct sg; rewrite ?tden_add, ?tden_sub in *;
  [apply (U_SAluw_lin E true a b) | apply (U_SAluw_lin E false a b)]; auto; lia.
- destruct (tr ent vs a) as [ta|]; [|symmetry; exact (tvar_sound E vs _ t H)].
  destruct (N.eqb w 32 && in_rng ent M31m1 ta) eqn:Hc; [|symmetry; exact (tvar_sound E vs _ t H)].
  injection H as <-. apply andb_prop in Hc as [Hw Hr]. apply N.eqb_eq in Hw. subst w.
  pose proof (in_rng_sound E vs ent _ _ He Hr) as R. apply U_SExt32_lin; [exact (IHa ta eq_refl) | lia].
Qed.

(* ---------- conditions ---------- *)
Definition S63 : Z := 2 ^ 63 - 1.
Definition cnd (ent : lterm -> bool) (c : branch_cond) (ta tb : lterm) : list lterm :=
match c with
| BC_LTU => [tadd (tsub ta tb) (tconst 1)]
| BC_GEU => [tsub tb ta]
| BC_EQ => [tsub ta tb; tsub tb ta]
| BC_NE => []
| BC_LT => if ent (tsub (tconst S63) ta) && ent (tsub (tconst S63) tb) then [tadd (tsub ta tb) (tconst 1)] else []
| BC_GE => if ent (tsub (tconst S63) ta) && ent (tsub (tconst S63) tb) then [tsub tb ta] else []
end.
(* srliw: (a >>u s) <u K, s in [1, 31], 0 <= a < 2^32  ==>  a <= K * 2^s - 1 *)
Definition srl_rule (ent : lterm -> bool) (vs : list sv) (ac : acond) : option (list lterm) :=
match ac_c ac, ac_a ac, ac_b ac with
| BC_LTU, SAluw ALU_SRL a (SLit s), SLit K =>
  if (1 <=? s) && (s <=? 31) then
    match tr ent vs a with
    | Some ta => if in_rng ent M32m1 ta then Some [tsub ta (tconst (zcanon K * 2 ^ s - 1))] else None
    | None => None
    end
  else None
| _, _, _ => None
end.
Definition cond_cs (ent : lterm -> bool) (vs : list sv) (ac : acond) : list lterm :=
match srl_rule ent vs ac with
| Some l => l
| None =>
  match tr ent vs (ac_a ac), tr ent vs (ac_b ac) with
  | Some ta, Some tb => cnd ent (ac_c ac) ta tb
  | _, _ => []
  end
end.

Lemma S_small : forall E v, 0 <= U E v <= S63 -> Sg E v = U E v.
Proof. intros E v H. rewrite S_of_U. apply swrap64_id. unfold half64, S63 in *. lia. Qed.

Lemma cnd_valid : forall E vs ent c a b ta tb, (forall t, ent t = true -> 0 <= tden E vs t) ->
  U E a = tden E vs ta -> U E b = tden E vs tb -> branch_taken c (sv_denot E a) (sv_denot E b) = true ->
  Forall (valid E vs) (cnd ent c ta tb).
Proof.
intros E vs ent c a b ta tb He Ha Hb H.
assert (Hs : forall t, ent (tsub (tconst S63) t) = true -> tden E vs t <= S63).
{ intros t Ht. pose proof (He _ Ht) as Q. rewrite tden_sub, !tden_const in Q. lia. }
destruct c; cbn [cnd branch_taken] in *; unfold valid.
- rewrite bv_eqb_unsigned in H. apply Z.eqb_eq in H. change (bv_unsigned (sv_denot E a)) with (U E a) in H.
  change (bv_unsigned (sv_denot E b)) with (U E b) in H.
  repeat constructor; unfold valid; rewrite tden_sub; lia.
- constructor.
- destruct (ent (tsub (tconst S63) ta) && ent (tsub (tconst S63) tb)) eqn:Hc; [|constructor].
  apply andb_prop in Hc as [H1 H2]. apply Hs in H1. apply Hs in H2.
  rewrite bv_lts_signed in H. apply Z.ltb_lt in H. change (bv_signed (sv_denot E a)) with (Sg E a) in H.
  change (bv_signed (sv_denot E b)) with (Sg E b) in H.
  pose proof (U_range E a). pose proof (U_range E b).
  rewrite !S_small in H by lia. repeat constructor; unfold valid; rewrite tden_add, tden_sub, !tden_const; lia.
- destruct (ent (tsub (tconst S63) ta) && ent (tsub (tconst S63) tb)) eqn:Hc; [|constructor].
  apply andb_prop in Hc as [H1 H2]. apply Hs in H1. apply Hs in H2.
  apply negb_true_iff in H. rewrite bv_lts_signed in H. apply Z.ltb_ge in H.
  change (bv_signed (sv_denot E a)) with (Sg E a) in H. change (bv_signed (sv_denot E b)) with (Sg E b) in H.
  pose proof (U_range E a). pose proof (U_range E b).
  rewrite !S_small in H by lia. repeat constructor; unfold valid; rewrite tden_sub; lia.
- rewrite bv_ltu_unsigned in H. apply Z.ltb_lt in H. change (bv_unsigned (sv_denot E a)) with (U E a) in H.
  change (bv_unsigned (sv_denot E b)) with (U E b) in H.
  repeat constructor; unfold valid; rewrite tden_add, tden_sub, !tden_const; lia.
- apply negb_true_iff in H. rewrite bv_ltu_unsigned in H. apply Z.ltb_ge in H.
  change (bv_unsigned (sv_denot E a)) with (U E a) in H. change (bv_unsigned (sv_denot E b)) with (U E b) in H.
  repeat constructor; unfold valid; rewrite tden_sub; lia.
Qed.

Lemma U_srliw : forall E a s x, 1 <= s <= 31 -> U E a = x -> 0 <= x <= M32m1 ->
  U E (SAluw ALU_SRL a (SLit s)) = x / 2 ^ s.
Proof.
intros E a s x Hs Ha Hx. rewrite U_of_S, S_SAluw, Ha, U_SLit. cbn [zalu_raw]. unfold M32m1 in Hx.
rewrite (Z.mod_small x) by lia. rewrite (zcanon_id s) by (unfold M64; lia).
rewrite (Z.mod_small s) by lia.
assert (Hl : Z.land s 31 = s).
{ change 31 with (Z.ones 5). rewrite Z.land_ones by lia. apply Z.mod_small. lia. }
rewrite Hl, Z.shiftr_div_pow2 by lia.
assert (Hq : 0 <= x / 2 ^ s < 2 ^ 31).
{ split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; [lia|].
  assert (2 <= 2 ^ s) by (change 2 with (2 ^ 1) at 1; apply Z.pow_le_mono_r; lia). nia. }
rewrite swrap32_id by lia. apply wrap64_id. unfold M64; lia.
Qed.

Lemma cond_cs_valid : forall E vs ent ac, (forall t, ent t = true -> 0 <= tden E vs t) -> acond_ok E ac ->
  Forall (valid E vs) (cond_cs ent vs ac).
Proof.
intros E vs ent [c a b] He Hac. unfold acond_ok in Hac. cbn [ac_c ac_a ac_b] in Hac. unfold cond_cs.
destruct (srl_rule ent vs (mkAC c a b)) as [l|] eqn:Hs.
- unfold srl_rule in Hs. cbn [ac_c ac_a ac_b] in Hs.
  destruct c; try discriminate Hs. destruct a as [| |op|op a' s'| | | | | | |]; try discriminate Hs.
  destruct op; try discriminate Hs. destruct s' as [s| | | | | | | | | |]; try discriminate Hs.
  destruct b as [K| | | | | | | | | |]; try discriminate Hs.
  destruct ((1 <=? s) && (s <=? 31)) eqn:Hsr; [|discriminate Hs].
  destruct (tr ent vs a') as [ta|] eqn:Ht; [|discriminate Hs].
  destruct (in_rng ent M32m1 ta) eqn:Hr; [|discriminate Hs]. injection Hs as <-.
  apply andb_prop in Hsr as [Hs1 Hs2]. apply Z.leb_le in Hs1, Hs2.
  pose proof (in_rng_sound E vs ent _ _ He Hr) as R.
  pose proof (tr_sound E ent vs He a' ta Ht) as Ha.
  cbn [branch_taken] in Hac. rewrite bv_ltu_unsigned in Hac. apply Z.ltb_lt in Hac.
  change (bv_unsigned (sv_denot E (SAluw ALU_SRL a' (SLit s)))) with (U E (SAluw ALU_SRL a' (SLit s))) in Hac.
  change (bv_unsigned (sv_denot E (SLit K))) with (U E (SLit K)) in Hac.
  rewrite (U_srliw E a' s (tden E vs ta)) in Hac by (try exact Ha; lia). rewrite U_SLit in Hac.
  constructor; [|constructor]. unfold valid. rewrite tden_sub, !tden_const.
  assert (Hp : 0 < 2 ^ s) by (apply Z.pow_pos_nonneg; lia).
  destruct (Z_lt_le_dec (tden E vs ta) (zcanon K * 2 ^ s)) as [Hlt|Hge]; [lia|].
  exfalso. pose proof (Z.div_le_lower_bound (tden E vs ta) (2 ^ s) (zcanon K) Hp ltac:(lia)). lia.
- cbn [ac_a ac_b ac_c]. destruct (tr ent vs a) as [ta|] eqn:Ha; [|constructor]. destruct (tr ent vs b) as [tb|] eqn:Hb; [|constructor].
  exact (cnd_valid E vs ent c a b ta tb He (tr_sound E ent vs He a ta Ha) (tr_sound E ent vs He b tb Hb) Hac).
Qed.
Lemma conds_cs_valid : forall E vs ent l, (forall t, ent t = true -> 0 <= tden E vs t) -> conds_ok E l ->
  Forall (valid E vs) (flat_map (cond_cs ent vs) l).
Proof.
intros E vs ent l He. induction l as [|ac l IH]; intros Hl; cbn [flat_map]; [constructor|].
destruct Hl as [Hac Hl]. apply Forall_app. split; [exact (cond_cs_valid E vs ent ac He Hac) | exact (IH Hl)].
Qed.

(* ---------- the variable list and the two passes ---------- *)
Fixpoint leaves (v : sv) : list sv :=
match v with
| SLit _ => []
| SOff n c => [SOff n 0; v]
| SAlu ALU_ADD a b | SAlu ALU_SUB a b | SAluw ALU_ADD a b | SAluw ALU_SUB a b => v :: leaves a ++ leaves b
| SAluw ALU_SRL a _ => v :: leaves a
| SExt _ _ a => v :: leaves a
| _ => [v]
end.
Fixpoint dedup (acc l : list sv) : list sv :=
match l with [] => rev acc | x :: t => if existsb (sv_eqb x) acc then dedup acc t else dedup (x :: acc) t end.
(* only conditions that mention an atom take part (the rest are byte-level facts with no linear content) *)
Fixpoint has_atom (v : sv) : bool :=
match v with
| SOff _ _ => true
| SAlu _ a b | SAluw _ a b | SMd _ a b | SMdw _ a b => has_atom a || has_atom b
| SExt _ _ a => has_atom a
| _ => false
end.
Definition lconds (G : facts) : list acond := List.filter (fun ac => has_atom (ac_a ac) || has_atom (ac_b ac)) (f_conds G).
Lemma lconds_ok : forall E G, facts_ok E G -> conds_ok E (lconds G).
Proof.
intros E G HG. pose proof (proj1 (proj2 HG)) as H. unfold lconds. induction (f_conds G) as [|c l IH]; [exact I|].
destruct H as [Hc Hl]. cbn [List.filter]. destruct (_ || _); [split; [exact Hc|]|]; exact (IH Hl).
Qed.
Definition mkvs (G : facts) (extra : list sv) : list sv :=
  dedup [] (flat_map (fun ac => leaves (ac_a ac) ++ leaves (ac_b ac)) (lconds G) ++ flat_map leaves extra).
Definition base1 (G : facts) (vs : list sv) (bs : list (Z * Z)) : list lterm :=
  box_cs bs ++ flat_map (cond_cs (ent_box bs) vs) (lconds G).
Definition ent2 (bs : list (Z * Z)) (nv : nat) (b1 : list lterm) (t : lterm) : bool :=
  ent_box bs t || unsat_g nv [tadd t (tconst 1)] b1.
Definition base2 (G : facts) (vs : list sv) (bs : list (Z * Z)) (b1 : list lterm) : list lterm :=
  box_cs bs ++ flat_map (cond_cs (ent2 bs (length vs) b1) vs) (lconds G).

Lemma base1_valid : forall E G vs, facts_ok E G -> Forall (valid E vs) (base1 G vs (map (vb G) vs)).
Proof.
intros E G vs HG. unfold base1. apply Forall_app. split; [exact (box_cs_valid E G vs HG)|].
apply conds_cs_valid; [intros t Ht; exact (ent_box_sound E G vs t HG Ht) | exact (lconds_ok E G HG)].
Qed.
Lemma ent2_sound : forall E G vs t, facts_ok E G ->
  ent2 (map (vb G) vs) (length vs) (base1 G vs (map (vb G) vs)) t = true -> 0 <= tden E vs t.
Proof.
intros E G vs t HG H. unfold ent2 in H. apply orb_prop in H as [H|H]; [exact (ent_box_sound E G vs t HG H)|].
destruct (Z_lt_le_dec (tden E vs t) 0) as [Hn|Hp]; [|exact Hp]. exfalso.
apply (unsat_g_sound E vs _ _ _ H); [|exact (base1_valid E G vs HG)].
constructor; [|constructor]. unfold valid. rewrite tden_add, !tden_const. lia.
Qed.
Lemma base2_valid : forall E G vs, facts_ok E G ->
  Forall (valid E vs) (base2 G vs (map (vb G) vs) (base1 G vs (map (vb G) vs))).
Proof.
intros E G vs HG. unfold base2. apply Forall_app. split; [exact (box_cs_valid E G vs HG)|].
apply conds_cs_valid; [intros t Ht; exact (ent2_sound E G vs t HG Ht) | exact (lconds_ok E G HG)].
Qed.
(* everything computed once per query *)
Record lctx := LC { lc_vs : list sv; lc_e : lterm -> bool; lc_B : list lterm }.
Definition mkctx (G : facts) (extra : list sv) : lctx :=
  let vs := mkvs G extra in let bs := map (vb G) vs in let b1 := base1 G vs bs in
  let e := ent2 bs (length vs) b1 in LC vs e (base2 G vs bs b1).
Lemma mkctx_ok : forall E G extra, facts_ok E G -> let C := mkctx G extra in
  (forall t, lc_e C t = true -> 0 <= tden E (lc_vs C) t) /\ Forall (valid E (lc_vs C)) (lc_B C).
Proof.
intros E G extra HG. cbn zeta. unfold mkctx. cbn [lc_e lc_vs lc_B].
split; [intros t Ht; exact (ent2_sound E G _ t HG Ht) | exact (base2_valid E G _ HG)].
Qed.

(* ---------- the decision procedures ---------- *)
(* the facts are contradictory *)
Definition lin_unsat (G : facts) : bool := let C := mkctx G [] in unsat_all (length (lc_vs C)) (lc_B C).
Theorem lin_unsat_sound : forall E G, facts_ok E G -> lin_unsat G = true -> False.
Proof.
intros E G HG H. unfold lin_unsat in H. destruct (mkctx_ok E G [] HG) as [_ HB].
exact (unsat_all_sound E _ _ _ H HB).
Qed.

(* a branch: refute one side; each side as a disjunction of conjunctions *)
Definition dnf (ent : lterm -> bool) (c : branch_cond) (ta tb : lterm) : list (list lterm) :=
match c with
| BC_NE => [[tadd (tsub ta tb) (tconst 1)]; [tadd (tsub tb ta) (tconst 1)]]
| _ => [cnd ent c ta tb]
end.
Lemma dnf_valid : forall E vs ent c a b ta tb, (forall t, ent t = true -> 0 <= tden E vs t) ->
  U E a = tden E vs ta -> U E b = tden E vs tb -> branch_taken c (sv_denot E a) (sv_denot E b) = true ->
  exists g, In g (dnf ent c ta tb) /\ Forall (valid E vs) g.
Proof.
intros E vs ent c a b ta tb He Ha Hb H.
destruct c as [| | | | |] eqn:Hc; [ | | exists (cnd ent c ta tb) .. ]; subst c;
  try (split; [left; reflexivity | exact (cnd_valid E vs ent _ a b ta tb He Ha Hb H)]).
{ exists (cnd ent BC_EQ ta tb). split; [left; reflexivity | exact (cnd_valid E vs ent _ a b ta tb He Ha Hb H)]. }
cbn [branch_taken] in H. apply negb_true_iff in H. rewrite bv_eqb_unsigned in H. apply Z.eqb_neq in H.
change (bv_unsigned (sv_denot E a)) with (U E a) in H. change (bv_unsigned (sv_denot E b)) with (U E b) in H.
destruct (Z_lt_le_dec (U E a) (U E b)).
- exists [tadd (tsub ta tb) (tconst 1)]. split; [left; reflexivity|]. constructor; [|constructor].
  unfold valid. rewrite tden_add, tden_sub, !tden_const. lia.
- exists [tadd (tsub tb ta) (tconst 1)]. split; [right; left; reflexivity|]. constructor; [|constructor].
  unfold valid. rewrite tden_add, tden_sub, !tden_const. lia.
Qed.
Definition refutes (nv : nat) (base : list lterm) (d : list (list lterm)) : bool :=
  forallb (fun g => unsat_g nv g base) d.
Definition decideL (G : facts) (c : branch_cond) (a b : sv) : option bool :=
  let C := mkctx G [a; b] in let vs := lc_vs C in let e := lc_e C in let B := lc_B C in
  match tr e vs a, tr e vs b with
  | Some ta, Some tb =>
    if refutes (length vs) B (dnf e c ta tb) then Some false
    else if refutes (length vs) B (dnf e (neg_bc c) ta tb) then Some true
    else None
  | _, _ => None
  end.
Lemma refutes_sound : forall E vs ent nv base c a b ta tb, (forall t, ent t = true -> 0 <= tden E vs t) ->
  Forall (valid E vs) base -> U E a = tden E vs ta -> U E b = tden E vs tb ->
  refutes nv base (dnf ent c ta tb) = true -> branch_taken c (sv_denot E a) (sv_denot E b) = false.
Proof.
intros E vs ent nv base c a b ta tb He Hb Ha Hbb H.
destruct (branch_taken c (sv_denot E a) (sv_denot E b)) eqn:Ht; [|reflexivity]. exfalso.
destruct (dnf_valid E vs ent c a b ta tb He Ha Hbb Ht) as (g & Hg & Hv).
unfold refutes in H. rewrite forallb_forall in H. exact (unsat_g_sound E vs nv g base (H g Hg) Hv Hb).
Qed.
Theorem decideL_sound : forall E G c a b r, facts_ok E G -> decideL G c a b = Some r ->
  branch_taken c (sv_denot E a) (sv_denot E b) = r.
Proof.
intros E G c a b r HG H. unfold decideL in H. destruct (mkctx_ok E G [a; b] HG) as [He HB].
set (C := mkctx G [a; b]) in *. set (vs := lc_vs C) in *.
destruct (tr _ vs a) as [ta|] eqn:Ha; [|discriminate]. destruct (tr _ vs b) as [tb|] eqn:Hb; [|discriminate].
pose proof (tr_sound E _ vs He a ta Ha) as Ua. pose proof (tr_sound E _ vs He b tb Hb) as Ub.
destruct (refutes _ _ (dnf _ c ta tb)) eqn:R1.
- injection H as <-. exact (refutes_sound E vs _ _ _ c a b ta tb He HB Ua Ub R1).
- destruct (refutes _ _ (dnf _ (neg_bc c) ta tb)) eqn:R2; [|discriminate]. injection H as <-.
  pose proof (refutes_sound E vs _ _ _ (neg_bc c) a b ta tb He HB Ua Ub R2) as Q.
  rewrite branch_taken_neg in Q. apply negb_false_iff in Q. exact Q.
Qed.

(* bounds: U v <= k and k <= U v *)
Definition lin_ub (G : facts) (v : sv) (k : Z) : bool :=
  let C := mkctx G [v] in let vs := lc_vs C in
  match tr (lc_e C) vs v with
  | Some t => lc_e C (tsub (tconst k) t) || unsat_g (length vs) [tsub (tconst (k + 1)) t] (lc_B C)
  | None => false
  end.
Definition lin_lb (G : facts) (v : sv) (k : Z) : bool :=
  let C := mkctx G [v] in let vs := lc_vs C in
  match tr (lc_e C) vs v with
  | Some t => lc_e C (tsub t (tconst k)) || unsat_g (length vs) [tadd (tsub t (tconst k)) (tconst 1)] (lc_B C)
  | None => false
  end.
Lemma lin_ub_sound : forall E G v k, facts_ok E G -> lin_ub G v k = true -> U E v <= k.
Proof.
intros E G v k HG H. unfold lin_ub in H. destruct (mkctx_ok E G [v] HG) as [He HB].
set (C := mkctx G [v]) in *. set (vs := lc_vs C) in *.
destruct (tr _ vs v) as [t|] eqn:Ht; [|discriminate]. rewrite (tr_sound E _ vs He v t Ht).
apply orb_prop in H as [H|H].
- pose proof (He _ H) as Q. rewrite tden_sub, !tden_const in Q. lia.
- destruct (Z_le_gt_dec (tden E vs t) k) as [Hle|Hgt]; [exact Hle|]. exfalso.
  apply (unsat_g_sound E vs _ _ _ H); [|exact HB].
  constructor; [|constructor]. unfold valid. rewrite tden_sub, !tden_const. lia.
Qed.
Lemma lin_lb_sound : forall E G v k, facts_ok E G -> lin_lb G v k = true -> k <= U E v.
Proof.
intros E G v k HG H. unfold lin_lb in H. destruct (mkctx_ok E G [v] HG) as [He HB].
set (C := mkctx G [v]) in *. set (vs := lc_vs C) in *.
destruct (tr _ vs v) as [t|] eqn:Ht; [|discriminate]. rewrite (tr_sound E _ vs He v t Ht).
apply orb_prop in H as [H|H].
- pose proof (He _ H) as Q. rewrite tden_sub, !tden_const in Q. lia.
- destruct (Z_le_gt_dec k (tden E vs t)) as [Hle|Hgt]; [exact Hle|]. exfalso.
  apply (unsat_g_sound E vs _ _ _ H); [|exact HB].
  constructor; [|constructor]. unfold valid. rewrite tden_add, tden_sub, !tden_const. lia.
Qed.

(* ---------- the same queries against one context built once (for many queries over the same facts) ---------- *)
Definition ctx_ok (E : env) (C : lctx) : Prop :=
  (forall t, lc_e C t = true -> 0 <= tden E (lc_vs C) t) /\ Forall (valid E (lc_vs C)) (lc_B C).
Lemma mkctx_ok' : forall E G extra, facts_ok E G -> ctx_ok E (mkctx G extra).
Proof. intros E G extra HG. exact (mkctx_ok E G extra HG). Qed.
Definition ctx_decide (C : lctx) (c : branch_cond) (a b : sv) : option bool :=
  let vs := lc_vs C in let e := lc_e C in let B := lc_B C in
  match tr e vs a, tr e vs b with
  | Some ta, Some tb =>
    if refutes (length vs) B (dnf e c ta tb) then Some false
    else if refutes (length vs) B (dnf e (neg_bc c) ta tb) then Some true
    else None
  | _, _ => None
  end.
Theorem ctx_decide_sound : forall E C c a b r, ctx_ok E C -> ctx_decide C c a b = Some r ->
  branch_taken c (sv_denot E a) (sv_denot E b) = r.
Proof.
intros E C c a b r [He HB] H. unfold ctx_decide in H. set (vs := lc_vs C) in *.
destruct (tr _ vs a) as [ta|] eqn:Ha; [|discriminate]. destruct (tr _ vs b) as [tb|] eqn:Hb; [|discriminate].
pose proof (tr_sound E _ vs He a ta Ha) as Ua. pose proof (tr_sound E _ vs He b tb Hb) as Ub.
destruct (refutes _ _ (dnf _ c ta tb)) eqn:R1.
- injection H as <-. exact (refutes_sound E vs _ _ _ c a b ta tb He HB Ua Ub R1).
- destruct (refutes _ _ (dnf _ (neg_bc c) ta tb)) eqn:R2; [|discriminate]. injection H as <-.
  pose proof (refutes_sound E vs _ _ _ (neg_bc c) a b ta tb He HB Ua Ub R2) as Q.
  rewrite branch_taken_neg in Q. apply negb_false_iff in Q. exact Q.
Qed.
Definition ctx_ub (C : lctx) (v : sv) (k : Z) : bool :=
  let vs := lc_vs C in
  match tr (lc_e C) vs v with
  | Some t => lc_e C (tsub (tconst k) t) || unsat_g (length vs) [tsub (tconst (k + 1)) t] (lc_B C)
  | None => false
  end.
Definition ctx_lb (C : lctx) (v : sv) (k : Z) : bool :=
  let vs := lc_vs C in
  match tr (lc_e C) vs v with
  | Some t => lc_e C (tsub t (tconst k)) || unsat_g (length vs) [tadd (tsub t (tconst k)) (tconst 1)] (lc_B C)
  | None => false
  end.
Lemma ctx_ub_sound : forall E C v k, ctx_ok E C -> ctx_ub C v k = true -> U E v <= k.
Proof.
intros E C v k [He HB] H. unfold ctx_ub in H. set (vs := lc_vs C) in *.
destruct (tr _ vs v) as [t|] eqn:Ht; [|discriminate]. rewrite (tr_sound E _ vs He v t Ht).
apply orb_prop in H as [H|H].
- pose proof (He _ H) as Q. rewrite tden_sub, !tden_const in Q. lia.
- destruct (Z_le_gt_dec (tden E vs t) k) as [Hle|Hgt]; [exact Hle|]. exfalso.
  apply (unsat_g_sound E vs _ _ _ H); [|exact HB].
  constructor; [|constructor]. unfold valid. rewrite tden_sub, !tden_const. lia.
Qed.
Lemma ctx_lb_sound : forall E C v k, ctx_ok E C -> ctx_lb C v k = true -> k <= U E v.
Proof.
intros E C v k [He HB] H. unfold ctx_lb in H. set (vs := lc_vs C) in *.
destruct (tr _ vs v) as [t|] eqn:Ht; [|discriminate]. rewrite (tr_sound E _ vs He v t Ht).
apply orb_prop in H as [H|H].
- pose proof (He _ H) as Q. rewrite tden_sub, !tden_const in Q. lia.
- destruct (Z_le_gt_dec k (tden E vs t)) as [Hle|Hgt]; [exact Hle|]. exfalso.
  apply (unsat_g_sound E vs _ _ _ H); [|exact HB].
  constructor; [|constructor]. unfold valid. rewrite tden_add, tden_sub, !tden_const. lia.
Qed.

Print Assumptions decideL_sound.
Print Assumptions lin_unsat_sound.
Print Assumptions lin_ub_sound.
