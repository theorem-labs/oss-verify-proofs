(* Linear bound terms for symbolic-extent regions.  A lin (atoms, c) denotes  sum of u(ew E a) over atoms + c,
   over the integers (unsigned atom values, no wrap).  lin_le decides a <= b: common atoms cancel, the rest is
   bounded by atom bounds read off the facts (atom ranges, conditions on atom+z against a literal, alignment
   rounding), directly or through one linear fact x <= y.  lsubst applies a LoopCov renaming to a lin, after
   checking that every renamed atom's value SOff m z does not wrap. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YP0m YP0e YP09 YP0l.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import LoopCov.
Import ListNotations.
Open Scope Z_scope.

Definition lin := (list nat * Z)%type.
Definition uat (E : env) (n : nat) : Z := bv_unsigned (ew E n).
Fixpoint asum (E : env) (l : list nat) : Z := match l with [] => 0 | n :: t => uat E n + asum E t end.
Definition lden (E : env) (a : lin) : Z := asum E (fst a) + snd a.
Definition M64m1 : Z := 2 ^ 64 - 1.

Lemma uat_range : forall E n, 0 <= uat E n <= M64m1.
Proof. intros E n. unfold uat, M64m1. pose proof (bv_unsigned_in_range 64 (ew E n)) as H. unfold bv_modulus in H. cbn [Z.of_N] in H. lia. Qed.

Lemma asum_app : forall E a b, asum E (a ++ b) = asum E a + asum E b.
Proof. intros E a b. induction a as [|x a IH]; cbn; lia. Qed.

Fixpoint rem1 (n : nat) (l : list nat) : option (list nat) :=
match l with [] => None | m :: t => if Nat.eqb n m then Some t else option_map (cons m) (rem1 n t) end.
Lemma rem1_sum : forall E n l t, rem1 n l = Some t -> asum E l = uat E n + asum E t.
Proof.
intros E n l. induction l as [|m l IH]; intros t H; cbn in H; [discriminate|].
destruct (Nat.eqb n m) eqn:Hnm.
- apply Nat.eqb_eq in Hnm. subst. injection H as <-. reflexivity.
- destruct (rem1 n l) as [t'|] eqn:Hr; cbn in H; [|discriminate]. injection H as <-. cbn. rewrite (IH t' eq_refl). lia.
Qed.

Fixpoint cancel (xs ys : list nat) : list nat * list nat :=
match xs with
| [] => ([], ys)
| x :: t => match rem1 x ys with
  | Some ys' => cancel t ys'
  | None => let '(r, s) := cancel t ys in (x :: r, s) end
end.
Lemma cancel_sum : forall E xs ys, asum E xs - asum E (fst (cancel xs ys)) = asum E ys - asum E (snd (cancel xs ys)).
Proof.
intros E xs. induction xs as [|x t IH]; intros ys; cbn [cancel]; [cbn; lia|].
destruct (rem1 x ys) as [ys'|] eqn:Hr.
- pose proof (IH ys'). rewrite (rem1_sum E x ys ys' Hr). cbn [asum]. lia.
- pose proof (IH ys). destruct (cancel t ys) as [r s]. cbn [fst snd asum] in *. lia.
Qed.

(* ---------- bounds ---------- *)
Definition cbnd (v : sv) (lh : Z * Z) (c : acond) : Z * Z :=
let l := fst lh in let h := snd lh in
match ac_c c with
| BC_LTU =>
  match ac_a c with
  | SLit k => if sv_eqb (ac_b c) v then (Z.max l (zcanon k + 1), h) else lh
  | _ => match ac_b c with
         | SLit k => if sv_eqb (ac_a c) v then (l, Z.min h (zcanon k - 1)) else lh
         | _ => lh end
  end
| BC_GEU =>
  match ac_a c with
  | SLit k => if sv_eqb (ac_b c) v then (l, Z.min h (zcanon k)) else lh
  | _ => match ac_b c with
         | SLit k => if sv_eqb (ac_a c) v then (Z.max l (zcanon k), h) else lh
         | _ => lh end
  end
| _ => lh
end.

Definition inb (E : env) (v : sv) (lh : Z * Z) : Prop := fst lh <= bv_unsigned (sv_denot E v) <= snd lh.

Lemma inb_lo : forall E v l h b k, sv_eqb b v = true -> zcanon k < bv_unsigned (sv_denot E b) -> inb E v (l, h) ->
  inb E v (Z.max l (zcanon k + 1), h).
Proof.
intros E v l h b k He Hc Hin. apply sv_eqb_denot with (E := E) in He. rewrite He in Hc.
unfold inb in *. cbn [fst snd] in *. split; [apply Z.max_lub|]; lia.
Qed.
Lemma inb_lo' : forall E v l h b k, sv_eqb b v = true -> zcanon k <= bv_unsigned (sv_denot E b) -> inb E v (l, h) ->
  inb E v (Z.max l (zcanon k), h).
Proof.
intros E v l h b k He Hc Hin. apply sv_eqb_denot with (E := E) in He. rewrite He in Hc.
unfold inb in *. cbn [fst snd] in *. split; [apply Z.max_lub|]; lia.
Qed.
Lemma inb_hi : forall E v l h b k, sv_eqb b v = true -> bv_unsigned (sv_denot E b) < zcanon k -> inb E v (l, h) ->
  inb E v (l, Z.min h (zcanon k - 1)).
Proof.
intros E v l h b k He Hc Hin. apply sv_eqb_denot with (E := E) in He. rewrite He in Hc.
unfold inb in *. cbn [fst snd] in *. split; [|apply Z.min_glb]; lia.
Qed.
Lemma inb_hi' : forall E v l h b k, sv_eqb b v = true -> bv_unsigned (sv_denot E b) <= zcanon k -> inb E v (l, h) ->
  inb E v (l, Z.min h (zcanon k)).
Proof.
intros E v l h b k He Hc Hin. apply sv_eqb_denot with (E := E) in He. rewrite He in Hc.
unfold inb in *. cbn [fst snd] in *. split; [|apply Z.min_glb]; lia.
Qed.

Lemma cbnd_sound : forall E v lh c, acond_ok E c -> inb E v lh -> inb E v (cbnd v lh c).
Proof.
intros E v [l h] [cc a b] Hc Hin. unfold acond_ok in Hc. cbn [ac_c ac_a ac_b] in Hc. unfold cbnd. cbn [ac_c ac_a ac_b fst snd].
destruct cc; try exact Hin; cbn [branch_taken] in Hc.
- rewrite bv_ltu_unsigned in Hc. apply Z.ltb_lt in Hc.
  destruct a; [ (destruct (sv_eqb b v) eqn:He; [|exact Hin]); cbn [sv_denot] in Hc; rewrite unsigned_lit in Hc; exact (inb_lo E v l h b z He Hc Hin)
  | (destruct b; try exact Hin; (destruct (sv_eqb _ v) eqn:He; [|exact Hin]); cbn [sv_denot] in Hc; rewrite unsigned_lit in Hc;
       eapply inb_hi; [exact He | exact Hc | exact Hin]) .. ].
- apply negb_true_iff in Hc. rewrite bv_ltu_unsigned in Hc. apply Z.ltb_ge in Hc.
  destruct a; [ (destruct (sv_eqb b v) eqn:He; [|exact Hin]); cbn [sv_denot] in Hc; rewrite unsigned_lit in Hc; exact (inb_hi' E v l h b z He Hc Hin)
  | (destruct b; try exact Hin; (destruct (sv_eqb _ v) eqn:He; [|exact Hin]); cbn [sv_denot] in Hc; rewrite unsigned_lit in Hc;
       eapply inb_lo'; [exact He | exact Hc | exact Hin]) .. ].
Qed.

Definition vbnd (G : facts) (v : sv) : Z * Z :=
fold_left (cbnd v) (f_conds G) (match sv_range G v with Some lh => lh | None => (0, M64m1) end).

Lemma fold_cbnd_sound : forall E v l lh, conds_ok E l -> inb E v lh -> inb E v (fold_left (cbnd v) l lh).
Proof.
intros E v l. induction l as [|c t IH]; intros lh Hl Hin; cbn [fold_left]; [exact Hin|].
destruct Hl as [Hc Ht]. apply IH; [exact Ht|]. apply cbnd_sound; assumption.
Qed.

Lemma vbnd_sound : forall E G v, facts_ok E G -> inb E v (vbnd G v).
Proof.
intros E G v HG. unfold vbnd. apply fold_cbnd_sound; [exact (proj1 (proj2 HG))|].
destruct (sv_range G v) as [[l h]|] eqn:Hr.
- exact (sv_range_sound E G v l h HG Hr).
- unfold inb, M64m1. cbn [fst snd]. pose proof (bv_unsigned_in_range 64 (sv_denot E v)) as H.
  unfold bv_modulus in H. cbn [Z.of_N] in H. lia.
Qed.

(* bounds on an atom: its own sv bound, shifted bounds of atom+z (when that does not wrap), alignment rounding *)
Definition ab_side (G : facts) (n : nat) (lh : Z * Z) (v : sv) (c : acond) : Z * Z :=
match v with
| SOff m z =>
  if Nat.eqb m n then
    match sv_range G v with
    | Some _ => let lh' := cbnd v (0, M64m1) c in (Z.max (fst lh) (fst lh' - z), Z.min (snd lh) (snd lh' - z))
    | None => lh
    end
  else lh
| _ => lh
end.
Definition ab1 (G : facts) (n : nat) (lh : Z * Z) (c : acond) : Z * Z :=
ab_side G n (ab_side G n lh (ac_a c) c) (ac_b c) c.
Definition rnd (al2 : Z) (lh : Z * Z) : Z * Z :=
let k := 2 ^ al2 in (fst lh + (- fst lh) mod k, snd lh - snd lh mod k).
Definition abnd (G : facts) (n : nat) : Z * Z :=
let lh := fold_left (ab1 G n) (f_conds G) (vbnd G (SOff n 0)) in
match atom_lookup (f_atoms G) n with Some f => rnd (af_al2 f) lh | None => lh end.

Definition ina (E : env) (n : nat) (lh : Z * Z) : Prop := fst lh <= uat E n <= snd lh.

Lemma ab_side_sound : forall E G n lh v c, facts_ok E G -> acond_ok E c -> ina E n lh -> ina E n (ab_side G n lh v c).
Proof.
intros E G n lh v c HG Hc Hin. unfold ab_side. destruct v; try exact Hin.
destruct (Nat.eqb n0 n) eqn:Hn; [|exact Hin]. apply Nat.eqb_eq in Hn. subst n0.
destruct (sv_range G (SOff n z)) as [[lo hi]|] eqn:Hr; [|exact Hin].
pose proof (SOff_nowrap E G n z lo hi HG Hr) as Hnw.
assert (H0 : inb E (SOff n z) (0, M64m1)).
{ unfold inb, M64m1. cbn [fst snd]. pose proof (bv_unsigned_in_range 64 (sv_denot E (SOff n z))) as H.
  unfold bv_modulus in H. cbn [Z.of_N] in H. lia. }
pose proof (cbnd_sound E (SOff n z) (0, M64m1) c Hc H0) as H1.
destruct (cbnd (SOff n z) (0, M64m1) c) as [l' h']. unfold inb in H1. cbn [fst snd] in *. rewrite Hnw in H1.
unfold ina, uat in *. cbn [fst snd]. split; [apply Z.max_lub | apply Z.min_glb]; lia.
Qed.

Lemma fold_ab1_sound : forall E G n l lh, facts_ok E G -> conds_ok E l -> ina E n lh -> ina E n (fold_left (ab1 G n) l lh).
Proof.
intros E G n l. induction l as [|c t IH]; intros lh HG Hl Hin; cbn [fold_left]; [exact Hin|].
destruct Hl as [Hc Ht]. apply IH; [exact HG | exact Ht|]. unfold ab1.
apply ab_side_sound; [exact HG | exact Hc|]. apply ab_side_sound; assumption.
Qed.

Lemma rnd_sound : forall al2 l h x, 0 <= al2 -> x mod 2 ^ al2 = 0 -> l <= x <= h ->
  fst (rnd al2 (l, h)) <= x <= snd (rnd al2 (l, h)).
Proof.
intros al2 l h x Ha Hx [Hl Hh]. unfold rnd. cbn [fst snd]. set (k := 2 ^ al2) in *.
assert (Hk : 0 < k) by (subst k; apply Z.pow_pos_nonneg; lia).
pose proof (Z.div_mod x k ltac:(lia)) as Dx. rewrite Hx, Z.add_0_r in Dx.
pose proof (Z.div_mod (- l) k ltac:(lia)) as Dl. pose proof (Z.mod_pos_bound (- l) k Hk) as Rl.
pose proof (Z.div_mod h k ltac:(lia)) as Dh. pose proof (Z.mod_pos_bound h k Hk) as Rh.
set (q := x / k) in *. set (ql := (- l) / k) in *. set (qh := h / k) in *.
set (rl := (- l) mod k) in *. set (rh := h mod k) in *. clearbody q ql qh rl rh.
split.
- assert (- ql - q <= 0) by nia. nia.
- assert (q - qh <= 0) by nia. nia.
Qed.

Lemma abnd_sound : forall E G n, facts_ok E G -> ina E n (abnd G n).
Proof.
intros E G n HG. unfold abnd.
assert (H0 : ina E n (vbnd G (SOff n 0))).
{ pose proof (vbnd_sound E G (SOff n 0) HG) as H. unfold inb, ina, uat in *.
  cbn [sv_denot] in H. rewrite Z.add_0_r, lit_of_word in H. exact H. }
pose proof (fold_ab1_sound E G n (f_conds G) _ HG (proj1 (proj2 HG)) H0) as H1.
destruct (atom_lookup (f_atoms G) n) as [f|] eqn:Hl; [|exact H1].
pose proof (atom_lookup_ok E _ _ _ (proj1 HG) Hl) as (_ & Hm & Ha).
destruct (fold_left (ab1 G n) (f_conds G) (vbnd G (SOff n 0))) as [l h]. unfold ina in *.
apply rnd_sound; [lia | exact Hm | exact H1].
Qed.

(* ---------- comparison ---------- *)
Fixpoint sum_lo (G : facts) (l : list nat) : Z := match l with [] => 0 | n :: t => fst (abnd G n) + sum_lo G t end.
Fixpoint sum_hi (G : facts) (l : list nat) : Z := match l with [] => 0 | n :: t => snd (abnd G n) + sum_hi G t end.
Lemma sum_lo_sound : forall E G l, facts_ok E G -> sum_lo G l <= asum E l.
Proof. intros E G l HG. induction l as [|n t IH]; cbn; [lia|]. pose proof (abnd_sound E G n HG) as [H _]. lia. Qed.
Lemma sum_hi_sound : forall E G l, facts_ok E G -> asum E l <= sum_hi G l.
Proof. intros E G l HG. induction l as [|n t IH]; cbn; [lia|]. pose proof (abnd_sound E G n HG) as [_ H]. lia. Qed.

Definition dle (G : facts) (a b : lin) : bool :=
let rs := cancel (fst a) (fst b) in 0 <=? sum_lo G (snd rs) - sum_hi G (fst rs) + snd b - snd a.
Lemma dle_sound : forall E G a b, facts_ok E G -> dle G a b = true -> lden E a <= lden E b.
Proof.
intros E G [xa ca] [xb cb] HG H. unfold dle, lden in *. cbn [fst snd] in *. apply Z.leb_le in H.
pose proof (cancel_sum E xa xb). pose proof (sum_lo_sound E G (snd (cancel xa xb)) HG).
pose proof (sum_hi_sound E G (fst (cancel xa xb)) HG). lia.
Qed.

Definition lfacts_ok (E : env) (F : list (lin * lin)) : Prop := Forall (fun p => lden E (fst p) <= lden E (snd p)) F.
Definition ladd (a b : lin) : lin := (fst a ++ fst b, snd a + snd b).
Lemma ladd_den : forall E a b, lden E (ladd a b) = lden E a + lden E b.
Proof. intros E [xa ca] [xb cb]. unfold ladd, lden. cbn [fst snd]. rewrite asum_app. lia. Qed.

(* a <= b directly, or through a fact x <= y: a + y <= b + x *)
Definition lin_le (G : facts) (F : list (lin * lin)) (a b : lin) : bool :=
dle G a b || existsb (fun p => dle G (ladd a (snd p)) (ladd b (fst p))) F.
Lemma lin_le_sound : forall E G F a b, facts_ok E G -> lfacts_ok E F -> lin_le G F a b = true -> lden E a <= lden E b.
Proof.
intros E G F a b HG HF H. unfold lin_le in H. apply orb_prop in H as [H|H]; [exact (dle_sound E G a b HG H)|].
apply existsb_exists in H as (p & Hp & H).
unfold lfacts_ok in HF. rewrite Forall_forall in HF. pose proof (HF p Hp).
pose proof (dle_sound E G _ _ HG H) as Hd. rewrite !ladd_den in Hd. lia.
Qed.

Definition lin_eqb (a b : lin) : bool :=
match cancel (fst a) (fst b) with ([], []) => Z.eqb (snd a) (snd b) | _ => false end.
Lemma lin_eqb_sound : forall E a b, lin_eqb a b = true -> lden E a = lden E b.
Proof.
intros E [xa ca] [xb cb] H. unfold lin_eqb, lden in *. cbn [fst snd] in *. pose proof (cancel_sum E xa xb) as Hc.
destruct (cancel xa xb) as [[|] [|]]; try discriminate. apply Z.eqb_eq in H. cbn in Hc. lia.
Qed.

(* ---------- renaming ---------- *)
Definition rn1 (G : facts) (F : list (lin * lin)) (s : ren) (n : nat) : option lin :=
match ren_lookup s n with
| None => Some ([n], 0)
| Some (SOff m z) => if lin_le G F ([], 0) ([m], z) && lin_le G F ([m], z) ([], M64m1) then Some ([m], z) else None
| Some (SLit c) => Some ([], zcanon c)
| Some _ => None
end.
Fixpoint lsub_l (G : facts) (F : list (lin * lin)) (s : ren) (l : list nat) : option lin :=
match l with
| [] => Some ([], 0)
| n :: t => match rn1 G F s n, lsub_l G F s t with
            | Some (a, c), Some (b, d) => Some (a ++ b, c + d)
            | _, _ => None end
end.
Definition lsubst (G : facts) (F : list (lin * lin)) (s : ren) (a : lin) : option lin :=
match lsub_l G F s (fst a) with Some (b, c) => Some (b, c + snd a) | None => None end.

Lemma rn1_sound : forall E G F s n l, facts_ok E G -> lfacts_ok E F -> rn1 G F s n = Some l -> uat (renv E s) n = lden E l.
Proof.
intros E G F s n l HG HF H. unfold rn1 in H. unfold uat. cbn [ew renv].
destruct (ren_lookup s n) as [v|] eqn:Hl.
- destruct v; try discriminate.
  + injection H as <-. unfold lden. cbn [asum fst snd sv_denot]. rewrite unsigned_lit. lia.
  + destruct (lin_le G F ([], 0) ([n0], z)) eqn:H1; [|discriminate].
    destruct (lin_le G F ([n0], z) ([], M64m1)) eqn:H2; [|discriminate]. cbn in H. injection H as <-.
    pose proof (lin_le_sound E G F _ _ HG HF H1) as L1. pose proof (lin_le_sound E G F _ _ HG HF H2) as L2.
    unfold lden, M64m1 in *. cbn [asum fst snd] in *. unfold uat in *. cbn [sv_denot]. rewrite unsigned_lit. unfold zcanon, M64. rewrite Z.mod_small by lia. lia.
- injection H as <-. unfold lden. cbn [asum fst snd]. unfold uat. lia.
Qed.

Lemma lsub_l_sound : forall E G F s l a, facts_ok E G -> lfacts_ok E F -> lsub_l G F s l = Some a -> asum (renv E s) l = lden E a.
Proof.
intros E G F s l. induction l as [|n t IH]; intros a HG HF H; cbn [lsub_l] in H.
- injection H as <-. reflexivity.
- destruct (rn1 G F s n) as [[x c]|] eqn:H1; [|discriminate]. destruct (lsub_l G F s t) as [[y d]|] eqn:H2; [|discriminate].
  injection H as <-. cbn [asum]. rewrite (rn1_sound E G F s n _ HG HF H1), (IH _ HG HF eq_refl).
  unfold lden. cbn [fst snd]. rewrite asum_app. lia.
Qed.

Lemma lsubst_sound : forall E G F s a a', facts_ok E G -> lfacts_ok E F -> lsubst G F s a = Some a' -> lden (renv E s) a = lden E a'.
Proof.
intros E G F s [xa ca] a' HG HF H. unfold lsubst in H. cbn [fst snd] in H.
destruct (lsub_l G F s xa) as [[y d]|] eqn:H1; [|discriminate]. injection H as <-.
unfold lden at 1. cbn [fst snd]. rewrite (lsub_l_sound E G F s xa _ HG HF H1). unfold lden. cbn [fst snd]. lia.
Qed.
