(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* The table of ApartTab.v for one fixed range, and with it a walk over the knowledge that
   changes only the entries which the range can meet ([kfl]).

   WHY: a call summary changes one range of memory.  YK09.v then asks for each entry of the
   knowledge if it is apart from the range, and answers by a walk over the facts.  Here the
   facts about the range are taken out once, and an entry reads only those that name its own
   base.  A "yes" of the table is a "yes" of YK09.v's test; at a "no" the old test decides, so
   the result is the same list. *)
From OSSVerify.Common.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Common.Reusable Require Import YK11 YK0c YK0d YK09 YA01.
From OSSVerify.Common.Reusable Require Import NatKey ApartTab.
Import ListNotations.
Import AX2. Import AX2B. Import APC.
Open Scope Z_scope.
(* the facts with one side at key [q], or at a number *)
Fixpoint dsel (q : positive) (fk : list kentry) : list dent :=
match fk with
| [] => []
| KDisj c1 m1 c2 m2 :: r =>
let k1 := dkey (a_base c1) in let k2 := dkey (a_base c2) in
let l := dsel q r in
let l2 := if match k2 with xH => true | _ => Pos.eqb k2 q end then dent_add c2 m2 (k1, c1, m1) l else l in
if match k1 with xH => true | _ => Pos.eqb k1 q end then dent_add c1 m1 (k2, c2, m2) l2 else l2
| _ :: r => dsel q r
end.
Definition LOK (fk : list kentry) (l : list dent) : Prop := forall c m os o, In (c, m, os) l -> In o os -> DIN fk c m o.
Lemma LOK_add : forall fk c m o l, LOK fk l -> DIN fk c m o -> LOK fk (dent_add c m o l).
Proof.
intros fk c m o l HL HD c' m' os o' H Ho. destruct (dent_add_in _ _ _ _ _ _ _ _ H Ho) as [(-> & -> & ->)|(os' & A & B)];
[exact HD|].
exact (HL _ _ _ _ A B).
Qed.
Lemma dsel_ok : forall q fk, LOK fk (dsel q fk).
Proof.
intros q fk. induction fk as [|K r IH]; [intros c m os o []|].
assert (IH' : LOK (K :: r) (dsel q r)).
{ intros c m os [[k2 c2] m2] H1 H2. destruct (IH _ _ _ _ H1 H2) as [A|A]; [left|right]; right; exact A. }
destruct K; cbn [dsel]; try exact IH'. cbv zeta.
assert (I2 : forall x : bool, LOK (KDisj a1 n1 a2 n2 :: r) (if x then dent_add a2 n2 (dkey (a_base a1), a1, n1)
(dsel q r) else dsel q r)).
{ intros [|]; [|exact IH']. apply LOK_add; [exact IH'|]. right. left. reflexivity. }
match goal with |- LOK _ (if _ then dent_add _ _ _ (if ?y then _ else _) else _) => specialize (I2 y) end.
match goal with |- LOK _ (if ?x then _ else _) => destruct x end; [|exact I2]. apply LOK_add; [exact I2|]. left. left.
reflexivity.
Qed.
Lemma mk_fsides_okl : forall bc f l, LOK (bc_fk bc) l -> FSOK bc f (mk_fsides f l).
Proof.
intros bc f l Hl lo hi os H. unfold mk_fsides in H. apply in_flat_map in H as ([[c m] os'] & HI & H).
cbn [fst snd] in H.
destruct (f c m) as [[lo' hi']|] eqn:E; [|destruct H]. destruct H as [H|[]]. injection H as <- <- <-.
exists c, m. split; [exact E|]. intros o Ho. exact (Hl _ _ _ _ HI Ho).
Qed.
(* the base range, without a division for a number *)
Definition brF (bc : bctx) (e : expr) : option (Z * Z) := match e with ELit z => let v := zlit64 z in Some (v, v) | _ =>
base_rangeB bc e end.
Lemma brF_eq : forall bc e, brF bc e = base_rangeB bc e.
Proof. intros. destruct e; try reflexivity. cbn [brF base_rangeB]. cbv zeta. rewrite zlit64_mod. reflexivity. Qed.
(* a range with its facts *)
Record rdesc := RD { rd_b : expr; rd_k : Z; rd_n : Z; rd_q : positive; rd_r : option (Z * Z); rd_f : fsides; rd_l : list
dent }.
Definition mk_rdesc (bc : bctx) (b : expr) (k n : Z) : rdesc :=
let q := dkey b in let br := brF bc b in let l := dsel q (bc_fk bc) in RD b k n q br (mk_fsides (cls bc b br) l) l.
Definition RDOK (bc : bctx) (r : rdesc) : Prop :=
rd_r r = base_rangeB bc (rd_b r) /\ FSOK bc (cls bc (rd_b r) (base_rangeB bc (rd_b r))) (rd_f r) /\ 0 <= rd_n r /\ LOK
(bc_fk bc) (rd_l r).
Lemma mk_rdesc_ok : forall bc b k n, 0 <= n -> RDOK bc (mk_rdesc bc b k n).
Proof.
intros. unfold mk_rdesc, RDOK. cbv zeta. cbn [rd_r rd_b rd_f rd_n rd_l]. rewrite brF_eq. split; [reflexivity|].
split; [|split; [assumption|apply dsel_ok]].
apply mk_fsides_okl. apply dsel_ok.
Qed.
Definition rng_ap (r1 : option (Z * Z)) (k1 n1 : Z) (r2 : option (Z * Z)) (k2 n2 : Z) : bool :=
match r1, r2 with
| Some (lo1, hi1), Some (lo2, hi2) => if Z.leb (hi1 + k1 + n1) (lo2 + k2) then true else Z.leb (hi2 + k2 + n2)
(lo1 + k1)
| _, _ => false
end.
Definition rd_ap (bc : bctx) (r : rdesc) (b2 : expr) (k2 n2 : Z) : bool :=
let br2 := brF bc b2 in
if rng_ap (rd_r r) (rd_k r) (rd_n r) br2 k2 n2 then true
else fast (mk_pdesc bc (rd_f r) (rd_b r) (rd_q r) (rd_r r) b2 (dkey b2) br2) (rd_k r) (rd_n r) k2 n2.
Lemma rd_ap_ok : forall bc r b2 k2 n2, RDOK bc r -> 0 <= n2 -> rd_ap bc r b2 k2 n2 = true -> APART3 bc (rd_b r) (rd_k r)
(rd_n r) b2 k2 n2.
Proof.
intros bc r b2 k2 n2 (H1 & H2 & H3 & _) Hn H. unfold rd_ap in H. cbv zeta in H. rewrite brF_eq, H1 in H.
destruct (rng_ap (base_rangeB bc (rd_b r)) (rd_k r) (rd_n r) (base_rangeB bc b2) k2 n2) eqn:E.
- left. unfold rng_ap in E. destruct (base_rangeB bc (rd_b r)) as [[lo1 hi1]|] eqn:R1; [|discriminate].
destruct (base_rangeB bc b2) as [[lo2 hi2]|] eqn:R2; [|discriminate]. exists lo1, hi1, lo2, hi2. split; [exact R1|].
split; [exact R2|].
destruct (Z.leb_spec (hi1 + rd_k r + rd_n r) (lo2 + k2)); [left; assumption|right; apply Z.leb_le; exact E].
- exact (mk_pdesc_ok bc _ _ (rd_q r) b2 (dkey b2) H2 _ _ _ _ H3 Hn H).
Qed.
Lemma APART3_pz : forall bc b1 k1 z1 b2 k2 z2, APART3 bc b1 k1 (zlit64 z1) b2 k2 (zlit64 z2) ->
ranges_apart_pB bc (mk_sprepB bc b1 k1 (ELit z1)) b1 k1 (ELit z1) b2 k2 (ELit z2) = true.
Proof.
intros bc b1 k1 z1 b2 k2 z2 H. cbn [ranges_apart_pB]. unfold mk_sprepB. cbn [sp_rng sp_D]. cbv zeta.
destruct H as [(lo1 & hi1 & lo2 & hi2 & -> & -> & H)|[(c1 & m1 & c2 & m2 & HI & S1 & S2)|H]].
- match goal with |- (if ?x then _ else _) = _ => replace x with true; [reflexivity|] end.
symmetry. apply orb_true_iff. destruct H; [left|right]; apply Z.leb_le; lia.
- rewrite (in_sidesB_in _ _ _ _ _ _ _ (disj_sidesB_in _ _ _ _ _ _ _ _ _ HI S1) S2).
match goal with |- (if ?x then _ else _) = _ => destruct x end; reflexivity.
- rewrite H. repeat match goal with |- (if ?x then _ else _) = _ => destruct x end; reflexivity.
Qed.
(* the second range given first: only the tests that read the same from both sides *)
Definition rd_apS (bc : bctx) (r : rdesc) (b2 : expr) (k2 n2 : Z) : bool :=
let br2 := brF bc b2 in
if rng_ap (rd_r r) (rd_k r) (rd_n r) br2 k2 n2 then true
else fast (PD None (pd_f (mk_pdesc bc (rd_f r) (rd_b r) (rd_q r) (rd_r r) b2 (dkey b2) br2)) None) (rd_k r) (rd_n r) k2
n2.
Lemma rng_ap_ok : forall bc b1 k1 n1 b2 k2 n2, rng_ap (base_rangeB bc b1) k1 n1 (base_rangeB bc b2) k2 n2 = true -> RNG2
bc b1 k1 n1 b2 k2 n2.
Proof.
intros bc b1 k1 n1 b2 k2 n2 E. unfold rng_ap in E. destruct (base_rangeB bc b1) as [[lo1 hi1]|] eqn:R1; [|discriminate].
destruct (base_rangeB bc b2) as [[lo2 hi2]|] eqn:R2; [|discriminate]. exists lo1, hi1, lo2, hi2. split; [exact R1|].
split; [exact R2|].
destruct (Z.leb_spec (hi1 + k1 + n1) (lo2 + k2)); [left; assumption|right; apply Z.leb_le; exact E].
Qed.
Lemma APART3_sym : forall bc b1 k1 n1 b2 k2 n2, RNG2 bc b1 k1 n1 b2 k2 n2 \/ FACT2 bc b1 k1 n1 b2 k2 n2 -> APART3 bc b2
k2 n2 b1 k1 n1.
Proof.
intros bc b1 k1 n1 b2 k2 n2 [(lo1 & hi1 & lo2 & hi2 & R1 & R2 & H)|(c1 & m1 & c2 & m2 & HI & S1 & S2)].
- left. exists lo2, hi2, lo1, hi1. split; [exact R2|]. split; [exact R1|]. tauto.
- right. left. exists c2, m2, c1, m1. split; [tauto|]. split; assumption.
Qed.
Lemma rd_apS_ok : forall bc r b2 k2 n2, RDOK bc r -> 0 <= n2 -> rd_apS bc r b2 k2 n2 = true -> ranges_apartB bc b2 k2 n2
(rd_b r) (rd_k r) (rd_n r) = true.
Proof.
intros bc r b2 k2 n2 (H1 & H2 & H3 & _) Hn H. unfold rd_apS in H. cbv zeta in H. rewrite brF_eq, H1 in H.
apply APART3_ranges. apply APART3_sym.
destruct (rng_ap (base_rangeB bc (rd_b r)) (rd_k r) (rd_n r) (base_rangeB bc b2) k2 n2) eqn:E;
[left; apply rng_ap_ok; exact E|].
right. unfold fast in H. cbv zeta in H. cbn [pd_r pd_l pd_f] in H.
destruct (if Z.ltb (rd_n r) two63z then if Z.ltb n2 two63z then _ else false else false) eqn:E2; [|discriminate].
destruct (Z.ltb_spec (rd_n r) two63z) as [N1|]; [|discriminate].
destruct (Z.ltb_spec n2 two63z) as [N2|]; [|discriminate].
apply existsb_exists in E2 as ([[tlo thi] [ulo uhi]] & HI & HT).
destruct (mk_pdesc_ft bc _ _ _ _ _ _ H2 _ _ _ _ HI) as (c1 & m1 & c2 & m2 & k & C1 & HD & C2). unfold infact in HT.
destruct (Z.leb_spec tlo (rd_k r)); [|discriminate]. destruct (Z.leb_spec (rd_k r + rd_n r) thi); [|discriminate].
destruct (Z.leb_spec ulo k2); [|discriminate]. apply Z.leb_le in HT.
exists c1, m1, c2, m2. split; [exact HD|]. split.
- eapply cls_ok; [exact C1|reflexivity|lia|lia|lia].
- eapply cls_ok; [exact C2|reflexivity|lia|lia|lia].
Qed.
(* the second range with a symbolic length *)
Definition rd_apx (bc : bctx) (r : rdesc) (b2 : expr) (k2 : Z) (n2 : expr) : bool :=
if match xhiB bc n2 with Some h2 => rng_ap (rd_r r) (rd_k r) (rd_n r) (brF bc b2) k2 h2 | None => false end then true
else if Z.ltb (rd_n r) two63z then
let q2 := dkey b2 in let e1 := rd_k r + rd_n r in
existsb (fun e => let '(c, m, os) := e in
if existsb (fun o => let '(q, c2, m2) := o in if match q with xH => true | _ => Pos.eqb q q2 end then xinsideB bc b2 k2
n2 (a_base c2) (a_off c2) m2 else false) os then
match clsx bc (rd_b r) (rd_r r) c m with Some (lo, hi) => if Z.leb lo (rd_k r) then Z.leb e1 hi else false | None =>
false end
else false) (rd_l r)
else false.
Definition RNGX (bc : bctx) (b1 : expr) (k1 z1 : Z) (b2 : expr) (k2 : Z) (n2 : expr) : Prop :=
exists lo1 hi1 lo2 hi2 h2, base_rangeB bc b1 = Some (lo1, hi1) /\ base_rangeB bc b2 = Some (lo2, hi2) /\ xhiB bc n2 =
Some h2
/\ (hi1 + k1 + z1 <= lo2 + k2 \/ hi2 + k2 + h2 <= lo1 + k1).
Definition FACTX (bc : bctx) (b1 : expr) (k1 z1 : Z) (b2 : expr) (k2 : Z) (n2 : expr) : Prop :=
exists c1 m1 c2 m2, (In (KDisj c1 m1 c2 m2) (bc_fk bc) \/ In (KDisj c2 m2 c1 m1) (bc_fk bc))
/\ sub_itv_xB bc b1 k1 (ELit z1) c1 m1 = true /\ sub_itv_xB bc b2 k2 n2 c2 m2 = true.
Lemma rd_apx_ok : forall bc r b2 k2 n2, RDOK bc r -> rd_apx bc r b2 k2 n2 = true ->
RNGX bc (rd_b r) (rd_k r) (rd_n r) b2 k2 n2 \/ FACTX bc (rd_b r) (rd_k r) (rd_n r) b2 k2 n2.
Proof.
intros bc r b2 k2 n2 (H1 & _ & H3 & H4) H. unfold rd_apx in H. rewrite brF_eq, H1 in H.
match type of H with (if ?x then _ else _) = _ => destruct x eqn:E1 end.
- left. destruct (xhiB bc n2) as [h2|] eqn:X; [|discriminate].
destruct (rng_ap_ok _ _ _ _ _ _ _ E1) as (lo1 & hi1 & lo2 & hi2 & A & B & C).
exists lo1, hi1, lo2, hi2, h2. repeat split; assumption.
- right. clear E1. destruct (Z.ltb_spec (rd_n r) two63z) as [N|]; [|discriminate]. cbv zeta in H.
apply existsb_exists in H as ([[c m] os] & HI & H).
match type of H with (if ?x then _ else _) = _ => destruct x eqn:E2; [|discriminate] end.
apply existsb_exists in E2 as ([[q c2] m2] & HO & HX).
match type of HX with (if ?x then _ else _) = _ => destruct x; [|discriminate] end.
destruct (clsx bc (rd_b r) (base_rangeB bc (rd_b r)) c m) as [[lo hi]|] eqn:C; [|discriminate].
destruct (Z.leb_spec lo (rd_k r)); [|discriminate]. apply Z.leb_le in H.
exists c, m, c2, m2. split; [exact (H4 _ _ _ _ HI HO)|]. split; [|exact HX].
unfold sub_itv_xB. exact (clsx_ok bc _ _ c m lo hi _ _ C eq_refl (conj H3 N) H0 H).
Qed.
Lemma kdisj_apart_xB_in : forall bc kn b1 k1 n1 b2 k2 n2 c1 m1 c2 m2,
In (KDisj c1 m1 c2 m2) kn \/ In (KDisj c2 m2 c1 m1) kn -> sub_itv_xB bc b1 k1 n1 c1 m1 = true -> sub_itv_xB bc b2 k2 n2
c2 m2 = true ->
kdisj_apart_xB bc kn b1 k1 n1 b2 k2 n2 = true.
Proof.
intros bc kn b1 k1 n1 b2 k2 n2 c1 m1 c2 m2. induction kn as [|K r IH]; intros H S1 S2; [destruct H as [[]|[]]|].
assert (G : (K = KDisj c1 m1 c2 m2 \/ K = KDisj c2 m2 c1 m1) \/ (In (KDisj c1 m1 c2 m2) r \/ In (KDisj c2 m2 c1 m1) r)).
{ destruct H as [[H|H]|[H|H]]; tauto. }
clear H. destruct G as [[->| ->]|G].
- cbn [kdisj_apart_xB]. rewrite S1, S2. reflexivity.
- cbn [kdisj_apart_xB]. rewrite S1, S2. repeat match goal with |- context [if ?x then _ else _] => destruct x end;
reflexivity.
- specialize (IH G S1 S2). destruct K; cbn [kdisj_apart_xB]; try exact IH. rewrite IH.
repeat match goal with |- context [if ?x then _ else _] => destruct x end; reflexivity.
Qed.
Lemma nonlit_r : forall (Q : bool) (z1 : Z) (n2 : expr) (F : Z -> bool), is_lit_b n2 = false -> Q = true ->
match n2 with ELit z2 => F z2 | _ => Q end = true.
Proof. intros Q z1 n2 F H HQ. destruct n2; try exact HQ. discriminate H. Qed.
Lemma rd_apx_xS : forall bc b1 k1 z1 b2 k2 n2, zlit64 z1 = z1 -> is_lit_b n2 = false ->
RNGX bc b1 k1 z1 b2 k2 n2 \/ FACTX bc b1 k1 z1 b2 k2 n2 -> ranges_apart_xB bc b2 k2 n2 b1 k1 (ELit z1) = true.
Proof.
intros bc b1 k1 z1 b2 k2 n2 HZ HL H. unfold ranges_apart_xB. rewrite HZ. apply (nonlit_r _ z1); [exact HL|].
destruct H as [(lo1 & hi1 & lo2 & hi2 & h2 & -> & -> & -> & H)|(c1 & m1 & c2 & m2 & HI & S1 & S2)].
- cbn [xhiB]. rewrite ?HZ. match goal with |- context [(?a || ?b)%bool] => replace (a || b)%bool with true;
[reflexivity|] end.
symmetry. apply orb_true_iff. destruct H; [right|left]; apply Z.leb_le; lia.
- rewrite (kdisj_apart_xB_in bc (bc_fk bc) b2 k2 n2 b1 k1 (ELit z1) c2 m2 c1 m1).
+ match goal with |- (if ?x then _ else _) = _ => destruct x end; reflexivity.
+ tauto.
+ exact S2.
+ exact S1.
Qed.
Lemma rd_apx_p : forall bc b1 k1 z1 b2 k2 n2, zlit64 z1 = z1 -> is_lit_b n2 = false ->
RNGX bc b1 k1 z1 b2 k2 n2 \/ FACTX bc b1 k1 z1 b2 k2 n2 ->
ranges_apart_pB bc (mk_sprepB bc b1 k1 (ELit z1)) b1 k1 (ELit z1) b2 k2 n2 = true.
Proof.
intros bc b1 k1 z1 b2 k2 n2 HZ HL H. unfold ranges_apart_pB. rewrite HZ. apply (nonlit_r _ z1); [exact HL|].
unfold mk_sprepB. cbn [sp_rng sp_Dx sp_h1].
destruct H as [(lo1 & hi1 & lo2 & hi2 & h2 & -> & -> & -> & H)|(c1 & m1 & c2 & m2 & HI & S1 & S2)].
- cbn [xhiB]. rewrite ?HZ. match goal with |- context [(?a || ?b)%bool] => replace (a || b)%bool with true;
[reflexivity|] end.
symmetry. apply orb_true_iff. destruct H; [left|right]; apply Z.leb_le; lia.
- rewrite (in_sides_xB_in _ _ _ _ _ _ _ (disj_sides_xB_in _ _ _ _ _ _ _ _ _ HI S1) S2).
match goal with |- (if ?x then _ else _) = _ => destruct x end; reflexivity.
Qed.
(* the entries that are apart from the range *)
Definition kap_fast (bc : bctx) (r : rdesc) (K : kentry) : bool :=
match K with
| KWord (SA b k) w _ => if Nat.leb w 8 then rd_ap bc r b k (Z.of_nat w) else false
| KZero (SA b k) l | KBlob (SA b k) l _ | KWr (SA b k) l | KFill (SA b k) l _ | KUnk (SA b k) l =>
match l with ELit z => rd_ap bc r b k (zlit64 z) | _ => rd_apx bc r b k l end
| KImg lo hi => if (if Z.leb 0 lo then if Z.leb lo hi then Z.ltb (hi - lo) two64 else false else false) then rd_ap bc r
(ELit 0) lo (hi - lo) else false
| KAlign _ _ | KRange _ _ _ | KDisj _ _ _ _ => true
end.
Lemma kap_fast_ok : forall bc b k z K, zlit64 z = z -> kap_fast bc (mk_rdesc bc b k z) K = true ->
kentry_apart_bpB bc (mk_sprepB bc b k (ELit z)) b k (ELit z) K = true.
Proof.
intros bc b k z K HZ H.
assert (HR : RDOK bc (mk_rdesc bc b k z)) by (apply mk_rdesc_ok; rewrite <- HZ; exact (proj1 (zlit64_bound z))).
assert (G : forall b2 k2 z2, rd_ap bc (mk_rdesc bc b k z) b2 k2 (zlit64 z2) = true ->
ranges_apart_pB bc (mk_sprepB bc b k (ELit z)) b k (ELit z) b2 k2 (ELit z2) = true).
{ intros b2 k2 z2 E. apply APART3_pz. rewrite HZ. exact (rd_ap_ok bc _ b2 k2 _ HR (proj1 (zlit64_bound z2)) E). }
assert (GX : forall b2 k2 l, match l with ELit z3 => rd_ap bc (mk_rdesc bc b k z) b2 k2 (zlit64 z3) | _ => rd_apx bc
(mk_rdesc bc b k z) b2 k2 l end = true ->
ranges_apart_pB bc (mk_sprepB bc b k (ELit z)) b k (ELit z) b2 k2 l = true).
{ intros b2 k2 l E. destruct l; [apply G; exact E|..]; (apply rd_apx_p;
[exact HZ|reflexivity|exact (rd_apx_ok bc _ b2 k2 _ HR E)]). }
destruct K as [[b2 k2] w v|[b2 k2] l|[b2 k2] l bk|lo hi|e m|e lo hi|[b2 k2] l|a1 n1 a2 n2|[b2 k2] l c|[b2 k2] l]; cbn
[kap_fast kentry_apart_bpB] in *; try reflexivity; try (apply GX; exact H).
- destruct (Nat.leb w 8) eqn:E; [|discriminate]. cbn [andb]. apply G. rewrite (zlit64_id (Z.of_nat w)); [exact H|].
apply Nat.leb_le in E. unfold two64. lia.
- destruct (Z.leb_spec 0 lo); [|discriminate]. destruct (Z.leb_spec lo hi); [|discriminate].
destruct (Z.ltb_spec (hi - lo) two64); [|discriminate].
cbn [andb]. apply G. rewrite (zlit64_id (hi - lo)); [exact H|]. lia.
Qed.
Definition mk_rdo (bc : bctx) (b : expr) (k : Z) (n : expr) : option rdesc :=
match n with ELit z => if Z.eqb (zlit64 z) z then Some (mk_rdesc bc b k z) else None | _ => None end.
Definition kap_o (bc : bctx) (rd : option rdesc) (K : kentry) : bool := match rd with Some r => kap_fast bc r K | None
=> false end.
Lemma kap_o_ok : forall bc ub uk un K, kap_o bc (mk_rdo bc ub uk un) K = true -> kentry_apart_bpB bc
(mk_sprepB bc ub uk un) ub uk un K = true.
Proof.
intros bc ub uk un K H. unfold kap_o, mk_rdo in H. destruct un; try discriminate.
destruct (Z.eqb_spec (zlit64 z) z) as [E|]; [|discriminate].
exact (kap_fast_ok bc ub uk z K E H).
Qed.
Definition kap_F (bc : bctx) (rd : option rdesc) (sp : sprep) (ub : expr) (uk : Z) (un : expr) (K : kentry) : bool :=
if kap_o bc rd K then true else kentry_apart_bpB bc sp ub uk un K.
Lemma kap_F_eq : forall bc ub uk un K, kap_F bc (mk_rdo bc ub uk un) (mk_sprepB bc ub uk un) ub uk un K =
kentry_apart_bpB bc (mk_sprepB bc ub uk un) ub uk un K.
Proof.
intros. unfold kap_F. destruct (kap_o bc (mk_rdo bc ub uk un) K) eqn:E; [|reflexivity]. symmetry. apply kap_o_ok.
exact E.
Qed.
(* the whole apartness test with the prepared range as the second one *)
Definition apart_rF (bc : bctx) (rd : option rdesc) (b2 : expr) (k2 : Z) (n2 : expr) (db : expr) (dk : Z) (ne : expr) :
bool :=
if match rd with Some r => match n2 with ELit z => rd_apS bc r b2 k2 (zlit64 z) | _ => rd_apx bc r b2 k2 n2 end | None
=> false end then true
else ranges_apart_xB bc b2 k2 n2 db dk ne.
Lemma apart_rF_eq : forall bc b2 k2 n2 db dk ne, apart_rF bc (mk_rdo bc db dk ne) b2 k2 n2 db dk ne = ranges_apart_xB bc
b2 k2 n2 db dk ne.
Proof.
intros. unfold apart_rF. match goal with |- (if ?x then _ else _) = _ => destruct x eqn:H end; [|reflexivity]. symmetry.
unfold mk_rdo in H. destruct ne; try discriminate. destruct (Z.eqb_spec (zlit64 z) z) as [HZ|]; [|discriminate].
assert (HR : RDOK bc (mk_rdesc bc db dk z)) by (apply mk_rdesc_ok; rewrite <- HZ; exact (proj1 (zlit64_bound z))).
destruct n2; [|(apply rd_apx_xS; [exact HZ|reflexivity|exact (rd_apx_ok bc _ b2 k2 _ HR H)]) ..].
cbn [ranges_apart_xB]. rewrite HZ. exact (rd_apS_ok bc _ b2 k2 _ HR (proj1 (zlit64_bound z0)) H).
Qed.
(* the same test for a whole list: one table per base, made at the first entry of the base *)
Fixpoint pd_find (l : list (expr * pdesc)) (b : expr) : option pdesc :=
match l with [] => None | (b', p) :: r => if expr_eqb b b' then Some p else pd_find r b end.
Definition btab : Type := ptree (list (expr * pdesc)).
Definition bt_ask (bc : bctx) (r : rdesc) (t : btab) (b : expr) : pdesc * btab :=
let q := dkey b in let l := bkt t q in
match pd_find l b with
| Some p => (p, t)
| None => let p := mk_pdesc bc (rd_f r) (rd_b r) (rd_q r) (rd_r r) b q (brF bc b) in (p, pt_set q ((b, p) :: l) t)
end.
Definition BTOK (bc : bctx) (r : rdesc) (t : btab) : Prop := forall q b p, In (b, p) (bkt t q) -> PDOK bc (rd_b r) b p.
Lemma pd_find_in : forall l b p, pd_find l b = Some p -> In (b, p) l.
Proof.
intros l b p. induction l as [|[b' p'] r IH]; [discriminate|]. cbn [pd_find]. destruct (expr_eqb b b') eqn:E.
- apply p_expr_eqb_eq in E. subst b'. intros H. injection H as ->. left. reflexivity.
- intros H. right. exact (IH H).
Qed.
Lemma bt_ask_ok : forall bc r t b, RDOK bc r -> BTOK bc r t -> PDOK bc (rd_b r) b (fst (bt_ask bc r t b)) /\ BTOK bc r
(snd (bt_ask bc r t b)).
Proof.
intros bc r t b (H1 & H2 & _) HT. unfold bt_ask. cbv zeta. destruct (pd_find (bkt t (dkey b)) b) as [p|] eqn:E.
- split; [exact (HT _ _ _ (pd_find_in _ _ _ E))|exact HT].
- assert (HP : PDOK bc (rd_b r) b (mk_pdesc bc (rd_f r) (rd_b r) (rd_q r) (rd_r r) b (dkey b) (brF bc b))).
{ rewrite brF_eq, H1. apply mk_pdesc_ok. exact H2. }
split; [exact HP|]. cbn [snd]. intros q b' p' H. unfold bkt in H at 1. destruct (Pos.eq_dec q (dkey b)) as [->|NE].
+ rewrite pt_gss in H. destruct H as [H|H]; [injection H as <- <-; exact HP|exact (HT _ _ _ H)].
+ rewrite pt_gso in H by exact NE. exact (HT _ _ _ H).
Qed.
Definition kap_c (bc : bctx) (r : rdesc) (t : btab) (K : kentry) : bool * btab :=
match K with
| KWord (SA b k) w _ => if Nat.leb w 8 then let '(p, t') := bt_ask bc r t b in
(fast p (rd_k r) (rd_n r) k (Z.of_nat w), t') else (false, t)
| KZero (SA b k) l | KBlob (SA b k) l _ | KWr (SA b k) l | KFill (SA b k) l _ | KUnk (SA b k) l =>
match l with ELit z => let '(p, t') := bt_ask bc r t b in (fast p (rd_k r) (rd_n r) k (zlit64 z), t') | _ =>
(rd_apx bc r b k l, t) end
| KImg lo hi => if (if Z.leb 0 lo then if Z.leb lo hi then Z.ltb (hi - lo) two64 else false else false)
then let '(p, t') := bt_ask bc r t (ELit 0) in (fast p (rd_k r) (rd_n r) lo (hi - lo), t') else (false, t)
| KAlign _ _ | KRange _ _ _ | KDisj _ _ _ _ => (true, t)
end.
Lemma kap_c_ok : forall bc b k z t K, zlit64 z = z -> BTOK bc (mk_rdesc bc b k z) t ->
(fst (kap_c bc (mk_rdesc bc b k z) t K) = true -> kentry_apart_bpB bc (mk_sprepB bc b k (ELit z)) b k (ELit z) K = true)
/\ BTOK bc (mk_rdesc bc b k z) (snd (kap_c bc (mk_rdesc bc b k z) t K)).
Proof.
intros bc b k z t K HZ HT.
assert (HR : RDOK bc (mk_rdesc bc b k z)) by (apply mk_rdesc_ok; rewrite <- HZ; exact (proj1 (zlit64_bound z))).
assert (Hz : 0 <= z) by (rewrite <- HZ; exact (proj1 (zlit64_bound z))).
assert (G : forall b2 k2 n2 z2, zlit64 z2 = n2 ->
(fst (let '(p, t') := bt_ask bc (mk_rdesc bc b k z) t b2 in (fast p k z k2 n2, t')) = true ->
ranges_apart_pB bc (mk_sprepB bc b k (ELit z)) b k (ELit z) b2 k2 (ELit z2) = true)
/\ BTOK bc (mk_rdesc bc b k z) (snd (let '(p, t') := bt_ask bc (mk_rdesc bc b k z) t b2 in (fast p k z k2 n2, t')))).
{ intros b2 k2 n2 z2 E. pose proof (bt_ask_ok bc _ t b2 HR HT) as [A B]. destruct (bt_ask bc (mk_rdesc bc b k z) t b2)
as [p t']. cbn [fst snd] in *.
split; [|exact B]. intros H. apply APART3_pz. rewrite HZ. apply (A _ _ _ _ Hz (proj1 (zlit64_bound z2))). rewrite E.
exact H. }
assert (GX : forall b2 k2 l,
(fst (match l with ELit z3 => let '(p, t') := bt_ask bc (mk_rdesc bc b k z) t b2 in (fast p k z k2 (zlit64 z3), t') | _
=> (rd_apx bc (mk_rdesc bc b k z) b2 k2 l, t) end) = true ->
ranges_apart_pB bc (mk_sprepB bc b k (ELit z)) b k (ELit z) b2 k2 l = true)
/\ BTOK bc (mk_rdesc bc b k z) (snd (match l with ELit z3 => let '(p, t') := bt_ask bc (mk_rdesc bc b k z) t b2 in
(fast p k z k2 (zlit64 z3), t') | _ => (rd_apx bc (mk_rdesc bc b k z) b2 k2 l, t) end))).
{ intros b2 k2 l. destruct l; [apply G; reflexivity|..]; (split; [|exact HT]; cbn [fst]; intros E; apply rd_apx_p;
[exact HZ|reflexivity|exact (rd_apx_ok bc _ b2 k2 _ HR E)]). }
destruct K as [[b2 k2] w v|[b2 k2] l|[b2 k2] l bk|lo hi|e m|e lo hi|[b2 k2] l|a1 n1 a2 n2|[b2 k2] l c|[b2 k2] l]; cbn
[kap_c kentry_apart_bpB] in *;
try (split; [reflexivity|exact HT]); try (exact (GX b2 k2 l)).
- destruct (Nat.leb w 8) eqn:E; [|split; [discriminate|exact HT]]. cbn [andb]. apply (G b2 k2 _ (Z.of_nat w)).
apply zlit64_id.
apply Nat.leb_le in E. unfold two64. lia.
- destruct (Z.leb_spec 0 lo); [|split; [discriminate|exact HT]].
destruct (Z.leb_spec lo hi); [|split; [discriminate|exact HT]].
destruct (Z.ltb_spec (hi - lo) two64); [|split; [discriminate|exact HT]].
cbn [andb]. apply (G (ELit 0) lo _ (hi - lo)). apply zlit64_id. lia.
Qed.
Fixpoint kfl (bc : bctx) (r : rdesc) (f : kentry -> list kentry) (t : btab) (k : list kentry) : list kentry :=
match k with
| [] => []
| K :: rest =>
if kwr_b K then K :: kfl bc r f t rest else
let '(ok, t') := kap_c bc r t K in
if ok then K :: kfl bc r f t' rest else f K ++ kfl bc r f t' rest
end.
Lemma kfl_eq : forall bc b k z (f : kentry -> list kentry), zlit64 z = z ->
(forall K, kwr_b K = true -> f K = [K]) -> (forall K, kentry_apart_bpB bc (mk_sprepB bc b k (ELit z)) b k (ELit z) K =
true -> f K = [K]) ->
forall kn t, BTOK bc (mk_rdesc bc b k z) t -> kfl bc (mk_rdesc bc b k z) f t kn = List.flat_map f kn.
Proof.
intros bc b k z f HZ F1 F2 kn. induction kn as [|K r IH]; intros t HT; [reflexivity|]. cbn [kfl flat_map].
destruct (kwr_b K) eqn:E; [rewrite (F1 K E), (IH t HT); reflexivity|].
destruct (kap_c_ok bc b k z t K HZ HT) as [A B]. destruct (kap_c bc (mk_rdesc bc b k z) t K) as [ok t'].
cbn [fst snd] in *.
rewrite (IH t' B). destruct ok; [rewrite (F2 K (A eq_refl)); reflexivity|reflexivity].
Qed.
