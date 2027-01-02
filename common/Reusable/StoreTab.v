(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* The stores of a block with what the tables of ApartTab.v need of them: for each base of an
   entry the tables against the bases of the stores ([row]), for a group of entries the stores
   that can meet the group's hull ([mk_flF]), and the stores by 8-byte cell ([cl_add]).

   WHY: YK0d.v compares each store of a block with each knowledge entry of another base by
   walking the disjointness facts, and compares the stores with each other pair by pair.  With
   these tables a store and an entry are compared by numbers, the entries of one group are
   compared once, and in a block whose stores all have one base a store or an entry inside one
   cell meets only the stores of that cell. *)
From OSSVerify.Common.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Common.Reusable Require Import YK11 YK0c YK0d YK09.
From OSSVerify.Common.Reusable Require Import NatKey ApartTab.
Import ListNotations.
Import AX2. Import AX2B. Import APC.
Open Scope Z_scope.
(* ---- the stores of the log, oldest first ---- *)
Record stf := STF { sf_a : saddr; sf_w : nat; sf_v : expr; sf_bid : positive; sf_br : option (Z * Z);
sf_n : Z (* the width *); sf_m : Z (* the width as the range tests read it *) }.
Definition mk_stf (a : saddr) (w : nat) (v : expr) (bid : positive) (br : option (Z * Z)) : stf :=
let n := Z.of_nat w in STF a w v bid br n (zlit64 n).
Definition sf_sp (bc : bctx) (sf : stf) : sprep := mk_sprepB bc (a_base (sf_a sf)) (a_off (sf_a sf)) (elen (sf_w sf)).
Definition slowsx (bc : bctx) (sf : stf) : stx := STX (sf_a sf) (sf_w sf) (sf_v sf) (sf_sp bc sf) (sf_bid sf)
(sf_br sf).
Definition sp0 : sprep := SPrep None None [] [].
(* ---- the bases of the stores, and per entry base the tables against them ---- *)
Record sbase := SB { sb_id : positive; sb_b : expr; sb_k : positive; sb_br : option (Z * Z); sb_fs : fidx; sb_fsx :
fsides }.
Fixpoint mk_sbases (bc : bctx) (d : dctx) (sfs : list stf) (acc : list sbase) : list sbase :=
match sfs with
| [] => acc
| sf :: r => if existsb (fun s => Pos.eqb (sb_id s) (sf_bid sf)) acc then mk_sbases bc d r acc
else let b := a_base (sf_a sf) in let k := dkey b in
mk_sbases bc d r (SB (sf_bid sf) b k (sf_br sf) (mk_fidx (fs_of bc d b k (sf_br sf))) (fsx_of bc d b k (sf_br sf)) ::
acc)
end.
Definition row : Type := ptree pdesc.
Definition mk_row (bc : bctx) (d : dctx) (sbs : list sbase) (kb : expr) (br : option (Z * Z)) : row :=
let k := dkey kb in
let ctk := mk_ctab bc kb br (bkt d k) in let ctl := mk_ctab bc kb br (bkt d xH) in
fold_right (fun s t => pt_set (sb_id s) (mk_pdescI bc (sb_fs s) (sb_b s) (sb_k s) (sb_br s) ctk ctl kb k br) t) PTLeaf
sbs.
Definition row_at (rs : ptree row) (b : positive) : row := match pt_get rs b with Some r => r | None => PTLeaf end.
Definition rfast (r : row) (sf : stf) (k2 n2 : Z) : bool :=
match pt_get r (sf_bid sf) with Some pd => fast pd (a_off (sf_a sf)) (sf_m sf) k2 n2 | None => false end.
Definition xrow : Type := ptree xivs.
Definition mk_xrow (bc : bctx) (sbs : list sbase) (kb : expr) (kk : Z) (len : expr) (br : option (Z * Z)) : xrow :=
fold_right (fun s t => pt_set (sb_id s) (mk_xivs bc (sb_fsx s) (sb_br s) kb kk len br) t) PTLeaf sbs.
Definition xfast (x : xrow) (sf : stf) : bool :=
match pt_get x (sf_bid sf) with
| Some l => if Z.ltb (sf_n sf) two63z then let k := a_off (sf_a sf) in existsb (ivin k (k + sf_n sf)) l else false
| None => false end.
Inductive arow := ARow (r : row) | AXRow (x : xrow) | ANo.
Definition is_arow (r : arow) : arow := match r with ARow _ => r | _ => ANo end.
(* ---- an entry K at offset ki_k of its base; ki_m its length if that is a number;
   ki_nm: a store at K's base that does not meet K leaves K as it is ---- *)
Record kinf := KI { ki_k : Z; ki_m : option Z; ki_nm : bool }.
Definition knorm (K : kentry) : bool :=
match K with
| KZero _ (ELit l) | KFill _ (ELit l) _ | KUnk _ (ELit l) => if Z.ltb 0 l then Z.ltb l two64 else false
| KZero _ _ | KFill _ _ _ | KUnk _ _ => false
| KWord _ w _ => Nat.leb w 64
| _ => true
end.
Definition kpos (K : kentry) : kinf := match kdescr K with Some (_, kk, m) => KI kk m (knorm K) | None => KI 0 None
false end.
Definition sapart (sf : stf) (lo hi : Z) : bool := let k := a_off (sf_a sf) in if Z.leb (k + sf_n sf) lo then true else
Z.leb hi k.
(* ---- groups of entries: the stores that can meet the group's hull ---- *)
Definition gverdict (r : row) (g : gval) (sf : stf) : bool :=
let '(b, _, (glo, ghi)) := g in
if Pos.eqb b (sf_bid sf) then sapart sf glo ghi else rfast r sf glo (ghi - glo).
Fixpoint mk_flF (r : row) (g : gval) (sfs : list stf) : list (stf * list stf) :=
match sfs with
| [] => []
| sf :: rest => if gverdict r g sf then mk_flF r g rest else (sf, rest) :: mk_flF r g rest
end.
Definition gflF : Type := (gval * list (stf * list stf))%type.
(* ---- 8-byte cells, for a log whose stores all have one base ---- *)
Definition ckey (a : Z) : positive := kx_gkey (Z.shiftr a 3).
Definition cellt : Type := ptree (list (stf * list stf)).
Definition cl_add {A : Type} (k n : Z) (x : A) (t : ptree (list A)) : ptree (list A) :=
let c1 := ckey k in let c2 := ckey (k + n - 1) in
let t1 := pt_set c1 (x :: bkt t c1) t in
if Pos.eqb c1 c2 then t1 else pt_set c2 (x :: bkt t c2) t1.
Definition incell (k n : Z) : bool := if Z.ltb 0 n then Pos.eqb (ckey k) (ckey (k + n - 1)) else false.
Definition wok (n : Z) : bool := if Z.ltb 0 n then Z.leb n 8 else false.
Definition mono_id (sfs : list stf) : option positive :=
match sfs with
| [] => None
| sf :: _ => if forallb (fun s => if Pos.eqb (sf_bid s) (sf_bid sf) then wok (sf_n s) else false) sfs then Some
(sf_bid sf) else None
end.
Definition sfK (sf : stf) : kentry := KWord (sf_a sf) (sf_w sf) (sf_v sf).
Definition sfI (sf : stf) : kinf := KI (a_off (sf_a sf)) (Some (sf_m sf)) (Nat.leb (sf_w sf) 64).
Lemma ckey_inj : forall a b, ckey a = ckey b -> a / 8 = b / 8.
Proof.
intros a b. unfold ckey, kx_gkey. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
destruct (a / 8), (b / 8); intros H; try discriminate; try reflexivity; injection H as ->; reflexivity.
Qed.
Lemma ckey_eq : forall a b, a / 8 = b / 8 -> ckey a = ckey b.
Proof. intros a b H. unfold ckey. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. rewrite H. reflexivity. Qed.
Lemma bkt_add : forall (A : Type) k n (x : A) t c,
bkt (cl_add k n x t) c = if (Pos.eqb c (ckey k) || Pos.eqb c (ckey (k + n - 1)))%bool then x :: bkt t c else bkt t c.
Proof.
intros A k n x t c. unfold cl_add. cbv zeta. set (c1 := ckey k). set (c2 := ckey (k + n - 1)).
assert (S : forall c' c0 (l : list A) t0, bkt (pt_set c0 l t0) c' = if Pos.eqb c' c0 then l else bkt t0 c').
{ intros c' c0 l t0. unfold bkt. destruct (Pos.eqb_spec c' c0) as [->|NE];
[rewrite pt_gss; reflexivity|rewrite pt_gso by exact NE; reflexivity]. }
destruct (Pos.eqb_spec c1 c2) as [E|E].
- rewrite S, <- E. destruct (Pos.eqb_spec c c1) as [->|]; reflexivity.
- rewrite !S. destruct (Pos.eqb_spec c c2) as [->|N2].
+ rewrite orb_true_r. destruct (Pos.eqb_spec c2 c1) as [X|]; [congruence|reflexivity].
+ rewrite orb_false_r. destruct (Pos.eqb_spec c c1) as [->|]; reflexivity.
Qed.
