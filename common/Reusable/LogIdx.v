(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Three indexes of a block run: the knowledge entries with their two end addresses ([kxf],
   for a load), the writable ranges ([wrix], for a store), and the stores of the log by base and
   8-byte cell ([lidx], for a load of what the block wrote).

   WHY: YK0d.v's index gives a load all entries of its 4 KiB page, several hundred words in a
   start-up run, and each is compared with the load's address as an expression.  Here the
   entries that do not touch the load's bytes are dropped by two comparisons of numbers.  A
   store asks first the writable ranges whose base has the same first variable as its own.  A
   load inside one cell meets only the stores of that cell, when a table says that the stores
   of the other bases are apart; in each other case the walk over the log ([slow]) decides. *)
From OSSVerify.Common.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Common.Reusable Require Import YK11 YK0c YK0d YK09.
From OSSVerify.Common.Reusable Require Import NatKey ApartTab ApartSel StoreTab EngineG.
Import ListNotations.
Import AX2. Import AX2B. Import APC.
Open Scope Z_scope.
(* ---- the knowledge entries ---- *)
Definition xent : Type := (positive * kentry * option (Z * Z))%type.
Definition ann (x : positive * kentry) : xent := (x, lit0_extent (snd x)).
Fixpoint xsel (rk e : Z) (l : list xent) : list (positive * kentry) :=
match l with
| [] => []
| (x, o) :: r => match o with
| Some (lo, hi) => if Z.leb e lo then xsel rk e r else if Z.leb hi rk then xsel rk e r else x :: xsel rk e r
| None => x :: xsel rk e r end
end.
(* a range of zeros or of one byte at a base with a variable holds no load from a numeric address *)
Definition klive (K : kentry) : bool := match K with KZero (SA kb _) _ | KFill (SA kb _) _ _ => novars kb | _ => true
end.
Record kxf : Type := KXF { kf_kx : kix; kf_gran : ptree (list xent); kf_w0 : list xent }.
Definition mk_kxf (kx : kix) : kxf := KXF kx (pt_map (map ann) (kx_gran kx))
(map ann (List.filter (fun x => klive (snd x)) (kx_w0 kx))).
(* ---- equality ---- *)
Definition khit (rk e : Z) (K : kentry) : bool :=
match lit0_extent K with Some (lo, hi) => if Z.leb e lo then false else if Z.leb hi rk then false else true | None =>
true end.
Lemma xsel_ann : forall rk e l, xsel rk e (map ann l) = List.filter (fun x => khit rk e (snd x)) l.
Proof.
intros rk e l. induction l as [|x r IH]; [reflexivity|]. cbn [map xsel List.filter]. unfold ann at 1. unfold khit at 1.
destruct (lit0_extent (snd x)) as [[lo hi]|]; [|rewrite IH; reflexivity]. destruct (Z.leb e lo); [exact IH|].
destruct (Z.leb hi rk); [exact IH|]. rewrite IH. reflexivity.
Qed.
Lemma filter2 : forall (T : Type) (f g : T -> bool) l, List.filter f (List.filter g l) = List.filter
(fun x => (g x && f x)%bool) l.
Proof.
intros T f g l. induction l as [|x r IH]; [reflexivity|]. cbn [List.filter].
destruct (g x); cbn [andb List.filter]; [|exact IH].
destruct (f x); rewrite IH; reflexivity.
Qed.
(* ---- the store check ---- *)
Definition wrix : Type := list (positive * kentry).
Definition mk_wrix (fk : list kentry) : wrix := flat_map (fun K => match K with KWr a _ => [(dkey (a_base a), K)] | _ =>
[] end) fk.
Definition wr_any (bc : bctx) (l : wrix) (same : bool) (q : positive) (a : saddr) (n : nat) : bool :=
existsb (fun p => if Bool.eqb (Pos.eqb (fst p) q) same then wr_coveredB bc [snd p] a n else false) l.
Definition storeokF (bc : bctx) (wrs : wrix) (a : saddr) (n : nat) : list sidecond :=
let q := dkey (a_base a) in if (if wr_any bc wrs true q a n then true else wr_any bc wrs false q a n) then [] else
[SCStoreOk a n].
(* ---- a load looked up in the log, with the tables of ApartTab.v ---- *)
Record lkcache := LkC { lk_fs : option fsides; lk_pd : list (expr * pdesc) }.
Definition lk_get (bc : bctx) (d : dctx) (rb : expr) (kb : expr) (c : lkcache) : pdesc * lkcache :=
match pd_find (lk_pd c) kb with
| Some p => (p, c)
| None =>
let k1 := dkey rb in let r1 := base_rangeB bc rb in
let fs := match lk_fs c with Some f => f | None => fs_of bc d rb k1 r1 end in
let p := mk_pdesc bc fs rb k1 r1 kb (dkey kb) (base_rangeB bc kb) in
(p, LkC (Some fs) ((kb, p) :: lk_pd c))
end.
(* ---- the log by base and 8-byte cell ---- *)
(* the offsets from which a base may be written, by the writable ranges near it *)
Definition wr_ivs (bc : bctx) (wrs : wrix) (b : expr) (q : positive) (br : option (Z * Z)) : list (Z * Z) :=
flat_map (fun p => if (if Pos.eqb (fst p) q then true else Pos.eqb (fst p) xH) then
match snd p with KWr a len => match cls bc b br a len with Some iv => [iv] | None => [] end | _ => [] end else []) wrs.
(* the stores of one base: by cell, their hull, what is apart from what against the other
   bases, and where the base may be written *)
Record lgrp := LG { lg_b : expr; lg_t : ptree (list sentry); lg_lo : Z; lg_hi : Z; lg_pd : list (expr * pdesc); lg_wr :
list (Z * Z) }.
Definition lidx : Type := option (list lgrp).
Definition lg_new (bc : bctx) (d : dctx) (wrs : wrix) (b : expr) (gs : list lgrp) : list lgrp :=
let q := dkey b in let br := base_rangeB bc b in let fs := fs_of bc d b q br in
LG b PTLeaf 0 0 (map (fun g => (lg_b g, mk_pdesc bc fs b q br (lg_b g) (dkey (lg_b g)) (base_rangeB bc (lg_b g)))) gs)
(wr_ivs bc wrs b q br)
:: map (fun g => let qg := dkey (lg_b g) in let rg := base_rangeB bc (lg_b g) in
LG (lg_b g) (lg_t g) (lg_lo g) (lg_hi g) ((b, mk_pdesc bc (fs_of bc d (lg_b g) qg rg) (lg_b g) qg rg b q br) :: lg_pd g)
(lg_wr g)) gs.
Fixpoint lg_find (gs : list lgrp) (b : expr) : option lgrp :=
match gs with [] => None | g :: r => if expr_eqb b (lg_b g) then Some g else lg_find r b end.
Definition lg_none (g : lgrp) : bool := Z.leb (lg_hi g) (lg_lo g).
Definition lg_add (k n : Z) (s : sentry) (g : lgrp) : lgrp :=
let e := k + n in let nw := lg_none g in
LG (lg_b g) (cl_add k n s (lg_t g)) (if nw then k else if Z.leb (lg_lo g) k then lg_lo g else k)
(if nw then e else if Z.leb e (lg_hi g) then lg_hi g else e) (lg_pd g) (lg_wr g).
Definition lx_add (bc : bctx) (d : dctx) (wrs : wrix) (s : sentry) (lx : lidx) : lidx :=
match lx, s with
| Some gs, SE a w _ =>
let n := Z.of_nat w in
if wok n then
let b := a_base a in let gs1 := match lg_find gs b with Some _ => gs | None => lg_new bc d wrs b gs end in
Some (map (fun g => if expr_eqb b (lg_b g) then lg_add (a_off a) n s g else g) gs1)
else None
| None, _ => None
end.
Definition lx0 (bc : bctx) (wrs : wrix) : lidx := Some [LG (ELit 0) PTLeaf 0 0 []
(wr_ivs bc wrs (ELit 0) xH (base_rangeB bc (ELit 0)))].
Definition storeokX (bc : bctx) (wrs : wrix) (lx : lidx) (a : saddr) (n : nat) : list sidecond :=
if match lx with
| Some gs => match lg_find gs (a_base a) with
| Some g => let k := a_off a in let m := Z.of_nat n in let e := k + m in
if wok m then existsb (fun iv => if Z.leb (fst iv) k then Z.leb e (snd iv) else false) (lg_wr g) else false
| None => false end
| None => false end then [] else storeokF bc wrs a n.
Fixpoint cell_lookup (l : list sentry) (rk n : Z) (nn : nat) (sx : bool) (hints : list bool) (acc : list sidecond) :
option lres :=
match l with
| [] => Some (LMiss acc hints)
| SE a w v :: r =>
let k := a_off a in let e := k + Z.of_nat w in
if (if Z.leb k rk then Z.leb (rk + n) e else false) then Some (LHit (mkExt sx (Z.to_nat (rk - k)) nn v) acc hints)
else if (if Z.leb (rk + n) k then true else Z.leb e rk) then cell_lookup r rk n nn sx hints acc
else None
end.
(* a range at the base of [g] is apart from all stores of the other bases *)
Definition lg_apart (g : lgrp) (gs : list lgrp) (rk n : Z) : bool :=
forallb (fun g' => if lg_none g' then true else if expr_eqb (lg_b g) (lg_b g') then true
else match pd_find (lg_pd g) (lg_b g') with Some pd => fast pd rk n (lg_lo g') (lg_hi g' - lg_lo g') | None => false
end) gs.
Definition lookG (slow : lktype) (lx : lidx) (log : list sentry) (rb : expr) (rk : Z) (nn : nat) (sx : bool)
(hints : list bool) (acc : list sidecond) : lres :=
match (match lx with
| Some gs => let n := Z.of_nat nn in
match lg_find gs rb with
| Some g => if (if incell rk n then lg_apart g gs rk n else false) then cell_lookup (bkt (lg_t g) (ckey rk)) rk n nn sx
hints acc else None
| None => None end
| None => None end) with
| Some r => r
| None => slow log rb rk nn sx hints acc
end.
Definition lx_step (bc : bctx) (d : dctx) (wrs : wrix) (i : instr) (ss' : sym_state) (lx : lidx) : lidx :=
match i with
| Store _ _ _ _ | Sc _ _ _ _ _ _ | Amo _ _ _ _ _ _ _ => match s_log ss' with s :: _ => lx_add bc d wrs s lx | [] => lx
end
| _ => lx
end.
