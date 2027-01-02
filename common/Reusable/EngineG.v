(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Functions of the plan checker with some of the functions that they call as parameters: the
   instruction step ([stepXG]: the log lookup, the knowledge lookup and the store check), the
   granted mmap ([node_mmap2gG]), the two call summaries that change one range ([summary_fillG],
   [summary_copyG]), and the checker itself ([checkG], [check_collG]: the block run, the
   granted-mmap node, the summary nodes and the system-call nodes).

   WHY: the text of each function stays in one place (YK0d.v, YK09.v, YA01.v, YA0c.v).  A tactic
   makes the forms below from it, and with the old functions as arguments they are the old
   functions by conversion. *)
From OSSVerify.Common.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Common.Reusable Require Import YK11 YK0c YK0d YK09 YA01 YA0c.
Import ListNotations.
Import AX2. Import AX2B. Import APG.
Open Scope Z_scope.
(* ---- the instruction step with the log lookup and the store check as parameters ---- *)
Definition lktype : Type := list sentry -> expr -> Z -> nat -> bool -> list bool -> list sidecond -> lres.
Definition sotype : Type := saddr -> nat -> list sidecond.
Definition kltype : Type := list Segment -> list kentry -> expr -> Z -> nat -> bool -> list bool -> list sidecond ->
lres.
Definition stepXG : lktype -> kltype -> sotype -> list Segment -> bctx -> kix -> nat -> instr -> sym_state -> stepres.
intros lk kl so segs bc kx K i ss.
let t := eval cbv beta delta [sym_stepXBI sym_stepBI sym_readBI] in (sym_stepXBI segs bc kx K i ss scr_nil) in
let t := eval pattern (log_lookupB bc), (know_lookupABI bc kx), (storeok_scB bc) in t in
match t with ?f _ _ _ => let r := eval cbv beta in (f lk kl so) in exact r end.
Defined.
Definition gftype : Type := atable -> list kentry -> list kentry -> list amap -> expr -> expr -> list kentry.
Definition node_mmap2gG (gf : gftype) : atable -> nat -> Z -> acs -> option (acs * acs).
let t := eval cbv beta delta [node_mmap2g mmap_null_g] in node_mmap2g in
let t := eval pattern kn_grant_filter_g2 in t in
match t with ?f _ => let r := eval cbv beta in (f gf) in exact r end.
Defined.
(* the two call summaries that change one range, over the filter that they use *)
Definition hvtype : Type := list kentry -> expr -> Z -> expr -> list kentry.
Definition actype : Type := nat -> acs -> Z -> option expr -> list kentry -> option acs.
Definition summary_fillG (hv : hvtype) (ac : actype) : atable -> nat -> acs -> Z -> Z -> option acs.
let t := eval cbv delta [summary_fill] in summary_fill in
let t := eval pattern kn_havocM, after_call in t in
match t with ?f _ _ => let r := eval cbv beta in (f hv ac) in exact r end.
Defined.
Definition summary_copyG (hv : hvtype) (ac : actype) : list Segment -> atable -> nat -> acs -> Z -> option acs.
let t := eval cbv delta [summary_copy] in summary_copy in
let t := eval pattern kn_havocM, after_call in t in
match t with ?f _ _ => let r := eval cbv beta in (f hv ac) in exact r end.
Defined.
Definition rbtype : Type := list Segment -> itab -> nat -> nat -> nat -> list Z -> acs -> option acs.
Definition mmtype : Type := atable -> nat -> Z -> acs -> option (acs * acs).
Definition nxtype : Type := list Segment -> atable -> nat -> Z -> xnode -> list expr -> acs -> option acs.
Definition sytype : Type := atable -> nat -> snode -> acs -> option acs.
Definition checkG (rb : rbtype) (mm : mmtype) (nx : nxtype) (sy : sytype) : list Segment -> itab -> atable -> nat -> Z
-> Z ->
(nat -> list expr -> acs -> option acs) -> (nat -> list expr -> acs -> option (Z * list spiece * acs)) ->
(nat -> list expr -> acs -> option (acs * acs)) ->
(nat -> option acs) -> (nat -> nat -> bool) -> nat -> nat -> nat -> option loopctx -> acs -> plan -> cres.
let t := eval cbv delta [check] in check in
let t := eval pattern run_block_gc, node_mmap2g, node_x, node_sys in t in
match t with ?f _ _ _ _ => let r := eval cbv beta in (f rb mm nx sy) in exact r end.
Defined.
Definition check_collG (rb : rbtype) (mm : mmtype) (nx : nxtype) (sy : sytype) : list Segment -> itab -> atable -> nat
-> Z -> Z ->
(nat -> list expr -> acs -> option acs) -> (nat -> list expr -> acs -> option (Z * list spiece * acs)) ->
(nat -> list expr -> acs -> option (acs * acs)) ->
(nat -> nat -> bool) -> nat -> nat -> forall M : Type, (nat -> acs -> M -> M) -> nat -> option loopctx -> acs -> plan ->
M -> cres * M.
let t := eval cbv delta [check_coll] in check_coll in
let t := eval pattern run_block_gc, node_mmap2g, node_x, node_sys in t in
match t with ?f _ _ _ _ => let r := eval cbv beta in (f rb mm nx sy) in exact r end.
Defined.
Lemma check_G : check = checkG run_block_gc node_mmap2g node_x node_sys. Proof. reflexivity. Qed.
