(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YA0c.v, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3, with libreac/fuzz_boxreg's port of its copy of this file (changed node_x, check_all; added check_coll). *)
(* Modified by Theorem Labs, 2026-11: copied from projects/libreac/fuzz_pcap/proofs/lib/Reusable/YA0c.v for another project's ASan builds, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-11: made for another project's asan-ubsan build, whose start-up certificate is too long for one compile of the unit check: the tools that check a start-up plan in pieces.  [check_step] is the body of [check] (the other project's lib/AR/Reusable/YA0c.v, this repository) with [check]'s recursive calls replaced by the parameter [rec], made from that text by a script outside the tree; nothing else here is copied. *)
(* Modified by Theorem Labs, 2026-12: copied from another project's file (SHA-256 on last line) for this harness, with its module paths changed and with LIMIT given to node_sys, which takes it in BudgetWit/AW/YA0c_w.v. *)
(* Checking a start-up plan in pieces.  The kit's [check] (BudgetWit/AW/YA0c_w.v) is one fixpoint on its fuel, so one
   certificate is one computation.  Here a plan may name sub-plans by marker hand-offs: [MK h = Some q] says that
   [PHandoff h] stands for [q].  [checkX] is [check] over the marked plan; at a marker it does not run the sub-plan but
   returns [X h fuel lc cs], the value the caller supplies for [check fuel lc cs q].  [checkX_sound]: when every value
   [X] supplies is [check]'s ([HX]), a [COk] of [checkX] on the marked plan is [check]'s [COk] on the plan with the
   sub-plans put back ([psubst]).  So the sub-plans' checks can be separate lemmas, each one computation, and the
   certificate of the whole plan is [checkX] computed with [X] left abstract and those lemmas rewritten in.
   Nothing is assumed: [check_unfold] proves by reflexivity that [check_step] is [check]'s body. *)
From OSSVerify.Proofs.plugin_hostd.fuzz_command.lib.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.plugin_hostd.fuzz_command.lib.Reusable Require Import YK11 YK0c YK09 YA01.
From OSSVerify.Proofs.plugin_hostd.fuzz_command.lib.BudgetWit.AW Require Import YA0c_w YA02_w YA0h_w PlanRegen_w.
Import ListNotations.
Import AX2. Import APG.
Open Scope Z_scope.

(* The first marker; the plans' own hand-offs are smaller. *)
Definition MARK0 : nat := 1000%nat.

(* The first node, in the order of PlanRegen's [via_cont] and BudgetWit/AW/AB01rb_w.v's [split_node] (a node, then its sub-plans in
   their order), that [sel] takes, replaced by what [sel] gives. *)
Fixpoint pfirst (sel : plan -> option plan) (p : plan) : option plan :=
match sel p with
| Some q => Some q
| None =>
match p with
| PRun a0 a1 => match pfirst sel a1 with Some q => Some (PRun a0 q) | None => None end
| PSplit a0 a1 a2 a3 => match pfirst sel a2 with Some q => Some (PSplit a0 a1 q a3) | None => match pfirst sel a3 with Some q => Some (PSplit a0 a1 a2 q) | None => None end end
| PCase2 a0 a1 a2 a3 => match pfirst sel a2 with Some q => Some (PCase2 a0 a1 q a3) | None => match pfirst sel a3 with Some q => Some (PCase2 a0 a1 a2 q) | None => None end end
| PCaseDisj a0 a1 a2 a3 => match pfirst sel a2 with Some q => Some (PCaseDisj a0 a1 q a3) | None => match pfirst sel a3 with Some q => Some (PCaseDisj a0 a1 a2 q) | None => None end end
| PShDisj a0 a1 a2 a3 a4 => match pfirst sel a4 with Some q => Some (PShDisj a0 a1 a2 a3 q) | None => None end
| PFact a0 a1 => match pfirst sel a1 with Some q => Some (PFact a0 q) | None => None end
| PJoin a0 a1 a2 a3 => match pfirst sel a3 with Some q => Some (PJoin a0 a1 a2 q) | None => None end
| PForget a0 a1 => match pfirst sel a1 with Some q => Some (PForget a0 q) | None => None end
| PDropRange a0 a1 a2 => match pfirst sel a2 with Some q => Some (PDropRange a0 a1 q) | None => None end
| PGcKeep a0 a1 => match pfirst sel a1 with Some q => Some (PGcKeep a0 q) | None => None end
| PBump a0 a1 => match pfirst sel a1 with Some q => Some (PBump a0 q) | None => None end
| PHavoc a0 a1 => match pfirst sel a1 with Some q => Some (PHavoc a0 q) | None => None end
| PHavocBig a0 a1 => match pfirst sel a1 with Some q => Some (PHavocBig a0 q) | None => None end
| PFresh a0 a1 a2 a3 => match pfirst sel a3 with Some q => Some (PFresh a0 a1 a2 q) | None => None end
| PSys a0 a1 => match pfirst sel a1 with Some q => Some (PSys a0 q) | None => None end
| PMmap a0 a1 => match pfirst sel a0 with Some q => Some (PMmap q a1) | None => match pfirst sel a1 with Some q => Some (PMmap a0 q) | None => None end end
| PMmapIn a0 a1 a2 => match pfirst sel a0 with Some q => Some (PMmapIn q a1 a2) | None => match pfirst sel a1 with Some q => Some (PMmapIn a0 q a2) | None => match pfirst sel a2 with Some q => Some (PMmapIn a0 a1 q) | None => None end end end
| PMprotect a0 a1 => match pfirst sel a0 with Some q => Some (PMprotect q a1) | None => match pfirst sel a1 with Some q => Some (PMprotect a0 q) | None => None end end
| PBrk2 a0 a1 => match pfirst sel a0 with Some q => Some (PBrk2 q a1) | None => match pfirst sel a1 with Some q => Some (PBrk2 a0 q) | None => None end end
| PX a0 a1 a2 => match pfirst sel a2 with Some q => Some (PX a0 a1 q) | None => None end
| PExt a0 a1 a2 => match pfirst sel a2 with Some q => Some (PExt a0 a1 q) | None => None end
| PEmit a0 a1 a2 => match pfirst sel a2 with Some q => Some (PEmit a0 a1 q) | None => None end
| PExt2 a0 a1 a2 a3 => match pfirst sel a2 with Some q => Some (PExt2 a0 a1 q a3) | None => match pfirst sel a3 with Some q => Some (PExt2 a0 a1 a2 q) | None => None end end
| PLoop a0 a1 a2 a3 a4 => match pfirst sel a3 with Some q => Some (PLoop a0 a1 a2 q a4) | None => match pfirst sel a4 with Some q => Some (PLoop a0 a1 a2 a3 q) | None => None end end
| PFog a0 a1 a2 => match pfirst sel a2 with Some q => Some (PFog a0 a1 q) | None => None end
| PFogNew a0 a1 a2 => match pfirst sel a2 with Some q => Some (PFogNew a0 a1 q) | None => None end
| PGhost a0 a1 a2 => match pfirst sel a2 with Some q => Some (PGhost a0 a1 q) | None => None end
| PUnvis a0 a1 a2 => match pfirst sel a2 with Some q => Some (PUnvis a0 a1 q) | None => None end
| PHavocBrk a0 a1 a2 => match pfirst sel a2 with Some q => Some (PHavocBrk a0 a1 q) | None => None end
| PIntro a0 a1 a2 => match pfirst sel a2 with Some q => Some (PIntro a0 a1 q) | None => None end
| PDiamond a0 a1 a2 => match pfirst sel a2 with Some q => Some (PDiamond a0 a1 q) | None => None end
| PRename a0 a1 => match pfirst sel a1 with Some q => Some (PRename a0 q) | None => None end
| PCompact a0 => match pfirst sel a0 with Some q => Some (PCompact q) | None => None end
| PVia a0 a1 a2 a3 a4 => match pfirst sel a3 with Some q => Some (PVia a0 a1 a2 q a4) | None => match pfirst sel a4 with Some q => Some (PVia a0 a1 a2 a3 q) | None => None end end
| PAbstractCell a0 a1 a2 => match pfirst sel a2 with Some q => Some (PAbstractCell a0 a1 q) | None => None end
| PHavocWords a0 a1 => match pfirst sel a1 with Some q => Some (PHavocWords a0 q) | None => None end
| PRespell a0 a1 a2 => match pfirst sel a2 with Some q => Some (PRespell a0 a1 q) | None => None end
| PMmapInH a0 a1 a2 => match pfirst sel a0 with Some q => Some (PMmapInH q a1 a2) | None => match pfirst sel a1 with Some q => Some (PMmapInH a0 q a2) | None => match pfirst sel a2 with Some q => Some (PMmapInH a0 a1 q) | None => None end end end
| PMmapIn2 a0 a1 => match pfirst sel a0 with Some q => Some (PMmapIn2 q a1) | None => match pfirst sel a1 with Some q => Some (PMmapIn2 a0 q) | None => None end end
| _ => None
end
end.
Definition sel_split (q p : plan) : option plan := match p with PSplit _ _ _ _ => Some q | _ => None end.
Definition sel_via (g : plan -> option plan) (p : plan) : option plan :=
match p with
| PVia j js lo karms k => match g k with Some k' => Some (PVia j js lo karms k') | None => None end
| _ => None
end.
(* The plan with the first case split of its first [PVia]'s continuation replaced by [q]. *)
Definition mark_plan (q p : plan) : plan :=
match pfirst (sel_via (pfirst (sel_split q))) p with Some p' => p' | None => PContra end.

(* The depth of [PHandoff hm] below a plan: [check] spends one unit of fuel per node on the way. *)
Fixpoint pdepth (hm : nat) (p : plan) : option nat :=
match p with
| PRun a0 a1 => match pdepth hm a1 with Some d => Some (S d) | None => None end
| PSplit a0 a1 a2 a3 => match pdepth hm a2 with Some d => Some (S d) | None => match pdepth hm a3 with Some d => Some (S d) | None => None end end
| PCase2 a0 a1 a2 a3 => match pdepth hm a2 with Some d => Some (S d) | None => match pdepth hm a3 with Some d => Some (S d) | None => None end end
| PCaseDisj a0 a1 a2 a3 => match pdepth hm a2 with Some d => Some (S d) | None => match pdepth hm a3 with Some d => Some (S d) | None => None end end
| PShDisj a0 a1 a2 a3 a4 => match pdepth hm a4 with Some d => Some (S d) | None => None end
| PFact a0 a1 => match pdepth hm a1 with Some d => Some (S d) | None => None end
| PJoin a0 a1 a2 a3 => match pdepth hm a3 with Some d => Some (S d) | None => None end
| PForget a0 a1 => match pdepth hm a1 with Some d => Some (S d) | None => None end
| PDropRange a0 a1 a2 => match pdepth hm a2 with Some d => Some (S d) | None => None end
| PGcKeep a0 a1 => match pdepth hm a1 with Some d => Some (S d) | None => None end
| PBump a0 a1 => match pdepth hm a1 with Some d => Some (S d) | None => None end
| PHavoc a0 a1 => match pdepth hm a1 with Some d => Some (S d) | None => None end
| PHavocBig a0 a1 => match pdepth hm a1 with Some d => Some (S d) | None => None end
| PFresh a0 a1 a2 a3 => match pdepth hm a3 with Some d => Some (S d) | None => None end
| PSys a0 a1 => match pdepth hm a1 with Some d => Some (S d) | None => None end
| PMmap a0 a1 => match pdepth hm a0 with Some d => Some (S d) | None => match pdepth hm a1 with Some d => Some (S d) | None => None end end
| PMmapIn a0 a1 a2 => match pdepth hm a0 with Some d => Some (S d) | None => match pdepth hm a1 with Some d => Some (S d) | None => match pdepth hm a2 with Some d => Some (S d) | None => None end end end
| PMprotect a0 a1 => match pdepth hm a0 with Some d => Some (S d) | None => match pdepth hm a1 with Some d => Some (S d) | None => None end end
| PBrk2 a0 a1 => match pdepth hm a0 with Some d => Some (S d) | None => match pdepth hm a1 with Some d => Some (S d) | None => None end end
| PX a0 a1 a2 => match pdepth hm a2 with Some d => Some (S d) | None => None end
| PExt a0 a1 a2 => match pdepth hm a2 with Some d => Some (S d) | None => None end
| PEmit a0 a1 a2 => match pdepth hm a2 with Some d => Some (S d) | None => None end
| PExt2 a0 a1 a2 a3 => match pdepth hm a2 with Some d => Some (S d) | None => match pdepth hm a3 with Some d => Some (S d) | None => None end end
| PLoop a0 a1 a2 a3 a4 => match pdepth hm a3 with Some d => Some (S d) | None => match pdepth hm a4 with Some d => Some (S d) | None => None end end
| PHandoff a0 => if Nat.eqb hm a0 then Some O else None
| PFog a0 a1 a2 => match pdepth hm a2 with Some d => Some (S d) | None => None end
| PFogNew a0 a1 a2 => match pdepth hm a2 with Some d => Some (S d) | None => None end
| PGhost a0 a1 a2 => match pdepth hm a2 with Some d => Some (S d) | None => None end
| PUnvis a0 a1 a2 => match pdepth hm a2 with Some d => Some (S d) | None => None end
| PHavocBrk a0 a1 a2 => match pdepth hm a2 with Some d => Some (S d) | None => None end
| PIntro a0 a1 a2 => match pdepth hm a2 with Some d => Some (S d) | None => None end
| PDiamond a0 a1 a2 => match pdepth hm a2 with Some d => Some (S d) | None => None end
| PRename a0 a1 => match pdepth hm a1 with Some d => Some (S d) | None => None end
| PCompact a0 => match pdepth hm a0 with Some d => Some (S d) | None => None end
| PVia a0 a1 a2 a3 a4 => match pdepth hm a3 with Some d => Some (S d) | None => match pdepth hm a4 with Some d => Some (S d) | None => None end end
| PAbstractCell a0 a1 a2 => match pdepth hm a2 with Some d => Some (S d) | None => None end
| PHavocWords a0 a1 => match pdepth hm a1 with Some d => Some (S d) | None => None end
| PRespell a0 a1 a2 => match pdepth hm a2 with Some d => Some (S d) | None => None end
| PMmapInH a0 a1 a2 => match pdepth hm a0 with Some d => Some (S d) | None => match pdepth hm a1 with Some d => Some (S d) | None => match pdepth hm a2 with Some d => Some (S d) | None => None end end end
| PMmapIn2 a0 a1 => match pdepth hm a0 with Some d => Some (S d) | None => match pdepth hm a1 with Some d => Some (S d) | None => None end end
| _ => None
end.

(* BudgetWit/AW/AB01rb_w.v's [split_arms], giving the case split with each arm it lists replaced by a marker ([n], [n + 1], ... in
   the order of its list), and for each arm the path of its shape in the shape [check] returns for the split: 0 and 1
   are the two sides of an [SCase], 2 a split with one live side (which returns that side's shape). *)
Fixpoint split_mark (nx0 d : nat) (cs : acs) (p : plan) (n : nat) (path : list nat) {struct d} : plan * (nat * list (list nat)) :=
match d with
| O => (PHandoff n, (S n, [rev path]))
| S d' =>
match p with
| PSplit e mid k1 k2 =>
if expr_vars_lt nx0 e then
match erange (kn cs) e with
| Some (lo, hi) =>
if (Z.leb lo mid && Z.ltb mid hi)%bool then
match split_mark nx0 d' (set_kn cs (KRange e lo mid :: kn cs)) k1 n (0%nat :: path) with
| (q1, (n1, l1)) =>
match split_mark nx0 d' (set_kn cs (KRange e (mid + 1) hi :: kn cs)) k2 n1 (1%nat :: path) with
| (q2, (n2, l2)) => (PSplit e mid q1 q2, (n2, l1 ++ l2))
end
end
else if Z.leb hi mid then
match split_mark nx0 d' cs k1 n (2%nat :: path) with (q1, (n1, l1)) => (PSplit e mid q1 k2, (n1, l1)) end
else
match split_mark nx0 d' cs k2 n (2%nat :: path) with (q2, (n2, l2)) => (PSplit e mid k1 q2, (n2, l2)) end
| None => (p, (n, []))
end
else (p, (n, []))
| _ => (PHandoff n, (S n, [rev path]))
end
end.
Fixpoint sproj (path : list nat) (s : shape) : shape :=
match path with
| [] => s
| O :: r => match s with SCase _ _ s1 _ => sproj r s1 | _ => SNil end
| S O :: r => match s with SCase _ _ _ s2 => sproj r s2 | _ => SNil end
| _ :: r => sproj r s
end.

Section x.
Variable segs : list Segment.
Variable IT : itab.
Variable A : atable.
Variable nx0 : nat.
Variable LIMIT : Z.
Variable rz : Z.
Variable XN : nat -> list expr -> acs -> option acs.
Variable XE : nat -> list expr -> acs -> option (Z * list spiece * acs).
Variable XB : nat -> list expr -> acs -> option (acs * acs).
Variable HS : nat -> option acs.
Variable hole_le : nat -> nat -> bool.
Variable KC : nat.
Variable bfuel : nat.

(* [check]'s body (BudgetWit/AW/YA0c_w.v), its recursive calls [rec]. *)
Definition check_step (rec : option loopctx -> acs -> plan -> cres) (lc : option loopctx) (cs : acs) (p : plan) : cres :=
let gcb := match lc with Some c => lc_bnd c | None => nx0 end in
if negb match lc with Some c => Nat.leb (lc_bnd c) (nxt cs) | None => true end then CErr 9 p cs else
match p with
| PRun stops k =>
match run_block_gc segs IT gcb KC bfuel (stops ++ STOPS A) cs with
| Some cs' => rec lc cs' k
| None => CErr 1 p cs
end
| PSplit e mid k1 k2 =>
if expr_vars_lt nx0 e then
match erange (kn cs) e with
| Some (lo, hi) =>
if (Z.leb lo mid && Z.ltb mid hi)%bool then
match rec lc (set_kn cs (KRange e lo mid :: kn cs)) k1 with
| COk s1 =>
match rec lc (set_kn cs (KRange e (mid + 1) hi :: kn cs)) k2 with
| COk s2 => COk (SCase e mid s1 s2)
| err => err
end
| err => err
end
else
if Z.leb hi mid then rec lc cs k1 else rec lc cs k2
| None => CErr 3 p cs
end
else CErr 3 p cs
| PCase2 e mid k1 k2 =>
match erange (kn cs) e with
| Some (lo, hi) =>
if negb (Z.leb lo mid && Z.ltb mid hi)%bool then (if Z.leb hi mid then rec lc cs k1 else rec lc cs k2) else
if (Z.leb lo mid && Z.ltb mid hi)%bool then
let cs1 := set_kn cs (KRange e lo mid :: kn cs) in
let cs2 := set_kn cs (KRange e (mid + 1) hi :: kn cs) in
if kn_contra (kn cs1) then rec lc cs2 k2
else if kn_contra (kn cs2) then rec lc cs1 k1
else
match rec lc cs1 k1 with
| COk s1 =>
match rec lc cs2 k2 with
| COk s2 => if shape_eqb s1 s2 then COk s1
else if (brk2_holes_ok hole_le s1 s2 && brk2_holes_ok hole_le s2 s1)%bool then COk (salt2 s1 s2)
else CErr 6 p cs
| err => err
end
| err => err
end
else CErr 3 p cs
| None => CErr 3 p cs
end
| PCaseDisj b1 b2 k1 k2 =>
match node_casedisj_g cs b1 b2 with
| Some (csa, csb) =>
match rec lc csa k1 with
| COk s1 => match rec lc csb k2 with
| COk s2 => if shape_eqb s1 s2 then COk s1
else if (brk2_holes_ok hole_le s1 s2 && brk2_holes_ok hole_le s2 s1)%bool then COk (salt2 s1 s2)
else CErr 6 p cs
| err => err
end
| err => err
end
| None => CErr 3 p cs
end
| PShDisj b1 n1 b2 n2 k => match node_shdisj A cs b1 n1 b2 n2 with Some cs' => rec lc cs' k | None => CErr 3 p cs end
| PContra => if kn_contra (kn cs) then COk SNil else CErr 3 p cs
| PFact K k => if fact_ok (kn cs) K then rec lc (add_kn cs [K]) k else CErr 3 p cs
| PJoin b off n k => match node_join segs cs b off n with Some cs' => rec lc cs' k | None => CErr 3 p cs end
| PForget ixs k => rec lc (set_kn cs (drop_ixs ixs 0 (kn cs))) k
| PDropRange b n k => rec lc (node_droprange cs b n) k
| PGcKeep ws k => rec lc (set_kn cs (kn_keep (kn cs) ws)) k
| PBump m k => match node_bump cs m with Some cs' => rec lc cs' k | None => CErr 3 p cs end
| PHavoc rs k => match node_havoc nx0 cs rs with Some cs' => rec lc cs' k | None => CErr 3 p cs end
| PHavocBig K k => match node_havocbig nx0 cs K with Some cs' => rec lc cs' k | None => CErr 3 p cs end
| PFresh r logc base k => match node_fresh nx0 cs r logc base with Some cs' => rec lc cs' k | None => CErr 3 p cs end
| PSys y k =>
if is_ecall_at segs cs then
match node_sys A nx0 LIMIT y cs with Some cs' => rec lc cs' k | None => CErr 3 p cs end
else CErr 2 p cs
| PBrk2 ka kb =>
if is_ecall_at segs cs then
match node_brk2g A LIMIT cs with
| Some (csa, csb) =>
match rec lc csa ka with
| COk sa => match rec lc csb kb with
| COk sb => if (brk2_holes_ok hole_le sa sb && brk2_holes_ok hole_le sb sa)%bool then COk (salt2 sa sb) else CErr 6 p cs
| err => err
end
| err => err
end
| None => CErr 3 p cs
end
else CErr 2 p cs
| PMmap ka kb =>
if is_ecall_at segs cs then
match node_mmap2g A nx0 LIMIT cs with
| Some (_, csb) => rec lc csb kb
| None => CErr 3 p cs
end
else CErr 2 p cs
| PMmapIn ka kb kc =>
if is_ecall_at segs cs then
match node_mmapin_g A LIMIT false cs with
| Some (_, csb, _) => rec lc csb kb
| None => CErr 3 p cs
end
else CErr 2 p cs
| PMmapInH ka kb kc =>
if is_ecall_at segs cs then
match node_mmapin_g A LIMIT true cs with
| Some (_, csb, _) => rec lc csb kb
| None => CErr 3 p cs
end
else CErr 2 p cs
| PMmapIn2 ka kb =>
if is_ecall_at segs cs then
match node_mmapin2_g A LIMIT cs with
| Some (_, csb) => rec lc csb kb
| None => CErr 3 p cs
end
else CErr 2 p cs
| PMprotect ka kb =>
if is_ecall_at segs cs then
match node_mprotect2g A LIMIT cs with
| Some (_, csb) => rec lc csb kb
| None => CErr 3 p cs
end
else CErr 2 p cs
| PX x args k => match node_x segs A nx0 rz x args cs with Some cs' => rec lc cs' k | None => CErr 3 p cs end
| PExt id args k => match XN id args cs with Some cs' => rec lc cs' k | None => CErr 3 p cs end
| PEmit id args k =>
match XE id args cs with
| Some (fd, ps, cs') => match rec lc cs' k with COk s => COk (SEmitP fd ps s) | err => err end
| None => CErr 3 p cs
end
| PExt2 id args k1 k2 =>
match XB id args cs with
| Some (csa, csb) =>
match rec lc csa k1 with
| COk sa => match rec lc csb k2 with COk sb => COk (SAlt2 sa sb) | err => err end
| err => err
end
| None => CErr 3 p cs
end
| PLoop J N inv body k =>
match loop_ok nx0 cs J N inv with
| Some nhi =>
let lo := S J in let hi := nxt inv in
if (Z.eqb (pc inv) (pc cs) && entails_h A lo hi cs (inst inv J (ELit 0)))%bool then
match rec (Some (LC (pc cs) (inst inv J (eaddz (EVar J) 1)) lo hi)) (loop_body_state J N nhi inv) body with
| COk SNext => rec lc (inst inv J N) k
| COk _ => CErr 7 p cs
| err => err
end
else CErr 3 p cs
| None => CErr 3 p cs
end
| PNext =>
match lc with
| Some (LC h nx lo hi) =>
if (Z.eqb (pc cs) h && entails_h A lo hi cs nx)%bool then COk SNext else CErr 3 p cs
| _ => CErr 8 p cs
end
| PHandoff h =>
match HS h with
| Some ch => if entails cs ch then COk (SHole h) else CErr 3 p cs
| None => CErr 4 p cs
end
| PExit =>
if is_ecall_at segs cs then
match node_exit cs with Some code => COk (SExit code) | None => CErr 3 p cs end
else CErr 2 p cs
| PSpin => CErr 2 p cs
| PFog i sz k => match node_fog cs i sz with Some cs' => rec lc cs' k | None => CErr 3 p cs end
| PFogNew i sz k => match node_fognew cs i sz with Some cs' => rec lc cs' k | None => CErr 3 p cs end
| PGhost b n k => match node_ghost LIMIT cs b n with Some cs' => rec lc cs' k | None => CErr 3 p cs end
| PUnvis b n k => match node_unvis_g A cs b n with Some cs' => rec lc cs' k | None => CErr 3 p cs end
| PHavocBrk lo hi k => match node_havocbrk nx0 cs lo hi with Some cs' => rec lc cs' k | None => CErr 3 p cs end
| PIntro lo hi k => match node_intro nx0 cs lo hi with Some cs' => rec lc cs' k | None => CErr 3 p cs end
| PRename m k => match node_rename gcb cs m with Some cs' => rec lc cs' k | None => CErr 3 p cs end
| PCompact k => match node_compact gcb cs with Some cs' => rec lc cs' k | None => CErr 3 p cs end
| PVia j js lo karms k =>
if via_ok nx0 cs js lo then
match rec lc js k with
| COk sk => rec (Some (JC j js sk (nxt cs) lo)) cs karms
| err => err
end
else CErr 3 p cs
| PMerge j =>
match lc with
| Some (JC j' js sk b lo) =>
if (Nat.eqb j j' && Z.eqb (pc cs) (pc js) && shape_vars_lt nx0 sk && entails_h A lo (nxt js) cs js)%bool
then COk sk else CErr 3 p cs
| _ => CErr 8 p cs
end
| PAbstractCell b n k => match node_abstractcell A cs b n with Some cs' => rec lc cs' k | None => CErr 3 p cs end
| PHavocWords bs k => match node_havocwords nx0 cs bs with Some cs' => rec lc cs' k | None => CErr 3 p cs end
| PRespell r e k => match node_respell cs r e with Some cs' => rec lc cs' k | None => CErr 3 p cs end
| PDiamond joinpc rs k =>
match branch_probe IT cs with
| Some e =>
match erange (kn cs) e with
| Some (lo, hi) =>
if (Z.ltb hi 1 || Z.ltb 0 lo)%bool then
match run_block_gc segs IT gcb KC bfuel (joinpc :: STOPS A) cs with
| Some cs' => if Z.eqb (pc cs') joinpc then rec lc cs' k else CErr 3 p cs'
| None => CErr 1 p cs
end
else
let cs1 := set_kn cs (KRange e lo 0 :: kn cs) in
let cs2 := set_kn cs (KRange e 1 hi :: kn cs) in
match run_block_gc segs IT gcb KC bfuel (joinpc :: STOPS A) cs1 with
| Some ca =>
match run_block_gc segs IT gcb KC bfuel (joinpc :: STOPS A) cs2 with
| Some cb =>
match node_diamond_join A nx0 (nxt cs) joinpc rs ca cb with
| Some csj => rec lc csj k
| None => CErr 3 p ca
end
| None => CErr 1 p cs2
end
| None => CErr 1 p cs1
end
| None => CErr 3 p cs
end
| None => CErr 2 p cs
end
end.
Lemma check_unfold : forall f lc cs p, check segs IT A nx0 LIMIT rz XN XE XB HS hole_le KC bfuel (S f) lc cs p = check_step (check segs IT A nx0 LIMIT rz XN XE XB HS hole_le KC bfuel f) lc cs p.
Proof. reflexivity. Qed.

Variable MK : nat -> option plan.
Variable X : nat -> nat -> option loopctx -> acs -> cres.
Fixpoint psubst (p : plan) : plan :=
match p with
| PRun a0 a1 => PRun a0 (psubst a1)
| PSplit a0 a1 a2 a3 => PSplit a0 a1 (psubst a2) (psubst a3)
| PCase2 a0 a1 a2 a3 => PCase2 a0 a1 (psubst a2) (psubst a3)
| PCaseDisj a0 a1 a2 a3 => PCaseDisj a0 a1 (psubst a2) (psubst a3)
| PShDisj a0 a1 a2 a3 a4 => PShDisj a0 a1 a2 a3 (psubst a4)
| PContra => PContra
| PFact a0 a1 => PFact a0 (psubst a1)
| PJoin a0 a1 a2 a3 => PJoin a0 a1 a2 (psubst a3)
| PForget a0 a1 => PForget a0 (psubst a1)
| PDropRange a0 a1 a2 => PDropRange a0 a1 (psubst a2)
| PGcKeep a0 a1 => PGcKeep a0 (psubst a1)
| PBump a0 a1 => PBump a0 (psubst a1)
| PHavoc a0 a1 => PHavoc a0 (psubst a1)
| PHavocBig a0 a1 => PHavocBig a0 (psubst a1)
| PFresh a0 a1 a2 a3 => PFresh a0 a1 a2 (psubst a3)
| PSys a0 a1 => PSys a0 (psubst a1)
| PMmap a0 a1 => PMmap (psubst a0) (psubst a1)
| PMmapIn a0 a1 a2 => PMmapIn (psubst a0) (psubst a1) (psubst a2)
| PMprotect a0 a1 => PMprotect (psubst a0) (psubst a1)
| PBrk2 a0 a1 => PBrk2 (psubst a0) (psubst a1)
| PX a0 a1 a2 => PX a0 a1 (psubst a2)
| PExt a0 a1 a2 => PExt a0 a1 (psubst a2)
| PEmit a0 a1 a2 => PEmit a0 a1 (psubst a2)
| PExt2 a0 a1 a2 a3 => PExt2 a0 a1 (psubst a2) (psubst a3)
| PLoop a0 a1 a2 a3 a4 => PLoop a0 a1 a2 (psubst a3) (psubst a4)
| PNext => PNext
| PHandoff a0 => match MK a0 with Some q => q | None => PHandoff a0 end
| PExit => PExit
| PSpin => PSpin
| PFog a0 a1 a2 => PFog a0 a1 (psubst a2)
| PFogNew a0 a1 a2 => PFogNew a0 a1 (psubst a2)
| PGhost a0 a1 a2 => PGhost a0 a1 (psubst a2)
| PUnvis a0 a1 a2 => PUnvis a0 a1 (psubst a2)
| PHavocBrk a0 a1 a2 => PHavocBrk a0 a1 (psubst a2)
| PIntro a0 a1 a2 => PIntro a0 a1 (psubst a2)
| PDiamond a0 a1 a2 => PDiamond a0 a1 (psubst a2)
| PRename a0 a1 => PRename a0 (psubst a1)
| PCompact a0 => PCompact (psubst a0)
| PVia a0 a1 a2 a3 a4 => PVia a0 a1 a2 (psubst a3) (psubst a4)
| PMerge a0 => PMerge a0
| PAbstractCell a0 a1 a2 => PAbstractCell a0 a1 (psubst a2)
| PHavocWords a0 a1 => PHavocWords a0 (psubst a1)
| PRespell a0 a1 a2 => PRespell a0 a1 (psubst a2)
| PMmapInH a0 a1 a2 => PMmapInH (psubst a0) (psubst a1) (psubst a2)
| PMmapIn2 a0 a1 => PMmapIn2 (psubst a0) (psubst a1)
end.
Definition ismark (p : plan) : option nat :=
match p with PHandoff h => match MK h with Some _ => Some h | None => None end | _ => None end.
Fixpoint checkX (fuel : nat) (lc : option loopctx) (cs : acs) (p : plan) {struct fuel} : cres :=
match ismark p with
| Some h => X h fuel lc cs
| None => match fuel with O => CErr 0 p cs | S f => check_step (checkX f) lc cs p end
end.

Lemma ismark_some : forall p h, ismark p = Some h -> exists q, MK h = Some q /\ psubst p = q.
Proof.
intros p h. destruct p; simpl; try discriminate.
destruct (MK h0) as [q|] eqn:E; [|discriminate]. intros H. injection H as <-.
exists q. split; [exact E | reflexivity].
Qed.

(* One step: when [rec1]'s [COk] on a plan is [rec2]'s on the plan with the markers put back, so is the step's. *)
Lemma check_step_sub : forall rec1 rec2 : option loopctx -> acs -> plan -> cres,
(forall lc cs p s, rec1 lc cs p = COk s -> rec2 lc cs (psubst p) = COk s) ->
forall lc cs p s, ismark p = None ->
check_step rec1 lc cs p = COk s -> check_step rec2 lc cs (psubst p) = COk s.
Proof.
intros rec1 rec2 Hr lc cs p s Hm.
destruct p; cbn [ismark] in Hm;
try (match type of Hm with context [MK ?h] => destruct (MK h) eqn:EM; [discriminate Hm|] end);
cbn [psubst]; try rewrite EM; unfold check_step;
repeat first
[ progress cbv beta iota zeta
| match goal with
  | |- ?P -> ?P => exact (fun H => H)
  | |- CErr _ _ _ = COk _ -> _ => let H := fresh in intro H; discriminate H
  | |- rec1 ?L ?C ?K = COk ?s0 -> _ => let H := fresh in intro H; exact (Hr L C K s0 H)
  | |- context [match rec1 ?L ?C ?K with _ => _ end] =>
    let E := fresh "E" in destruct (rec1 L C K) eqn:E; [rewrite (Hr L C K _ E)|]
  | |- context [match ?x with _ => _ end] => destruct x
  end ].
Qed.

Hypothesis HX : forall h q f lc cs s, MK h = Some q -> X h f lc cs = COk s -> check segs IT A nx0 LIMIT rz XN XE XB HS hole_le KC bfuel f lc cs q = COk s.
Lemma checkX_sound : forall fuel lc cs p s, checkX fuel lc cs p = COk s -> check segs IT A nx0 LIMIT rz XN XE XB HS hole_le KC bfuel fuel lc cs (psubst p) = COk s.
Proof.
induction fuel as [|f IH]; intros lc cs p s H.
- change (match ismark p with Some h => X h O lc cs | None => CErr 0 p cs end = COk s) in H.
  destruct (ismark p) as [h|] eqn:Em; [|discriminate H].
  destruct (ismark_some _ _ Em) as (q & Eq & Ep). rewrite Ep. exact (HX h q O lc cs s Eq H).
- change (match ismark p with Some h => X h (S f) lc cs | None => check_step (checkX f) lc cs p end = COk s) in H.
  destruct (ismark p) as [h|] eqn:Em.
  + destruct (ismark_some _ _ Em) as (q & Eq & Ep). rewrite Ep. exact (HX h q (S f) lc cs s Eq H).
  + rewrite check_unfold. exact (check_step_sub (checkX f) (check segs IT A nx0 LIMIT rz XN XE XB HS hole_le KC bfuel f) IH lc cs p s Em H).
Qed.
(* The form the certificates use: [p'] is the plan, [p] the marked plan. *)
Lemma check_of_checkX : forall fuel lc cs p p' s,
psubst p = p' -> checkX fuel lc cs p = COk s -> check segs IT A nx0 LIMIT rz XN XE XB HS hole_le KC bfuel fuel lc cs p' = COk s.
Proof. intros fuel lc cs p p' s <-. apply checkX_sound. Qed.
End x.
(* SHA-256 of the other project's file named above: 5ebdc10483f30c5f68f18e5524247d8d7646b015ddd0c46818790e4d61cdcce2 *)
