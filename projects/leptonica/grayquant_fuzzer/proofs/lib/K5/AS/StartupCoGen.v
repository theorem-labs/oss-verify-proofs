(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-12: gc_m, gc_row and gc_one copied from projects/leptonica/edge_fuzzer/proofs/lib/K5/AS/StartupCoGen.v at theorem-labs/oss-verify-proofs commit 07c9dc0b0c67ecc958335a5a694601b3276fb07c; gc_go and gc_go2 removed. *)
(* Theorem Labs, 2026-11 (LPS 75d69e00): THE START-UP'S JOIN AND HAND-OFF TABLES, COMPUTED.

   LPS 75d69e00 leaves [kb_rseq] free ([Run.recorded_kernel], Run.v:4575-4581), so the initial
   knowledge is one state per CONFIG_RSEQ value ([AsanPlanCore.init_kn_with r]) and the recorded
   join ([js_j]) and hole ([HS_*]) tables, collected over one older initial state, no longer
   describe either run.  Instead of recording new literals, each image's tables are COMPUTED
   from its own start state by one run of a collector, and the certificate re-checks them.

   [lsub J p] puts [J j] where [p] has [PVia j js ...], so the shipped plan term is used
   unedited.  [gc_one run J] is one run of the collector ([StartupCoGenCheck.gc_cc] at an image's
   [check] arguments) from the join seeds [J]; that file says how an arriving state enters a table.
   Only [COk] returns a shape.

   NOTHING HERE IS TRUSTED.  A table is a value; the certificate
   [check .. (gc_get (go_H R)) .. init (lsub (gc_jget (go_J R) dflt) plan) = COk s] is what is
   proved, by computation, and a wrong table can only make it fail.

   Design: RseqGen's number-indexed collector (G3, recipes/rseq-symbolic-asan-start.md, pieces
   1-2), in the shape of openssl/pem's shipped Start/PlanCoGen.v. *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.leptonica.grayquant_fuzzer.lib.K5.AS Require Import AxSymExec3 AsanPlanCore AsanPlan.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.

(* every [PVia j js ..]'s join state replaced by [J j]; the other nodes are rebuilt unchanged *)
Fixpoint lsub (J : nat -> acs) (p : plan) {struct p} : plan :=
  match p with
  | PRun x0 x1 => PRun x0 (lsub J x1)
  | PSplit x0 x1 x2 x3 => PSplit x0 x1 (lsub J x2) (lsub J x3)
  | PCase2 x0 x1 x2 x3 => PCase2 x0 x1 (lsub J x2) (lsub J x3)
  | PCaseDisj x0 x1 x2 x3 => PCaseDisj x0 x1 (lsub J x2) (lsub J x3)
  | PShDisj x0 x1 x2 x3 x4 => PShDisj x0 x1 x2 x3 (lsub J x4)
  | PContra => PContra
  | PFact x0 x1 => PFact x0 (lsub J x1)
  | PJoin x0 x1 x2 x3 => PJoin x0 x1 x2 (lsub J x3)
  | PForget x0 x1 => PForget x0 (lsub J x1)
  | PDropRange x0 x1 x2 => PDropRange x0 x1 (lsub J x2)
  | PGcKeep x0 x1 => PGcKeep x0 (lsub J x1)
  | PBump x0 x1 => PBump x0 (lsub J x1)
  | PHavoc x0 x1 => PHavoc x0 (lsub J x1)
  | PHavocBig x0 x1 => PHavocBig x0 (lsub J x1)
  | PFresh x0 x1 x2 x3 => PFresh x0 x1 x2 (lsub J x3)
  | PSys x0 x1 => PSys x0 (lsub J x1)
  | PMmap x0 x1 => PMmap (lsub J x0) (lsub J x1)
  | PMmapIn x0 x1 x2 => PMmapIn (lsub J x0) (lsub J x1) (lsub J x2)
  | PMprotect x0 x1 => PMprotect (lsub J x0) (lsub J x1)
  | PBrk2 x0 x1 => PBrk2 (lsub J x0) (lsub J x1)
  | PX x0 x1 x2 => PX x0 x1 (lsub J x2)
  | PExt x0 x1 x2 => PExt x0 x1 (lsub J x2)
  | PEmit x0 x1 x2 => PEmit x0 x1 (lsub J x2)
  | PExt2 x0 x1 x2 x3 => PExt2 x0 x1 (lsub J x2) (lsub J x3)
  | PLoop x0 x1 x2 x3 x4 => PLoop x0 x1 x2 (lsub J x3) (lsub J x4)
  | PNext => PNext
  | PHandoff x0 => PHandoff x0
  | PExit => PExit
  | PSpin => PSpin
  | PFog x0 x1 x2 => PFog x0 x1 (lsub J x2)
  | PFogNew x0 x1 x2 => PFogNew x0 x1 (lsub J x2)
  | PGhost x0 x1 x2 => PGhost x0 x1 (lsub J x2)
  | PUnvis x0 x1 x2 => PUnvis x0 x1 (lsub J x2)
  | PHavocBrk x0 x1 x2 => PHavocBrk x0 x1 (lsub J x2)
  | PIntro x0 x1 x2 => PIntro x0 x1 (lsub J x2)
  | PDiamond x0 x1 x2 => PDiamond x0 x1 (lsub J x2)
  | PRename x0 x1 => PRename x0 (lsub J x1)
  | PCompact x0 => PCompact (lsub J x0)
  | PVia x0 _ x2 x3 x4 => PVia x0 (J x0) x2 (lsub J x3) (lsub J x4)
  | PMerge x0 => PMerge x0
  | PAbstractCell x0 x1 x2 => PAbstractCell x0 x1 (lsub J x2)
  | PHavocWords x0 x1 => PHavocWords x0 (lsub J x1)
  | PRespell x0 x1 x2 => PRespell x0 x1 (lsub J x2)
  | PMmapInH x0 x1 x2 => PMmapInH (lsub J x0) (lsub J x1) (lsub J x2)
  | PHavocCell x0 x1 x2 => PHavocCell x0 x1 (lsub J x2)
  | PBrk2S x0 x1 => PBrk2S (lsub J x0) (lsub J x1)
  | PCaseDisjJ x0 x1 x2 x3 x4 => PCaseDisjJ x0 x1 x2 x3 (lsub J x4)
  | PFreshAnd x0 x1 => PFreshAnd x0 (lsub J x1)
  | PVisSlice x0 x1 x2 => PVisSlice x0 x1 (lsub J x2)
  | PKWrJoin x0 x1 x2 x3 x4 x5 x6 => PKWrJoin x0 x1 x2 x3 x4 x5 (lsub J x6)
  | PIntroW x0 x1 x2 => PIntroW x0 x1 (lsub J x2)
  end.

(* an arriving state with its store log and reservation dropped *)
Definition cg_clean (c : acs) : acs :=
  let s := a_ss c in
  ACS (SSR (s_pc s) (s_regs s) [] (s_know s) (s_next s) None) (a_maps c) (a_totsz c) (a_ylo c) (a_eager c)
      (a_vis c) (a_ghost c) (a_abytes c) (a_brk c) (a_fd c) (a_tidset c).
(* the meet: the facts of [c0] that [c] also has; the ledger bounds widened to cover both *)
Definition cg_meet (c0 c : acs) : acs :=
  let s := a_ss c0 in
  ACS (SSR (s_pc s) (s_regs s) [] (List.filter (fun K => existsb (kentry_eqb K) (kn c)) (s_know s)) (s_next s) None)
      (a_maps c0) (Z.max (a_totsz c0) (a_totsz c)) (Z.min (a_ylo c0) (a_ylo c)) (Z.max (a_eager c0) (a_eager c))
      (a_vis c0) (a_ghost c0) (Z.max (a_abytes c0) (a_abytes c)) (a_brk c0) (a_fd c0) (a_tidset c0).
Definition cg_tag (p : plan) : Z :=
  match p with PMerge j => 1000000 + Z.of_nat j | PHandoff h => 100000 + Z.of_nat h | PExt id _ _ => Z.of_nat id | _ => -1 end.

(* a table: (index, state, met at least once) *)
Definition gtab := list (nat * acs * bool).
Fixpoint gc_get (t : gtab) (i : nat) : option acs :=
  match t with [] => None | (j, c, _) :: r => if Nat.eqb i j then Some c else gc_get r i end.
Fixpoint gc_seen (t : gtab) (i : nat) : bool :=
  match t with [] => false | (j, _, b) :: r => if Nat.eqb i j then b else gc_seen r i end.
Fixpoint gc_put (t : gtab) (i : nat) (c : acs) : gtab :=
  match t with
  | [] => [(i, c, true)]
  | (j, c0, b) :: r => if Nat.eqb i j then (j, c, true) :: r else (j, c0, b) :: gc_put r i c
  end.
Definition gc_absorb (t : gtab) (i : nat) (cs : acs) : gtab :=
  if gc_seen t i then match gc_get t i with Some c0 => gc_put t i (cg_meet c0 cs) | None => gc_put t i (cg_clean cs) end
  else gc_put t i (cg_clean cs).
Definition gc_jget (J : gtab) (dflt : acs) (j : nat) : acs := match gc_get J j with Some c => c | None => dflt end.

Record gc_out := GCO { go_log : list (Z * Z * Z * Z); go_J : gtab; go_H : gtab; go_shape : option shape }.

(* the join table, the hand-off table and the log that a run threads through the plan *)
Definition gc_m : Type := (gtab * gtab * list (Z * Z * Z * Z))%type.
Definition gc_row (c : Z) (w : plan) (cs : acs) : Z * Z * Z * Z := (c, s_pc (a_ss cs), cg_tag w, Z.of_nat (nxt cs)).

(* one [gc_cc] run from the join seeds [J] and an empty hand-off table: its tables, its log (a row
   per entry it added or met, then [(0, 0, 0, 0)] when the run ended in [COk], or the row of the
   refusal that ended it) and the shape it returned *)
Definition gc_one (run : gc_m -> cres * gc_m) (J : gtab) : gc_out :=
  match run (J, [], []) with
  | (COk s, (J', H', lg)) => GCO (rev ((0, 0, 0, 0) :: lg)) J' H' (Some s)
  | (CErr c w cs, (J', H', lg)) => GCO (rev (gc_row c w cs :: lg)) J' H' None
  end.

(* the shape a run returned, or a hole no plan reaches (so a failed run cannot certify) *)
Definition gc_shape (R : gc_out) : shape := match go_shape R with Some s => s | None => SHole 999999 end.

(* every state in a table passes a boolean test, and so does each one [gc_get] returns *)
Lemma gc_get_forallb : forall (P : acs -> bool) (t : gtab) i c,
  forallb (fun e => P (snd (fst e))) t = true -> gc_get t i = Some c -> P c = true.
Proof.
  intros P t i c. induction t as [|[[j c0] b] r IH]; cbn [gc_get forallb]; [discriminate|].
  intros Hall Hg. apply andb_prop in Hall as [H1 H2].
  destruct (Nat.eqb i j); [injection Hg as <-; exact H1 | exact (IH H2 Hg)].
Qed.
