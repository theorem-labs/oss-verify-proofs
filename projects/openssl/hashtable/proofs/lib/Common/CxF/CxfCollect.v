(* SPDX-License-Identifier: MIT *)
(** * CxfCollect: the hand-off collector on the fast checker's parts.

    [CAP.collect] runs a plan once and returns the state at each hand-off that it reaches.
    [collect_f] is the same function with three parts replaced: the block runner by
    [CXFEL.RB_f], the branch tree of a diamond by the same tree on that runner, and the
    register respelling by [CXFNL.node_respell_f].  [CXFL.check_f] runs on the same block
    runner and respelling.

    [hand_table] builds the hand-off table from the leaves of several runs (the two
    CONFIG_RSEQ values), in two passes over all leaves: a state at a hand-off that the table
    lacks is added, and one that the table's state does not cover is joined to it.  The
    certificate that uses the table checks its run against it. *)
From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.openssl.hashtable.lib Require Import AxSymExec3 AsanPlanCore CxPlan PlanRegen.
From OSSVerify.Proofs.openssl.hashtable.lib Require CxfL3 CxfL4 CxfL6 CxfL7.
Import ListNotations.
Open Scope Z_scope.

Module CXFC.
Import CxfL3 CxfL4 CxfL6 CxfL7.

(* [t] with the constant [a] replaced by [b] *)
Ltac put_for t a b :=
  lazymatch eval pattern a in t with ?f _ => let r := eval cbv beta in (f b) in r end.

Definition run_sw (segs : list Segment) (IT : AX2.itab) (GC : bool) (gb KC bfuel : nat) (stops : list Z) (cs : APC.acs) : option APC.acs :=
  CXFEL.RB_f segs IT GC KC bfuel gb stops cs.
Definition tree_sw :=
  ltac:(let t := eval cbv delta [CAPL.diamond_tree] in @CAPL.diamond_tree in
        let t := put_for t (@CAPL.run_block_gcx) run_sw in exact t).
Definition collect_f :=
  ltac:(let t := eval cbv delta [CAPL.collect] in @CAPL.collect in
        let t := put_for t (@CAPL.run_block_gcx) run_sw in
        let t := put_for t (@CAPL.diamond_tree) tree_sw in
        let t := put_for t (@APCL.node_respell) (@CXFNL.node_respell_f) in exact t).
Definition hand_add (covers : APC.acs -> APC.acs -> bool) (m : list (nat * APC.acs)) (l : nat * APC.acs) : list (nat * APC.acs) :=
  match hlookup m (fst l) with
  | None => hupd (fst l) (snd l) m
  | Some a => if covers (snd l) a then m else hupd (fst l) (join_states a (snd l)) m
  end.
(* a run's leaves come last first *)
Definition hand_table (covers : APC.acs -> APC.acs -> bool) (runs : list (list (nat * APC.acs))) : list (nat * APC.acs) :=
  let pass (m : list (nat * APC.acs)) := fold_left (fun m0 ls => fold_left (hand_add covers) (rev ls) m0) runs m in
  pass (pass []).
End CXFC.
