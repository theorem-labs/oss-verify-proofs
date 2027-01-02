(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3: the plan dispatcher takes the run's CONFIG_RSEQ flag rz as a section variable and passes it to node_pnscan, node_layout and init_acs_of; taken in part from projects/simdjson/fuzz_utf8/proofs/lib/AS/AsanPlan.v, lines 28-34, 127-128, 153. *)
(* Modified by Theorem Labs, 2026-12: a collector of start-up hand-off states; the two-armed cases of [walk] are taken from [check] in projects/simdjson/fuzz_parser/proofs/lib/AS/AsanPlan.v of theorem-labs/oss-verify-proofs@1993f7b908b36a9ac1fcb4577d6ea3fa7fd1e147. *)
(* Modified by Theorem Labs, 2026-12: copied from projects/simdjson/fuzz_parser/proofs/lib/AS/PlanWalk.v; the imports name this fuzz target's files, [hput] writes a new state as [set_kn c (kn c)] in place of [hform c], and a few comments are changed. *)
(* The hand-off states and the result shape of a start-up plan, from one walk over the plan.

   [run c q] is the certificate's own check of the plan [q] from the state [c], with an empty hand-off table, so it
   refuses at a hand-off and returns the state it reached there.  [walk] uses that to take the plan in straight parts:
   [cut] puts a hand-off in the place of the plan's first node with more than one arm, [run] takes the state to it, and
   [walk] goes into each arm from there.  Each straight part is run once.  Only the arms of a [PVia] are checked again,
   by [vjoin], after each state that their [PMerge] refuses.

   Two states at one hand-off are joined ([join_states]), so the stored one follows from both.  A [PVia]'s join state is
   [vjoin]'s, from the state at the node and the node's arms.

   NOTHING HERE IS TRUSTED: a wrong state or shape can only make a certificate fail, since each certificate checks its
   whole plan again. *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.simdjson.fuzz_print_json.lib.AS Require Import AxSymExec3 AsanPlanCore AsanPlan PlanRegen.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.

(* the join states and the hand-off states found so far *)
Definition tabs : Type := (list (nat * acs) * list (nat * acs))%type.

(* Two limits of [walk]: the nodes of one straight part, and the nodes with more than one arm on one path of the plan.
   This unit's plans are below both.  Past one, [walk] gives an error or a wrong state and nothing fails here: the
   certificate that uses the result fails. *)
Definition walk_part : nat := 3000.
Definition walk_depth : nat := 100.

Section Walk.
  Variable run : acs -> plan -> cres.
  Variable rng : list kentry -> expr -> option (Z * Z).      (* the range test of [check]'s splits *)
  Variable brk2 : acs -> option (acs * acs).                 (* the two states after a [PBrk2] *)
  Variable hole : nat -> nat.                                (* the hole a hand-off leaves in the shape *)
  Variable vjoin : nat -> nat -> acs -> plan -> option acs.  (* [vjoin j lo c arms]: the join state of [PVia j] *)
  Variable more : plan -> option (plan * (plan -> plan)).    (* [rest_of] on nodes that it does not name *)

  (* What follows a node with one arm that goes on, and the node over another continuation. *)
  Definition rest_of (p : plan) : option (plan * (plan -> plan)) :=
    match p with
    | PRun l k => Some (k, PRun l)
    | PShDisj b1 n1 b2 n2 k => Some (k, PShDisj b1 n1 b2 n2)
    | PFact K k => Some (k, PFact K)
    | PJoin b off n k => Some (k, PJoin b off n)
    | PForget l k => Some (k, PForget l)
    | PDropRange b n k => Some (k, PDropRange b n)
    | PGcKeep l k => Some (k, PGcKeep l)
    | PBump m k => Some (k, PBump m)
    | PHavoc l k => Some (k, PHavoc l)
    | PHavocBig K k => Some (k, PHavocBig K)
    | PFresh r c b k => Some (k, PFresh r c b)
    | PSys y k => Some (k, PSys y)
    | PMmap a k => Some (k, PMmap a)
    | PMmapIn a k c => Some (k, fun k' => PMmapIn a k' c)
    | PMmapInH a k c => Some (k, fun k' => PMmapInH a k' c)
    | PMprotect a k => Some (k, PMprotect a)
    | PX x l k => Some (k, PX x l)
    | PExt i l k => Some (k, PExt i l)
    | PFog i z k => Some (k, PFog i z)
    | PFogNew i z k => Some (k, PFogNew i z)
    | PGhost b n k => Some (k, PGhost b n)
    | PUnvis b n k => Some (k, PUnvis b n)
    | PHavocBrk lo hi k => Some (k, PHavocBrk lo hi)
    | PIntro lo hi k => Some (k, PIntro lo hi)
    | PDiamond j l k => Some (k, PDiamond j l)
    | PRename l k => Some (k, PRename l)
    | PCompact k => Some (k, PCompact)
    | PAbstractCell b n k => Some (k, PAbstractCell b n)
    | PHavocWords l k => Some (k, PHavocWords l)
    | PRespell r e k => Some (k, PRespell r e)
    | _ => more p
    end.

  (* [p] up to its first node [rest_of] does not pass, with a hand-off in that node's place; and that node *)
  Fixpoint cut (n : nat) (p : plan) : plan * plan :=
    match n with
    | O => (p, p)
    | S n' =>
        match rest_of p with
        | Some (k, mk) => let '(q, b) := cut n' k in (mk q, b)
        | None => (PHandoff 0, p)
        end
    end.

  (* a reached state in the table: without its store log, and joined with the one stored there *)
  Definition hput (h : nat) (c : acs) (m : list (nat * acs)) : list (nat * acs) :=
    hupd h (match hlookup m h with None => set_kn c (kn c) | Some a => join_states a c end) m.

  Fixpoint walk (n : nat) (m : tabs) (c0 : acs) (p : plan) : tabs * cres :=
    match n with
    | O => (m, CErr 0 p c0)
    | S n' =>
        let '(q, b) := cut walk_part p in
        match run c0 q with
        | CErr 4 (PHandoff _) c =>
            let two (mk : shape -> shape -> shape) (c1 : acs) (k1 : plan) (c2 : acs) (k2 : plan) : tabs * cres :=
              match walk n' m c1 k1 with
              | (m1, COk s1) =>
                  match walk n' m1 c2 k2 with (m2, COk s2) => (m2, COk (mk s1 s2)) | err => err end
              | err => err
              end in
            let split (e : expr) (mid : Z) (k1 k2 : plan) (both : acs -> acs -> tabs * cres) : tabs * cres :=
              match rng (kn c) e with
              | Some (lo, hi) =>
                  if (Z.leb lo mid && Z.ltb mid hi)%bool
                  then both (set_kn c (KRange e lo mid :: kn c)) (set_kn c (KRange e (mid + 1) hi :: kn c))
                  else walk n' m c (if Z.leb hi mid then k1 else k2)
              | None => (m, CErr 3 b c)
              end in
            match b with
            | PHandoff h => ((fst m, hput h c (snd m)), COk (SHole (hole h)))
            | PSplit e mid k1 k2 => split e mid k1 k2 (fun c1 c2 => two (SCase e mid) c1 k1 c2 k2)
            | PCase2 e mid k1 k2 =>
                split e mid k1 k2 (fun c1 c2 =>
                  if kn_contra (kn c1) then walk n' m c2 k2
                  else if kn_contra (kn c2) then walk n' m c1 k1
                  else two (fun s _ => s) c1 k1 c2 k2)
            | PBrk2 k1 k2 =>
                match brk2 c with
                | Some (c1, c2) => two (fun s _ => s) c1 k1 c2 k2
                | None => (m, CErr 3 b c)
                end
            | PVia j _ lo arms k =>
                match vjoin j lo c arms with
                | Some js => walk n' (hupd j js (fst m), snd m) js k
                | None => (m, CErr 3 b c)
                end
            | _ => (m, run c b)
            end
        | r => (m, r)
        end
    end.
End Walk.
