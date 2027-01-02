(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: for LPS 727298f3, the recorded hand-off state HS0 is gone: the hand-off and join states are computed in the build, once per CONFIG_RSEQ layout, by PlanRegen.collect_hj over the start-up check, the plan's fresh variables are renumbered where it is checked (vsh_su), and its stack window is 6144513 bytes, was 8388608. *)
(* Modified by Theorem Labs, 2026-12: the fuels, the instruction table, the variable map, the plan and the weakening, cut from lib/Asan/StartupHSBoth.v at theorem-labs/oss-verify-proofs commit 1993f7b908b36a9ac1fcb4577d6ea3fa7fd1e147; [walk_su] and [regen_su] are new. *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.skcms.iccprofile_info.lib.Asan Require Import AxSymExec3 AsanPlanCore AsanPlan AsanPlanFO AsanInit
  BothAsanPlanImages StartHooksBoth StartupPlanBoth PlanRegen PlanWalk.
Import ListNotations. Import AX2. Import APC. Import AP.
Open Scope Z_scope.

Definition KC0 : nat := 0.
Definition BFUEL : nat := 400000.
Definition FUEL : nat := 3000.
Definition IT0 : itab := mk_itab_ranges ASEGS startup_plan_ranges.

(** The start-up plan's fresh variables, renumbered where the plan is checked.  The launch has
    three more slots ([AsanInit.V_VDSO], [V_MSS], [V_GID]: the first fresh variable is [NX_HW] = 13,
    not 10) and reads more of the auxv, so the run allocates its fresh variables at other numbers
    than the run the recorded plan was written against.  The map is read from builds that
    stop the plan where it names a variable:
    below 10 unchanged, 10..333
    shifted by 4, 334 and above by 5.  A wrong map can only make the certificate below red. *)
Definition vsh_su (v : nat) : nat := if Nat.ltb v 10 then v else if Nat.ltb v 334 then (v + 4)%nat else (v + 5)%nat.

(** The plan at layout [r] with [w] in front of its hand-off ([pre_ho]), its join state read from
    [J], or the recorded one renumbered as the collector's seed. *)
Definition startup_plan_w (w : plan -> plan) (J : nat -> option acs) : plan :=
  pre_ho w (psh vsh_su (startup_plan_of (match J 1%nat with Some js => js | None => ash vsh_su startup_js1 end))).
Definition chk_su (r : Z) (H : nat -> option acs) (lc : option loopctx) (cs : acs) (p : plan) : cres :=
  APF.check ASEGS IT0 (INFO_BOTH_at r) NX0 AsanInit.LIMIT (XNS r) XE0 XB0 H KC0 BFUEL FUEL lc cs p.

(** One run of the plan by that check, with a [PVia]'s arms checked more than once: its join states, its hand-off states
    and its shape.  A join state is collected from the arms alone, from a state no arm entails ([seal]); [walk] never
    reads the join state the plan holds. *)
Definition via_su (r : Z) (j lo : nat) (cs : acs) (arms : plan) : option acs :=
  hlookup (snd (collect_hj 40 (fun H J =>
    chk_su r H (Some (JC j (match J j with Some a => a | None => seal cs end) SNil (nxt cs) lo)) cs arms) [] [] [])) j.
(** The arms again, against the join state: an arm that splits has a shape of its own, with [s] at each join. *)
Definition arms_su (r : Z) (j lo : nat) (js : acs) (s : shape) (cs : acs) (arms : plan) : cres :=
  chk_su r (fun _ => None) (Some (JC j js s (nxt cs) lo)) cs arms.
Definition walk_su (r : Z) : tabs * cres :=
  walk (chk_su r (fun _ => None) None) erange (node_brku (INFO_BOTH_at r) AsanInit.LIMIT) (fun h => h) (via_su r) (arms_su r)
    (fun p => match p with
       | PBrk2 a k => Some (k, PBrk2 a)
       | PDisjDia b1 b2 o joinpc rs k => Some (k, PDisjDia b1 b2 o joinpc rs)
       | PWordFresh b n k => Some (k, PWordFresh b n)
       | _ => None
       end)
    walk_depth ([], []) (init_acs_hw (INFO_BOTH_at r)) (startup_plan_w (fun k => k) (fun _ => None)).

(** What the start-up hands off, made blob-free.  At LPS 727298f3 the launch's sixteen AT_RANDOM
    bytes are a known blob ([AsanInit]'s [KBlob] at [e_atrandom]), so the run hands off that
    block and the canary it copies from it as blob bytes: byte 0 at 6269360 and bytes 2..7 at
    6269362; the main forest is checked against
    a blob-free hand-off state ([acs_noblob]).  The recorded hand-off state held the canary as
    one 8-byte word whose value was the start-up variable the thread's copy at 6138208 also held.
    Before the hand-off the plan therefore
    - gives the canary an 8-byte word with a fresh value ([PWordFresh]) and removes the two blob
      pieces ([PWordFresh] then [PHavocWords] on a piece's address renames the first word there
      and drops the later ones; [PForget [0]] drops the renamed copy just put in front), the
      word itself getting a fresh value in that step;
    - drops the thread's copy ([PDropRange]) and renames the word's variable to the variable that
      copy held ([PRename]), so the canary is again one start-up variable and the hand-off
      counter, which numbers the main plans' variables, is what the run without the weakening
      leaves;
    - drops the AT_RANDOM block ([PDropRange]).
    The run without the weakening ([walk_su]) supplies the copy's variable and the counter.  The run
    then checks the weakened state, so the weakening only forgets. *)
Definition tls_var (a : acs) : nat :=
  match find (fun K => match K with KWord (SA (ELit 0) k) 8%nat (EVar _) => Z.eqb k 6138208 | _ => false end) (kn a) with
  | Some (KWord _ _ (EVar u)) => u
  | _ => 0%nat
  end.
Definition su_weaken_by (r : Z) (n u : nat) (k : plan) : plan :=
  PWordFresh (ELit 6269360) 8 (PWordFresh (ELit 6269362) 6 (PHavocWords [ELit 6269362] (PForget [0%nat]
    (PHavocWords [ELit 6269360] (PDropRange (ELit 6138208) (ELit 8)
      (PRename [((n + 3)%nat, u)] (PDropRange (e_atrandom (INFO_BOTH_at r)) (ELit 16) k))))))).

(** What [StartupHSBoth] stores at layout [r]: the join states and the weakened hand-off state, the counter and the copy's
    variable that the weakening names, and the shape.  The hand-off state is the one [walk_su] reached, taken through
    the weakening alone. *)
Definition regen_su (r : Z) : tabs * (nat * nat) * cres :=
  let '(m, s) := walk_su r in
  match hlookup (snd m) 0%nat with
  | Some a =>
      let n := nxt a in
      let u := tls_var a in
      match chk_su r (fun _ => None) None a (su_weaken_by r n u (PHandoff 0)) with
      | CErr 4 (PHandoff _) c => (fst m, [(0%nat, set_kn c (kn c))], (n, u), s)
      | e => (m, (n, u), e)
      end
  | None => (m, (0, 0)%nat, s)
  end.
