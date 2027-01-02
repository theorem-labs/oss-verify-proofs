(* SPDX-License-Identifier: MIT *)
(* Copied from libreac/fuzz_boxreg's proofs/lib/Reusable/PlanRegen.v (itself copied from cgif/cgif_file_fuzzer's proofs/lib/PlanRegen.v), with its module paths changed. *)
(* Made from Reusable/PlanRegen.v for the ASan run at the 16 GiB limit (lib/BudgetWit/AW): the checker it walks is the twin YA0c_w. *)
(* What the recorded start-up plan needs before the checker of the 16 GiB library can run it, at
   LPS 727298f3 (the method of jsoncons/fuzz_bigint's PlanRegenK.v).

   WHY: the 727298f3 launch has a longer auxv (27 or 29 pairs by the run's CONFIG_RSEQ
   flag), AT_RANDOM below the strings, and two more launch variables ([V_G], [V_GID]), so
   the plan's variables, and the one state it joins two arms at, are spelled differently from
   those recorded against the released model.  The states of the new run are computed once for
   both libraries, in A/AB01r0.v and A/AB01r1.v with Reusable/PlanRegen.v.

   1. [hlookup]: the state at a hand-off, from a list of the run's hand-off states.

   2. [pvia_set]: a plan's [PVia] join state and its fresh-variable floor, replaced where
   the plan is checked, so the recorded plan is not rewritten by hand.

   A plan made this way is a definition, not an assumption: the certificate is about the plan
   that these functions give, so a wrong change can only make a certificate red. *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Common.Reusable Require Import YK0c YK09 YA01.
From OSSVerify.Common.BudgetWit.AW Require Import YA0c_w.
Import ListNotations. Import AX2. Import APG.
Open Scope Z_scope.

Definition hlookup (m : list (nat * acs)) (h : nat) : option acs :=
match find (fun q => Nat.eqb (fst q) h) m with Some q => Some (snd q) | None => None end.

(* 3. [psh f]: a plan's variable renumbering, as a total function applied where the plan is
   checked, so a recorded plan is not rewritten by hand.  The map is read off the new run (a
   probe that stops the run where the plan names a variable and prints the state), never
   chosen.  WHICH plan fields are variables: the classification of fuzz_bigint's
   [PlanRegenK.v], read from the checker's arms -- PBump
   m, PLoop J, PRename m (both sides), PVia lo; every embedded expr and kentry.  Every other
   nat field stays (registers, list indices, ids, counts).  The embedded states of PLoop and
   PVia are not shifted.  Soundness does not rest on this classification: the certificate
   re-checks the shifted plan, so a wrong map can only make it red. *)
Section Shift.
Variable f : nat -> nat.
Fixpoint esh (e : expr) : expr :=
match e with
| ELit _ => e
| EVar v => EVar (f v)
| EAlu op a b => EAlu op (esh a) (esh b)
| EAluw op a b => EAluw op (esh a) (esh b)
| EMd op a b => EMd op (esh a) (esh b)
| EMdw op a b => EMdw op (esh a) (esh b)
| EExt sx lo n a => EExt sx lo n (esh a)
| EBlob _ _ _ _ => e
end.
Definition sash (a : saddr) : saddr := SA (esh (a_base a)) (a_off a).
Definition ksh (K : kentry) : kentry :=
match K with
| KWord a w v => KWord (sash a) w (esh v)
| KZero a n => KZero (sash a) (esh n)
| KBlob a n k => KBlob (sash a) (esh n) k
| KImg _ _ => K
| KAlign x m => KAlign (esh x) m
| KRange x lo hi => KRange (esh x) lo hi
| KWr a n => KWr (sash a) (esh n)
| KDisj a1 n1 a2 n2 => KDisj (sash a1) (esh n1) (sash a2) (esh n2)
| KFill a n c => KFill (sash a) (esh n) c
| KUnk a n => KUnk (sash a) (esh n)
end.
Definition pesh (p : expr * expr) : expr * expr := (esh (fst p), esh (snd p)).
Fixpoint psh (p : plan) : plan :=
match p with
| PRun stops k => PRun stops (psh k)
| PSplit e mid k1 k2 => PSplit (esh e) mid (psh k1) (psh k2)
| PCase2 e mid k1 k2 => PCase2 (esh e) mid (psh k1) (psh k2)
| PCaseDisj b1 b2 k1 k2 => PCaseDisj (esh b1) (esh b2) (psh k1) (psh k2)
| PShDisj b1 n1 b2 n2 k => PShDisj (esh b1) (esh n1) (esh b2) (esh n2) (psh k)
| PContra => PContra
| PFact K k => PFact (ksh K) (psh k)
| PJoin b off n k => PJoin (esh b) off n (psh k)
| PForget ixs k => PForget ixs (psh k)
| PDropRange b n k => PDropRange (esh b) (esh n) (psh k)
| PGcKeep ws k => PGcKeep (map pesh ws) (psh k)
| PBump m k => PBump (f m) (psh k)
| PHavoc rs k => PHavoc rs (psh k)
| PHavocBig K k => PHavocBig K (psh k)
| PFresh r logc base k => PFresh r logc (option_map esh base) (psh k)
| PSys y k => PSys y (psh k)
| PMmap ka kb => PMmap (psh ka) (psh kb)
| PMmapIn a b c => PMmapIn (psh a) (psh b) (psh c)
| PMprotect a b => PMprotect (psh a) (psh b)
| PBrk2 a b => PBrk2 (psh a) (psh b)
| PX x args k => PX x (map esh args) (psh k)
| PExt id args k => PExt id (map esh args) (psh k)
| PEmit id args k => PEmit id (map esh args) (psh k)
| PExt2 id args k1 k2 => PExt2 id (map esh args) (psh k1) (psh k2)
| PLoop J N inv body k => PLoop (f J) (esh N) inv (psh body) (psh k)
| PNext => PNext
| PHandoff h => PHandoff h
| PExit => PExit
| PSpin => PSpin
| PFog i sz k => PFog i sz (psh k)
| PFogNew i sz k => PFogNew i sz (psh k)
| PGhost b n k => PGhost (esh b) (esh n) (psh k)
| PUnvis b n k => PUnvis (esh b) (esh n) (psh k)
| PHavocBrk lo hi k => PHavocBrk lo hi (psh k)
| PIntro lo hi k => PIntro lo hi (psh k)
| PDiamond joinpc rs k => PDiamond joinpc rs (psh k)
| PRename m k => PRename (map (fun q => (f (fst q), f (snd q))) m) (psh k)
| PCompact k => PCompact (psh k)
| PVia j js lo karms k => PVia j js (f lo) (psh karms) (psh k)
| PMerge j => PMerge j
| PAbstractCell b n k => PAbstractCell (esh b) n (psh k)
| PHavocWords bs k => PHavocWords (map esh bs) (psh k)
| PRespell r e k => PRespell r (esh e) (psh k)
| PMmapInH a b c => PMmapInH (psh a) (psh b) (psh c)
| PMmapIn2 a b => PMmapIn2 (psh a) (psh b)
end.
End Shift.

Fixpoint pvia_set (js : acs) (lo : nat) (p : plan) : plan :=
match p with
| PRun stops k => PRun stops (pvia_set js lo k)
| PSplit e mid k1 k2 => PSplit e mid (pvia_set js lo k1) (pvia_set js lo k2)
| PCase2 e mid k1 k2 => PCase2 e mid (pvia_set js lo k1) (pvia_set js lo k2)
| PCaseDisj b1 b2 k1 k2 => PCaseDisj b1 b2 (pvia_set js lo k1) (pvia_set js lo k2)
| PShDisj b1 n1 b2 n2 k => PShDisj b1 n1 b2 n2 (pvia_set js lo k)
| PContra => PContra
| PFact K k => PFact K (pvia_set js lo k)
| PJoin b off n k => PJoin b off n (pvia_set js lo k)
| PForget ixs k => PForget ixs (pvia_set js lo k)
| PDropRange b n k => PDropRange b n (pvia_set js lo k)
| PGcKeep ws k => PGcKeep ws (pvia_set js lo k)
| PBump m k => PBump m (pvia_set js lo k)
| PHavoc rs k => PHavoc rs (pvia_set js lo k)
| PHavocBig K k => PHavocBig K (pvia_set js lo k)
| PFresh r logc base k => PFresh r logc base (pvia_set js lo k)
| PSys y k => PSys y (pvia_set js lo k)
| PMmap ka kb => PMmap (pvia_set js lo ka) (pvia_set js lo kb)
| PMmapIn a b c => PMmapIn (pvia_set js lo a) (pvia_set js lo b) (pvia_set js lo c)
| PMprotect a b => PMprotect (pvia_set js lo a) (pvia_set js lo b)
| PBrk2 a b => PBrk2 (pvia_set js lo a) (pvia_set js lo b)
| PX x args k => PX x args (pvia_set js lo k)
| PExt id args k => PExt id args (pvia_set js lo k)
| PEmit id args k => PEmit id args (pvia_set js lo k)
| PExt2 id args k1 k2 => PExt2 id args (pvia_set js lo k1) (pvia_set js lo k2)
| PLoop J N inv body k => PLoop J N inv (pvia_set js lo body) (pvia_set js lo k)
| PNext => PNext
| PHandoff h => PHandoff h
| PExit => PExit
| PSpin => PSpin
| PFog i sz k => PFog i sz (pvia_set js lo k)
| PFogNew i sz k => PFogNew i sz (pvia_set js lo k)
| PGhost b n k => PGhost b n (pvia_set js lo k)
| PUnvis b n k => PUnvis b n (pvia_set js lo k)
| PHavocBrk l h k => PHavocBrk l h (pvia_set js lo k)
| PIntro l h k => PIntro l h (pvia_set js lo k)
| PDiamond joinpc rs k => PDiamond joinpc rs (pvia_set js lo k)
| PRename m k => PRename m (pvia_set js lo k)
| PCompact k => PCompact (pvia_set js lo k)
| PVia j _ _ karms k => PVia j js lo (pvia_set js lo karms) (pvia_set js lo k)
| PMerge j => PMerge j
| PAbstractCell b n k => PAbstractCell b n (pvia_set js lo k)
| PHavocWords bs k => PHavocWords bs (pvia_set js lo k)
| PRespell r e k => PRespell r e (pvia_set js lo k)
| PMmapInH a b c => PMmapInH (pvia_set js lo a) (pvia_set js lo b) (pvia_set js lo c)
| PMmapIn2 a b => PMmapIn2 (pvia_set js lo a) (pvia_set js lo b)
end.
