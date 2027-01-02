(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-12: made from lib/PlanRegen.v at theorem-labs/oss-verify-proofs commit 1993f7b908b36a9ac1fcb4577d6ea3fa7fd1e147: its traversal pvia_set, which here replaces the continuation of the first PVia and keeps its join state, so that each root certificate hands off at the join. *)
From OSSVerify.Proofs.cgif.cgif_rgb_fuzzer.lib Require Import YA0c PlanRegen.
Import APG.
Fixpoint pvia_cont_set (tail : plan) (p : plan) : plan :=
match p with
| PRun stops k => PRun stops (pvia_cont_set tail k)
| PSplit e mid k1 k2 => PSplit e mid (pvia_cont_set tail k1) (pvia_cont_set tail k2)
| PCase2 e mid k1 k2 => PCase2 e mid (pvia_cont_set tail k1) (pvia_cont_set tail k2)
| PCaseDisj b1 b2 k1 k2 => PCaseDisj b1 b2 (pvia_cont_set tail k1) (pvia_cont_set tail k2)
| PShDisj b1 n1 b2 n2 k => PShDisj b1 n1 b2 n2 (pvia_cont_set tail k)
| PContra => PContra
| PFact K k => PFact K (pvia_cont_set tail k)
| PJoin b off n k => PJoin b off n (pvia_cont_set tail k)
| PForget ixs k => PForget ixs (pvia_cont_set tail k)
| PDropRange b n k => PDropRange b n (pvia_cont_set tail k)
| PGcKeep ws k => PGcKeep ws (pvia_cont_set tail k)
| PBump m k => PBump m (pvia_cont_set tail k)
| PHavoc rs k => PHavoc rs (pvia_cont_set tail k)
| PHavocBig K k => PHavocBig K (pvia_cont_set tail k)
| PFresh r logc base k => PFresh r logc base (pvia_cont_set tail k)
| PSys y k => PSys y (pvia_cont_set tail k)
| PMmap ka kb => PMmap (pvia_cont_set tail ka) (pvia_cont_set tail kb)
| PMmapIn a b c => PMmapIn (pvia_cont_set tail a) (pvia_cont_set tail b) (pvia_cont_set tail c)
| PMprotect a b => PMprotect (pvia_cont_set tail a) (pvia_cont_set tail b)
| PBrk2 a b => PBrk2 (pvia_cont_set tail a) (pvia_cont_set tail b)
| PMunmap2 a b => PMunmap2 (pvia_cont_set tail a) (pvia_cont_set tail b)
| PX x args k => PX x args (pvia_cont_set tail k)
| PExt id args k => PExt id args (pvia_cont_set tail k)
| PEmit id args k => PEmit id args (pvia_cont_set tail k)
| PExt2 id args k1 k2 => PExt2 id args (pvia_cont_set tail k1) (pvia_cont_set tail k2)
| PLoop J N inv body k => PLoop J N inv (pvia_cont_set tail body) (pvia_cont_set tail k)
| PNext => PNext
| PHandoff h => PHandoff h
| PExit => PExit
| PSpin => PSpin
| PFog i sz k => PFog i sz (pvia_cont_set tail k)
| PFogNew i sz k => PFogNew i sz (pvia_cont_set tail k)
| PGhost b n k => PGhost b n (pvia_cont_set tail k)
| PUnvis b n k => PUnvis b n (pvia_cont_set tail k)
| PHavocBrk l h k => PHavocBrk l h (pvia_cont_set tail k)
| PIntro l h k => PIntro l h (pvia_cont_set tail k)
| PDiamond joinpc rs k => PDiamond joinpc rs (pvia_cont_set tail k)
| PRename m k => PRename m (pvia_cont_set tail k)
| PCompact k => PCompact (pvia_cont_set tail k)
| PVia j js lo karms _ => PVia j js lo karms tail
| PMerge j => PMerge j
| PAbstractCell b n k => PAbstractCell b n (pvia_cont_set tail k)
| PHavocWords bs k => PHavocWords bs (pvia_cont_set tail k)
| PRespell r e k => PRespell r e (pvia_cont_set tail k)
| PMmapInH a b c => PMmapInH (pvia_cont_set tail a) (pvia_cont_set tail b) (pvia_cont_set tail c)
| PMmapIn2 a b => PMmapIn2 (pvia_cont_set tail a) (pvia_cont_set tail b)
end.
