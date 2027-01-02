(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: written or adapted for zlib/example_large_fuzzer. *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import AxSymExec3 AsanPlanCore AsanPlan.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.

Section Renum.
Variable base k : nat.
Definition rv (n : nat) : nat := if Nat.ltb n base then n else (n + k)%nat.
Fixpoint re (e : expr) : expr :=
  match e with
  | ELit z => ELit z | EVar n => EVar (rv n)
  | EAlu op a b => EAlu op (re a) (re b) | EAluw op a b => EAluw op (re a) (re b)
  | EMd op a b => EMd op (re a) (re b) | EMdw op a b => EMdw op (re a) (re b)
  | EExt sx lo n e => EExt sx lo n (re e) | EBlob sx kk i n => EBlob sx kk i n
  end.
Definition rsa (a : saddr) : saddr := SA (re (a_base a)) (a_off a).
Definition rk (K : kentry) : kentry :=
  match K with
  | KWord a w v => KWord (rsa a) w (re v) | KZero a n => KZero (rsa a) (re n) | KBlob a n kk => KBlob (rsa a) (re n) kk
  | KImg lo hi => KImg lo hi | KAlign e m => KAlign (re e) m | KRange e lo hi => KRange (re e) lo hi
  | KWr a n => KWr (rsa a) (re n) | KDisj a1 n1 a2 n2 => KDisj (rsa a1) (re n1) (rsa a2) (re n2)
  | KFill a n c => KFill (rsa a) (re n) c | KUnk a n => KUnk (rsa a) (re n)
  end.
Definition rse (s : sentry) : sentry := SE (rsa (e_addr s)) (e_width s) (re (e_val s)).
Definition rss (ss : sym_state) : sym_state :=
  SSR (s_pc ss) (map re (s_regs ss)) (map rse (s_log ss)) (map rk (s_know ss)) (rv (s_next ss)) (option_map rsa (s_resv ss)).
Definition ram (m : amap) : amap := AM (re (am_base m)) (re (am_len m)) (am_kind m).
Definition rfd (f : afd) : afd := match f with FdStd => FdStd | FdFile kk len off => FdFile kk (re len) (re off) | FdDir => FdDir end.
Definition rpair (p : expr * expr) : expr * expr := (re (fst p), re (snd p)).
Definition racs (cs : acs) : acs :=
  ACS (rss (a_ss cs)) (map ram (a_maps cs)) (a_totsz cs) (a_ylo cs) (a_eager cs) (map rpair (a_vis cs)) (map rpair (a_ghost cs))
      (a_abytes cs) (re (a_brk cs)) (rfd (a_fd cs)) (a_tidset cs).
Fixpoint rshape (s : shape) : shape :=
  match s with
  | SNil => SNil | SExit c => SExit c | SEmitP fd ps s' => SEmitP fd ps (rshape s') | SAlt2 a b => SAlt2 (rshape a) (rshape b)
  | SCase e m a b => SCase (re e) m (rshape a) (rshape b) | SHole h => SHole h | SNext => SNext
  end.
Fixpoint rplan (p : plan) : plan :=
  match p with
  | PRun st k0 => PRun st (rplan k0)
  | PSplit e m k1 k2 => PSplit (re e) m (rplan k1) (rplan k2)
  | PCase2 e m k1 k2 => PCase2 (re e) m (rplan k1) (rplan k2)
  | PCaseDisj b1 b2 k1 k2 => PCaseDisj (re b1) (re b2) (rplan k1) (rplan k2)
  | PShDisj b1 n1 b2 n2 k0 => PShDisj (re b1) (re n1) (re b2) (re n2) (rplan k0)
  | PContra => PContra
  | PFact K k0 => PFact (rk K) (rplan k0)
  | PJoin b off n k0 => PJoin (re b) off n (rplan k0)
  | PForget ixs k0 => PForget ixs (rplan k0)
  | PDropRange b n k0 => PDropRange (re b) (re n) (rplan k0)
  | PGcKeep ws k0 => PGcKeep (map rpair ws) (rplan k0)
  | PBump m k0 => PBump (rv m) (rplan k0)
  | PHavoc rs k0 => PHavoc rs (rplan k0)
  | PHavocBig K k0 => PHavocBig K (rplan k0)
  | PFresh r logc b0 k0 => PFresh r logc (option_map re b0) (rplan k0)
  | PSys y k0 => PSys y (rplan k0)
  | PMmap a b => PMmap (rplan a) (rplan b)
  | PMmapIn a b c => PMmapIn (rplan a) (rplan b) (rplan c)
  | PMprotect a b => PMprotect (rplan a) (rplan b)
  | PBrk2 a b => PBrk2 (rplan a) (rplan b)
  | PX x args k0 => PX x (map re args) (rplan k0)
  | PExt id args k0 => PExt id (map re args) (rplan k0)
  | PEmit id args k0 => PEmit id (map re args) (rplan k0)
  | PExt2 id args k1 k2 => PExt2 id (map re args) (rplan k1) (rplan k2)
  | PLoop J N inv body k0 => PLoop (rv J) (re N) (racs inv) (rplan body) (rplan k0)
  | PNext => PNext | PHandoff h => PHandoff h | PExit => PExit | PSpin => PSpin
  | PFog i sz k0 => PFog i sz (rplan k0)
  | PFogNew i sz k0 => PFogNew i sz (rplan k0)
  | PGhost b n k0 => PGhost (re b) (re n) (rplan k0)
  | PUnvis b n k0 => PUnvis (re b) (re n) (rplan k0)
  | PHavocBrk lo hi k0 => PHavocBrk lo hi (rplan k0)
  | PIntro lo hi k0 => PIntro lo hi (rplan k0)
  | PDiamond jpc rs k0 => PDiamond jpc rs (rplan k0)
  | PRename m k0 => PRename (map (fun q => (rv (fst q), rv (snd q))) m) (rplan k0)
  | PCompact k0 => PCompact (rplan k0)
  | PVia j js lo karms k0 => PVia j (racs js) (rv lo) (rplan karms) (rplan k0)
  | PMerge j => PMerge j
  | PAbstractCell b n k0 => PAbstractCell (re b) n (rplan k0)
  | PHavocWords bs k0 => PHavocWords (map re bs) (rplan k0)
  | PRespell r e k0 => PRespell r (re e) (rplan k0)
  | PMmapInH a b c => PMmapInH (rplan a) (rplan b) (rplan c)
  | PHavocCell b n k0 => PHavocCell (re b) n (rplan k0)
  | PBrk2S a b => PBrk2S (rplan a) (rplan b)
  | PCaseDisjJ b1 b2 jpc rs k0 => PCaseDisjJ (re b1) (re b2) jpc rs (rplan k0)
  | PFreshAnd r k0 => PFreshAnd r (rplan k0)
  | PVisSlice b n k0 => PVisSlice (re b) (re n) (rplan k0)
  | PKWrJoin b1 o1 n1 b2 o2 n2 k0 => PKWrJoin (re b1) o1 (re n1) (re b2) o2 (re n2) (rplan k0)
  | PIntroW w fs k0 => PIntroW w (map rk fs) (rplan k0)
  end.
End Renum.

(* a plan with its join states replaced: PVia j takes JS j when JS has one; every other node is kept *)
Fixpoint rejoin (JS : nat -> option acs) (p : plan) : plan :=
  match p with
  | PRun st k0 => PRun st (rejoin JS k0)
  | PSplit e m k1 k2 => PSplit e m (rejoin JS k1) (rejoin JS k2)
  | PCase2 e m k1 k2 => PCase2 e m (rejoin JS k1) (rejoin JS k2)
  | PCaseDisj b1 b2 k1 k2 => PCaseDisj b1 b2 (rejoin JS k1) (rejoin JS k2)
  | PShDisj b1 n1 b2 n2 k0 => PShDisj b1 n1 b2 n2 (rejoin JS k0)
  | PContra => PContra
  | PFact K k0 => PFact K (rejoin JS k0)
  | PJoin b off n k0 => PJoin b off n (rejoin JS k0)
  | PForget ixs k0 => PForget ixs (rejoin JS k0)
  | PDropRange b n k0 => PDropRange b n (rejoin JS k0)
  | PGcKeep ws k0 => PGcKeep ws (rejoin JS k0)
  | PBump m k0 => PBump m (rejoin JS k0)
  | PHavoc rs k0 => PHavoc rs (rejoin JS k0)
  | PHavocBig K k0 => PHavocBig K (rejoin JS k0)
  | PFresh r logc b0 k0 => PFresh r logc b0 (rejoin JS k0)
  | PSys y k0 => PSys y (rejoin JS k0)
  | PMmap a b => PMmap (rejoin JS a) (rejoin JS b)
  | PMmapIn a b c => PMmapIn (rejoin JS a) (rejoin JS b) (rejoin JS c)
  | PMprotect a b => PMprotect (rejoin JS a) (rejoin JS b)
  | PBrk2 a b => PBrk2 (rejoin JS a) (rejoin JS b)
  | PX x args k0 => PX x args (rejoin JS k0)
  | PExt id args k0 => PExt id args (rejoin JS k0)
  | PEmit id args k0 => PEmit id args (rejoin JS k0)
  | PExt2 id args k1 k2 => PExt2 id args (rejoin JS k1) (rejoin JS k2)
  | PLoop J N inv body k0 => PLoop J N inv (rejoin JS body) (rejoin JS k0)
  | PNext => PNext | PHandoff h => PHandoff h | PExit => PExit | PSpin => PSpin
  | PFog i sz k0 => PFog i sz (rejoin JS k0)
  | PFogNew i sz k0 => PFogNew i sz (rejoin JS k0)
  | PGhost b n k0 => PGhost b n (rejoin JS k0)
  | PUnvis b n k0 => PUnvis b n (rejoin JS k0)
  | PHavocBrk lo hi k0 => PHavocBrk lo hi (rejoin JS k0)
  | PIntro lo hi k0 => PIntro lo hi (rejoin JS k0)
  | PDiamond jpc rs k0 => PDiamond jpc rs (rejoin JS k0)
  | PRename m k0 => PRename m (rejoin JS k0)
  | PCompact k0 => PCompact (rejoin JS k0)
  | PVia j js lo karms k0 =>
      PVia j (match JS j with Some x => x | None => js end) lo (rejoin JS karms) (rejoin JS k0)
  | PMerge j => PMerge j
  | PAbstractCell b n k0 => PAbstractCell b n (rejoin JS k0)
  | PHavocWords bs k0 => PHavocWords bs (rejoin JS k0)
  | PRespell r e k0 => PRespell r e (rejoin JS k0)
  | PMmapInH a b c => PMmapInH (rejoin JS a) (rejoin JS b) (rejoin JS c)
  | PHavocCell b n k0 => PHavocCell b n (rejoin JS k0)
  | PBrk2S a b => PBrk2S (rejoin JS a) (rejoin JS b)
  | PCaseDisjJ b1 b2 jpc rs k0 => PCaseDisjJ b1 b2 jpc rs (rejoin JS k0)
  | PFreshAnd r k0 => PFreshAnd r (rejoin JS k0)
  | PVisSlice b n k0 => PVisSlice b n (rejoin JS k0)
  | PKWrJoin b1 o1 n1 b2 o2 n2 k0 => PKWrJoin b1 o1 n1 b2 o2 n2 (rejoin JS k0)
  | PIntroW w fs k0 => PIntroW w fs (rejoin JS k0)
  end.

(* one source start-up plan / shape / state / variable bound of these rows at 727298f3; JS = the 727 join states *)
Definition plan727 (JS : nat -> option acs) (p : plan) : plan := rejoin JS (rplan 10 4 p).
Definition shape727 (s : shape) : shape := rshape 10 4 s.
Definition acs727 (cs : acs) : acs := racs 10 4 cs.
Definition nx727 (n : nat) : nat := rv 10 4 n.
(* the choice between the two rseq values' states (r = the rseq flag as 0 / 1) *)
Definition rsel (r : Z) (a0 a1 : acs) : acs := if Z.eqb r 1 then a1 else a0.
