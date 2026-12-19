(* Untrusted, computation only: the join state of two symbolic states at the same pc, by anti-unification.
   - registers / FP registers: equal values are kept; a pair that differs becomes a fresh atom x, with s1(x), s2(x)
     the two values and, when both have a range (sv_range), the fact "x in the hull of the two ranges";
   - memory: the regions must have the same skeleton.  Chunks are cut at the union of both sides' chunk boundaries;
     a piece both sides describe the same way (zero, image, same input bytes, an equal word) is kept, a word on one
     side against a different word or a zero on the other becomes a fresh atom, anything else is dropped (forgotten);
     adjacent kept pieces from the same chunks are merged again;
   - facts: atoms both sides know (hull of the ranges, same alignment), conditions and aliases both sides list.
   The result is checked with JoinCov.ss_covers3 against both sides (the check drive3_ok makes at each goto), so a
   wrong join is rejected here, not trusted.  au_many joins a list of states, composing the renamings. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YP0m YP0e YP09 YP0l.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import LoopCov JoinCov.
Import ListNotations.
Open Scope Z_scope.

Definition bceq (c d : branch_cond) : bool :=
match c, d with
| BC_EQ, BC_EQ | BC_NE, BC_NE | BC_LT, BC_LT | BC_GE, BC_GE | BC_LTU, BC_LTU | BC_GEU, BC_GEU => true
| _, _ => false
end.
Definition aceq (c d : acond) : bool := bceq (ac_c c) (ac_c d) && sv_eqb (ac_a c) (ac_a d) && sv_eqb (ac_b c) (ac_b d).

(* fresh-atom state: next atom, bindings (x, value on side 1, value on side 2) *)
Record aus := AUS { au_next : nat; au_binds : list (nat * sv * sv) }.
Definition au_sv (st : aus) (v1 v2 : sv) : sv * aus :=
if sv_eqv v1 v2 then (v1, st) else (SOff (au_next st) 0, AUS (S (au_next st)) ((au_next st, v1, v2) :: au_binds st)).
Fixpoint au_list (st : aus) (l1 l2 : list sv) : list sv * aus :=
match l1, l2 with
| a :: t1, b :: t2 => let '(v, st1) := au_sv st a b in let '(t, st2) := au_list st1 t1 t2 in (v :: t, st2)
| _, _ => ([], st)
end.

(* memory *)
Definition cv_eqb (a b : cval) : bool :=
match a, b with
| CVal w v, CVal w' v' => N.eqb w w' && sv_eqb v v'
| CZero l, CZero l' | CImg l, CImg l' => Z.eqb l l'
| CData d i l, CData d' i' l' => Nat.eqb d d' && Z.eqb i i' && Z.eqb l l'
| _, _ => false
end.
Fixpoint chunks_eqb (a b : list chunk) : bool :=
match a, b with
| [], [] => true
| c :: t, c' :: t' => Z.eqb (c_off c) (c_off c') && cv_eqb (c_val c) (c_val c') && chunks_eqb t t'
| _, _ => false
end.
Definition shape_eqb (r r' : region) : bool :=
obase_eqb (r_base r) (r_base r') && Z.eqb (r_lo r) (r_lo r') && Z.eqb (r_hi r) (r_hi r')
&& Z.eqb (r_wlo r) (r_wlo r') && Z.eqb (r_whi r) (r_whi r').

Inductive piece := PZ | PI | PD (d : nat) (s : Z) | PV (w : N) (v : sv) | PN.
Definition piece_of (c : chunk) (a b : Z) : piece :=
match c_val c with
| CZero _ => PZ
| CImg _ => PI
| CData d s _ => PD d (s + (a - c_off c))
| CVal w v => if (a =? c_off c) && (b =? c_off c + Z.of_N w) then PV w v else if sv_eqv v (SLit 0) then PZ else PN
end.
Fixpoint find_in (cs : list chunk) (i : nat) (a b : Z) : option (nat * chunk) :=
match cs with
| [] => None
| c :: t => if (c_off c <=? a) && (b <=? c_off c + c_len c) then Some (i, c) else find_in t (S i) a b
end.
Fixpoint zins (x : Z) (l : list Z) : list Z :=
match l with [] => [x] | y :: t => if x =? y then l else if x <? y then x :: l else y :: zins x t end.
Definition bounds (cs : list chunk) : list Z := fold_left (fun acc c => zins (c_off c) (zins (c_off c + c_len c) acc)) cs [].

(* a kept piece with the chunk indices it came from (for re-merging) *)
Definition jpiece := (chunk * nat * nat)%type.
Definition au_piece (st : aus) (p1 p2 : piece) (a b : Z) : option cval * aus :=
match p1, p2 with
| PZ, PZ => (Some (CZero (b - a)), st)
| PI, PI => (Some (CImg (b - a)), st)
| PD d s, PD d' s' => if Nat.eqb d d' && (s =? s') then (Some (CData d s (b - a)), st) else (None, st)
| PV w v, PV w' v' => if N.eqb w w' then let '(x, st') := au_sv st v v' in (Some (CVal w x), st') else (None, st)
| PV w v, PZ => let '(x, st') := au_sv st v (SLit 0) in (Some (CVal w x), st')
| PZ, PV w v => let '(x, st') := au_sv st (SLit 0) v in (Some (CVal w x), st')
| _, _ => (None, st)
end.
Definition mergeable (x y : cval) : option cval :=
match x, y with
| CZero l, CZero l' => Some (CZero (l + l'))
| CImg l, CImg l' => Some (CImg (l + l'))
| CData d s l, CData d' _ l' => if Nat.eqb d d' then Some (CData d s (l + l')) else None
| _, _ => None
end.
Fixpoint au_pieces (st : aus) (cs1 cs2 : list chunk) (bs : list Z) (acc : list jpiece) : list jpiece * aus :=
match bs with
| a :: ((b :: _) as t) =>
  match find_in cs1 0 a b, find_in cs2 0 a b with
  | Some (i1, c1), Some (i2, c2) =>
    let '(o, st') := au_piece st (piece_of c1 a b) (piece_of c2 a b) a b in
    match o with
    | Some cv =>
      let acc' := match acc with
        | (pc, j1, j2) :: rest =>
          if Nat.eqb j1 i1 && Nat.eqb j2 i2 && (c_off pc + c_len pc =? a) then
            match mergeable (c_val pc) cv with
            | Some m => (mkChunk (c_off pc) m, j1, j2) :: rest
            | None => (mkChunk a cv, i1, i2) :: acc
            end
          else (mkChunk a cv, i1, i2) :: acc
        | [] => [(mkChunk a cv, i1, i2)]
        end in
      au_pieces st' cs1 cs2 t acc'
    | None => au_pieces st' cs1 cs2 t acc
    end
  | _, _ => au_pieces st cs1 cs2 t acc
  end
| _ => (acc, st)
end.
Definition au_region (st : aus) (r1 r2 : region) : option (region * aus) :=
if negb (shape_eqb r1 r2) then None else
if chunks_eqb (r_chunks r1) (r_chunks r2) then Some (r1, st) else
let bs := bounds (r_chunks r1 ++ r_chunks r2) in
let '(ps, st') := au_pieces st (r_chunks r1) (r_chunks r2) bs [] in
Some (mkRegion (r_base r1) (r_lo r1) (r_hi r1) (r_wlo r1) (r_whi r1) (rev (map (fun p => fst (fst p)) ps)), st').
Fixpoint au_mem (st : aus) (m1 m2 : smem) : option (smem * aus) :=
match m1, m2 with
| [], [] => Some ([], st)
| r1 :: t1, r2 :: t2 =>
  match au_region st r1 r2 with
  | Some (r, st1) => match au_mem st1 t1 t2 with Some (t, st2) => Some (r :: t, st2) | None => None end
  | None => None
  end
| _, _ => None
end.

(* facts *)
Fixpoint nodup_atoms (l : list (nat * afact)) (seen : list nat) : list (nat * afact) :=
match l with
| [] => []
| (n, f) :: t => if existsb (Nat.eqb n) seen then nodup_atoms t seen else (n, f) :: nodup_atoms t (n :: seen)
end.
Definition au_atoms (G1 G2 : facts) : list (nat * afact) :=
flat_map (fun nf => let '(n, f1) := nf in
  match atom_lookup (f_atoms G2) n with
  | Some f2 => if af_al2 f1 =? af_al2 f2
               then [(n, mkAF (Z.min (af_lo f1) (af_lo f2)) (Z.max (af_hi f1) (af_hi f2)) (af_al2 f1))] else []
  | None => []
  end) (nodup_atoms (f_atoms G1) []).
Definition fresh_facts (G1 G2 : facts) (bs : list (nat * sv * sv)) : list (nat * afact) :=
flat_map (fun b => let '(x, v1, v2) := b in
  match sv_range G1 v1, sv_range G2 v2 with
  | Some (l1, h1), Some (l2, h2) => [(x, mkAF (Z.min l1 l2) (Z.max h1 h2) 0)]
  | _, _ => []
  end) bs.

Definition au_state (next : nat) (L1 L2 : sstate) : option (sstate * ren * ren * nat) :=
if negb (ss_pc L1 =? ss_pc L2) then None else
let rv := match ss_resv L1, ss_resv L2 with
          | None, None => Some None
          | Some a, Some b => if sv_eqv a b then Some (Some a) else None
          | _, _ => None end in
match rv with
| None => None
| Some rv =>
  let st0 := AUS next [] in
  let '(rs, st1) := au_list st0 (ss_regs L1) (ss_regs L2) in
  let '(fs, st2) := au_list st1 (ss_fregs L1) (ss_fregs L2) in
  match au_mem st2 (ss_mem L1) (ss_mem L2) with
  | None => None
  | Some (m, st3) =>
    let G1 := ss_facts L1 in let G2 := ss_facts L2 in
    let bs := au_binds st3 in
    let G := mkFacts (fresh_facts G1 G2 bs ++ au_atoms G1 G2)
                     (List.filter (fun c => existsb (aceq c) (f_conds G2)) (f_conds G1))
                     (List.filter (fun p => existsb (fun q => sv_eqb (fst p) (fst q) && sv_eqb (snd p) (snd q)) (f_alias G2)) (f_alias G1)) in
    Some (mkSST (ss_pc L1) rs fs m rv G,
          map (fun b => let '(x, v1, _) := b in (x, v1)) bs,
          map (fun b => let '(x, _, v2) := b in (x, v2)) bs,
          au_next st3)
  end
end.

(* the renaming of an original state composed through a later join: x of the new join stands for tau(x), which is a
   term over the previous join, whose atoms the original's sigma names *)
Definition ren_comp (tau sigma : ren) : ren := map (fun xv => (fst xv, subst sigma (snd xv))) tau.

(* join a list of states: the join state, one renaming per state (in order), and the next fresh atom *)
Fixpoint au_many (next : nat) (J : sstate) (sigs : list ren) (l : list sstate) : option (sstate * list ren * nat) :=
match l with
| [] => Some (J, sigs, next)
| L :: t =>
  match au_state next J L with
  | Some (J', tau, s2, next') => au_many next' J' (map (ren_comp tau) sigs ++ [s2]) t
  | None => None
  end
end.
(* a join that both covers checks accept *)
Definition join_states (ps : list nat) (next : nat) (l : list sstate) : option (sstate * list ren * nat) :=
match l with
| [] => None
| L :: t =>
  match au_many next L [[]] t with
  | Some (J, sigs, next') =>
    if forallb (fun p => ss_covers3 ps (fst p) J (snd p)) (combine sigs l) then Some (J, sigs, next') else None
  | None => None
  end
end.
