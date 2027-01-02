(*           (ASan first step): the main-entry export (AS/MainFactsAsan) computed from the start-up handoff
   states at main (HS_asan2_1 / HS_asan2_2) instead of written by hand: every knowledge entry that MainHint's mj1 /
   pj1 accepts becomes a fact (MCell / MZeroC when its bytes are covered by a write, else MRo / MZero), the facts
   both states give are the common lists, the rest the per-state lists, and each fact's hint is the first entry
   that justifies it. vis / ghost / ledger are the states' own lists. Only computation: soundness stays in
   MainHint's mjust_hints_sound / pjust_hints_sound and MainExport's matchers. *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import AxSymExec3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlanCore. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlan. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import MainExport. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import MainHint.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.

Definition sa_z (sa : saddr) : option zexp :=
  match zexp_of (a_base sa) with Some bz => Some (mkaddr bz (a_off sa)) | None => None end.

Definition len_m (ne : expr) (lit : Z -> mfact) (sym : zexp -> mfact) : option mfact :=
  match ne with ELit n => Some (lit n) | _ => option_map sym (zexp_of ne) end.

Definition mfact_of (kn : list kentry) (K : kentry) : option mfact :=
  match K with
  | KWord sa w e =>
      match sa_z sa, zexp_of e with
      | Some a, Some v => Some (if is_cellw w && covered kn sa (Z.of_nat w) then MCell a w v else MRo a w v)
      | _, _ => None
      end
  | KZero sa ne =>
      match sa_z sa with
      | Some a => len_m ne (fun n => if covered kn sa n then MZeroC a n else MZero a n) (fun n => MZeroS a n)
      | None => None
      end
  | KFill sa (ELit n) c => option_map (fun a => MFill a n c) (sa_z sa)
  | KImg lo hi => Some (MImg lo hi)
  | KWr sa ne =>
      match sa_z sa with Some a => len_m ne (fun n => MWr a n) (fun n => MWrS a n) | None => None end
  | _ => None
  end.

Definition pfact_of (K : kentry) : option pfact :=
  match K with
  | KRange (EVar n) lo hi => Some (PVar n lo hi)
  | KRange e lo hi => option_map (fun z => PRange z lo hi) (zexp_of e)
  | KDisj sa1 (ELit n1) sa2 (ELit n2) =>
      match sa_z sa1, sa_z sa2 with Some a1, Some a2 => Some (PDisj a1 n1 a2 n2) | _, _ => None end
  | KDisj sa1 ne1 sa2 ne2 =>
      match sa_z sa1, sa_z sa2, zexp_of ne1, zexp_of ne2 with
      | Some a1, Some a2, Some n1, Some n2 => Some (PDisjS a1 n1 a2 n2)
      | _, _, _, _ => None
      end
  | _ => None
  end.

Definition mfact_eqb (x y : mfact) : bool :=
  match x, y with
  | MCell a w v, MCell a' w' v' => zexp_eqb a a' && Nat.eqb w w' && zexp_eqb v v'
  | MZeroC a n, MZeroC a' n' => zexp_eqb a a' && Z.eqb n n'
  | MRo a w v, MRo a' w' v' => zexp_eqb a a' && Nat.eqb w w' && zexp_eqb v v'
  | MZero a n, MZero a' n' => zexp_eqb a a' && Z.eqb n n'
  | MFill a n c, MFill a' n' c' => zexp_eqb a a' && Z.eqb n n' && Z.eqb c c'
  | MImg lo hi, MImg lo' hi' => Z.eqb lo lo' && Z.eqb hi hi'
  | MWr a n, MWr a' n' => zexp_eqb a a' && Z.eqb n n'
  | MZeroS a n, MZeroS a' n' => zexp_eqb a a' && zexp_eqb n n'
  | MWrS a n, MWrS a' n' => zexp_eqb a a' && zexp_eqb n n'
  | _, _ => false
  end.

Definition pfact_eqb (x y : pfact) : bool :=
  match x, y with
  | PVar n lo hi, PVar n' lo' hi' => Nat.eqb n n' && Z.eqb lo lo' && Z.eqb hi hi'
  | PRange e lo hi, PRange e' lo' hi' => zexp_eqb e e' && Z.eqb lo lo' && Z.eqb hi hi'
  | PDisj a1 n1 a2 n2, PDisj a1' n1' a2' n2' => zexp_eqb a1 a1' && Z.eqb n1 n1' && zexp_eqb a2 a2' && Z.eqb n2 n2'
  | PDisjS a1 n1 a2 n2, PDisjS a1' n1' a2' n2' =>
      zexp_eqb a1 a1' && zexp_eqb n1 n1' && zexp_eqb a2 a2' && zexp_eqb n2 n2'
  | _, _ => false
  end.

(* the state's exportable facts, in knowledge order, without repeats *)
Definition kn_of (hs : acs) : list kentry := s_know (a_ss hs).
Definition dedup {T} (eqb : T -> T -> bool) (l : list T) : list T :=
  rev (fold_left (fun acc x => if existsb (eqb x) acc then acc else x :: acc) l []).
Definition exportM (HLO HHI : Z) (hs : acs) : list mfact :=
  let kn := kn_of hs in let VR := var_ranges kn in
  dedup mfact_eqb (flat_map (fun K => match mfact_of kn K with
                                     | Some f => if mj1 kn VR HLO HHI f K then [f] else []
                                     | None => [] end) kn).
Definition exportP (hs : acs) : list pfact :=
  let kn := kn_of hs in let VR := var_ranges kn in
  dedup pfact_eqb (flat_map (fun K => match pfact_of K with
                                     | Some f => if pj1 VR f K then [f] else []
                                     | None => [] end) kn).

Definition commonM HLO HHI (h1 h2 : acs) : list mfact :=
  let e2 := exportM HLO HHI h2 in filter (fun f => existsb (mfact_eqb f) e2) (exportM HLO HHI h1).
Definition onlyM HLO HHI (h1 h2 : acs) : list mfact :=
  let e2 := exportM HLO HHI h2 in filter (fun f => negb (existsb (mfact_eqb f) e2)) (exportM HLO HHI h1).
Definition commonP (h1 h2 : acs) : list pfact :=
  let e2 := exportP h2 in filter (fun f => existsb (pfact_eqb f) e2) (exportP h1).
Definition onlyP (h1 h2 : acs) : list pfact :=
  let e2 := exportP h2 in filter (fun f => negb (existsb (pfact_eqb f) e2)) (exportP h1).

(* the first knowledge entry that justifies each fact *)
Fixpoint find_idx {T} (p : T -> bool) (l : list T) (i : N) : N :=
  match l with [] => i | x :: l' => if p x then i else find_idx p l' (N.succ i) end.
Definition hintsM (HLO HHI : Z) (hs : acs) (fs : list mfact) : list N :=
  let kn := kn_of hs in let VR := var_ranges kn in map (fun f => find_idx (mj1 kn VR HLO HHI f) kn 0) fs.
Definition hintsP (hs : acs) (fs : list pfact) : list N :=
  let kn := kn_of hs in let VR := var_ranges kn in map (fun f => find_idx (pj1 VR f) kn 0) fs.

Definition vis_of (ps : list (expr * expr)) : list (zexp * zexp) :=
  flat_map (fun p => match zexp_of (fst p), zexp_of (snd p) with Some b, Some n => [(b, n)] | _, _ => [] end) ps.
Definition ledger_of (ms : list amap) : list lentry :=
  flat_map (fun m => match am_len m with
                     | ELit n => if is_fog m then [LFog n]
                                 else match zexp_of (am_base m) with Some b => [LMap b n (kerase (am_kind m))] | None => [] end
                     | _ => []
                     end) ms.
(* one (map base, map length, window base, window length) entry per KNONEW map *)
Definition windows_of (ms : list amap) : list (zexp * Z * zexp * Z) :=
  flat_map (fun m => match am_kind m with
                     | KNONEW w wn =>
                         match zexp_of (am_base m), am_len m, zexp_of w, wn with
                         | Some b, ELit n, Some wz, ELit wnz => [(b, n, wz, wnz)]
                         | _, _, _, _ => []
                         end
                     | _ => []
                     end) ms.
