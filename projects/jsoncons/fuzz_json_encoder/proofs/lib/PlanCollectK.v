(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the rseq-dependent auxv, the launch input's kernel build): changed check, check_all, node_x; added rz; taken in part from projects/jsoncons/fuzz_json_cursor/proofs/lib/AsanPlanK.v, 80 lines within its lines 23-390. *)
(* Modified by Theorem Labs, 2026-12: [coll] is the text of [check], cut from lib/AsanPlanK.v at theorem-labs/oss-verify-proofs commit 1993f7b908b36a9ac1fcb4577d6ea3fa7fd1e147, with the hand-off table threaded through it; [tlook] and [kmeet] are cut from lib/Pm5PlanK.v at the same commit; the rest of the file is new. *)
(* THE HAND-OFF TABLE FROM ONE RUN. [coll] goes once through a plan as [check] does. A state that reaches a hole with
   no entry becomes the entry; a state that does not entail the entry leaves there only the knowledge both carry.
   [entails] (AsanPlanCoreK) compares every other field for EQUALITY, so a hole two branches reach with different
   registers or maps cannot be solved here and the run stops there. A state that entails an entry entails the entry
   with less knowledge, so no earlier state has to run again. NOTHING HERE IS TRUSTED: each certificate runs [check]
   itself against the table. *)
From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From OSSVerify.Proofs.jsoncons.fuzz_json_encoder.lib Require Import AxSymExec3K AsanPlanCoreK AsanPlanK AsanPlanFastK.
Import ListNotations. Import AX2K. Import APCK. Import APK.
Open Scope Z_scope.

Module APKC.

Fixpoint tlook (T : list (nat * acs)) (h : nat) : option acs :=
  match T with [] => None | (h', c) :: T' => if Nat.eqb h h' then Some c else tlook T' h end.
Definition kmeet (ch cs : acs) : acs := set_kn ch (filter (fun K => existsb (kentry_eqb K) (kn cs)) (kn ch)).

Section Coll.
Variable segs : list Segment.
Variable IT : itab.
Variable A : atable.
Variable nx0 : nat.
Variable LIMIT : Z.
Variable rz : Z.
Variable XN : nat -> list expr -> acs -> option acs.
Variable XE : nat -> list expr -> acs -> option (Z * list spiece * acs).
Variable XB : nat -> list expr -> acs -> option (acs * acs).
Variable KC : nat.
Variable bfuel : nat.

(* [check]'s text (AsanPlanK.v) with the table [T] in and out; only the arm [PHandoff] differs. *)
Fixpoint coll (fuel : nat) (lc : option loopctx) (cs : acs) (p : plan) (T : list (nat * acs)) {struct fuel} : cres * list (nat * acs) :=
  match fuel with
  | O => (CErr 0 p cs, T)
  | S f =>
  let coll_in := coll in
  let coll (f : nat) := coll_in f lc in
  let gcb := match lc with Some c => lc_bnd c | None => nx0 end in
  if negb match lc with Some c => Nat.leb (lc_bnd c) (nxt cs) | None => true end then (CErr 9 p cs, T) else
  match p with
  | PRun stops k =>
      match run_block_gc segs IT gcb KC bfuel (stops ++ STOPS A) cs with
      | Some cs' => coll f cs' k T
      | None => (CErr 1 p cs, T)
      end
  | PSplit e mid k1 k2 =>
      if expr_vars_lt nx0 e then
      match erange (kn cs) e with
      | Some (lo, hi) =>
          if (Z.leb lo mid && Z.ltb mid hi)%bool then
            match coll f (set_kn cs (KRange e lo mid :: kn cs)) k1 T with
            | (COk s1, T) =>
                match coll f (set_kn cs (KRange e (mid + 1) hi :: kn cs)) k2 T with
                | (COk s2, T) => (COk (SCase e mid s1 s2), T)
                | err => err
                end
            | err => err
            end
          else
            if Z.leb hi mid then coll f cs k1 T else coll f cs k2 T
      | None => (CErr 3 p cs, T)
      end
      else (CErr 3 p cs, T)
  | PCase2 e mid k1 k2 =>
      match erange (kn cs) e with
      | Some (lo, hi) =>
          if negb (Z.leb lo mid && Z.ltb mid hi)%bool then (if Z.leb hi mid then coll f cs k1 T else coll f cs k2 T) else
          if (Z.leb lo mid && Z.ltb mid hi)%bool then
            let cs1 := set_kn cs (KRange e lo mid :: kn cs) in
            let cs2 := set_kn cs (KRange e (mid + 1) hi :: kn cs) in
            if kn_contra (kn cs1) then coll f cs2 k2 T
            else if kn_contra (kn cs2) then coll f cs1 k1 T
            else
            match coll f cs1 k1 T with
            | (COk s1, T) =>
                match coll f cs2 k2 T with
                | (COk s2, T) => if shape_eqb s1 s2 then (COk s1, T) else (CErr 6 p cs, T)
                | err => err
                end
            | err => err
            end
          else (CErr 3 p cs, T)
      | None => (CErr 3 p cs, T)
      end
  | PCaseDisj b1 b2 k1 k2 =>
      match node_casedisj cs b1 b2 with
      | Some (csa, csb) =>
          match coll f csa k1 T with
          | (COk s1, T) => match coll f csb k2 T with
                      | (COk s2, T) => if shape_eqb s1 s2 then (COk s1, T) else (CErr 6 p cs, T)
                      | err => err
                      end
          | err => err
          end
      | None => (CErr 3 p cs, T)
      end
  | PShDisj b1 n1 b2 n2 k => match node_shdisj A cs b1 n1 b2 n2 with Some cs' => coll f cs' k T | None => (CErr 3 p cs, T) end
  | PContra => if kn_contra (kn cs) then (COk SNil, T) else (CErr 3 p cs, T)
  | PFact K k => if fact_ok (kn cs) K then coll f (add_kn cs [K]) k T else (CErr 3 p cs, T)
  | PJoin b off n k => match node_join segs cs b off n with Some cs' => coll f cs' k T | None => (CErr 3 p cs, T) end
  | PForget ixs k => coll f (set_kn cs (drop_ixs ixs 0 (kn cs))) k T
  | PDropRange b n k => coll f (node_droprange cs b n) k T
  | PGcKeep ws k => coll f (set_kn cs (kn_keep (kn cs) ws)) k T
  | PBump m k => match node_bump cs m with Some cs' => coll f cs' k T | None => (CErr 3 p cs, T) end
  | PHavoc rs k => match node_havoc nx0 cs rs with Some cs' => coll f cs' k T | None => (CErr 3 p cs, T) end
  | PHavocBig K k => match node_havocbig nx0 cs K with Some cs' => coll f cs' k T | None => (CErr 3 p cs, T) end
  | PFresh r logc base k => match node_fresh nx0 cs r logc base with Some cs' => coll f cs' k T | None => (CErr 3 p cs, T) end
  | PSys y k =>
      if is_ecall_at segs cs then
        match node_sys A nx0 y cs with Some cs' => coll f cs' k T | None => (CErr 3 p cs, T) end
      else (CErr 2 p cs, T)
  | PBrk2 ka kb =>
      if is_ecall_at segs cs then
        match node_brk2 A LIMIT cs with
        | Some (csa, csb) =>
            match coll f csa ka T with
            | (COk sa, T) => match coll f csb kb T with
                        | (COk sb, T) => if (hole_only sa && hole_only sb)%bool then (COk (salt2 sa sb), T) else (CErr 6 p cs, T)
                        | err => err
                        end
            | err => err
            end
        | None => (CErr 3 p cs, T)
        end
      else (CErr 2 p cs, T)
  | PMmap ka kb =>
      if is_ecall_at segs cs then
        match node_mmap2 A nx0 LIMIT rz false cs with
        | Some (csa, csb) => coll f csb kb T
        | None => (CErr 3 p cs, T)
        end
      else (CErr 2 p cs, T)
  | PMmapLH ka kb =>
      if is_ecall_at segs cs then
        match node_mmap2 A nx0 LIMIT rz true cs with
        | Some (csa, csb) =>
            if kn_contra (kn csa) then coll f csb kb T
            else if kn_contra (kn csb) then coll f csa ka T
            else match coll f csa ka T with
                 | (COk sa, T) => match coll f csb kb T with
                             | (COk sb, T) => if shape_eqb sa sb then (COk sa, T) else (CErr 6 p cs, T)
                             | err => err
                             end
                 | err => err
                 end
        | None => (CErr 3 p cs, T)
        end
      else (CErr 2 p cs, T)
  | PMmapIn ka kb kc =>
      if is_ecall_at segs cs then
        match node_mmapin A LIMIT false cs with
        | Some (csa, csb, cscs) => coll f csb kb T
        | None => (CErr 3 p cs, T)
        end
      else (CErr 2 p cs, T)
  | PMmapInH ka kb kc =>
      if is_ecall_at segs cs then
        match node_mmapin A LIMIT true cs with
        | Some (csa, csb, cscs) => coll f csb kb T
        | None => (CErr 3 p cs, T)
        end
      else (CErr 2 p cs, T)
  | PMprotect ka kb =>
      if is_ecall_at segs cs then
        match node_mprotect2 A LIMIT cs with
        | Some (csa, csb) => coll f csb kb T
        | None => (CErr 3 p cs, T)
        end
      else (CErr 2 p cs, T)
  | PX x args k => match node_x segs A nx0 rz x args cs with Some cs' => coll f cs' k T | None => (CErr 3 p cs, T) end
  | PExt id args k => match XN id args cs with Some cs' => coll f cs' k T | None => (CErr 3 p cs, T) end
  | PEmit id args k =>
      match XE id args cs with
      | Some (fd, ps, cs') => match coll f cs' k T with (COk s, T) => (COk (SEmitP fd ps s), T) | err => err end
      | None => (CErr 3 p cs, T)
      end
  | PExt2 id args k1 k2 =>
      match XB id args cs with
      | Some (csa, csb) =>
          match coll f csa k1 T with
          | (COk sa, T) => match coll f csb k2 T with (COk sb, T) => (COk (SAlt2 sa sb), T) | err => err end
          | err => err
          end
      | None => (CErr 3 p cs, T)
      end
  | PLoop J N inv body k =>
      match loop_ok nx0 cs J N inv with
      | Some nhi =>
          let lo := S J in let hi := nxt inv in
          if (Z.eqb (pc inv) (pc cs) && entails_h A lo hi cs (inst inv J (ELit 0)))%bool then
            match coll_in f (Some (LC (pc cs) (inst inv J (eaddz (EVar J) 1)) lo hi)) (loop_body_state J N nhi inv) body T with
            | (COk SNext, T) => coll f (inst inv J N) k T
            | (COk _, T) => (CErr 7 p cs, T)
            | err => err
            end
          else (CErr 3 p cs, T)
      | None => (CErr 3 p cs, T)
      end
  | PNext =>
      match lc with
      | Some (LC h nx lo hi) =>
          if (Z.eqb (pc cs) h && entails_h A lo hi cs nx)%bool then (COk SNext, T) else (CErr 3 p cs, T)
      | _ => (CErr 8 p cs, T)
      end
  | PHandoff h =>
      match tlook T h with
      | Some ch =>
          if entails cs ch then (COk (SHole h), T) else
          let ch' := kmeet ch cs in
          let T' := map (fun hc => if Nat.eqb (fst hc) h then (h, ch') else hc) T in
          if entails cs ch' then (COk (SHole h), T') else (CErr 3 p cs, T')
      | None => (COk (SHole h), (h, cs) :: T)
      end
  | PExit =>
      if is_ecall_at segs cs then
        match node_exit cs with Some code => (COk (SExit code), T) | None => (CErr 3 p cs, T) end
      else (CErr 2 p cs, T)
  | PSpin => (CErr 2 p cs, T)
  | PFog i sz k => match node_fog cs i sz with Some cs' => coll f cs' k T | None => (CErr 3 p cs, T) end
  | PFogNew i sz k => match node_fognew cs i sz with Some cs' => coll f cs' k T | None => (CErr 3 p cs, T) end
  | PGhost b n k => match node_ghost LIMIT cs b n with Some cs' => coll f cs' k T | None => (CErr 3 p cs, T) end
  | PUnvis b n k => match node_unvis A cs b n with Some cs' => coll f cs' k T | None => (CErr 3 p cs, T) end
  | PHavocBrk lo hi k => match node_havocbrk nx0 cs lo hi with Some cs' => coll f cs' k T | None => (CErr 3 p cs, T) end
  | PIntro lo hi k => match node_intro nx0 cs lo hi with Some cs' => coll f cs' k T | None => (CErr 3 p cs, T) end
  | PHAbs i lo hi nlo nhi k => match node_habs nx0 cs i lo hi nlo nhi with Some cs' => coll f cs' k T | None => (CErr 3 p cs, T) end
  | PAbsWord b off n lo hi k => match node_absword nx0 cs b off n lo hi with Some cs' => coll f cs' k T | None => (CErr 3 p cs, T) end
  | PRename m k => match node_rename gcb cs m with Some cs' => coll f cs' k T | None => (CErr 3 p cs, T) end
  | PCompact k => match node_compact gcb cs with Some cs' => coll f cs' k T | None => (CErr 3 p cs, T) end
  | PVia j js lo karms k =>
      if via_ok nx0 cs js lo then
        match coll f js k T with
        | (COk sk, T) => coll_in f (Some (JC j js sk (nxt cs) lo)) cs karms T
        | err => err
        end
      else (CErr 3 p cs, T)
  | PMerge j =>
      match lc with
      | Some (JC j' js sk b lo) =>
          if (Nat.eqb j j' && Z.eqb (pc cs) (pc js) && shape_vars_lt nx0 sk && entails_h A lo (nxt js) cs js)%bool
          then (COk sk, T) else (CErr 3 p cs, T)
      | _ => (CErr 8 p cs, T)
      end
  | PAbstractCell b n k => match node_abstractcell A cs b n with Some cs' => coll f cs' k T | None => (CErr 3 p cs, T) end
  | PHavocWords bs k => match node_havocwords nx0 cs bs with Some cs' => coll f cs' k T | None => (CErr 3 p cs, T) end
  | PRespell r e k => match node_respell cs r e with Some cs' => coll f cs' k T | None => (CErr 3 p cs, T) end
  | PDiamond joinpc rs k =>
      match branch_probe IT cs with
      | Some e =>
          match erange (kn cs) e with
          | Some (lo, hi) =>
              if (Z.ltb hi 1 || Z.ltb 0 lo)%bool then
                match run_block_gc segs IT gcb KC bfuel (joinpc :: STOPS A) cs with
                | Some cs' => if Z.eqb (pc cs') joinpc then coll f cs' k T else (CErr 3 p cs', T)
                | None => (CErr 1 p cs, T)
                end
              else
                let cs1 := set_kn cs (KRange e lo 0 :: kn cs) in
                let cs2 := set_kn cs (KRange e 1 hi :: kn cs) in
                match run_block_gc segs IT gcb KC bfuel (joinpc :: STOPS A) cs1 with
                | Some ca =>
                    match run_block_gc segs IT gcb KC bfuel (joinpc :: STOPS A) cs2 with
                    | Some cb =>
                        match node_diamond_join A nx0 (nxt cs) joinpc rs ca cb with
                        | Some csj => coll f csj k T
                        | None => (CErr 3 p ca, T)
                        end
                    | None => (CErr 1 p cs2, T)
                    end
                | None => (CErr 1 p cs1, T)
                end
          | None => (CErr 3 p cs, T)
          end
      | None => (CErr 2 p cs, T)
      end
  end
  end.
End Coll.

(* [coll] with the grant filter of [APKF.check_fast]. *)
Definition coll_g :=
  ltac:(let t := eval cbv beta delta [coll APCK.node_mmap2 APCK.node_brk2 APCK.mmap_null APCK.mmap_fixed_free
                                      APCK.mmap_fixed_free1 APCK.mmap_fixed_grant] in @coll in
        let t' := eval pattern (@APCK.kn_grant_filter) in t in
        lazymatch t' with ?F _ => exact F end).
Definition coll_fast := coll_g APKF.kgf_fast.

End APKC.
