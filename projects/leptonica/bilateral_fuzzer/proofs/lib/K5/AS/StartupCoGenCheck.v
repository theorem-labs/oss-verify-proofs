(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (proofs and definitions restated for the model's changed definitions). *)
(* Modified by Theorem Labs, 2026-12: made from K5/AS/AsanPlan.v at theorem-labs/oss-verify-proofs commit 1993f7b908b36a9ac1fcb4577d6ea3fa7fd1e147: its check, as gc_cc, with the join and hand-off tables and the log threaded through it, with the PMerge, PHandoff and PVia arms collecting into them, and on the fast functions of K5/AS/AsanPlanFast.v and K5/AS/AsanPlanFast2.v; gc_cc moved here from K5/AS/StartupCoGen.v. *)
(* THE START-UP'S JOIN AND HAND-OFF TABLES FROM ONE RUN.  [gc_cc] is [AsanPlan.check] with the two
   tables and the log ([StartupCoGen.gc_m]) threaded through it in [check]'s own order.  It collects
   in one run because a run of [check] stops at its first refusal, so a loop over [check] goes
   through the whole plan again for each entry that it adds or meets.  Three arms differ:
   - [PMerge j] tests the arriving state against the table's entry [j] (where [check] tests it
     against the join state its [PVia] was given, which in the certificate is that entry).  The
     first refusal at an entry puts the state in the place of the seed, each later one meets the
     state into the entry ([gc_absorb]), and the test is made again against the new entry.
   - [PHandoff h] does the same with the hand-off table (a missing entry takes the state).
   - [PVia j _ lo karms k] runs its arms first, again until a run of them changes no entry (at
     most [rounds] runs, [PMerge] giving a placeholder shape there), so that entry [j] is one every
     arrival entails; then, as [check] does, the continuation from that entry and the arms with the
     continuation's shape.
   So the hand-off states come from runs from the final join states only.  A state that passes an
   entry passes the entry met with another state, so each node meets the tables the certificate
   checks it with.  NOTHING HERE IS TRUSTED: [check] re-checks the tables in the certificate. *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.leptonica.bilateral_fuzzer.lib.K5.AS Require Import AxSymExec3 AsanPlanCore AsanPlan StartupCoGen.
From OSSVerify.Proofs.leptonica.bilateral_fuzzer.lib.K5.AS Require AsanPlanFast AsanPlanFast2.
From LinuxProcessSemantics.LinuxProcessSem Require MemImageType.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.

Section Coll.
Variable segs : list MemImageType.Segment.
Variable IT : itab.
Variable A : atable.
Variable nx0 : nat.
Variable LIMIT : Z.
Variable XN : nat -> list expr -> acs -> option acs.
Variable XE : nat -> list expr -> acs -> option (Z * list spiece * acs).
Variable XB : nat -> list expr -> acs -> option (acs * acs).
Variable KC : nat.
Variable bfuel : nat.
Variable dflt : acs.
Variable rounds : nat.

Fixpoint gc_cc (fuel : nat) (lc : option loopctx) (cs : acs) (p : plan) (m : gc_m) {struct fuel} : cres * gc_m :=
  match fuel with
  | O => (CErr 0 p cs, m)
  | S f =>
  let cc_in := gc_cc in
  let cc (f : nat) := cc_in f lc in
  let gcb := match lc with Some c => lc_bnd c | None => nx0 end in
  if negb match lc with Some c => Nat.leb (lc_bnd c) (nxt cs) | None => true end then (CErr 9 p cs, m) else
  match p with
  | PRun stops k =>
      match AsanPlanFast2.APF2.run_block_gc_fast2 segs IT gcb KC bfuel (stops ++ STOPS A) cs with
      | Some cs' => cc f cs' k m
      | None => (CErr 1 p cs, m)
      end
  | PSplit e mid k1 k2 =>
      if expr_vars_lt nx0 e then
      match crange (kn cs) e with
      | Some (lo, hi) =>
          if (Z.leb lo mid && Z.ltb mid hi)%bool then
            match cc f (set_kn cs (KRange e lo mid :: kn cs)) k1 m with
            | (COk s1, m) =>
                match cc f (set_kn cs (KRange e (mid + 1) hi :: kn cs)) k2 m with
                | (COk s2, m) => (COk (SCase e mid s1 s2), m)
                | err => err
                end
            | err => err
            end
          else
            if Z.leb hi mid then cc f cs k1 m else cc f cs k2 m
      | None => (CErr 3 p cs, m)
      end
      else (CErr 3 p cs, m)
  | PCase2 e mid k1 k2 =>
      match crange (kn cs) e with
      | Some (lo, hi) =>
          if negb (Z.leb lo mid && Z.ltb mid hi)%bool then (if Z.leb hi mid then cc f cs k1 m else cc f cs k2 m) else
          if (Z.leb lo mid && Z.ltb mid hi)%bool then
            let cs1 := set_kn cs (KRange e lo mid :: kn cs) in
            let cs2 := set_kn cs (KRange e (mid + 1) hi :: kn cs) in
            if kn_contra (kn cs1) then cc f cs2 k2 m
            else if kn_contra (kn cs2) then cc f cs1 k1 m
            else
            match cc f cs1 k1 m with
            | (COk s1, m) =>
                match cc f cs2 k2 m with
                | (COk s2, m) => if shape_eqb s1 s2 then (COk s1, m) else (CErr 6 p cs, m)
                | err => err
                end
            | err => err
            end
          else (CErr 3 p cs, m)
      | None => (CErr 3 p cs, m)
      end
  | PCaseDisj b1 b2 k1 k2 =>
      match node_casedisj cs b1 b2 with
      | Some (csa, csb) =>
          match cc f csa k1 m with
          | (COk s1, m) => match cc f csb k2 m with
                      | (COk s2, m) => if shape_eqb s1 s2 then (COk s1, m) else (CErr 6 p cs, m)
                      | err => err
                      end
          | err => err
          end
      | None => (CErr 3 p cs, m)
      end
  | PShDisj b1 n1 b2 n2 k => match node_shdisj A cs b1 n1 b2 n2 with Some cs' => cc f cs' k m | None => (CErr 3 p cs, m) end
  | PContra => if kn_contra (kn cs) then (COk SNil, m) else (CErr 3 p cs, m)
  | PFact K k => if fact_ok (kn cs) K then cc f (add_kn cs [K]) k m else (CErr 3 p cs, m)
  | PJoin b off n k => match node_join segs cs b off n with Some cs' => cc f cs' k m | None => (CErr 3 p cs, m) end
  | PForget ixs k => cc f (set_kn cs (drop_ixs ixs 0 (kn cs))) k m
  | PDropRange b n k => cc f (AsanPlanFast.APF.node_droprange_fast cs b n) k m
  | PGcKeep ws k => cc f (set_kn cs (kn_keep (kn cs) ws)) k m
  | PBump mb k => match node_bump cs mb with Some cs' => cc f cs' k m | None => (CErr 3 p cs, m) end
  | PHavoc rs k => match node_havoc nx0 cs rs with Some cs' => cc f cs' k m | None => (CErr 3 p cs, m) end
  | PHavocBig K k => match node_havocbig nx0 cs K with Some cs' => cc f cs' k m | None => (CErr 3 p cs, m) end
  | PFresh r logc base k => match node_fresh nx0 cs r logc base with Some cs' => cc f cs' k m | None => (CErr 3 p cs, m) end
  | PSys y k =>
      if is_ecall_at segs cs then
        match node_sys A nx0 y cs with Some cs' => cc f cs' k m | None => (CErr 3 p cs, m) end
      else (CErr 2 p cs, m)
  | PBrk2 ka kb =>
      if is_ecall_at segs cs then
        match AsanPlanFast.APF.node_brk2_fast A LIMIT cs with
        | Some (csa, csb) => cc f csb kb m
        | None => (CErr 3 p cs, m)
        end
      else (CErr 2 p cs, m)
  | PMmap ka kb =>
      if is_ecall_at segs cs then
        match AsanPlanFast.APF.node_mmap2_fast A nx0 LIMIT cs with
        | Some (csa, csb) => cc f csb kb m
        | None => (CErr 3 p cs, m)
        end
      else (CErr 2 p cs, m)
  | PMmapIn ka kb kc =>
      if is_ecall_at segs cs then
        match node_mmapin A LIMIT false cs with
        | Some (csa, csb, cscs) => cc f csb kb m
        | None => (CErr 3 p cs, m)
        end
      else (CErr 2 p cs, m)
  | PMmapInH ka kb kc =>
      if is_ecall_at segs cs then
        match node_mmapin A LIMIT true cs with
        | Some (csa, csb, cscs) => cc f csb kb m
        | None => (CErr 3 p cs, m)
        end
      else (CErr 2 p cs, m)
  | PMprotect ka kb =>
      if is_ecall_at segs cs then
        match node_mprotect2 A LIMIT cs with
        | Some (csa, csb) => cc f csb kb m
        | None => (CErr 3 p cs, m)
        end
      else (CErr 2 p cs, m)
  | PX x args k => match AsanPlanFast.APF.node_x_fast segs A nx0 x args cs with Some cs' => cc f cs' k m | None => (CErr 3 p cs, m) end
  | PHavocCell b n k => match node_havoccell segs nx0 cs b n with Some cs' => cc f cs' k m | None => (CErr 3 p cs, m) end
  | PBrk2S ka kb =>
      if is_ecall_at segs cs then
        match AsanPlanFast.APF.node_brk2s_fast A LIMIT cs with
        | Some (csa, csb) =>
            match cc f csa ka m with
            | (COk sa, m) => match cc f csb kb m with
                        | (COk sb, m) => if shape_eqb sa sb then (COk sa, m) else (CErr 6 p cs, m)
                        | err => err
                        end
            | err => err
            end
        | None => (CErr 3 p cs, m)
        end
      else (CErr 2 p cs, m)
  | PFreshAnd r k =>
      let '(e', sa) := AX2.deand (reg cs r) in
      match node_fresh nx0 cs r 0 (Some (eaddz e' (- sa))) with Some cs' => cc f cs' k m | None => (CErr 3 p cs, m) end
  | PVisSlice b n k => match vis_slice A LIMIT cs b n with Some cs' => cc f cs' k m | None => (CErr 3 p cs, m) end
  | PKWrJoin b1 o1 n1 b2 o2 n2 k => match node_kwrjoin cs b1 o1 n1 b2 o2 n2 with Some cs' => cc f cs' k m | None => (CErr 3 p cs, m) end
  | PIntroW w fs k => match node_introw nx0 cs w fs with Some cs' => cc f cs' k m | None => (CErr 3 p cs, m) end
  | PCaseDisjJ b1 b2 joinpc rs k =>
      match node_casedisj cs b1 b2 with
      | Some (cs1, cs2) =>
          match AsanPlanFast2.APF2.run_block_gc_fast2 segs IT gcb KC bfuel (joinpc :: STOPS A) cs1 with
          | Some ca =>
              match AsanPlanFast2.APF2.run_block_gc_fast2 segs IT gcb KC bfuel (joinpc :: STOPS A) cs2 with
              | Some cb =>
                  match AsanPlanFast.APF.node_diamond_join_fast A nx0 (nxt cs) joinpc rs ca cb with
                  | Some csj => cc f csj k m
                  | None => (CErr 3 p ca, m)
                  end
              | None => (CErr 1 p cs2, m)
              end
          | None => (CErr 1 p cs1, m)
          end
      | None => (CErr 3 p cs, m)
      end
  | PExt id args k => match XN id args cs with Some cs' => cc f cs' k m | None => (CErr 3 p cs, m) end
  | PEmit id args k =>
      match XE id args cs with
      | Some (fd, ps, cs') => match cc f cs' k m with (COk s, m) => (COk (SEmitP fd ps s), m) | err => err end
      | None => (CErr 3 p cs, m)
      end
  | PExt2 id args k1 k2 =>
      match XB id args cs with
      | Some (csa, csb) =>
          match cc f csa k1 m with
          | (COk sa, m) => match cc f csb k2 m with (COk sb, m) => (COk (SAlt2 sa sb), m) | err => err end
          | err => err
          end
      | None => (CErr 3 p cs, m)
      end
  | PLoop J N inv body k =>
      match loop_ok nx0 cs J N inv with
      | Some nhi =>
          let lo := S J in let hi := nxt inv in
          if (Z.eqb (pc inv) (pc cs) && AsanPlanFast.APF.entails_h_fast A lo hi cs (inst inv J (ELit 0)))%bool then
            match cc_in f (Some (LC (pc cs) (inst inv J (eaddz (EVar J) 1)) lo hi)) (loop_body_state J N nhi inv) body m with
            | (COk SNext, m) => cc f (inst inv J N) k m
            | (COk _, m) => (CErr 7 p cs, m)
            | err => err
            end
          else (CErr 3 p cs, m)
      | None => (CErr 3 p cs, m)
      end
  | PNext =>
      match lc with
      | Some (LC h nx lo hi) =>
          if (Z.eqb (pc cs) h && AsanPlanFast.APF.entails_h_fast A lo hi cs nx)%bool then (COk SNext, m) else (CErr 3 p cs, m)
      | _ => (CErr 8 p cs, m)
      end
  | PHandoff h =>
      let '(Jt, Ht, lg) := m in
      let hok (t : gtab) := match gc_get t h with Some ch => AsanPlanFast.APF.entails_fast cs ch | None => false end in
      if hok Ht then (COk (SHole (hole_of h)), m) else
      let Ht' := gc_absorb Ht h cs in
      let m' := (Jt, Ht', gc_row (match gc_get Ht h with Some _ => 3 | None => 4 end) p cs :: lg) in
      if hok Ht' then (COk (SHole (hole_of h)), m') else (CErr 3 p cs, m')
  | PExit =>
      if is_ecall_at segs cs then
        match node_exit cs with Some code => (COk (SExit code), m) | None => (CErr 3 p cs, m) end
      else (CErr 2 p cs, m)
  | PSpin => if node_spin segs cs then (COk SNil, m) else (CErr 2 p cs, m)
  | PFog i sz k => match node_fog cs i sz with Some cs' => cc f cs' k m | None => (CErr 3 p cs, m) end
  | PFogNew i sz k => match node_fognew cs i sz with Some cs' => cc f cs' k m | None => (CErr 3 p cs, m) end
  | PGhost b n k => match node_ghost LIMIT cs b n with Some cs' => cc f cs' k m | None => (CErr 3 p cs, m) end
  | PUnvis b n k => match node_unvis A cs b n with Some cs' => cc f cs' k m | None => (CErr 3 p cs, m) end
  | PHavocBrk lo hi k => match node_havocbrk nx0 cs lo hi with Some cs' => cc f cs' k m | None => (CErr 3 p cs, m) end
  | PIntro lo hi k => match node_intro nx0 cs lo hi with Some cs' => cc f cs' k m | None => (CErr 3 p cs, m) end
  | PRename mr k => match node_rename gcb cs mr with Some cs' => cc f cs' k m | None => (CErr 3 p cs, m) end
  | PCompact k => match node_compact gcb cs with Some cs' => cc f cs' k m | None => (CErr 3 p cs, m) end
  | PVia j _ lo karms k =>
      (* the arms, until a run of them changes no table entry; then the continuation from entry [j].
         Each change of an entry adds one row to the log, so an equal length means no change.  Code 5:
         the last of the [rounds] runs still changed an entry. *)
      let fix arms (n : nat) (m : gc_m) {struct n} : cres * gc_m :=
        match n with
        | O => (CErr 5 p cs, m)
        | S n' =>
            match cc_in f (Some (JC j (gc_jget (fst (fst m)) dflt j) SNil (nxt cs) lo)) cs karms m with
            | (COk _, m1) => if Nat.eqb (length (snd m1)) (length (snd m)) then (COk SNil, m1) else arms n' m1
            | err => err
            end
        end in
      match arms rounds m with
      | (COk _, m) =>
          let js := gc_jget (fst (fst m)) dflt j in
          if via_ok nx0 cs js lo then
            match cc f js k m with
            | (COk sk, m) => cc_in f (Some (JC j js sk (nxt cs) lo)) cs karms m
            | err => err
            end
          else (CErr 3 p cs, m)
      | err => err
      end
  | PMerge j =>
      match lc with
      | Some (JC j' _ sk _ lo) =>
          let '(Jt, Ht, lg) := m in
          let mok (t : gtab) := let js := gc_jget t dflt j in
            (Nat.eqb j j' && Z.eqb (pc cs) (pc js) && shape_vars_lt nx0 sk && AsanPlanFast.APF.entails_h_fast A lo (nxt js) cs js)%bool in
          if mok Jt then (COk sk, m) else
          if negb (Nat.eqb j j') then (CErr 3 p cs, m) else
          let Jt' := gc_absorb Jt j cs in
          let m' := (Jt', Ht, gc_row 3 p cs :: lg) in
          if mok Jt' then (COk sk, m') else (CErr 3 p cs, m')
      | _ => (CErr 8 p cs, m)
      end
  | PAbstractCell b n k => match node_abstractcell A cs b n with Some cs' => cc f cs' k m | None => (CErr 3 p cs, m) end
  | PHavocWords bs k => match node_havocwords nx0 cs bs with Some cs' => cc f cs' k m | None => (CErr 3 p cs, m) end
  | PRespell r e k => match node_respell cs r e with Some cs' => cc f cs' k m | None => (CErr 3 p cs, m) end
  | PDiamond joinpc rs k =>
      match branch_probe IT cs with
      | Some e =>
          match crange (kn cs) e with
          | Some (lo, hi) =>
              if (Z.ltb hi 1 || Z.ltb 0 lo)%bool then
                match AsanPlanFast2.APF2.run_block_gc_fast2 segs IT gcb KC bfuel (joinpc :: STOPS A) cs with
                | Some cs' => if Z.eqb (pc cs') joinpc then cc f cs' k m else (CErr 3 p cs', m)
                | None => (CErr 1 p cs, m)
                end
              else
                let cs1 := set_kn cs (KRange e lo 0 :: kn cs) in
                let cs2 := set_kn cs (KRange e 1 hi :: kn cs) in
                match AsanPlanFast2.APF2.run_block_gc_fast2 segs IT gcb KC bfuel (joinpc :: STOPS A) cs1 with
                | Some ca =>
                    match AsanPlanFast2.APF2.run_block_gc_fast2 segs IT gcb KC bfuel (joinpc :: STOPS A) cs2 with
                    | Some cb =>
                        match AsanPlanFast.APF.node_diamond_join_fast A nx0 (nxt cs) joinpc rs ca cb with
                        | Some csj => cc f csj k m
                        | None => (CErr 3 p ca, m)
                        end
                    | None => (CErr 1 p cs2, m)
                    end
                | None => (CErr 1 p cs1, m)
                end
          | None => (CErr 3 p cs, m)
          end
      | None => (CErr 2 p cs, m)
      end
  end
  end.
End Coll.
