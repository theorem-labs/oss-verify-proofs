(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: for LPS 727298f3, a munmap is the PMunmap2 node with a refused and a granted arm, the layout node reads the table's rseq layout, and PCaseNJ checks its branches through nj_starts_all. *)
(* Modified by Theorem Labs, 2026-12: [tc_cc] is the text of [check], cut from lib/Asan/AsanPlan.v at theorem-labs/oss-verify-proofs commit 1993f7b908b36a9ac1fcb4577d6ea3fa7fd1e147, with the state of a collection threaded through it; the rest of the file is new. *)
(* coturn MAIN TREE COLLECTOR, ONE NODE IN ONE RUN. [tc_run] runs a node's plan once, as [check] does, and records on
   the way what [check] needs: the hole table, the join states, the loop invariants and the register respellings. A
   computation, not a proof: no certificate depends on its correctness. *)
From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From OSSVerify.Proofs.coturn.FuzzStunClient.lib.Asan Require Import AxSymExec3 AsanPlanCore AsanPlan MainCol TreeColLib.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.

(* The state of a run: the hole table; the holes whose entry comes from this run; the register respellings before
   each hand-off; the entries of the joins that are open, innermost first, each with a flag that says whether it
   comes from this run; and one row (code, pc, tag) for each entry that the run made or changed, newest first. *)
Record tcm : Type := TCM { m_H : list (nat * acs); m_RH : list nat; m_RS : list (nat * nat * expr);
                           m_J : list (nat * (acs * bool)); m_lg : list (Z * Z * Z) }.
Definition with_J (m : tcm) (J : list (nat * (acs * bool))) : tcm := TCM (m_H m) (m_RH m) (m_RS m) J (m_lg m).
Definition m_row (c : Z) (w : plan) (cs : acs) (m : tcm) : tcm :=
  TCM (m_H m) (m_RH m) (m_RS m) (m_J m) ((c, s_pc (a_ss cs), tc_tag w) :: m_lg m).

(* What a run gives for a plan: its shape as a function of the shapes of the open joins (a join's continuation runs
   after its arms), the plan with the run's states, and the state of the run; or the refusal, as [check] gives it. *)
Inductive tcr : Type :=
| TOk (s : (nat -> shape) -> shape) (p : plan) (m : tcm)
| TErr (code : Z) (where_ : plan) (cs : acs) (m : tcm).
Definition t1 (F : plan -> plan) (r : tcr) : tcr := match r with TOk s p m => TOk s (F p) m | err => err end.
Definition t2 (S : shape -> shape -> shape) (F : plan -> plan -> plan) (r1 : tcr) (r2 : tcm -> tcr) : tcr :=
  match r1 with
  | TOk s1 p1 m1 => match r2 m1 with TOk s2 p2 m2 => TOk (fun e => S (s1 e) (s2 e)) (F p1 p2) m2 | err => err end
  | err => err
  end.
(* two arms that [check] wants of one shape: the first arm's *)
Definition fst2 (a b : shape) : shape := a.
(* A state [cs] arrives at hole [h]: it passes the entry (and the entry then counts as this run's); or a first
   arrival takes the place of the seed; or the entry gives way: where only registers differ, and one side is a
   literal, by a respelling ([rgen2]), else by the meet of the two. A state that passes an entry passes the entry met
   with another state, so earlier arrivals are not run again; the certificate runs them all. *)
Definition t_resp (RS : list (nat * nat * expr)) (h : nat) (cs : acs) : option acs :=
  fold_left (fun o e => match o, e with
                        | Some c, (h', r, x) => if Nat.eqb h h' then node_respell c r x else o
                        | None, _ => None
                        end) RS (Some cs).
Fixpoint t_hand (n : nat) (h : nat) (cs : acs) (m : tcm) : option tcm :=
  match n with
  | O => None
  | S n' =>
      match t_resp (m_RS m) h cs with
      | None => None
      | Some cr =>
          let put (st : acs) (RS : list (nat * nat * expr)) (c : Z) :=
            t_hand n' h cs (m_row c (PHandoff h) cr (TCM (tupd (m_H m) h st) (h :: m_RH m) RS (m_J m) (m_lg m))) in
          match tlook (m_H m) h with
          | None => put (mc_clean cr) (m_RS m) 4
          | Some st =>
              if entails cr st then
                Some (if existsb (Nat.eqb h) (m_RH m) then m else TCM (m_H m) (h :: m_RH m) (m_RS m) (m_J m) (m_lg m))
              else if existsb (Nat.eqb h) (m_RH m) then
                let '(rs, chg, okr) := rgen2 0 (s_regs (a_ss st)) (s_regs (a_ss cr)) in
                if match chg with [] => false | _ => if okr then same_but_regs st cr else false end
                then put (with_ss st (mk_ss (s_pc (a_ss st)) rs (kn st) (nxt st))) (map (fun e => (h, fst e, snd e)) chg ++ m_RS m) 3
                else put (mc_meet st cr) (m_RS m) 3
              else put (mc_clean cr) (m_RS m) 3
          end
      end
  end.

Section Coll.
Variable segs : list Segment.
Variable IT : itab.
Variable A : atable.
Variable nx0 : N.
Variable LIMIT : Z.
Variable XN : nat -> list expr -> acs -> option acs.
Variable XE : nat -> list expr -> acs -> option (Z * list spiece * acs).
Variable XB : nat -> list expr -> acs -> option (acs * acs).
Variable KC : nat.
Variable bfuel : nat.

(* The states [css], one after the other, through one plan: each state after the first meets the states that the ones
   before it left in the plan. The shape is the first state's. *)
Fixpoint t_all (chk : bool -> acs -> plan -> tcm -> tcr) (first : option ((nat -> shape) -> shape)) (css : list acs) (k : plan) (m : tcm) : tcr :=
  match css with
  | [] => match first with Some s => TOk s k m | None => TErr 3 k (init_acs_of A) m end
  | cs :: css' =>
      match chk (match first with Some _ => true | None => false end) cs k m with
      | TOk s k' m' => t_all chk (Some (match first with Some s0 => s0 | None => s end)) css' k' m'
      | err => err
      end
  end.

(* A state arrives at the innermost open join, whose variables start at [lo]: as at a hole, with [jmeet] for the meet. *)
Fixpoint t_join (n : nat) (lo : N) (cs : acs) (m : tcm) : option tcm :=
  match n, m_J m with
  | S n', (j, (js, seen)) :: J' =>
      if (if Z.eqb (pc cs) (pc js) then entails_h A lo (nxt js) cs js else false)
      then Some (if seen then m else with_J m ((j, (js, true)) :: J'))
      else t_join n' lo cs (m_row 3 (PMerge j) cs (with_J m ((j, (if seen then jmeet lo js cs else mc_clean cs, true)) :: J')))
  | _, _ => None
  end.

(* [check]'s text (AsanPlan.v) with the run's state [m] threaded through it in [check]'s own order. [re] says that the
   plan already holds states of this run. The arms that differ from [check]'s:
   - [PHandoff] and [PMerge] change the entry where [check] refuses ([t_hand], [t_join]);
   - [PVia] runs its arms first, and then the continuation from the join state that the arms leave;
   - [PLoop] whose invariant [check] refuses takes the transplanted one ([tpl]) once, and a transplanted invariant
     whose body [check] refuses at [PNext] loses the facts that the body does not establish, then the body runs again;
   - an arm that [check] compares by shape is not compared.
   Nothing here is trusted: [mtree_ok] checks the tree that comes out with [check] itself. *)
Fixpoint tc_cc (fuel : nat) (lc : option loopctx) (re : bool) (cs : acs) (p : plan) (m : tcm) {struct fuel} : tcr :=
  match fuel with
  | O => TErr 0 p cs m
  | S f =>
  let cc_in := tc_cc in
  let cc (f : nat) := cc_in f lc re in
  let gcb := match lc with Some c => lc_bnd c | None => nx0 end in
  if negb match lc with Some c => N.leb (lc_bnd c) (nxt cs) | None => true end then TErr 9 p cs m else
  match p with
  | PRun stops k =>
      match run_block_gc segs IT gcb KC bfuel (stops ++ STOPS A) cs with
      | Some cs' => t1 (PRun stops) (cc f cs' k m)
      | None => TErr 1 p cs m
      end
  | PSplit e mid k1 k2 =>
      if expr_vars_lt nx0 e then
      match erange (kn cs) e with
      | Some (lo, hi) =>
          if (Z.leb lo mid && Z.ltb mid hi)%bool then
            t2 (SCase e mid) (PSplit e mid) (cc f (set_kn cs (KRange e lo mid :: kn cs)) k1 m)
               (cc f (set_kn cs (KRange e (mid + 1) hi :: kn cs)) k2)
          else
            if Z.leb hi mid then t1 (fun q => PSplit e mid q k2) (cc f cs k1 m) else t1 (PSplit e mid k1) (cc f cs k2 m)
      | None => TErr 3 p cs m
      end
      else TErr 3 p cs m
  | PCase2 e mid k1 k2 =>
      match erange (kn cs) e with
      | Some (lo, hi) =>
          let l (cs1 : acs) := t1 (fun q => PCase2 e mid q k2) (cc f cs1 k1 m) in
          let r (cs2 : acs) := t1 (PCase2 e mid k1) (cc f cs2 k2 m) in
          if negb (Z.leb lo mid && Z.ltb mid hi)%bool then (if Z.leb hi mid then l cs else r cs) else
            let cs1 := set_kn cs (KRange e lo mid :: kn cs) in
            let cs2 := set_kn cs (KRange e (mid + 1) hi :: kn cs) in
            if kn_contra (kn cs1) then r cs2
            else if kn_contra (kn cs2) then l cs1
            else t2 fst2 (PCase2 e mid) (cc f cs1 k1 m) (cc f cs2 k2)
      | None => TErr 3 p cs m
      end
  | PCaseDisj b1 b2 k1 k2 =>
      match node_casedisj cs b1 b2 with
      | Some (csa, csb) => t2 fst2 (PCaseDisj b1 b2) (cc f csa k1 m) (cc f csb k2)
      | None => TErr 3 p cs m
      end
  | PShDisj b1 n1 b2 n2 k => match node_shdisj A cs b1 n1 b2 n2 with Some cs' => t1 (PShDisj b1 n1 b2 n2) (cc f cs' k m) | None => TErr 3 p cs m end
  | PContra => if kn_contra (kn cs) then TOk (fun _ => SNil) p m else TErr 3 p cs m
  | PFact K k => if fact_okc cs K then t1 (PFact K) (cc f (add_kn cs [K]) k m) else TErr 3 p cs m
  | PJoin b off n k => match node_join segs cs b off n with Some cs' => t1 (PJoin b off n) (cc f cs' k m) | None => TErr 3 p cs m end
  | PForget ixs k => t1 (PForget ixs) (cc f (set_kn cs (drop_ixsM ixs (kn cs))) k m)
  | PDropRange b n k => t1 (PDropRange b n) (cc f (node_droprange cs b n) k m)
  | PGcKeep ws k => t1 (PGcKeep ws) (cc f (set_kn cs (kn_keep (kn cs) ws)) k m)
  | PBump mm k => match node_bump cs (vN mm) with Some cs' => t1 (PBump mm) (cc f cs' k m) | None => TErr 3 p cs m end
  | PHavoc rs k => match node_havoc nx0 cs rs with Some cs' => t1 (PHavoc rs) (cc f cs' k m) | None => TErr 3 p cs m end
  | PHavocBig K k => match node_havocbig nx0 cs K with Some cs' => t1 (PHavocBig K) (cc f cs' k m) | None => TErr 3 p cs m end
  | PFresh r logc base k => match node_fresh nx0 cs r logc base with Some cs' => t1 (PFresh r logc base) (cc f cs' k m) | None => TErr 3 p cs m end
  | PSys y k =>
      if is_ecall_at segs cs then
        match node_sys A nx0 y cs with Some cs' => t1 (PSys y) (cc f cs' k m) | None => TErr 3 p cs m end
      else TErr 2 p cs m
  | PBrk2 ka kb =>
      if is_ecall_at segs cs then
        match node_brk2 A LIMIT cs with
        | Some (csa, csb) => t2 salt2 PBrk2 (cc f csa ka m) (cc f csb kb)
        | None =>
            match node_brk2s A LIMIT cs with
            | Some (csa, csb) => t2 fst2 PBrk2 (cc f csa ka m) (cc f csb kb)
            | None => TErr 3 p cs m
            end
        end
      else TErr 2 p cs m
  | PMunmap2 ka kb =>
      if is_ecall_at segs cs then
        match node_munmap2 A cs with
        | Some (csa, csb) => t2 salt2 PMunmap2 (cc f csa ka m) (cc f csb kb)
        | None => TErr 3 p cs m
        end
      else TErr 2 p cs m
  | PMmap ka kb =>
      if is_ecall_at segs cs then
        match node_mmap2 A nx0 LIMIT cs with
        | Some (csa, csb) => t2 salt2 PMmap (cc f csa ka m) (cc f csb kb)
        | None => TErr 3 p cs m
        end
      else TErr 2 p cs m
  | PMmapIn ka kb kc =>
      if is_ecall_at segs cs then
        match node_mmapin A LIMIT false cs with
        | Some (csa, csb, cscs) =>
            match cc f csa ka m with
            | TOk sa ka' m1 =>
                match cc f csb kb m1 with
                | TOk sb kb' m2 =>
                    match t_all (fun r c q => cc_in f lc (re || r)%bool c q) None cscs kc m2 with
                    | TOk sc kc' m3 => TOk (fun e => salt2 (sa e) (salt2 (sb e) (sc e))) (PMmapIn ka' kb' kc') m3
                    | err => err
                    end
                | err => err
                end
            | err => err
            end
        | None => TErr 3 p cs m
        end
      else TErr 2 p cs m
  | PMmapInH ka kb kc =>
      if is_ecall_at segs cs then
        match node_mmapin A LIMIT true cs with
        | Some (csa, csb, cscs) =>
            match cc f csa ka m with
            | TOk sa ka' m1 =>
                match cc f csb kb m1 with
                | TOk sb kb' m2 =>
                    match t_all (fun r c q => cc_in f lc (re || r)%bool c q) None cscs kc m2 with
                    | TOk sc kc' m3 => TOk (fun e => salt2 (sa e) (salt2 (sb e) (sc e))) (PMmapInH ka' kb' kc') m3
                    | err => err
                    end
                | err => err
                end
            | err => err
            end
        | None => TErr 3 p cs m
        end
      else TErr 2 p cs m
  | PMprotect ka kb =>
      if is_ecall_at segs cs then
        match node_mprotect2 A LIMIT cs with
        | Some (csa, csb) => t2 salt2 PMprotect (cc f csa ka m) (cc f csb kb)
        | None => TErr 3 p cs m
        end
      else TErr 2 p cs m
  | PX x args k => match node_x segs A nx0 x args cs with Some cs' => t1 (PX x args) (cc f cs' k m) | None => TErr 3 p cs m end
  | PExt id args k => match XN id args cs with Some cs' => t1 (PExt id args) (cc f cs' k m) | None => TErr 3 p cs m end
  | PEmit id args k =>
      match XE id args cs with
      | Some (fd, ps, cs') =>
          match cc f cs' k m with TOk s k' m' => TOk (fun e => SEmitP fd ps (s e)) (PEmit id args k') m' | err => err end
      | None => TErr 3 p cs m
      end
  | PExt2 id args k1 k2 =>
      match XB id args cs with
      | Some (csa, csb) => t2 SAlt2 (PExt2 id args) (cc f csa k1 m) (cc f csb k2)
      | None => TErr 3 p cs m
      end
  | PLoop J0 N inv0 body0 k0 =>
      (fix go (n : nat) (tp : bool) (J0 : nat) (inv : acs) (body k : plan) (m : tcm) {struct n} : tcr :=
         match n with
         | O => TErr 3 p cs m
         | S n' =>
         let J := vN J0 in
         let retry (_ : unit) :=
           if tp then TErr 3 p cs m else
           let '(J', inv') := tpl J inv cs in
           let f1 := fun v => if N.ltb v J then v else (v + (J' - J))%N in
           go n' true (N.to_nat J') inv' (psh_f f1 body) (psh_f f1 k) (m_row 3 p cs m) in
         match loop_ok nx0 cs J N inv with
         | Some nhi =>
             let lo := N.succ J in let hi := nxt inv in
             if (Z.eqb (pc inv) (pc cs) && entails_h A lo hi cs (inst inv J (ELit 0)))%bool then
               match cc_in f (Some (LC (pc cs) (inst inv J (eaddz (EVar J) 1)) lo hi)) re (loop_body_state J N nhi inv) body m with
               | TOk s body' m' =>
                   match s (fun _ => SNil) with
                   | SNext => t1 (PLoop J0 N inv body') (cc f (inst inv J N) k m')
                   | _ => TErr 7 p cs m'
                   end
               | TErr c PNext csn m' =>
                   let kn' := filter (fun K => forallb (fun K' => existsb (kentry_eqb K') (kn csn))
                                                       (kn (inst (set_kn inv [K]) J (eaddz (EVar J) 1)))) (kn inv) in
                   if (tp && Z.eqb c 3 && Nat.ltb (List.length kn') (List.length (kn inv)))%bool
                   then go n' tp J0 (set_kn inv kn') body k (m_row c PNext csn m) else TErr c PNext csn m'
               | err => err
               end
             else retry tt
         | None => retry tt
         end
         end) 64%nat false J0 inv0 body0 k0 m
  | PNext =>
      match lc with
      | Some (LC h nx lo hi) =>
          if (Z.eqb (pc cs) h && entails_h A lo hi cs nx)%bool then TOk (fun _ => SNext) p m else TErr 3 p cs m
      | _ => TErr 8 p cs m
      end
  | PHandoff h =>
      match t_hand 8 h cs m with Some m' => TOk (fun _ => SHole h) p m' | None => TErr 3 p cs m end
  | PExit =>
      if is_ecall_at segs cs then
        match node_exit cs with Some code => TOk (fun _ => (SExit code)) p m | None => TErr 3 p cs m end
      else TErr 2 p cs m
  | PSpin => if node_spin segs cs then TOk (fun _ => SNil) p m else TErr 2 p cs m
  | PFog i sz k => match node_fog cs i sz with Some cs' => t1 (PFog i sz) (cc f cs' k m) | None => TErr 3 p cs m end
  | PFogNew i sz k => match node_fognew cs i sz with Some cs' => t1 (PFogNew i sz) (cc f cs' k m) | None => TErr 3 p cs m end
  | PGhost b n k => match node_ghost LIMIT cs b n with Some cs' => t1 (PGhost b n) (cc f cs' k m) | None => TErr 3 p cs m end
  | PUnvis b n k => match node_unvis A cs b n with Some cs' => t1 (PUnvis b n) (cc f cs' k m) | None => TErr 3 p cs m end
  | PHavocBrk lo hi k => match node_havocbrk nx0 cs lo hi with Some cs' => t1 (PHavocBrk lo hi) (cc f cs' k m) | None => TErr 3 p cs m end
  | PIntro lo hi k => match node_intro nx0 cs lo hi with Some cs' => t1 (PIntro lo hi) (cc f cs' k m) | None => TErr 3 p cs m end
  | PRename mm k => match node_rename gcb cs (vNm mm) with Some cs' => t1 (PRename mm) (cc f cs' k m) | None => TErr 3 p cs m end
  | PCompact k => match node_compact gcb cs with Some cs' => t1 PCompact (cc f cs' k m) | None => TErr 3 p cs m end
  | PVia j js lo0 karms k =>
      let lo := vN lo0 in
      match cc_in f (Some (JC j js SNil (nxt cs) lo)) re cs karms (with_J m ((j, (js, re)) :: m_J m)) with
      | TOk sa karms' m' =>
          let js' := match m_J m' with (_, (s, _)) :: _ => s | [] => js end in
          if via_ok nx0 cs js' lo then
            match cc f js' k (with_J m' (m_J m)) with
            | TOk sk k' m'' => TOk (fun e => sa (fun i => if Nat.eqb i j then sk e else e i)) (PVia j js' lo0 karms' k') m''
            | err => err
            end
          else TErr 3 p cs m'
      | err => err
      end
  | PMerge j =>
      match lc with
      | Some (JC j' _ _ _ lo) =>
          if Nat.eqb j j' then
            match t_join 8 lo cs m with Some m' => TOk (fun e => e j) p m' | None => TErr 3 p cs m end
          else TErr 3 p cs m
      | _ => TErr 8 p cs m
      end
  | PAbstractCell b n k => match node_abstractcell A cs b n with Some cs' => t1 (PAbstractCell b n) (cc f cs' k m) | None => TErr 3 p cs m end
  | PHavocWords bs k => match node_havocwords nx0 cs bs with Some cs' => t1 (PHavocWords bs) (cc f cs' k m) | None => TErr 3 p cs m end
  | PRespell r e k => match node_respell cs r e with Some cs' => t1 (PRespell r e) (cc f cs' k m) | None => TErr 3 p cs m end
  | PDiamond joinpc rs k =>
      match branch_probe IT cs with
      | Some e =>
          match erange (kn cs) e with
          | Some (lo, hi) =>
              if (Z.ltb hi 1 || Z.ltb 0 lo)%bool then
                match run_block_gc segs IT gcb KC bfuel (joinpc :: STOPS A) cs with
                | Some cs' => if Z.eqb (pc cs') joinpc then t1 (PDiamond joinpc rs) (cc f cs' k m) else TErr 3 p cs' m
                | None => TErr 1 p cs m
                end
              else
                let cs1 := set_kn cs (KRange e lo 0 :: kn cs) in
                let cs2 := set_kn cs (KRange e 1 hi :: kn cs) in
                match run_block_gc segs IT gcb KC bfuel (joinpc :: STOPS A) cs1 with
                | Some ca =>
                    match run_block_gc segs IT gcb KC bfuel (joinpc :: STOPS A) cs2 with
                    | Some cb =>
                        match node_diamond_join A nx0 (nxt cs) joinpc rs ca cb with
                        | Some csj => t1 (PDiamond joinpc rs) (cc f csj k m)
                        | None => TErr 3 p ca m
                        end
                    | None => TErr 1 p cs2 m
                    end
                | None => TErr 1 p cs1 m
                end
          | None => TErr 3 p cs m
          end
      | None => TErr 2 p cs m
      end
  | PCaseDisjJ b1 b2 joinpc rs k =>
      match node_casedisj cs b1 b2 with
      | Some (cs1, cs2) =>
          match run_block_gc segs IT gcb KC bfuel (joinpc :: STOPS A) cs1 with
          | Some ca =>
              match run_block_gc segs IT gcb KC bfuel (joinpc :: STOPS A) cs2 with
              | Some cb =>
                  match node_diamond_join A nx0 (nxt cs) joinpc rs ca cb with
                  | Some csj => t1 (PCaseDisjJ b1 b2 joinpc rs) (cc f csj k m)
                  | None => TErr 3 p ca m
                  end
              | None => TErr 1 p cs2 m
              end
          | None => TErr 1 p cs1 m
          end
      | None => TErr 3 p cs m
      end
  | PCaseP ck1 ck2 =>
      match branch_probe IT cs with
      | Some ce =>
      let l (cs1 : acs) := t1 (fun q => PCaseP q ck2) (cc f cs1 ck1 m) in
      let r (cs2 : acs) := t1 (PCaseP ck1) (cc f cs2 ck2 m) in
      match concretize (kn cs) ce with
      | Some v => if Z.eqb (v mod two64) 0 then l cs else r cs
      | None =>
      match erange (kn cs) ce with
      | Some (lo, hi) =>
          if negb (Z.leb lo 0 && Z.ltb 0 hi)%bool then (if Z.leb hi 0 then l cs else r cs) else
            let cs1 := set_kn cs (KRange ce lo 0 :: kn cs) in
            let cs2 := set_kn cs (KRange ce (0 + 1) hi :: kn cs) in
            if kn_contra (kn cs1) then r cs2
            else if kn_contra (kn cs2) then l cs1
            else t2 fst2 PCaseP (cc f cs1 ck1 m) (cc f cs2 ck2)
      | None => TErr 3 p cs m
      end
      end
      | None => TErr 3 p cs m
      end
  | PCaseNJ e cuts joinpc rs ws k =>
      match erange (kn cs) e with
      | Some (lo, hi) =>
          match nj_ends (run_block_gc segs IT gcb KC bfuel (joinpc :: STOPS A)) joinpc (nj_starts_all cs e (nj_arms lo hi cuts)) with
          | Some ends =>
              match node_joinN segs A nx0 (nxt cs) joinpc rs ws ends with
              | Some csj => t1 (PCaseNJ e cuts joinpc rs ws) (cc f csj k m)
              | None => TErr 3 p cs m
              end
          | None => TErr 1 p cs m
          end
      | None => TErr 3 p cs m
      end
  | PVisAbsorb b n k => match node_visabsorb A cs b n with Some cs' => t1 (PVisAbsorb b n) (cc f cs' k m) | None => TErr 3 p cs m end
  | PFreshCell b n k => match node_freshcell segs nx0 cs b n with Some cs' => t1 (PFreshCell b n) (cc f cs' k m) | None => TErr 3 p cs m end
  | PVisSplit b n d k => match node_vissplit LIMIT cs b n d with Some cs' => t1 (PVisSplit b n d) (cc f cs' k m) | None => TErr 3 p cs m end
  | PVisHead b mm L k => match node_vishead A LIMIT cs b mm L with Some cs' => t1 (PVisHead b mm L) (cc f cs' k m) | None => TErr 3 p cs m end
  | PUnvisHead b mm k => match node_unvishead A cs b mm with Some cs' => t1 (PUnvisHead b mm) (cc f cs' k m) | None => TErr 3 p cs m end
  | PGhostDedup k => t1 PGhostDedup (cc f (node_ghostdedup cs) k m)
  | PHavocBrkP lo hi k => match node_havocbrkp nx0 cs lo hi with Some cs' => t1 (PHavocBrkP lo hi) (cc f cs' k m) | None => TErr 3 p cs m end
  | PKeep ws vs k => t1 (PKeep ws vs) (cc f (set_kn cs (kn_keepm nx0 (kn cs) ws (map vN vs))) k m)
  | PFactMem K k => if (if memfact_ok segs A (kn cs) K then true else memfact_fd (kn cs) (a_fd cs) K) then t1 (PFactMem K) (cc f (add_kn cs [K]) k m) else TErr 3 p cs m
  | PVisRespell b n b' n' k => match node_visrespell cs b n b' n' with Some cs' => t1 (PVisRespell b n b' n') (cc f cs' k m) | None => TErr 3 p cs m end
  | PMapRespell b n b' n' k => match node_maprespell cs b n b' n' with Some cs' => t1 (PMapRespell b n b' n') (cc f cs' k m) | None => TErr 3 p cs m end
  | PMemRespell b lo hi b' d k => match node_memrespell cs b lo hi b' d with Some cs' => t1 (PMemRespell b lo hi b' d) (cc f cs' k m) | None => TErr 3 p cs m end
  | PSrlSplit r s k => match node_srlsplit cs r s with Some cs' => t1 (PSrlSplit r s) (cc f cs' k m) | None => TErr 3 p cs m end
  | PAndRange r logc ub k => match node_andrange cs r logc ub with Some cs' => t1 (PAndRange r logc ub) (cc f cs' k m) | None => TErr 3 p cs m end
  | PAndRangeR r logc rs k => match node_andrange cs r logc (reg cs rs) with Some cs' => t1 (PAndRangeR r logc rs) (cc f cs' k m) | None => TErr 3 p cs m end
  | PSrlSplitAll r s k => match node_srlsplitall cs r s with Some cs' => t1 (PSrlSplitAll r s) (cc f cs' k m) | None => TErr 3 p cs m end
  | PFdHavoc lo hi k => match node_fdhavoc nx0 cs lo hi with Some cs' => t1 (PFdHavoc lo hi) (cc f cs' k m) | None => TErr 3 p cs m end
  | PFreshCellK b n k => match node_freshcellk segs nx0 cs b n with Some cs' => t1 (PFreshCellK b n) (cc f cs' k m) | None => TErr 3 p cs m end
  | PVisPerm perm k => match node_visperm cs perm with Some cs' => t1 (PVisPerm perm) (cc f cs' k m) | None => TErr 3 p cs m end
  | PHandoffM m0 =>
      let mm := vNm m0 in
      match lc with
      | Some (MC b v h st) =>
          match find_src mm v with
          | Some w =>
              if lin_ge0 (kn cs) [(EVar w, -1)] [(EVar v, 0)] then
                match node_rename nx0 cs mm with
                | Some cs' => if entails cs' st then TOk (fun _ => (SHole h)) p m else TErr 3 p cs m
                | None => TErr 3 p cs m
                end
              else TErr 3 p cs m
          | None => TErr 3 p cs m
          end
      | _ => TErr 8 p cs m
      end
  | PFdRespell len off k => match node_fdrespell cs len off with Some cs' => t1 (PFdRespell len off) (cc f cs' k m) | None => TErr 3 p cs m end
  | PDisjNth b1 n1 i k => match disj_nth cs b1 n1 i with
                          | Some K => if fact_okc cs K then t1 (PDisjNth b1 n1 i) (cc f (add_kn cs [K]) k m) else TErr 3 p cs m
                          | None => TErr 3 p cs m
                          end
  | PMmapInS ka kb kc =>
      if is_ecall_at segs cs then
        match node_mmapinS A LIMIT cs with
        | Some (csa, csb, cscs) =>
            match cc f csa ka m with
            | TOk sa ka' m1 =>
                match cc f csb kb m1 with
                | TOk sb kb' m2 =>
                    match t_all (fun r c q => cc_in f lc (re || r)%bool c q) None cscs kc m2 with
                    | TOk sc kc' m3 => TOk (fun e => salt2 (sa e) (salt2 (sb e) (sc e))) (PMmapInS ka' kb' kc') m3
                    | err => err
                    end
                | err => err
                end
            | err => err
            end
        | None => TErr 3 p cs m
        end
      else TErr 2 p cs m
  end
  end.

(* One run from the state [cs] with the hole table [seed]: the plan with the join states, loop invariants and
   respelled hand-offs of the run, the hole table, the plan's shape ([None] where the run stopped, with the plan as
   given) and the log. *)
Definition tc_run (fuel : nat) (cs : acs) (p : plan) (seed : list (nat * acs)) : plan * list (nat * acs) * option shape * list (Z * Z * Z) :=
  match tc_cc fuel None false cs p (TCM seed [] [] [] []) with
  | TOk s p' m => (prsp (m_RS m) p', m_H m, Some (s (fun _ => SNil)), rev (m_lg m))
  | TErr c w cs' m => (p, m_H m, None, rev (m_lg (m_row c w cs' m)))
  end.
End Coll.
