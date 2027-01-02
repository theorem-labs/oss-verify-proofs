(* SPDX-License-Identifier: MIT *)
(* The ONE plan-cut machine of the start-up hole-state pieces and of their certificate: AsanPlan.check is cut in its
   PLAN, not re-implemented. The subplan at depth n of the
   leftmost CHECKED path is replaced by [PHandoff hz] with [HS hz = None], so check stops there with
   [CErr 4 (PHandoff hz) cs'], the state reached; [cut_resume] / [cut_step] continue from it. The path child is the one
   check visits with the same lc and no result wrapper ([lin]); PEmit, PLoop, PVia and the two-child nodes are not on it:
   one unfolding of check opens them (the PSplit lemmas below). [mk_itab_fuel_add] splits a decode-table build.
   No layout value is in this text. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlanCore AsanPlan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require AxSymExec3B.
Import ListNotations. Import AX2. Import APC. Import AP.
Open Scope Z_scope.

Module HSM.

(* the reserved hole of the cuts (no start-up plan uses it) *)
Definition HZ : nat := 999%nat.

(* the block-run step budget every start-up check passes (the one home of this count) *)
Definition BFUEL : nat := 400048%nat.

(* Piece selectors. A piece is [Eval vm_compute in <selector> args]: the match is inside a function, so elaborating the
   piece never makes the pretyper reduce a check run or a plan (with an expected type, [match <check ..> with ..]
   costs a lazy reduction of the scrutinee BEFORE vm_compute). *)
Definition warm (t : itab) : bool := match t with PTLeaf => false | _ => true end.
Definition hole_st (r : cres) (d : acs) : acs :=
  match r with CErr 4 (PHandoff h) cs => if Nat.eqb h HZ then cs else d | _ => d end.
Definition split_er (q : plan) (st : acs) : option (Z * Z) :=
  match q with PSplit e _ _ _ => erange (kn st) e | _ => None end.
Definition split_lo (q : plan) (er : option (Z * Z)) (st : acs) : acs :=
  match q, er with PSplit e mid _ _, Some (lo, hi) => set_kn st (KRange e lo mid :: kn st) | _, _ => st end.
Definition split_hi (q : plan) (er : option (Z * Z)) (st : acs) : acs :=
  match q, er with PSplit e mid _ _, Some (lo, hi) => set_kn st (KRange e (mid + 1) hi :: kn st) | _, _ => st end.
(* the case check takes at a PSplit: 0 both sides, 1 low side only, 2 high side only (3: no PSplit / no range) *)
Definition split_case (q : plan) (er : option (Z * Z)) : nat :=
  match q, er with
  | PSplit _ mid _ _, Some (lo, hi) =>
      if (Z.leb lo mid && Z.ltb mid hi)%bool then 0%nat else if Z.leb hi mid then 1%nat else 2%nat
  | _, _ => 3%nat
  end.
Definition kid1 (q : plan) : plan :=
  match q with PSplit _ _ k1 _ | PCase2 _ _ k1 _ => k1 | PBrk2 k1 _ => k1 | p => p end.
Definition kid2 (q : plan) : plan :=
  match q with PSplit _ _ _ k2 | PCase2 _ _ _ k2 => k2 | PBrk2 _ k2 => k2 | p => p end.
(* PCase2 as check opens it: the range, the two narrowed states, and the case taken: 0 both sides, 1 k1 at cs (out of
   range, hi <= mid), 2 k2 at cs (out of range), 3 k2 at cs2 (cs1 contradictory), 4 k1 at cs1 (cs2 contradictory) *)
Definition case_er (q : plan) (st : acs) : option (Z * Z) :=
  match q with PCase2 e _ _ _ => erange (kn st) e | _ => None end.
Definition case_lo (q : plan) (er : option (Z * Z)) (st : acs) : acs :=
  match q, er with PCase2 e mid _ _, Some (lo, hi) => set_kn st (KRange e lo mid :: kn st) | _, _ => st end.
Definition case_hi (q : plan) (er : option (Z * Z)) (st : acs) : acs :=
  match q, er with PCase2 e mid _ _, Some (lo, hi) => set_kn st (KRange e (mid + 1) hi :: kn st) | _, _ => st end.
Definition case_kind (q : plan) (er : option (Z * Z)) (st : acs) : nat :=
  match q, er with
  | PCase2 _ mid _ _, Some (lo, hi) =>
      if negb (Z.leb lo mid && Z.ltb mid hi)%bool then (if Z.leb hi mid then 1%nat else 2%nat)
      else if kn_contra (kn (case_lo q er st)) then 3%nat
      else if kn_contra (kn (case_hi q er st)) then 4%nat else 0%nat
  | _, _ => 5%nat
  end.
(* warm-ups: [Eval vm_compute in warm_<type> x] makes the VM compute (and keep) the value of a plain Definition x
   without reading it back (only [true] comes back). Each MATCHES on x: a global the VM has not computed yet is a lazy
   reference, and a function that ignores its argument would leave it so. *)
Definition warm_acs (x : acs) : bool := match x with ACS _ _ _ _ _ _ _ _ _ _ _ => true end.
Definition warm_ss (x : sym_state) : bool := match x with SSR _ _ _ _ _ _ => true end.
Definition warm_list {A : Type} (x : list A) : bool := match x with [] => true | _ :: _ => true end.
Definition warm_pair {A B : Type} (x : A * B) : bool := match x with (_, _) => true end.
Definition warm_opt {A : Type} (x : option A) : bool := match x with Some _ => true | None => true end.
Definition warm_cres (x : cres) : bool := match x with COk _ => true | CErr _ _ _ => true end.
Definition warm_sp (x : sprep) : bool := match x with SPrep _ _ _ _ => true end.

(* the close of a block run in parts: rcut_close's carryK (hints = []) is carryG's four passes over the deduplicated
   log, then the gc of the new state; [close_parts] equates rcut_close's body with them. AX2B by full path (no Import:
   its short names would shadow AX2 / APC ones). *)
Definition cl_log (ss' : sym_state) : list sentry := log_dd (s_log ss').
Definition cl_stx (bc : AxSymExec3B.AX2B.bctx) (lg : list sentry) : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab :=
  AxSymExec3B.AX2B.mk_stxs bc lg AxSymExec3B.AX2B.nt_empty.
Definition cl_scan (bc : AxSymExec3B.AX2B.bctx) (ss' : sym_state) (sx : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab)
  : list (option AxSymExec3B.AX2B.einfo) * AxSymExec3B.AX2B.ntab * AxSymExec3B.AX2B.gst :=
  AxSymExec3B.AX2B.scan_entries bc (s_know ss') (snd sx) AxSymExec3B.AX2B.gst_empty.
Definition cl_sp (bc : AxSymExec3B.AX2B.bctx) (sx : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab) : list kentry :=
  AxSymExec3B.AX2B.stores_part bc (fst sx).
Definition cl_en (bc : AxSymExec3B.AX2B.bctx) (ss' : sym_state) (sx : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab)
  (sc : list (option AxSymExec3B.AX2B.einfo) * AxSymExec3B.AX2B.ntab * AxSymExec3B.AX2B.gst) : list kentry :=
  AxSymExec3B.AX2B.entriesG bc (fst sx) (AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd sc)) (fst sx))
    (s_know ss') (fst (fst sc)).
Definition cl_kn (ss' : sym_state) (lg : list sentry) (sp en : list kentry) : list kentry :=
  match lg with [] => s_know ss' | _ => sp ++ en end.
Definition cl_mk (nx0 : nat) (cs : acs) (ss' : sym_state) (kn' : list kentry) : acs :=
  cs_gc nx0 (with_ss cs (mk_ss (s_pc ss') (s_regs ss') kn' (s_next ss'))).
(* entriesG over windows of the knowledge list (and of its infos, at the same positions): part i of m; entriesG maps
   the two lists entry by entry and appends, so the parts' concatenation is the whole *)
Definition cl_gl (sx : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab)
  (sc : list (option AxSymExec3B.AX2B.einfo) * AxSymExec3B.AX2B.ntab * AxSymExec3B.AX2B.gst) :=
  AxSymExec3B.AX2B.mk_gl (AxSymExec3B.AX2B.gs_bnds (snd sc)) (fst sx).
Definition win {A : Type} (l : list A) (i m L : nat) : list A :=
  let c := Nat.div (L + m - 1) m in firstn c (skipn (i * c) l).
Definition cl_en_part (bc : AxSymExec3B.AX2B.bctx) (ss' : sym_state) (sx : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab)
  (gl : ptree AxSymExec3B.AX2B.gfl)
  (sc : list (option AxSymExec3B.AX2B.einfo) * AxSymExec3B.AX2B.ntab * AxSymExec3B.AX2B.gst) (i m : nat) : list kentry :=
  let L := length (s_know ss') in
  AxSymExec3B.AX2B.entriesG bc (fst sx) gl (win (s_know ss') i m L) (win (fst (fst sc)) i m L).
Definition cl_cat (ps : list (list kentry)) : list kentry := concat ps.
(* mk_stxs over windows of the log: it folds from the OLDEST entry, threading its name table, so window i of m is run
   on the table the older windows left ([cl_stx_part]); [cl_stx_join] appends the parts' lists (oldest window first)
   and keeps the last table *)
Definition cl_stx_part (bc : AxSymExec3B.AX2B.bctx) (lg : list sentry) (i m : nat) (t : AxSymExec3B.AX2B.ntab)
  : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab :=
  AxSymExec3B.AX2B.mk_stxs bc (win lg i m (length lg)) t.
Definition cl_stx_join (ps : list (list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab)) (t0 : AxSymExec3B.AX2B.ntab)
  : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab :=
  (concat (map fst ps), last (map snd ps) t0).

(* PDropRange (node_droprange: kn_havoc, a flat_map over the knowledge list) over windows of that list: part i of m *)
Definition dr_b (q : plan) : expr := match q with PDropRange b _ _ => b | _ => ELit 0 end.
Definition dr_n (q : plan) : expr := match q with PDropRange _ n _ => n | _ => ELit 0 end.
Definition dr_sp (st : acs) (q : plan) : sprep :=
  mk_sprep (kn st) (fst (split_lit (dr_b q))) (snd (split_lit (dr_b q))) (dr_n q).
Definition dr_part (st : acs) (q : plan) (sp : sprep) (i m : nat) : list kentry :=
  flat_map (havoc1p (kn st) sp (fst (split_lit (dr_b q))) (snd (split_lit (dr_b q))) (dr_n q))
    (win (kn st) i m (length (kn st))).
Definition dr_fin (st : acs) (ps : list (list kentry)) : acs := set_kn st (concat ps).

Lemma close_parts : forall nx0 bc cs ss',
  match AxSymExec3B.AX2B.carryK bc (log_dd (s_log ss')) (s_know ss') [] with
  | (kn', [], _) => Some (cs_gc nx0 (with_ss cs (mk_ss (s_pc ss') (s_regs ss') kn' (s_next ss'))))
  | _ => None
  end =
  Some (cl_mk nx0 cs ss' (cl_kn ss' (cl_log ss') (cl_sp bc (cl_stx bc (cl_log ss')))
                           (cl_en bc ss' (cl_stx bc (cl_log ss')) (cl_scan bc ss' (cl_stx bc (cl_log ss')))))).
Proof.
  intros nx0 bc cs ss'. unfold cl_mk, cl_kn, cl_en, cl_sp, cl_scan, cl_stx, cl_log, AxSymExec3B.AX2B.carryK.
  destruct (log_dd (s_log ss')) as [|e lg]; [reflexivity|].
  unfold AxSymExec3B.AX2B.carryG.
  destruct (AxSymExec3B.AX2B.mk_stxs bc (e :: lg) AxSymExec3B.AX2B.nt_empty) as [sxs t0]. cbn [fst snd].
  destruct (AxSymExec3B.AX2B.scan_entries bc (s_know ss') t0 AxSymExec3B.AX2B.gst_empty) as [[infos t1] gs].
  cbn [fst snd]. reflexivity.
Qed.

Definition warm_bool (x : bool) : bool := match x with true => true | false => true end.

(* a hand-off leaf, as check opens it ([PHandoff h] at fuel >= 1, no loop context): the hole's state [och] (the hole
   map's lookup, given), then [entails]'s conjuncts: the cheap ones ([ent_pre]) and its knowledge part over windows of the
   hole's knowledge list ([ent_win], part i of m); [leaf_res] combines them *)
Definition leaf_h (q : plan) : nat := match q with PHandoff h => h | _ => O end.
Definition ent_pre (cs : acs) (och : option acs) : bool :=
  match och with
  | Some ch =>
      (Z.eqb (pc cs) (pc ch)
       && match s_log (a_ss ch) with [] => true | _ => false end
       && list_eqb expr_eqb (s_regs (a_ss cs)) (s_regs (a_ss ch))
       && list_eqb amap_eqb (a_maps cs) (a_maps ch)
       && list_eqb pair_eqb (a_vis cs) (a_vis ch)
       && list_eqb pair_eqb (a_ghost cs) (a_ghost ch)
       && expr_eqb (a_brk cs) (a_brk ch)
       && afd_eqb (a_fd cs) (a_fd ch)
       && Bool.eqb (a_tidset cs) (a_tidset ch)
       && Z.leb (a_totsz cs) (a_totsz ch) && Z.leb (a_ylo ch) (a_ylo cs)
       && Z.leb (a_eager cs) (a_eager ch) && Z.leb (a_abytes cs) (a_abytes ch))%bool
  | None => true
  end.
Definition ent_win (cs : acs) (och : option acs) (i m : nat) : bool :=
  match och with
  | Some ch => forallb (fun K => existsb (kentry_eqb K) (kn cs)) (win (kn ch) i m (length (kn ch)))
  | None => true
  end.
Definition leaf_res (q : plan) (och : option acs) (cs : acs) (oks : list bool) : cres :=
  match och with
  | Some ch => if forallb (fun b => b) oks then COk (SHole (leaf_h q)) else CErr 3 q cs
  | None => CErr 4 q cs
  end.
(* the settle step: a round's result [r] updates the hole map ([u] = the map's update function, given) *)
Definition upd_with (u : nat -> acs -> list (nat * acs)) (r : cres) (m : list (nat * acs)) : list (nat * acs) :=
  match r with CErr 3 (PHandoff h) cs => u h cs | _ => m end.
(* a state rebuilt from its parts: [kn_set_exact x k] is x with its knowledge list replaced (all other fields kept);
   a big literal state is written as [kn_set_exact x []] plus windows of [kn x] *)
Definition kn_set_exact (x : acs) (k : list kentry) : acs :=
  with_ss x (SSR (s_pc (a_ss x)) (s_regs (a_ss x)) (s_log (a_ss x)) k (s_next (a_ss x)) (s_resv (a_ss x))).

(* PBrk2: the two states of node_brk2 (given as an Eval'd option) *)
Definition brk_a (o : option (acs * acs)) (d : acs) : acs := match o with Some (a, _) => a | None => d end.
Definition brk_b (o : option (acs * acs)) (d : acs) : acs := match o with Some (_, b) => b | None => d end.
Definition pstops (q : plan) : list Z := match q with PRun s _ => s | _ => [] end.
Definition opt_st (o : option acs) (d : acs) : acs := match o with Some c => c | None => d end.
Definition comb (q : plan) (a b : cres) : cres :=
  match a with
  | COk s1 => match b with COk s2 => COk (match q with PSplit e mid _ _ => SCase e mid s1 s2 | _ => SNil end) | err => err end
  | err => err
  end.
(* the combine of PCase2 / PBrk2 (both sides): equal shapes, else CErr 6 at the node's plan and state *)
Definition comb_eq (q : plan) (cs : acs) (a b : cres) : cres :=
  match a with
  | COk s1 => match b with COk s2 => if shape_eqb s1 s2 then COk s1 else CErr 6 q cs | err => err end
  | err => err
  end.

Fixpoint cutl (hz n : nat) (p : plan) : plan :=
  match n with
  | O => PHandoff hz
  | S n' =>
  match p with
  | PRun a0 k => PRun a0 (cutl hz n' k)
  | PShDisj a0 a1 a2 a3 k => PShDisj a0 a1 a2 a3 (cutl hz n' k)
  | PFact a0 k => PFact a0 (cutl hz n' k)
  | PJoin a0 a1 a2 k => PJoin a0 a1 a2 (cutl hz n' k)
  | PForget a0 k => PForget a0 (cutl hz n' k)
  | PDropRange a0 a1 k => PDropRange a0 a1 (cutl hz n' k)
  | PGcKeep a0 k => PGcKeep a0 (cutl hz n' k)
  | PBump a0 k => PBump a0 (cutl hz n' k)
  | PHavoc a0 k => PHavoc a0 (cutl hz n' k)
  | PHavocBig a0 k => PHavocBig a0 (cutl hz n' k)
  | PFresh a0 a1 a2 k => PFresh a0 a1 a2 (cutl hz n' k)
  | PSys a0 k => PSys a0 (cutl hz n' k)
  | PX a0 a1 k => PX a0 a1 (cutl hz n' k)
  | PExt a0 a1 k => PExt a0 a1 (cutl hz n' k)
  | PFog a0 a1 k => PFog a0 a1 (cutl hz n' k)
  | PFogNew a0 a1 k => PFogNew a0 a1 (cutl hz n' k)
  | PGhost a0 a1 k => PGhost a0 a1 (cutl hz n' k)
  | PUnvis a0 a1 k => PUnvis a0 a1 (cutl hz n' k)
  | PHavocBrk a0 a1 k => PHavocBrk a0 a1 (cutl hz n' k)
  | PIntro a0 a1 k => PIntro a0 a1 (cutl hz n' k)
  | PDiamond a0 a1 k => PDiamond a0 a1 (cutl hz n' k)
  | PRename a0 k => PRename a0 (cutl hz n' k)
  | PCompact k => PCompact (cutl hz n' k)
  | PAbstractCell a0 a1 k => PAbstractCell a0 a1 (cutl hz n' k)
  | PHavocWords a0 k => PHavocWords a0 (cutl hz n' k)
  | PRespell a0 a1 k => PRespell a0 a1 (cutl hz n' k)
  | PMmap a0 k => PMmap a0 (cutl hz n' k)
  | PMprotect a0 k => PMprotect a0 (cutl hz n' k)
  | PMmapIn a0 k a2 => PMmapIn a0 (cutl hz n' k) a2
  | PMmapInH a0 k a2 => PMmapInH a0 (cutl hz n' k) a2
  | q => q
  end
  end.

Fixpoint rest (n : nat) (p : plan) : plan :=
  match n with
  | O => p
  | S n' =>
  match p with
  | PRun _ k | PShDisj _ _ _ _ k | PFact _ k | PJoin _ _ _ k | PForget _ k | PDropRange _ _ k | PGcKeep _ k | PBump _ k
  | PHavoc _ k | PHavocBig _ k | PFresh _ _ _ k | PSys _ k | PX _ _ k | PExt _ _ k | PFog _ _ k | PFogNew _ _ k
  | PGhost _ _ k | PUnvis _ _ k | PHavocBrk _ _ k | PIntro _ _ k | PDiamond _ _ k | PRename _ k | PCompact k
  | PAbstractCell _ _ k | PHavocWords _ k | PRespell _ _ k
  | PMmap _ k | PMprotect _ k | PMmapIn _ k _ | PMmapInH _ k _ => rest n' k
  | q => q
  end
  end.

Fixpoint lin (n : nat) (p : plan) : bool :=
  match n with
  | O => true
  | S n' =>
  match p with
  | PRun _ k | PShDisj _ _ _ _ k | PFact _ k | PJoin _ _ _ k | PForget _ k | PDropRange _ _ k | PGcKeep _ k | PBump _ k
  | PHavoc _ k | PHavocBig _ k | PFresh _ _ _ k | PSys _ k | PX _ _ k | PExt _ _ k | PFog _ _ k | PFogNew _ _ k
  | PGhost _ _ k | PUnvis _ _ k | PHavocBrk _ _ k | PIntro _ _ k | PDiamond _ _ k | PRename _ k | PCompact k
  | PAbstractCell _ _ k | PHavocWords _ k | PRespell _ _ k
  | PMmap _ k | PMprotect _ k | PMmapIn _ k _ | PMmapInH _ k _ => lin n' k
  | _ => false
  end
  end.

(* case split on every if / match of the goal except a check call, normalising after each *)
Local Ltac hsm_split :=
  repeat (match goal with
          | |- context [match ?x with _ => _ end] =>
              lazymatch x with
              | check _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => fail
              | _ => destruct x
              end
          end; cbn beta iota zeta).

Lemma cut_resume : forall segs IT A nx0 LIMIT XN XE XB HS KC bfuel hz n f lc cs p cs',
  HS hz = None -> lin n p = true ->
  check segs IT A nx0 LIMIT XN XE XB HS KC bfuel (n + f) lc cs (cutl hz n p) = CErr 4 (PHandoff hz) cs' ->
  check segs IT A nx0 LIMIT XN XE XB HS KC bfuel (n + f) lc cs p =
  check segs IT A nx0 LIMIT XN XE XB HS KC bfuel f lc cs' (rest n p).
Proof.
  intros segs IT A nx0 LIMIT XN XE XB HS KC bfuel hz n.
  induction n as [|n IH]; intros f lc cs p cs' Hz Hl Hc.
  - cbn [cutl rest Nat.add] in *.
    destruct f as [|f]; [cbn in Hc; discriminate Hc|].
    (* only the premise is unfolded: the cut plan is the bare PHandoff hz *)
    cbn [check] in Hc. rewrite Hz in Hc. cbn beta iota in Hc.
    match type of Hc with context [if ?b then _ else _] => destruct b end; [discriminate Hc|].
    injection Hc as <-. reflexivity.
  - destruct p; cbn [lin] in Hl; try discriminate Hl; cbn [cutl rest Nat.add] in Hc |- *;
      revert Hc; cbn [check]; hsm_split; intro Hc; first [discriminate Hc | exact (IH _ _ _ _ _ Hz Hl Hc)].
Qed.

Lemma cut_step : forall segs IT A nx0 LIMIT XN XE XB HS KC bfuel hz n f F lc cs p cs',
  HS hz = None -> lin n p = true -> F = (n + f)%nat ->
  check segs IT A nx0 LIMIT XN XE XB HS KC bfuel F lc cs (cutl hz n p) = CErr 4 (PHandoff hz) cs' ->
  check segs IT A nx0 LIMIT XN XE XB HS KC bfuel F lc cs p =
  check segs IT A nx0 LIMIT XN XE XB HS KC bfuel f lc cs' (rest n p).
Proof. intros; subst F; eapply cut_resume; eassumption. Qed.

(* PSplit, one unfolding of check: both sides / only the low side / only the high side *)
Lemma check_split_both : forall segs IT A nx0 LIMIT XN XE XB HS KC bfuel f lc cs e mid k1 k2 lo hi,
  match lc with Some c => Nat.leb (lc_bnd c) (nxt cs) | None => true end = true ->
  expr_vars_lt nx0 e = true -> erange (kn cs) e = Some (lo, hi) -> (Z.leb lo mid && Z.ltb mid hi)%bool = true ->
  check segs IT A nx0 LIMIT XN XE XB HS KC bfuel (S f) lc cs (PSplit e mid k1 k2) =
  match check segs IT A nx0 LIMIT XN XE XB HS KC bfuel f lc (set_kn cs (KRange e lo mid :: kn cs)) k1 with
  | COk s1 =>
      match check segs IT A nx0 LIMIT XN XE XB HS KC bfuel f lc (set_kn cs (KRange e (mid + 1) hi :: kn cs)) k2 with
      | COk s2 => COk (SCase e mid s1 s2)
      | err => err
      end
  | err => err
  end.
Proof.
  intros segs IT A nx0 LIMIT XN XE XB HS KC bfuel f lc cs e mid k1 k2 lo hi Hg Hv He Hm.
  cbn [check]. rewrite Hg. cbn beta iota. rewrite Hv. cbn beta iota. rewrite He. cbn beta iota. rewrite Hm.
  reflexivity.
Qed.

Lemma check_split_lo : forall segs IT A nx0 LIMIT XN XE XB HS KC bfuel f lc cs e mid k1 k2 lo hi,
  match lc with Some c => Nat.leb (lc_bnd c) (nxt cs) | None => true end = true ->
  expr_vars_lt nx0 e = true -> erange (kn cs) e = Some (lo, hi) -> (Z.leb lo mid && Z.ltb mid hi)%bool = false ->
  Z.leb hi mid = true ->
  check segs IT A nx0 LIMIT XN XE XB HS KC bfuel (S f) lc cs (PSplit e mid k1 k2) =
  check segs IT A nx0 LIMIT XN XE XB HS KC bfuel f lc cs k1.
Proof.
  intros segs IT A nx0 LIMIT XN XE XB HS KC bfuel f lc cs e mid k1 k2 lo hi Hg Hv He Hm Hh.
  cbn [check]. rewrite Hg. cbn beta iota. rewrite Hv. cbn beta iota. rewrite He. cbn beta iota. rewrite Hm.
  cbn beta iota. rewrite Hh. reflexivity.
Qed.

Lemma check_split_hi : forall segs IT A nx0 LIMIT XN XE XB HS KC bfuel f lc cs e mid k1 k2 lo hi,
  match lc with Some c => Nat.leb (lc_bnd c) (nxt cs) | None => true end = true ->
  expr_vars_lt nx0 e = true -> erange (kn cs) e = Some (lo, hi) -> (Z.leb lo mid && Z.ltb mid hi)%bool = false ->
  Z.leb hi mid = false ->
  check segs IT A nx0 LIMIT XN XE XB HS KC bfuel (S f) lc cs (PSplit e mid k1 k2) =
  check segs IT A nx0 LIMIT XN XE XB HS KC bfuel f lc cs k2.
Proof.
  intros segs IT A nx0 LIMIT XN XE XB HS KC bfuel f lc cs e mid k1 k2 lo hi Hg Hv He Hm Hh.
  cbn [check]. rewrite Hg. cbn beta iota. rewrite Hv. cbn beta iota. rewrite He. cbn beta iota. rewrite Hm.
  cbn beta iota. rewrite Hh. reflexivity.
Qed.

(* a decode-table build in two parts *)
Lemma mk_itab_fuel_add : forall segs a b pc t,
  mk_itab_fuel segs (a + b) pc t = mk_itab_fuel segs b (pc + 4 * Z.of_nat a) (mk_itab_fuel segs a pc t).
Proof.
  intros segs a; induction a as [|a IH]; intros b pc t.
  - cbn [Nat.add mk_itab_fuel]. f_equal. lia.
  - cbn [Nat.add mk_itab_fuel]. rewrite IH. f_equal. lia.
Qed.

(* a table over a range list in two parts (cut by list index: firstn / skipn, no address) *)
Lemma mk_itab_ranges_acc_app : forall segs r1 r2 t,
  mk_itab_ranges_acc segs (r1 ++ r2) t = mk_itab_ranges_acc segs r2 (mk_itab_ranges_acc segs r1 t).
Proof.
  intros segs r1; induction r1 as [|[lo n] r1 IH]; intros r2 t; [reflexivity|].
  cbn [app mk_itab_ranges_acc]. apply IH.
Qed.

Lemma mk_itab_ranges_cut : forall segs k rs,
  mk_itab_ranges segs rs = mk_itab_ranges_acc segs (skipn k rs) (mk_itab_ranges_acc segs (firstn k rs) PTLeaf).
Proof.
  intros segs k rs. unfold mk_itab_ranges. rewrite <- mk_itab_ranges_acc_app, firstn_skipn. reflexivity.
Qed.

(* ONE range of a range list (the i-th) built in two fuel halves: Nat.div2 n slots, then the other n - Nat.div2 n *)
Lemma one_range_halves : forall segs rs i d t, (i < length rs)%nat ->
  mk_itab_ranges_acc segs (firstn 1 (skipn i rs)) t =
  mk_itab_fuel segs (snd (nth i rs d) - Nat.div2 (snd (nth i rs d)))
    (fst (nth i rs d) + 4 * Z.of_nat (Nat.div2 (snd (nth i rs d))))
    (mk_itab_fuel segs (Nat.div2 (snd (nth i rs d))) (fst (nth i rs d)) t).
Proof.
  intros segs rs i d t Hi.
  assert (Hs : firstn 1 (skipn i rs) = [nth i rs d]).
  { revert rs Hi. induction i as [|i IH]; intros [|x rs] Hi; cbn in Hi |- *; try lia; [reflexivity|].
    apply IH. lia. }
  rewrite Hs. destruct (nth i rs d) as [lo n]. cbn [mk_itab_ranges_acc fst snd].
  rewrite <- mk_itab_fuel_add. f_equal. pose proof (Nat.div2_odd n). lia.
Qed.

(* ONE range (lo, n) built in k chunks of c slots: chunk j is mk_itab_fuel of the j-th window; [chunks_fuel]: when the
   chunks cover the range (n <= k * c), the chain is the range's build *)
Definition chunk segs (lo : Z) (c n j : nat) (t : itab) : itab :=
  mk_itab_fuel segs (Nat.min c (n - j * c)) (lo + 4 * Z.of_nat (j * c)) t.
Fixpoint chunks segs (lo : Z) (c n k : nat) (t : itab) {struct k} : itab :=
  match k with O => t | S k' => chunk segs lo c n k' (chunks segs lo c n k' t) end.
Lemma chunks_min : forall segs lo c n k t, chunks segs lo c n k t = mk_itab_fuel segs (Nat.min n (k * c)) lo t.
Proof.
  intros segs lo c n k; induction k as [|k IH]; intros t.
  - cbn [chunks]. rewrite Nat.mul_0_l, Nat.min_0_r. reflexivity.
  - cbn [chunks]. rewrite IH. unfold chunk.
    destruct (Nat.le_gt_cases (k * c) n) as [Hle|Hgt].
    + rewrite (Nat.min_r n (k * c)) by exact Hle. rewrite <- mk_itab_fuel_add. f_equal. lia.
    + rewrite (Nat.min_l n (k * c)) by lia. replace (n - k * c)%nat with 0%nat by lia. rewrite Nat.min_0_r.
      cbn [mk_itab_fuel]. rewrite (Nat.min_l n (S k * c)) by lia. reflexivity.
Qed.
Lemma chunks_fuel : forall segs lo c n k t, (n <= k * c)%nat -> chunks segs lo c n k t = mk_itab_fuel segs n lo t.
Proof. intros segs lo c n k t H. rewrite chunks_min, Nat.min_l by exact H. reflexivity. Qed.
(* a range list's first two ranges, opened *)
Lemma acc_two : forall segs rs d t, (2 <= length rs)%nat ->
  mk_itab_ranges_acc segs rs t =
  mk_itab_ranges_acc segs (skipn 2 rs)
    (mk_itab_fuel segs (snd (nth 1 rs d)) (fst (nth 1 rs d)) (mk_itab_fuel segs (snd (nth 0 rs d)) (fst (nth 0 rs d)) t)).
Proof.
  intros segs [|[lo0 n0] [|[lo1 n1] rs]] d t H; cbn [length] in H; try lia.
  cbn [mk_itab_ranges_acc skipn nth fst snd]. reflexivity.
Qed.

(* a table in three parts: the first a ranges, the next d, the rest *)
Lemma mk_itab_ranges_cut3 : forall segs a d rs,
  mk_itab_ranges segs rs =
  mk_itab_ranges_acc segs (skipn d (skipn a rs))
    (mk_itab_ranges_acc segs (firstn d (skipn a rs)) (mk_itab_ranges_acc segs (firstn a rs) PTLeaf)).
Proof.
  intros segs a d rs. unfold mk_itab_ranges.
  rewrite <- (mk_itab_ranges_acc_app segs (firstn d (skipn a rs)) (skipn d (skipn a rs))), firstn_skipn.
  rewrite <- mk_itab_ranges_acc_app, firstn_skipn. reflexivity.
Qed.

End HSM.
