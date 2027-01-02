(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-12: made from projects/omx-clap-core/fuzz_state/proofs/lib/Reusable/YK0d.v at
   a8cc535bbc1c7a8e3dd54171328c87334bfc5f9a, SHA-256 b58bfab1d444e77c43bc21d7bc2764abe322a0a3ecd927ebb2d9df4d7fd7a3d3;
   its module paths are those of the shared proof library. *)
(* Modified by Theorem Labs, 2026-12: made from common/Reusable/YK0d.v,
   SHA-256 ddc584ad61aabe8429f06bb4742910ec4d5540710a7e15a8d9f53d9b7a177183;
   projects/reac-pw/fuzz_headamp/proofs/lib/Reusable/YK09.v,
   SHA-256 0a8bf6a5fd3b26791e568e1c47fad3b2db8d82336375643de6b2d9cacfb70ce0;
   projects/reac-pw/fuzz_headamp/proofs/lib/Reusable/YA01.v,
   SHA-256 ab158cf589623a781e1895cc9683d317b085497fd5f9328dd28956b9ffa415f5;
   projects/reac-pw/fuzz_headamp/proofs/lib/Reusable/YA0c.v,
   SHA-256 9136f5a9e6e594acf7e7436841abc59f1f483418997250c19ac886414c681694;
   projects/reac-pw/fuzz_headamp/proofs/lib/Reusable/YA0h.v,
   SHA-256 2c70045a185b3979bc18587699bec8526951137b5f21e1169793d7806e75bb75.
   The block run with its look-ups in the store log and in the known memory, and the proofs here, come from YK0d.v; the
   tests on variables, the end of a call, the forgetting of a range and the loop of the block run from YK09.v; the
   granted mmap and the fill of a shadow range from YA01.v; [node_xF] from YA0c.v; [XNGL] from YA0h.v. The definitions
   are changed to compute less; the list below names the source of each item. *)
(* Modified by Theorem Labs, 2026-12: the number 64 gets the name XNGL_SPLITVIS; 2 comments reworded. *)
(* The fast forms of the plan checker's functions.  Each one follows a function of YK0d.v,
   YK09.v, YA01.v, YA0c.v or YA0h.v.  The checker that uses them, [checkF] of PlanEq.v, gives the result
   of the old checker at every argument ([checkF_eq]).  This does not hold for each function alone:
   some ask that a cache or a table agrees with the facts, for example [log_lookupF_eq] (StepEq.v)
   asks for [CCOK rb cc], and [carryF_eq] (CarryEq.v) holds for the tables made from one list of facts.
   The other proofs stand in VarEq.v, KnowEq.v and NodeEq.v.  All adapted definitions and proofs of the
   fast checker stand in this file and in BcPt.v; the tables that they read are new (NatKey.v, ApartTab.v,
   ApartSel.v, StoreTab.v, LogIdx.v).

   WHAT CHANGES against the old functions:
   - variable numbers are compared, and made into keys, sixteen steps at a time;
   - a test "a and b" or "a or b" computes b only when a does not decide it;
   - a pair of address ranges is decided by a table of offsets first, and only by the old walk
     over the facts when the table does not say "apart";
   - loads, stores and the store log are looked up in an index.

   Origin of each item:
     YK09.v: [vltF] expr_vars_lt, [kvltF] kentry_vars_lt, [knltF] kn_vars_lt, [evF] expr_vars_t,
       [live_varsF] live_vars_t, [fresh_okF] fresh_ok, [ealF] expr_all_live_t, [gc_entryF]
       kn_gc_entry_t, [cs_gcF] cs_gc, [after_callF] after_call, [inside_mapsF] inside_maps,
       [kn_havocF] kn_havocM, [run_blockF] run_block, [run_block_gcF] run_block_gc.
     YK0d.v: [stfs_go], [mk_stfs] mk_stxs, [prune1f] prune1pcK, [chainF], [chainFF], [chainI],
       [chainIF] chainK2 and chainKF, [mk_glF] mk_gl, [storesF], [storesM] stores_part, [entry1],
       [xr_of], [entriesF] entriesG, [carryF] carryG, [carryKF] carryK0, [know_lookupA0F]
       know_lookupA0I, [know_lookupF] know_lookupABI, [log_lookupF] log_lookupB, [execF]
       sym_execTXBI_go; lemmas: [chain_slow_flat] chain_slow_flat_map, [prune1pcK_B] prune1pcK_eq,
       [chainK2_slow] chainK2_eq, [entriesG_slow] entriesG_eq, [chain_slow_app],
       [know_skip], [know_dead] know_lookupA0B_skip0, [know_filter], [live_filter]
       know_lookupA0B_filter0, [stepBI_know] sym_step_know, [stepXBI_know] sym_stepX_know.
     YA01.v: [safe_range_gF] safe_range_g, [grant_keep_gF] grant_keep_g, [keep_lendF] keep_lend and
       lend_inside_maps, [kn_grant_filter_g2F] kn_grant_filter_g2, [vis_okF], [ghost_okF],
       [spad_condzF] spad_condz, [spad_fillzF] spad_fillz.
     YA0c.v: [node_xF] node_x.
     YA0h.v (a file of each target): [XNGL] XNG, [XNGL_SPLITVIS] XN_SPLITVIS. *)
From OSSVerify.Common.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Common.Reusable Require Import YK11 YK0c YK0d YK09 YA01 YA0c.
From OSSVerify.Common.Reusable Require Import NatKey ApartTab ApartSel StoreTab EngineG LogIdx.
Import ListNotations.
Import AX2. Import AX2B. Import APG.
Open Scope Z_scope.
(* ---- all variables below a bound; the entries whose variables are live (YK09.v) ---- *)
Fixpoint vltF (b : nat) (e : expr) : bool :=
match e with
| ELit _ => true
| EVar n => ltb16 n b
| EAlu _ x y | EAluw _ x y | EMd _ x y | EMdw _ x y => if vltF b x then vltF b y else false
| EExt _ _ _ x => vltF b x
| EBlob _ _ _ _ => true
end.
Definition kvltF (b : nat) (K : kentry) : bool :=
match K with
| KWord a _ e | KZero a e | KBlob a e _ | KWr a e | KFill a e _ | KUnk a e => if vltF b (a_base a) then vltF b e else
false
| KImg _ _ => true
| KAlign e _ => vltF b e
| KRange e _ _ => vltF b e
| KDisj a1 n1 a2 n2 => if vltF b (a_base a1) then if vltF b n1 then if vltF b (a_base a2) then vltF b n2 else false else
false else false
end.
Fixpoint knltF (b : nat) (k : list kentry) : bool := match k with [] => true | K :: r => if kvltF b K then knltF b r
else false end.
(* ---- the entries whose variables are live ---- *)
Fixpoint evF (e : expr) (acc : ptree unit) : ptree unit :=
match e with
| ELit _ => acc
| EVar n => pt_set (vkeyF n) tt acc
| EAlu _ x y | EAluw _ x y | EMd _ x y | EMdw _ x y => evF x (evF y acc)
| EExt _ _ _ x => evF x acc
| EBlob _ _ _ _ => acc
end.
Definition live_varsF (cs : acs) : ptree unit :=
let acc := fold_right evF PTLeaf (s_regs (a_ss cs)) in
let acc := fold_right (fun K acc => match K with
| KWord a _ v => evF (a_base a) (evF v acc)
| KZero a n => evF (a_base a) (evF n acc)
| KBlob a n _ => evF (a_base a) (evF n acc)
| KWr a n => evF (a_base a) (evF n acc)
| KFill a n _ => evF (a_base a) (evF n acc)
| KUnk a n => evF (a_base a) (evF n acc)
| _ => acc end) acc (kn cs) in
let acc := fold_right (fun m acc => evF (am_base m) (evF (am_len m) acc)) acc (a_maps cs) in
let acc := fold_right (fun p acc => evF (fst p) (evF (snd p) acc)) acc (a_vis cs) in
let acc := fold_right (fun p acc => evF (fst p) (evF (snd p) acc)) acc (a_ghost cs) in
let acc := match a_fd cs with FdFile _ l o => evF l (evF o acc) | _ => acc end in
evF (a_brk cs) acc.
Section V.
Variable nx0 : nat.
Definition fresh_okF (cs : acs) : bool :=
let v := nxt cs in
if knltF v (kn cs) then
(sr_vars_lt v (s_regs (a_ss cs))
&& maps_vars_lt v (a_maps cs) && pairs_vars_lt v (a_vis cs) && pairs_vars_lt v (a_ghost cs)
&& expr_vars_lt v (a_brk cs) && fd_vars_lt v (a_fd cs) && Nat.leb nx0 v)%bool
else false.
Fixpoint ealF (t : ptree unit) (e : expr) : bool :=
match e with
| ELit _ => true
| EVar n => if Nat.ltb n nx0 then true else match pt_get t (vkeyF n) with Some _ => true | None => false end
| EAlu _ x y | EAluw _ x y | EMd _ x y | EMdw _ x y => if ealF t x then ealF t y else false
| EExt _ _ _ x => ealF t x
| EBlob _ _ _ _ => true
end.
Definition gc_entryF (spb : expr) (spk : Z) (t : ptree unit) (K : kentry) : bool :=
match K with
| KWord (SA b k) w _ => if expr_eqb b spb then negb (Z.leb (k + Z.of_nat w) spk) else true
| KZero (SA b k) (ELit n) | KBlob (SA b k) (ELit n) _ | KFill (SA b k) (ELit n) _ | KUnk (SA b k) (ELit n) =>
if expr_eqb b spb then negb (Z.leb (k + n) spk) else true
| KRange e _ _ => ealF t e
| KAlign e _ => ealF t e
| KDisj a1 n1 a2 n2 => if ealF t (a_base a1) then if ealF t n1 then if ealF t (a_base a2) then ealF t n2 else false else
false else false
| _ => true
end.
Definition cs_gcF (cs : acs) : acs :=
let '(spb, spk) := split_lit (reg cs 2) in
let live := live_varsF cs in
set_kn cs (List.filter (gc_entryF spb spk live) (kn cs)).
(* ---- the end of a call ---- *)
Definition after_callF (cs : acs) (ret : Z) (rv : option expr) (k' : list kentry) : option acs :=
let ss := a_ss cs in
let nx := s_next ss in
let sr1 := sr_fresh (s_regs ss) caller_saved nx in
let sr2 := match rv with Some e => sr_upd sr1 10 e | None => sr1 end in
if (if fresh_okF cs then if knltF nx k' then match rv with Some e => vltF nx e | None => true end else false else false)
then Some (with_ss cs (mk_ss ret sr2 k' (nx + NCS)))
else None.
End V.
(* ---- the store log carried into the knowledge (YK0d.v) ---- *)
Fixpoint stfs_go (bc : bctx) (l : list sentry) (t : ntab) : list stf * ntab :=
match l with
| [] => ([], t)
| SE a w v :: r =>
let '(q, t1) := intern bc t (a_base a) in let '(bid, bi) := q in
let '(sfs, t2) := stfs_go bc r t1 in (mk_stf a w v bid (bi_br bi) :: sfs, t2)
end.
Definition mk_stfs (bc : bctx) (log : list sentry) (t : ntab) : list stf * ntab := stfs_go bc (rev_append log []) t.
Definition afast (r : arow) (sf : stf) (i : kinf) : bool :=
match r, ki_m i with
| ARow r, Some m => rfast r sf (ki_k i) m
| AXRow x, None => xfast x sf
| _, _ => false
end.
Definition prune1f (bc : bctx) (sf : stf) (K : kentry) (i : kinf) (same : bool) (br2 : option (Z * Z)) (r : arow) :
pk_res :=
if same then
if (if ki_nm i then match ki_m i with Some m => sapart sf (ki_k i) (ki_k i + m) | None => false end else false) then
PKeep
else prune1pcK bc sp0 (sf_a sf) (sf_w sf) (sf_v sf) K true br2
else if afast r sf i then PKeep
else prune1pcK bc (sf_sp bc sf) (sf_a sf) (sf_w sf) (sf_v sf) K false br2.
Fixpoint chainF (bc : bctx) (sfs : list stf) (K : kentry) (i : kinf) (kb : expr) (bid : positive) (br2 : option (Z * Z))
(r : arow) : list kentry :=
match sfs with
| [] => [K]
| sf :: rest =>
match prune1f bc sf K i (Pos.eqb bid (sf_bid sf)) br2 r with
| PKeep => chainF bc rest K i kb bid br2 r
| PRepl l =>
flat_map (fun K' => match kbase K' with
| Some kb' => if expr_eqb kb' kb then chainF bc rest K' (kpos K') kb bid br2 (is_arow r)
else chain_slow bc (map (slowsx bc) rest) [K']
| None => chain_slow bc (map (slowsx bc) rest) [K']
end) l
end
end.
(* the same over a list of the stores that can meet K, each with the stores after it *)
Fixpoint chainFF (bc : bctx) (fl : list (stf * list stf)) (K : kentry) (i : kinf) (kb : expr) (bid : positive)
(br2 : option (Z * Z)) (r : arow) : list kentry :=
match fl with
| [] => [K]
| (sf, rest) :: fl' =>
match prune1f bc sf K i (Pos.eqb bid (sf_bid sf)) br2 r with
| PKeep => chainFF bc fl' K i kb bid br2 r
| PRepl l =>
flat_map (fun K' => match kbase K' with
| Some kb' => if expr_eqb kb' kb then chainF bc rest K' (kpos K') kb bid br2 (is_arow r)
else chain_slow bc (map (slowsx bc) rest) [K']
| None => chain_slow bc (map (slowsx bc) rest) [K']
end) l
end
end.
(* a piece of the image *)
Fixpoint chainI (bc : bctx) (sfs : list stf) (lo hi : Z) (r : row) : list kentry :=
match sfs with
| [] => [KImg lo hi]
| sf :: rest =>
let k := a_off (sf_a sf) in
if is_lit0 (a_base (sf_a sf)) then
let h1 := Z.min k hi in let l2 := Z.max lo (k + sf_n sf) in
(if Z.ltb lo h1 then chainI bc rest lo h1 r else []) ++ (if Z.ltb l2 hi then chainI bc rest l2 hi r else [])
else if (if Z.ltb (hi - lo) (2 ^ 64) then rfast r sf lo (zlit64 (hi - lo)) else false) then chainI bc rest lo hi r
else chain_slow bc (map (slowsx bc) rest) (pk_list (KImg lo hi)
(prune1pcK bc (sf_sp bc sf) (sf_a sf) (sf_w sf) (sf_v sf) (KImg lo hi) false None))
end.
(* the same over a list of the stores that can meet the piece *)
Fixpoint chainIF (bc : bctx) (fl : list (stf * list stf)) (lo hi : Z) (r : row) : list kentry :=
match fl with
| [] => [KImg lo hi]
| (sf, rest) :: fl' =>
let k := a_off (sf_a sf) in
if is_lit0 (a_base (sf_a sf)) then
if (if Z.ltb lo hi then sapart sf lo hi else false) then chainIF bc fl' lo hi r else
let h1 := Z.min k hi in let l2 := Z.max lo (k + sf_n sf) in
(if Z.ltb lo h1 then chainI bc rest lo h1 r else []) ++ (if Z.ltb l2 hi then chainI bc rest l2 hi r else [])
else if (if Z.ltb (hi - lo) (2 ^ 64) then rfast r sf lo (zlit64 (hi - lo)) else false) then chainIF bc fl' lo hi r
else chain_slow bc (map (slowsx bc) rest) (pk_list (KImg lo hi)
(prune1pcK bc (sf_sp bc sf) (sf_a sf) (sf_w sf) (sf_v sf) (KImg lo hi) false None))
end.
Definition mk_glF (rs : ptree row) (bnds : gtab) (sfs : list stf) : ptree gflF :=
pt_map (fun g => (g, mk_flF (row_at rs (fst (fst g))) g sfs)) bnds.
Fixpoint storesF (bc : bctx) (rs : ptree row) (sfs : list stf) : list kentry :=
match sfs with
| [] => []
| sf :: newer => storesF bc rs newer ++ chainF bc newer (sfK sf) (sfI sf) (a_base (sf_a sf)) (sf_bid sf) (sf_br sf)
(ARow (row_at rs (sf_bid sf)))
end.
Fixpoint storesM (bc : bctx) (r : row) (sfs : list stf) : list kentry * cellt :=
match sfs with
| [] => ([], PTLeaf)
| sf :: newer =>
let '(rr, t) := storesM bc r newer in
let k := a_off (sf_a sf) in
let own := if incell k (sf_n sf) then chainFF bc (bkt t (ckey k)) (sfK sf) (sfI sf) (a_base (sf_a sf)) (sf_bid sf)
(sf_br sf) (ARow r)
else chainF bc newer (sfK sf) (sfI sf) (a_base (sf_a sf)) (sf_bid sf) (sf_br sf) (ARow r) in
(rev_append own rr, cl_add k (sf_n sf) (sf, newer) t)
end.
Definition entry1 (bc : bctx) (sfs : list stf) (rs : ptree row) (gl : ptree gflF) (ct : option (positive * cellt))
(K : kentry) (ei : einfo) (m : Z) : list kentry :=
let nm := knorm K in
let i := KI (ei_k ei) (Some m) nm in
match (if nm then match ct with Some (b0, t) => if Pos.eqb b0 (ei_bid ei) then if incell (ei_k ei) m then Some
(bkt t (ckey (ei_k ei))) else None else None | None => None end else None) with
| Some fl => chainFF bc fl K i (ei_kb ei) (ei_bid ei) (ei_br ei) ANo
| None =>
match (if nm then pt_get gl (ei_gid ei) else None) with
| Some (g, fl) =>
if inb g ei then
match fl with [] => [K] | _ => chainFF bc fl K i (ei_kb ei) (ei_bid ei) (ei_br ei) (ARow (row_at rs (ei_bid ei))) end
else chainF bc sfs K i (ei_kb ei) (ei_bid ei) (ei_br ei) (ARow (row_at rs (ei_bid ei)))
| None => chainF bc sfs K i (ei_kb ei) (ei_bid ei) (ei_br ei) (ARow (row_at rs (ei_bid ei)))
end
end.
Definition xr_of (bc : bctx) (sbs : list sbase) (K : kentry) (ei : einfo) : arow :=
match K with
| KZero _ len | KUnk _ len | KFill _ len _ | KBlob _ len _ => if is_lit_b len then ANo else AXRow
(mk_xrow bc sbs (ei_kb ei) (ei_k ei) len (ei_br ei))
| _ => ANo end.
Fixpoint entriesF (bc : bctx) (sbs : list sbase) (sfs : list stf) (rs : ptree row) (gl : ptree gflF)
(ct : option (positive * cellt))
(kn : list kentry) (infos : list (option einfo)) : list kentry :=
match kn, infos with
| K :: rest, oi :: irest =>
match oi with
| Some ei =>
match K with
| KImg lo hi =>
match (if Z.ltb lo hi then pt_get gl (ei_gid ei) else None) with
| Some (g, fl) => if inb g ei then match fl with [] => [K] | _ => chainIF bc fl lo hi (row_at rs (ei_bid ei)) end
else chainI bc sfs lo hi (row_at rs (ei_bid ei))
| None => chainI bc sfs lo hi (row_at rs (ei_bid ei))
end
| _ =>
match ei_m ei with
| Some m => entry1 bc sfs rs gl ct K ei m
| None => chainF bc sfs K (KI (ei_k ei) None (knorm K)) (ei_kb ei) (ei_bid ei) (ei_br ei) (xr_of bc sbs K ei)
end
end ++ entriesF bc sbs sfs rs gl ct rest irest
| None => K :: entriesF bc sbs sfs rs gl ct rest irest
end
| _, _ => []
end.
Definition carryF (bc : bctx) (d : dctx) (log : list sentry) (kn : list kentry) : list kentry :=
let '(sfs, t0) := mk_stfs bc log nt_empty in
let '(q, gs) := scan_entries bc kn t0 gst_empty in
let '(infos, t1) := q in
let sbs := mk_sbases bc d sfs [] in
let rs := pt_map (fun bi => mk_row bc d sbs (bi_base bi) (bi_br bi)) (nt_info t1) in
let gl := mk_glF rs (gs_bnds gs) sfs in
match mono_id sfs with
| Some b0 => let '(rr, ct) := storesM bc (row_at rs b0) sfs in rev_append rr
(entriesF bc sbs sfs rs gl (Some (b0, ct)) kn infos)
| None => storesF bc rs sfs ++ entriesF bc sbs sfs rs gl None kn infos
end.
Definition carryKF (bc : bctx) (d : dctx) (log : list sentry) (kn : list kentry) : list kentry :=
match log with [] => kn | _ => carryF bc d log kn end.
(* ---- a load looked up in the knowledge and in the log (YK0d.v) ---- *)
Definition know_lookupA0F (bc : bctx) (kf : kxf) (segs : list Segment) (rb : expr) (rk : Z)
(n : nat) (sx : bool) (hints : list bool) (acc : list sidecond) : lres :=
match (match hints, n with [], S _ => is_lit0 rb | _, _ => false end) with
| true => let e := rk + Z.of_nat n in
know_lookupA0B bc segs (kx_merge (xsel rk e (bkt (kf_gran kf) (kx_gkey (gran rk)))) (xsel rk e (kf_w0 kf))) rb rk n sx
hints acc
| false => know_lookupA0I bc (kf_kx kf) segs rb rk n sx hints acc
end.
Definition know_lookupF (bc : bctx) (kf : kxf) (segs : list Segment) (kn : list kentry) (rb : expr) (rk : Z)
(n : nat) (sx : bool) (hints : list bool) (acc : list sidecond) : lres :=
match know_lookupA0F bc kf segs rb rk n sx hints acc with
| LMiss acc' hints' =>
match know_bytes_lit segs kn rb rk n with
| Some bs => LHit (lit_of_bytes sx n bs) acc' hints'
| None => LMiss acc' hints'
end
| r => r
end.
Fixpoint log_lookupF (bc : bctx) (d : dctx) (cc : lkcache) (log : list sentry) (rb : expr) (rk : Z) (n : nat)
(sx : bool)
(hints : list bool) (acc : list sidecond) : lres :=
match log with
| [] => LMiss acc hints
| SE (SA kb kk) w v :: rest =>
match rel_lit rb rk (Z.of_nat n) kb kk (Z.of_nat w) with
| RInside dl => LHit (mkExt sx (Z.to_nat dl) n v) acc hints
| RDisjoint => log_lookupF bc d cc rest rb rk n sx hints acc
| RPartial => match log_bytes_lit log rb rk n with
| Some bs => LHit (lit_of_bytes sx n bs) acc hints
| None => LStuck
end
| RUnknown =>
let '(pd, cc') := lk_get bc d rb kb cc in
if (if fast pd rk (Z.of_nat n) kk (Z.of_nat w) then true else ranges_apartB bc rb rk (Z.of_nat n) kb kk (Z.of_nat w))
then log_lookupF bc d cc' rest rb rk n sx hints acc
else
match hints with
| false :: _ => LStuck
| _ => log_lookupF bc d cc' rest rb rk n sx (tl hints)
(SCDisj (SA rb rk) (elen n) (SA kb kk) (elen w) :: acc)
end
end
end.
Definition lookF (bc : bctx) (d : dctx) (lx : lidx) : lktype := lookG (log_lookupF bc d (LkC None [])) lx.
(* ---- the block run (YK0d.v, YK09.v) ---- *)
Fixpoint execF (d : dctx) (wrs : wrix) (segs : list Segment) (bc : bctx) (kf : kxf) (t : itab) (K : nat) (fuel : nat)
(first : bool) (stops : list Z)
(lx : lidx) (ss : sym_state) (ck : sym_state) : sym_state :=
match fuel with
| O => if s_clean ss then ss else ck
| S f =>
if (negb first && existsb (Z.eqb (s_pc ss)) stops)%bool then (if s_clean ss then ss else ck) else
match itab_lookup t (s_pc ss) with
| None => if s_clean ss then ss else ck
| Some i =>
match stepXG (lookF bc d lx) (know_lookupF bc kf) (storeokX bc wrs lx) segs bc (kf_kx kf) K i ss with
| SOk ss' [] _ => execF d wrs segs bc kf t K f false stops (lx_step bc d wrs i ss' lx) ss'
(if s_clean ss' then ss' else ck)
| _ => if s_clean ss then ss else ck
end
end
end.
Definition run_blockF (segs : list Segment) (IT : itab) (nx0 : nat) (K : nat) (fuel : nat) (stops : list Z) (cs : acs) :
option acs :=
if fresh_okF nx0 cs then
let ss := a_ss cs in
let fk := facts_of (s_know ss) in
let bc := mkbc fk in
let d := mk_dctx fk in
let wrs := mk_wrix fk in
let kf := mk_kxf (mk_kix (s_know ss)) in
let s1 := clr (SS (s_pc ss) (s_regs ss) [] (s_know ss) (s_next ss)) in
let ss' := execF d wrs segs bc kf IT K fuel true stops (lx0 bc wrs) s1 s1 in
Some (with_ss cs (mk_ss (s_pc ss') (s_regs ss') (carryKF bc d (s_log ss') (s_know ss')) (s_next ss')))
else None.
Definition run_block_gcF (segs : list Segment) (IT : itab) (nx0 : nat) (K : nat) (fuel : nat) (stops : list Z)
(cs : acs) : option acs :=
match run_blockF segs IT nx0 K fuel stops cs with Some cs' => Some (cs_gcF nx0 cs') | None => None end.
(* ---- the entries kept at a granted mmap, and those that a write to a range leaves (YK09.v, YA01.v) ---- *)
Definition kn_havocF (k : list kentry) (ub : expr) (uk : Z) (un : expr) : list kentry :=
let bc := mkbc k in let sp := mk_sprepB bc ub uk un in
match mk_rdo bc ub uk un with
| Some r => kfl bc r (havoc1pB bc sp ub uk un) PTLeaf k
| None => List.flat_map (havoc1pB bc sp ub uk un) k
end.
Section N.
Variable A : atable.
(* ---- the entries kept at a granted mmap ---- *)
Fixpoint inside_mapsF (bc : bctx) (ms : list amap) (b : expr) (off : Z) (len : expr) : bool :=
match ms with
| [] => false
| m :: rest => if (if is_fog m then false else xinsideB bc b off len (am_base m) 0 (am_len m)) then true else
inside_mapsF bc rest b off len
end.
Definition safe_range_gF (bc : bctx) (ms : list amap) (b : expr) (off : Z) (len : expr) : bool :=
if (if Z.leb STACK_LO off then expr_eqb b e_sp0 else false) then true
else if match xhiB bc len, base_rangeB bc b with
| Some lh, Some (lo, hi) => if Z.leb (img_lo A) (lo + off) then Z.leb (hi + off + lh) (img_hi A) else false
| _, _ => false
end then true else inside_mapsF bc ms b off len.
Definition grant_keep_gF (bc : bctx) (ms : list amap) (K : kentry) : bool :=
match K with
| KWord (SA b o) w _ => if Nat.leb w 8 then safe_range_gF bc ms b o (ELit (Z.of_nat w)) else false
| KZero (SA b o) l | KBlob (SA b o) l _ | KWr (SA b o) l | KFill (SA b o) l _ | KUnk (SA b o) l => safe_range_gF bc ms b
o l
| _ => true
end.
Definition keep_lendF (bc : bctx) (ms : list amap) (K : kentry) : bool :=
match K with
| KZero (SA b o) l | KWr (SA b o) l | KUnk (SA b o) l | KBlob (SA b o) l _ | KFill (SA b o) l _ =>
match mkAlu Instr.ALU_ADD (eaddz b o) l, base_rangeB bc b with
| ELit zend, Some (blo, _) =>
((0 <? zend) && (zend <? two64)
&& existsb (fun m => negb (is_fog m)
&& match am_base m, am_len m with
| ELit mb, ELit ml => (0 <=? mb) && (0 <=? ml) && (mb + ml <? two64) && (mb <=? blo + o) && (zend <=? mb + ml)
| _, _ => false
end) ms)%bool
| _, _ => false
end
| _ => false
end.
Definition kn_grant_filter_g2F (kctx k : list kentry) (ms : list amap) (nb ne : expr) : list kentry :=
let bk := bcf k in let bx := bcf kctx in let sp := mk_sprepB bx nb 0 ne in let rd := mk_rdo bx nb 0 ne in
kimg_clip A (List.filter (fun K => if grant_keep_gF bk ms K then true else if kap_F bx rd sp nb 0 ne K then true else
keep_lendF bk ms K) k).
(* ---- the guarded fill of a shadow range (YA01.v) ---- *)
Definition vis_okF (bc : bctx) (rd : option rdesc) (ms : list amap) (mL mG mH : amap) (db : expr) (dk : Z) (ne : expr)
(p : expr * expr) : bool :=
if pair_eqb stack_side p then true else
let '(pb, pk) := split_lit (fst p) in
if match base_rangeB bc pb, xloB bc (snd p), xhiB bc (snd p) with
| Some (lo, hi), Some nl, Some nh => (Z.leb 0 (lo + pk) && Z.leb (hi + pk + nh) two64 && Z.ltb 0 nl)%bool
| _, _, _ => false
end then
if apart_rF bc rd pb pk (snd p) db dk ne then
if match xhiB bc (fst p), xhiB bc (snd p), base_rangeB bc db with
| Some ph, Some lh, Some (dlo, _) => ((0 <=? ph) && (0 <=? lh) && (shadow_off A + (ph + lh) / 8 <=? dlo + dk))%bool
| _, _, _ => false
end then true
else existsb (fun m => if (negb (is_fog m) && negb (amap_eqb m mL) && negb (amap_eqb m mG) && negb (amap_eqb m mH))%bool
then xinsideB bc pb pk (snd p) (am_base m) 0 (am_len m) else false) ms
else false else false.
Definition ghost_okF (bc : bctx) (rd : option rdesc) (db : expr) (dk : Z) (ne : expr) (q : expr * expr) : bool :=
let '(qb, qk) := split_lit (fst q) in (flat_xB bc qb qk (snd q) && apart_rF bc rd qb qk (snd q) db dk ne)%bool.
Definition spad_condzF (bc : bctx) (cs : acs) (db : expr) (dk : Z) (ne cb : expr) (ck : Z) (cn : expr) (mL mG mH : amap)
(hb hl plo phi nhi nlo : Z) : bool :=
let k := kn cs in let rd := mk_rdo bc db dk ne in
(negb (is_fog mH) && mkind_eqb (am_kind mH) KRWLAZY
&& (0 <=? hb) && (hb + hl <? two64) && (hb <=? plo + P0k A) && (shadow_off A + 17592186044416 <=? hb + hl) &&
(0 <=? plo + P0k A)
&& Z.eqb (shadow_off A mod 4096) 0
&& (0 <? nlo) && (nhi <=? 2 ^ 40)
&& flat_xB bc db dk ne
&& Z.leb 12 (ealignB bc (escale 8 (eaddz db (dk - shadow_off A))))
&& lin_ge0B bc [(escale 8 (eaddz db (dk - shadow_off A)), 4095)] [(e_sp0, STACK_LO)]
&& lin_ge0B bc [(db, dk)] [(P0b, P0k A)]
&& lin_ge0B bc [(cb, ck); (cn, 0)] [(db, dk); (ne, 0)]
&& existsb (pair_eqb stack_side) (a_vis cs)
&& flat_xB bc cb ck cn && kwritable_x k k cb ck cn
&& existsb (kentry_eqb (KZero (SA cb ck) cn)) k
&& forallb (vis_okF bc rd (a_maps cs) mL mG mH db dk ne) (a_vis cs)
&& forallb (ghost_okF bc rd db dk ne) (a_ghost cs))%bool.
Variable nx0 : nat.
Definition spad_fillzF (cs : acs) (entry cmax : Z) : option acs :=
if negb (Z.eqb (pc cs) entry) then None else
match ret_lit cs, reg_lit cs 11, spad_parse A (a_maps cs) with
| Some ret, Some c, Some (hb, hl, mL, mG, mH) =>
let k := kn cs in
let dst := reg cs 10 in let ne := reg cs 12 in
let '(db, dk) := split_lit dst in
if negb (Z.eqb (c mod 256) 0 && Z.ltb c cmax && Z.leb 0 c)%bool then None else
let bc := bcf k in
let '(cb, ck, cn) := shadow_of A k (fst stack_side) (snd stack_side) in
match base_rangeB bc P0b, xhiB bc ne, xloB bc ne with
| Some (plo, phi), Some nhi, Some nlo =>
if spad_condzF bc cs db dk ne cb ck cn mL mG mH hb hl plo phi nhi nlo
then after_callF nx0 cs ret (Some dst) k
else None
| _, _, _ => None
end
| _, _, _ => None
end.
End N.
(* ---- the nodes of the checker (YA0c.v) ---- *)
Definition node_mmap2gF := node_mmap2gG kn_grant_filter_g2F.
Definition summary_fillF := summary_fillG kn_havocF after_callF.
Definition summary_copyF := summary_copyG kn_havocF after_callF.
Definition node_xF (segs : list Segment) (A : atable) (nx0 : nat) (rz : Z) (x : xnode) (args : list expr) (cs : acs) :
option acs :=
match x with
| XIMemset => match spad_fillzF A nx0 cs (x_imemset A) 256 with Some cs' => Some cs' | None =>
match spad_fill0 A nx0 cs (x_imemset A) 256 with Some cs' => Some cs' | None => summary_fillF A nx0 cs (x_imemset A) 256
end end
| XMemset => match spad_fillzF A nx0 cs (x_memset A) two64 with Some cs' => Some cs' | None =>
match spad_fill0 A nx0 cs (x_memset A) two64 with Some cs' => Some cs' | None => summary_fillF A nx0 cs (x_memset A)
two64 end end
| XIMemcpy => summary_copyF segs A nx0 cs (x_imemcpy A)
| XMemcpy => summary_copyF segs A nx0 cs (x_memcpy A)
| _ => node_x segs A nx0 rz x args cs
end.
(* ==== lemmas ==== *)
Lemma chain_slow_flat : forall bc sxs l, chain_slow bc sxs l = flat_map (fun K => chain_slow bc sxs [K]) l.
Proof.
intros bc sxs. induction sxs as [|sx rest IH]; intros l.
- cbn. induction l as [|x r IHl]; [reflexivity|]. cbn. rewrite <- IHl. reflexivity.
- cbn [chain_slow]. rewrite IH, flat_map_flat_map. apply flat_map_ext. intros K. cbn [flat_map].
rewrite app_nil_r, <- IH. reflexivity.
Qed.
Lemma prune1pcK_B : forall bc sp wa w wv K br2 same,
(match kbase K with Some kb => same = expr_eqb kb (a_base wa) | None => True end) ->
pk_list K (prune1pcK bc sp wa w wv K same br2) = fst (fst (prune1pcB bc sp wa w wv K [] br2)).
Proof.
intros bc sp wa w wv K br2 same H.
destruct K as [[kb kk] w' v|[kb kk] len|[kb kk] len bk|lo hi|e' m'|e' lo' hi'|[eb ek] en|c1 m1 c2 m2|[kb kk] len
fc|[kb kk] len];
cbn [kbase] in H; try subst same; unfold prune1pcK, prune1pcB, prune1pB, prune_zfB, kzero_cutB, kfill_cutB, kunk_cutB;
cbn [a_base a_off]; pk_crush.
Qed.
Lemma chainK2_slow : forall bc sxs K okb same_of br2,
Forall (fun sx => sx_sp sx = mk_sprepB bc (a_base (sx_a sx)) (a_off (sx_a sx)) (elen (sx_w sx))) sxs ->
okb = kbase K ->
match okb with
| Some kb => br2 = base_rangeB bc kb /\ Forall (fun sx => same_of (sx_bid sx) = expr_eqb kb (a_base (sx_a sx))) sxs
| None => br2 = None
end ->
chainK2 bc sxs K okb same_of br2 = chain_slow bc sxs [K].
Proof.
intros bc sxs. induction sxs as [|sx rest IH]; intros K okb same_of br2 HS Hokb HK; [reflexivity|].
apply Forall_cons_iff in HS as [H1 HS]. cbn [chainK2 chain_slow flat_map]. rewrite app_nil_r.
unfold g1cB at 1.
assert (E : pk_list K (prune1pcK bc (sx_sp sx) (sx_a sx) (sx_w sx) (sx_v sx) K (same_of (sx_bid sx)) br2)
= fst (fst (prune1pcB bc (sx_sp sx) (sx_a sx) (sx_w sx) (sx_v sx) K [] (obrB bc K)))).
{ unfold obrB. rewrite <- Hokb. destruct okb as [kb|].
- destruct HK as [-> HK]. apply Forall_cons_iff in HK as [HK1 HK]. apply prune1pcK_B. rewrite <- Hokb. exact HK1.
- subst br2. apply prune1pcK_B. rewrite <- Hokb. exact I. }
destruct (prune1pcK _ _ _ _ _ K _ br2) as [|l]; cbn [pk_list] in E; rewrite <- E.
- apply IH; [exact HS|exact Hokb|]. destruct okb as [kb|]; [|exact HK].
destruct HK as [Hbr HK]. apply Forall_cons_iff in HK as [_ HK]. exact (conj Hbr HK).
- destruct okb as [kb|]; [|reflexivity]. rewrite (chain_slow_flat _ rest l).
apply flat_map_ext. intros K'.
destruct (kbase K') as [kb'|] eqn:HB'; [|reflexivity].
destruct (expr_eqb kb' kb) eqn:EQ; [|reflexivity].
apply p_expr_eqb_eq in EQ. subst kb'.
apply IH; [exact HS|symmetry; exact HB'|].
destruct HK as [Hbr HK]. apply Forall_cons_iff in HK as [_ HK]. exact (conj Hbr HK).
Qed.
Lemma chain_slow_app : forall bc sxs l1 l2, chain_slow bc sxs (l1 ++ l2) = chain_slow bc sxs l1 ++ chain_slow bc sxs l2.
Proof. intros. rewrite (chain_slow_flat _ _ (l1 ++ l2)), flat_map_app', <- !chain_slow_flat. reflexivity. Qed.
Lemma entriesG_slow : forall bc t sxs bnds kn infos, NTI bc t -> Forall (SX_OK bc t) sxs -> Forall2 (EINF bc t) kn infos
->
entriesG bc sxs (mk_gl bnds sxs) kn infos = chain_slow bc sxs kn.
Proof.
intros bc t sxs bnds kn infos HT HS HF.
assert (HSP : Forall (fun sx => sx_sp sx = mk_sprepB bc (a_base (sx_a sx)) (a_off (sx_a sx)) (elen (sx_w sx))) sxs).
{ apply Forall_impl with (P := SX_OK bc t); [|exact HS]. intros sx (_ & _ & X). exact X. }
induction HF as [|K oi rest irest HK HF IH]; [rewrite chain_slow_flat; reflexivity|].
cbn [entriesG]. change (K :: rest) with ([K] ++ rest). rewrite chain_slow_app, IH. f_equal.
destruct oi as [ei|]; cbn [EINF] in HK.
- destruct HK as (HD & HIn & Hbr).
assert (FULL : chainK2 bc sxs K (kbase K) (match kbase K with Some _ => Pos.eqb (ei_bid ei) | None => fun _ => false
end)
(match kbase K with Some _ => ei_br ei | None => None end) = chain_slow bc sxs [K]).
{ apply chainK2_slow; [exact HSP|reflexivity|]. destruct (kbase K) as [kb|] eqn:HB; [|reflexivity].
destruct (kdescr_kbase _ _ _ _ HD) as [HB'|(lo & hi & -> & _ & _)]; [|discriminate HB]. rewrite HB in HB'.
injection HB' as ->.
split; [exact Hbr|]. apply Forall_impl with (P := SX_OK bc t); [|exact HS]. intros sx (H1 & _).
exact (nt_same_eq _ _ _ _ _ _ HT HIn H1). }
unfold mk_gl. rewrite pt_get_map. destruct (pt_get bnds (ei_gid ei)) as [g|]; [|exact FULL].
destruct (inb g ei) eqn:Hinb; [|exact FULL]. rewrite <- FULL. apply chainKF_eq. intros sx Hsx Hv.
assert (Hm : exists m, ei_m ei = Some m).
{ unfold inb in Hinb. destruct (ei_m ei) as [m|]; [exists m; reflexivity|discriminate]. }
destruct Hm as [m Hm].
destruct (verdict_inb_num _ _ _ _ Hv Hinb Hm) as (Hne & lo1 & hi1 & lo2 & hi2 & Hsp & Hbr2 & Hnum).
pose proof (proj1 (Forall_forall _ _) HS sx Hsx) as (SXin & _). rewrite Hm in HD.
destruct (kdescr_kbase _ _ _ _ HD) as [HB|(lo & hi & -> & Hkb & Hk)].
+ rewrite HB, Hne, Hbr. eapply prune1pcK_keep_based; [exact HB|exact HD|exact Hsp| |exact Hnum]. rewrite <- Hbr.
exact Hbr2.
+ cbn [kbase]. rewrite Hkb, Hk in *.
eapply prune1pcK_keep_img; [exact HD| |exact Hsp|rewrite <- Hbr; exact Hbr2|exact Hnum].
rewrite <- (nt_same_eq _ _ _ _ _ _ HT HIn SXin). exact Hne.
- apply chainK2_slow; [exact HSP|symmetry; apply kdescr_None_kbase; exact HK|reflexivity].
Qed.
Lemma know_skip : forall bc segs K rest rk n sx acc, khit rk (rk + Z.of_nat (S n)) K = false ->
know_lookupA0B bc segs (K :: rest) (ELit 0) rk (S n) sx [] acc = know_lookupA0B bc segs rest (ELit 0) rk (S n) sx []
acc.
Proof.
intros bc segs K rest rk n sx acc HC. cbn [know_lookupA0B]. unfold khit in HC.
assert (G : forall lo hi, lit0_extent K = Some (lo, hi) -> hi <= rk \/ rk + Z.of_nat (S n) <= lo).
{ intros lo hi E. rewrite E in HC. destruct (Z.leb_spec (rk + Z.of_nat (S n)) lo); [right; assumption|]. destruct
(Z.leb_spec hi rk); [left; assumption|discriminate]. }
destruct (lit0_extent K) as [[lo0 hi0]|] eqn:EX; [|discriminate]. specialize (G _ _ eq_refl). clear HC.
assert (NN : 0 < Z.of_nat (S n)) by lia.
assert (R : forall kk kl, (kk + kl <= rk \/ rk + Z.of_nat (S n) <= kk) -> rel_lit (ELit 0) rk (Z.of_nat (S n)) (ELit 0)
kk kl = RDisjoint).
{ intros kk kl H. rewrite rel_lit_same.
replace (Z.leb kk rk && Z.leb (rk + Z.of_nat (S n)) (kk + kl))%bool with false.
- replace (Z.leb (rk + Z.of_nat (S n)) kk || Z.leb (kk + kl) rk)%bool with true; [reflexivity|].
symmetry. apply orb_true_iff. destruct H; [right|left]; apply Z.leb_le; lia.
- symmetry. apply andb_false_iff. destruct H; [right|left]; apply Z.leb_gt; lia. }
destruct K as [[kb kk] w v|[kb kk] len|[kb kk] len bk|lo hi|e m|e lo hi|a wn|a1 n1 a2 n2|[kb kk] len c|[kb kk] len]; cbn
[lit0_extent] in EX; try discriminate.
- destruct kb as [z| | | | | | |]; try discriminate. destruct z; try discriminate. injection EX as <- <-.
rewrite R by lia. reflexivity.
- destruct kb as [z| | | | | | |]; try discriminate. destruct z; try discriminate.
destruct len as [l0| | | | | | |]; try discriminate.
injection EX as <- <-. rewrite zmod64_eq in G. rewrite R by lia. reflexivity.
- destruct kb as [z| | | | | | |]; try discriminate. destruct z; try discriminate.
destruct len as [l0| | | | | | |]; try discriminate.
injection EX as <- <-. rewrite zmod64_eq in G. rewrite kx_expr_eqb_refl.
destruct (Z.leb_spec kk rk) as [H1|H1]; [|reflexivity].
destruct (Z.leb_spec (rk + Z.of_nat (S n)) (kk + (l0 mod 2 ^ 64))) as [H2|H2]; [exfalso; lia|].
destruct (Z.leb_spec (kk + (l0 mod 2 ^ 64)) rk) as [H3|H3]; [reflexivity|exfalso; lia].
- injection EX as <- <-. destruct (Z.leb lo rk && Z.leb (rk + Z.of_nat (S n)) hi)%bool eqn:E; [|reflexivity].
exfalso. apply andb_prop in E as [E1 E2]. apply Z.leb_le in E1. apply Z.leb_le in E2. lia.
- destruct kb as [z| | | | | | |]; try discriminate. destruct z; try discriminate.
destruct len as [l0| | | | | | |]; try discriminate.
injection EX as <- <-. rewrite zmod64_eq in G. cbv zeta. rewrite R by lia. reflexivity.
Qed.
Lemma know_filter : forall bc segs l rk n sx acc,
know_lookupA0B bc segs (List.filter (khit rk (rk + Z.of_nat (S n))) l) (ELit 0) rk (S n) sx [] acc = know_lookupA0B bc
segs l (ELit 0) rk (S n) sx [] acc.
Proof.
intros bc segs l rk n sx. induction l as [|K rest IH]; intros acc; [reflexivity|].
cbn [List.filter]. destruct (khit rk (rk + Z.of_nat (S n)) K) eqn:HC.
- cbn [know_lookupA0B]. rewrite !IH.
destruct K as [[kb kk] w v|[kb kk] len|[kb kk] len bk|lo hi|e m|e lo hi|a wn|a1 n1 a2 n2|[kb kk] len c|[kb kk] len]; try
reflexivity.
- rewrite know_skip by exact HC. apply IH.
Qed.
Lemma shares_lit : forall z e, shares_var (ELit z) e = false.
Proof.
intros z e. induction e as [z1|v|op e1 IH1 e2 IH2|op e1 IH1 e2 IH2|op e1 IH1 e2 IH2|op e1 IH1 e2 IH2|sx lo n e1 IH1|sx k
i n]; cbn [shares_var]; try reflexivity;
try (rewrite IH1, IH2; reflexivity); try exact IH1.
Qed.
Lemma know_dead : forall bc segs K rest rk n sx acc, klive K = false ->
know_lookupA0B bc segs (K :: rest) (ELit 0) rk (S n) sx [] acc = know_lookupA0B bc segs rest (ELit 0) rk (S n) sx []
acc.
Proof.
intros bc segs K rest rk n sx acc H. cbn [know_lookupA0B].
assert (G : forall kb kk m, novars kb = false -> xinsideB bc (ELit 0) rk m kb kk m = false /\ forall l, xinsideB bc
(ELit 0) rk m kb kk l = false).
{ intros kb kk m N. unfold xinsideB. rewrite shares_lit, N. split; [reflexivity|]. intros l. reflexivity. }
assert (R : forall kb kk kl, novars kb = false -> rel_lit (ELit 0) rk (Z.of_nat (S n)) kb kk kl = RUnknown).
{ intros kb kk kl N. apply rel_lit_other. destruct kb; try reflexivity. discriminate N. }
destruct K as [[kb kk] w v|[kb kk] len|[kb kk] len bk|lo hi|e m|e lo hi|a wn|a1 n1 a2 n2|[kb kk] len c|[kb kk] len]; try
discriminate; cbn [klive] in H; cbv zeta;
(destruct (G kb kk (elen (S n)) H) as [_ G1]; rewrite G1; destruct len; try rewrite R by exact H; reflexivity).
Qed.
Lemma live_filter : forall bc segs l rk n sx acc,
know_lookupA0B bc segs (List.filter klive l) (ELit 0) rk (S n) sx [] acc = know_lookupA0B bc segs l (ELit 0) rk (S n) sx
[] acc.
Proof.
intros bc segs l rk n sx. induction l as [|K rest IH]; intros acc; [reflexivity|].
cbn [List.filter]. destruct (klive K) eqn:HC.
- cbn [know_lookupA0B]. rewrite !IH.
destruct K as [[kb kk] w v|[kb kk] len|[kb kk] len bk|lo hi|e m|e lo hi|a wn|a1 n1 a2 n2|[kb kk] len c|[kb kk] len]; try
reflexivity.
- rewrite know_dead by exact HC. apply IH.
Qed.
Lemma stepBI_know : forall segs bc kx i ss scr ss' scs scr', sym_stepBI bc kx segs i ss scr = SOk ss' scs scr' -> s_know
ss' = s_know ss.
Proof.
intros segs bc kx i ss scr ss' scs scr' H. unfold sym_stepBI in H. cbv zeta in H.
destruct i;
repeat match type of H with
| SStop = _ => discriminate H
| SOk _ _ _ = _ => injection H as <- <- <-
| match ?x with _ => _ end = _ => destruct x
end; reflexivity.
Qed.
Lemma stepXBI_know : forall segs bc kx K i ss scr ss' scs scr', sym_stepXBI segs bc kx K i ss scr = SOk ss' scs scr' ->
s_know ss' = s_know ss.
Proof.
intros segs bc kx K i ss scr ss' scs scr' H. unfold sym_stepXBI in H.
destruct (sym_stepBI bc kx segs i ss scr) as [s1 sc1 sr1|] eqn:E; [|discriminate].
destruct (Nat.leb (s_next ss) (s_next s1)); [|discriminate]. injection H as <- _ _. rewrite cap_rd_know.
exact (stepBI_know _ _ _ _ _ _ _ _ _ E).
Qed.
(* ---- the extension nodes every target has, at the memory limit [L] (YA0h.v) ----
   YA0h.v's [XNG] is this at its library's own limit, by conversion. *)
(* The number of the extension node [xn_splitvis]: [XN_SPLITVIS] of each target's YA0h.v is the same. *)
Definition XNGL_SPLITVIS : nat := 64%nat.
Definition XNGL (L : Z) (segs : list Segment) (XN1 : nat -> list expr -> acs -> option acs) (id : nat)
(args : list expr) (cs : acs) : option acs :=
if Nat.eqb id XNGL_SPLITVIS then xn_splitvis L args cs else
match id with O => xn_havoccell NX0G segs args cs | S i => XN1 i args cs end.
