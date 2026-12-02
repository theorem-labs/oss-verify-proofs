(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/U/Z_tr_st7.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 153 of its 284 lines of code are new or changed and 132 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/Z_trstA6.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees TreesTab SendModel BitsModel BitsModel2 FillWinModel TrSmallModel CompressModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_trkit ZA_trrod ZA_tremit Z_bkit Z_bkit2 Z_trcbA1 Z_trcbA4 Z_trstA1 Z_trstA2 Z_trstA3 Z_trstA4 Z_trstA5.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_dkit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shzo ].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.Tac.simpl_arr_sizes ::=
  try match goal with |- context [length (u32s _)] => rewrite !u32s_length end;
  try match goal with |- context [length (u64s _)] => rewrite !u64s_length end;
  try match goal with |- context [length (upd _ _ _)] => rewrite !upd_length end.

Local Notation wz := (Z_to_bv 64).
Local Notation G_BV L := (wz (Z.shiftr (dl_As L + 5940) 3)) (only parsing).
Local Notation G_BB L := (wz (Z.shiftr (dl_As L + 5936) 3)) (only parsing).
Local Notation G_PD L := (wz (Z.shiftr (dl_As L + 40) 3)) (only parsing).
Local Notation G_PB L := (wz (Z.shiftr (dl_As L + 16) 3)) (only parsing).

Lemma st_step_keep : forall f X t mc n prevlen nextlen count mx mn,
  1 <= mn -> n <= mc -> count + 1 < mx -> nextlen = Len X t (n + 1) ->
  send_tree_loop (S f) X t mc n prevlen nextlen count mx mn = send_tree_loop f X t mc (n + 1) prevlen (Len X t (n + 1)) (count + 1) mx mn.
Proof.
  intros f X t mc n prevlen nextlen count mx mn Hmn Hn Hc E. rewrite send_loop_S by exact Hmn. cbv zeta.
  rewrite (proj2 (Z.leb_le _ _) Hn), (proj2 (Z.ltb_lt _ _) Hc), (proj2 (Z.eqb_eq _ _) E). reflexivity.
Qed.
Lemma st_step_emit : forall f X t mc n prevlen nextlen count mx mn,
  1 <= mn -> n <= mc -> (mx <= count + 1 \/ nextlen <> Len X t (n + 1)) ->
  send_tree_loop (S f) X t mc n prevlen nextlen count mx mn
  = send_tree_loop f (sbs_run X (st_calls X mn nextlen prevlen (count + 1))) t mc (n + 1) nextlen (Len X t (n + 1)) 0
      (fst (tree_counts nextlen (Len X t (n + 1)))) (snd (tree_counts nextlen (Len X t (n + 1)))).
Proof.
  intros f X t mc n prevlen nextlen count mx mn Hmn Hn Hc. rewrite send_loop_S by exact Hmn. cbv zeta.
  rewrite (proj2 (Z.leb_le _ _) Hn).
  replace ((count + 1 <? mx) && (nextlen =? Len X t (n + 1))) with false.
  2:{ symmetry. apply andb_false_iff. destruct Hc as [Hc|Hc]; [left; apply Z.ltb_ge; exact Hc| right; apply Z.eqb_neq; exact Hc]. }
  destruct (tree_counts nextlen (Len X t (n + 1))); reflexivity.
Qed.
Lemma st_ok_keep : forall P f X t mc n prevlen nextlen count mx mn,
  n <= mc -> count + 1 < mx -> nextlen = Len X t (n + 1) ->
  send_tree_ok P (S f) X t mc n prevlen nextlen count mx mn -> send_tree_ok P f X t mc (n + 1) prevlen (Len X t (n + 1)) (count + 1) mx mn.
Proof.
  intros P f X t mc n prevlen nextlen count mx mn Hn Hc E H. cbn [send_tree_ok] in H. cbv zeta in H.
  rewrite (proj2 (Z.leb_le _ _) Hn), (proj2 (Z.ltb_lt _ _) Hc), (proj2 (Z.eqb_eq _ _) E) in H. exact H.
Qed.
Lemma st_ok_emit : forall P f X t mc n prevlen nextlen count mx mn,
  n <= mc -> (mx <= count + 1 \/ nextlen <> Len X t (n + 1)) ->
  send_tree_ok P (S f) X t mc n prevlen nextlen count mx mn ->
  sbs_ok P X (st_calls X mn nextlen prevlen (count + 1))
  /\ send_tree_ok P f (sbs_run X (st_calls X mn nextlen prevlen (count + 1))) t mc (n + 1) nextlen (Len X t (n + 1)) 0
       (fst (tree_counts nextlen (Len X t (n + 1)))) (snd (tree_counts nextlen (Len X t (n + 1)))).
Proof.
  intros P f X t mc n prevlen nextlen count mx mn Hn Hc H. cbn [send_tree_ok] in H. cbv zeta in H.
  rewrite (proj2 (Z.leb_le _ _) Hn) in H.
  replace ((count + 1 <? mx) && (nextlen =? Len X t (n + 1))) with false in H.
  2:{ symmetry. apply andb_false_iff. destruct Hc as [Hc|Hc]; [left; apply Z.ltb_ge; exact Hc| right; apply Z.eqb_neq; exact Hc]. }
  destruct (tree_counts nextlen (Len X t (n + 1))); exact H.
Qed.
Lemma tree_counts_0 : forall c, tree_counts c 0 = (138, 3).
Proof. reflexivity. Qed.
Lemma tree_counts_nz : forall c n, n <> 0 -> tree_counts c n = (if c =? n then 6 else 7, if c =? n then 3 else 4).
Proof. intros c n H. unfold tree_counts. rewrite (proj2 (Z.eqb_neq _ _) H). destruct (c =? n); reflexivity. Qed.
Lemma blc_flat : forall s PB PD BB BV c, blc (upd4 s PB PD BB BV) c = (arr_get (ds_bl_tree_fc s) c, arr_get (ds_bl_tree_dl s) c).
Proof. intros. unfold blc, Code, Len. rewrite upd4_tree_fc, upd4_tree_dl. reflexivity. Qed.
Lemma sbF_PD_nonneg : forall PD BV l, 0 <= PD -> 0 <= sbF_PD PD BV l.
Proof. intros PD BV l H. pose proof (sbF_PD_range PD BV l H). lia. Qed.

Lemma counts_mx : forall c n, 0 <= c -> 0 <= n -> Z.lxor (Z.b2z (Z.lxor c n <? 1)) 7 = if c =? n then 6 else 7.
Proof.
  intros c n Hc Hn. destruct (Z.eqb_spec c n) as [->|NE].
  - rewrite Z.lxor_nilpotent. reflexivity.
  - assert (Z.lxor c n <> 0) by (rewrite Z.lxor_eq_0_iff; exact NE).
    assert (0 <= Z.lxor c n) by (apply Z.lxor_nonneg; lia).
    rewrite (proj2 (Z.ltb_ge _ _)) by lia. reflexivity.
Qed.
Lemma counts_mn : forall c n, 0 <= c -> 0 <= n -> 4 - Z.b2z (Z.lxor c n <? 1) = if c =? n then 3 else 4.
Proof.
  intros c n Hc Hn. destruct (Z.eqb_spec c n) as [->|NE].
  - rewrite Z.lxor_nilpotent. reflexivity.
  - assert (Z.lxor c n <> 0) by (rewrite Z.lxor_eq_0_iff; exact NE).
    assert (0 <= Z.lxor c n) by (apply Z.lxor_nonneg; lia).
    rewrite (proj2 (Z.ltb_ge _ _)) by lia. reflexivity.
Qed.
Ltac fix_mn := match goal with |- context [bv_swrap 32 (if ?c then 3 else 4)] =>
  replace (bv_swrap 32 (if c then 3 else 4)) with (if c then 3 else 4) by (destruct c; reflexivity) end.

Definition ast_trip_post (L : dlay) (s : deflate_state) (t : tree_id) (T mc n1 nextlen' : Z) (f : nat) (R : deflate_state)
    (sp gp tp : word) (F : bvmap 5 word) (fc : bv 32) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x1 x5 x8 x10 x12 x16 x18 x19 x22 x24 x25 x28 x29 wbb PB' PD' BB' BV' prevlen' count' mx' mn' pcx m',
    ms' = MS (astR L x1 x5 (wz mn') (wz count') x8 (wz n1) x10 x12 x16 (wz mx') x18 x19 (wz prevlen') x22 x24 x25 (wz nextlen') x28 x29 (wz prevlen') (wz count') sp gp tp)
             F (wz pcx) fc None m' (seg_rom bsegs)
    /\ munch (Wem L) m0 m' /\ wmono bsegs m0 m' /\ mem_inv bsegs m'
    /\ EM m' L s PB' PD' wbb (wz BV') /\ bv_unsigned wbb mod 2^16 = BB' mod 2^16
    /\ R = send_tree_loop f (upd4 s PB' PD' BB' BV') t mc n1 prevlen' nextlen' count' mx' mn'
    /\ send_tree_ok 65536 f (upd4 s PB' PD' BB' BV') t mc n1 prevlen' nextlen' count' mx' mn'
    /\ 0 <= BV' <= 16 /\ 0 <= PD' /\ 0 <= count' < mx' /\ (mx' = 138 \/ mx' = 6 \/ mx' = 7) /\ (mn' = 3 \/ mn' = 4)
    /\ -1 <= prevlen' <= 15 /\ (mn' = 4 \/ prevlen' = nextlen' \/ nextlen' = 0)
    /\ ((pcx = ST_LOOP /\ n1 <= mc) \/ (pcx = ST_EXIT /\ n1 = mc + 1)).

Section STT.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Hypothesis LAY : dlay_okA haI L.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).
Hypothesis INb : In (dl_Ab L, 65536) (rt_live RT Σ).

Lemma ast_latch : forall (s : deflate_state) (t : tree_id) (T mc n1 nextlen' : Z) (f : nat) (R : deflate_state) (m0 : mem)
    (PB : arr) (PD BB BV prevlen' count' mx' mn' : Z) (wbb : word)
    (x1 x5 x8 x10 x12 x16 x18 x19 x22 x24 x25 x28 x29 x30 x31 sp gp tp : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  EM m L s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv bsegs m ->
  munch (Wem L) m0 m -> wmono bsegs m0 m ->
  rw_cells bsegs m0 (bv_unsigned sp) (ast_slots L T mc) -> dl_As L + 5968 <= bv_unsigned sp -> dl_Ab L + 65536 <= bv_unsigned sp -> bv_unsigned sp + 192 <= 2^47 ->
  R = send_tree_loop f (upd4 s PB PD BB BV) t mc n1 prevlen' nextlen' count' mx' mn' ->
  send_tree_ok 65536 f (upd4 s PB PD BB BV) t mc n1 prevlen' nextlen' count' mx' mn' ->
  0 <= BV <= 16 -> 0 <= PD -> 0 <= count' < mx' -> (mx' = 138 \/ mx' = 6 \/ mx' = 7) -> (mn' = 3 \/ mn' = 4) -> -1 <= prevlen' <= 15 ->
  (mn' = 4 \/ prevlen' = nextlen' \/ nextlen' = 0) ->
  0 <= n1 <= mc + 1 -> mc + 1 < 2^31 ->
  evt bsegs (ast_trip_post L s t T mc n1 nextlen' f R sp gp tp F fc m0)
      (MS (astR L x1 x5 (wz mn') (wz count') x8 (wz n1) x10 x12 x16 (wz mx') x18 x19 (wz prevlen') x22 x24 x25 (wz nextlen') x28 x29 x30 x31 sp gp tp)
          F (wz ST_LATCH) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros EMH HBB MI MU WM FRS SPs SPb SPH ER OK RBV RPD Rc Rmx Rmn Rpl INV Rn Rmc. unfold astR, ST_LATCH.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  apply (rw_cells_transport bsegs _ _ _ _ _ FRS) in MU as FR; [| exact WM| cbn [disjoint_from cells_size csize Nat.add ast_slots]; lia]. unfold ast_slots in FR.
  zstep. zstep. zstep. zstep. br_cases K.
  - apply evt_done. unfold ast_trip_post, astR. exists x1, x5, x8, (wz mc), x12, x16, x18, x19, x22, x24, x25, x28, x29, wbb, PB, PD, BB, BV, prevlen', count', mx', mn'. do 2 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact EMH|]. split; [exact HBB|].
    split; [exact ER|]. split; [exact OK|]. split; [exact RBV|]. split; [exact RPD|]. split; [exact Rc|].
    split; [exact Rmx|]. split; [exact Rmn|]. split; [exact Rpl|]. split; [exact INV|]. left. split; [reflexivity| lia].
  - zstep. apply evt_done. unfold ast_trip_post, astR. exists x1, x5, x8, (wz mc), x12, x16, x18, x19, x22, x24, x25, x28, x29, wbb, PB, PD, BB, BV, prevlen', count', mx', mn'. do 2 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact EMH|]. split; [exact HBB|].
    split; [exact ER|]. split; [exact OK|]. split; [exact RBV|]. split; [exact RPD|]. split; [exact Rc|].
    split; [exact Rmx|]. split; [exact Rmn|]. split; [exact Rpl|]. split; [exact INV|]. right. split; [reflexivity| lia].
Qed.

Lemma ast_tail : forall (s : deflate_state) (t : tree_id) (T mc n1 curlen nextlen' : Z) (f : nat) (R : deflate_state) (m0 : mem)
    (PB : arr) (PD BB BV : Z) (wbb : word)
    (x1 x5 x6 x7 x8 x10 x12 x16 x17 x18 x19 x22 x24 x25 x28 x29 x30 x31 sp gp tp : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  EM m L s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv bsegs m ->
  munch (Wem L) m0 m -> wmono bsegs m0 m ->
  rw_cells bsegs m0 (bv_unsigned sp) (ast_slots L T mc) -> dl_As L + 5968 <= bv_unsigned sp -> dl_Ab L + 65536 <= bv_unsigned sp -> bv_unsigned sp + 192 <= 2^47 ->
  R = send_tree_loop f (upd4 s PB PD BB BV) t mc n1 curlen nextlen' 0 (fst (tree_counts curlen nextlen')) (snd (tree_counts curlen nextlen')) ->
  send_tree_ok 65536 f (upd4 s PB PD BB BV) t mc n1 curlen nextlen' 0 (fst (tree_counts curlen nextlen')) (snd (tree_counts curlen nextlen')) ->
  0 <= BV <= 16 -> 0 <= PD -> 0 <= curlen <= 15 -> 0 <= nextlen' < 65536 -> 0 <= n1 <= mc + 1 -> mc + 1 < 2^31 ->
  evt bsegs (ast_trip_post L s t T mc n1 nextlen' f R sp gp tp F fc m0)
      (MS (astR L x1 x5 x6 x7 x8 (wz n1) x10 x12 x16 x17 x18 x19 (wz curlen) x22 x24 x25 (wz nextlen') x28 x29 x30 x31 sp gp tp) F (wz ST_TAILZ) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros EMH HBB MI MU WM FRS SPs SPb SPH ER OK RBV RPD Rcl Rnl Rn Rmc. unfold astR, ST_TAILZ.
  zstep. zstep. br_cases_s K.
  - subst nextlen'. rewrite tree_counts_0 in ER, OK. cbn [fst snd] in ER, OK.
    zstep. zstep. zstep.
    eapply (ast_latch s t T mc n1 0 f R m0 PB PD BB BV curlen 0 138 3 wbb); try eassumption; try lia; auto.
  - rewrite tree_counts_nz in ER, OK by exact K. cbn [fst snd] in ER, OK.
    do 5 zs2. rewrite counts_mx, counts_mn by lia. fix_mn. zstep.
    eapply (ast_latch s t T mc n1 nextlen' f R m0 PB PD BB BV curlen 0 (if curlen =? nextlen' then 6 else 7) (if curlen =? nextlen' then 3 else 4) wbb);
      try eassumption; try lia; destruct (Z.eqb_spec curlen nextlen'); auto; lia.
Qed.

Ltac ast_fin s t T mc n1 curlen nextlen' f R m0 ER OK2 FRS SPs SPb SPH :=
  match goal with H : EM ?mm _ _ ?pb ?pd ?wb (wz ?bv), HB : bv_unsigned ?wb mod _ = ?bb mod _, MUr : munch _ m0 ?mm, WMr : wmono bsegs m0 ?mm
    |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    eapply (ast_tail s t T mc n1 curlen nextlen' f R m0 pb pd bb bv wb);
    [exact H| exact HB| eassumption| exact MUr| exact WMr| exact FRS| exact SPs| exact SPb| exact SPH| exact ER| exact OK2| | | | | |] end.

Lemma ast_emit : forall (s : deflate_state) (t : tree_id) (bfc bdl : arr) (T mc n1 : Z) (f : nat) (R : deflate_state) (m0 : mem)
    (PB : arr) (PD BB BV prevlen curlen nextlen' count mx mn : Z) (wbb : word)
    (x1 x5 x8 x10 x12 x16 x18 x19 x22 x24 x25 x28 x29 sp gp tp : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  EM m L s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv bsegs m ->
  munch (Wem L) m0 m -> wmono bsegs m0 m -> (forall m', munch (Wem L) m0 m' -> wmono bsegs m0 m' -> ART RT Σ m') ->
  rw_cells bsegs m0 (bv_unsigned sp) (ast_slots L T mc) -> dl_As L + 5968 <= bv_unsigned sp -> dl_Ab L + 65536 <= bv_unsigned sp -> bv_unsigned sp + 192 <= 2^47 ->
  ct_readable (Wem L) m0 (dl_As L + 2748) bfc bdl 39 -> bfc = ds_bl_tree_fc s -> bdl = ds_bl_tree_dl s ->
  (forall i, 0 <= i < 19 -> 0 <= arr_get bfc i < 32768) ->
  0 <= curlen <= 15 -> 0 <= nextlen' < 65536 -> 0 <= n1 <= mc + 1 -> mc + 1 < 2^31 ->
  0 <= BV <= 16 -> 0 <= PD -> 0 <= count < 138 -> (mn = 3 \/ mn = 4) -> -1 <= prevlen <= 15 ->
  (mn = 4 \/ prevlen = curlen \/ curlen = 0) ->
  R = send_tree_loop f (sbs_run (upd4 s PB PD BB BV) (st_calls (upd4 s PB PD BB BV) mn curlen prevlen (count + 1))) t mc n1 curlen nextlen' 0
        (fst (tree_counts curlen nextlen')) (snd (tree_counts curlen nextlen')) ->
  sbs_ok 65536 (upd4 s PB PD BB BV) (st_calls (upd4 s PB PD BB BV) mn curlen prevlen (count + 1)) ->
  send_tree_ok 65536 f (sbs_run (upd4 s PB PD BB BV) (st_calls (upd4 s PB PD BB BV) mn curlen prevlen (count + 1))) t mc n1 curlen nextlen' 0
        (fst (tree_counts curlen nextlen')) (snd (tree_counts curlen nextlen')) ->
  evt bsegs (ast_trip_post L s t T mc n1 nextlen' f R sp gp tp F fc m0)
      (MS (astR L x1 x5 (wz mn) (wz (count + 1)) x8 (wz n1) x10 x12 x16 (wz mx) x18 x19 (wz curlen) x22 x24 x25 (wz nextlen') x28 x29 (wz prevlen) (wz count) sp gp tp)
          F (wz ST_EMIT) fc None m (seg_rom bsegs)).
Proof using AF INs INb LAY.
  intros until m. intros EMH HBB MI MU WM AM FRS SPs SPb SPH RDB Ebfc Ebdl RBf Rcl Rnl Rn Rmc RBV RPD Rc Rmn Rpl INV ER OK1 OK2.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  unfold astR, ST_EMIT. zstep. zstep. zstep. zstep.
  zstep. br_cases K1.
  -
    zstep. br_cases_s K2.
    +
      destruct (Z_lt_le_dec 9 count) as [C138|C10].
      * assert (ESC : st_calls (upd4 s PB PD BB BV) mn curlen prevlen (count + 1) = [(arr_get bfc 18, arr_get bdl 18); (count - 10, 7)]).
        { unfold st_calls, REPZ_11_138. rewrite (proj2 (Z.ltb_ge _ _)) by lia. rewrite (proj2 (Z.eqb_eq curlen 0)) by lia.
          rewrite (proj2 (Z.leb_gt _ _)) by lia. cbn [negb]. rewrite blc_flat, <- Ebfc, <- Ebdl. replace (count + 1 - 11) with (count - 10) by lia. reflexivity. }
        rewrite ESC in ER, OK1, OK2. clear ESC. rewrite !sbs_run_cons_flat in ER, OK2. cbn [sbs_run] in ER, OK2.
        pose proof OK1 as OKc. apply sbs_ok_cons_flat in OKc. destruct OKc as (Rl1 & _ & _).
        callA (astRZ138 RT AF Σ L LAY INs INb s bfc bdl T mc n1 nextlen' curlen count (arr_get bfc 18) (arr_get bdl 18) PB PD BB BV wbb m0).
        1:{ reflexivity. } 1:{ reflexivity. } 1:{ exact EMH. } 1:{ exact HBB. } 1:{ exact MI. } 1:{ exact MU. } 1:{ exact WM. } 1:{ exact AM. }
        1:{ exact FRS. } 1:{ exact SPs. } 1:{ exact SPb. } 1:{ exact SPH. } 1:{ exact RDB. }
        1:{ apply RBf. lia. } 1:{ exact RBV. } 1:{ exact RPD. } 1:{ lia. } 1:{ exact OK1. }
        clear MU WM MI EMH HBB.
        ast_fin s t T mc n1 curlen nextlen' f R m0 ER OK2 FRS SPs SPb SPH; try assumption; try lia.
        { repeat (apply sbF_BV_range; [|first [assumption| lia]]). exact RBV. }
        { repeat apply sbF_PD_nonneg. exact RPD. }
      * assert (ESC : st_calls (upd4 s PB PD BB BV) mn curlen prevlen (count + 1) = [(arr_get bfc 17, arr_get bdl 17); (count - 2, 3)]).
        { unfold st_calls, REPZ_3_10. rewrite (proj2 (Z.ltb_ge _ _)) by lia. rewrite (proj2 (Z.eqb_eq curlen 0)) by lia.
          rewrite (proj2 (Z.leb_le _ _)) by lia. cbn [negb]. rewrite blc_flat, <- Ebfc, <- Ebdl. replace (count + 1 - 3) with (count - 2) by lia. reflexivity. }
        rewrite ESC in ER, OK1, OK2. clear ESC. rewrite !sbs_run_cons_flat in ER, OK2. cbn [sbs_run] in ER, OK2.
        pose proof OK1 as OKc. apply sbs_ok_cons_flat in OKc. destruct OKc as (Rl1 & _ & _).
        callA (astRZ10 RT AF Σ L LAY INs INb s bfc bdl T mc n1 nextlen' curlen count (arr_get bfc 17) (arr_get bdl 17) PB PD BB BV wbb m0).
        1:{ reflexivity. } 1:{ reflexivity. } 1:{ exact EMH. } 1:{ exact HBB. } 1:{ exact MI. } 1:{ exact MU. } 1:{ exact WM. } 1:{ exact AM. }
        1:{ exact FRS. } 1:{ exact SPs. } 1:{ exact SPb. } 1:{ exact SPH. } 1:{ exact RDB. }
        1:{ apply RBf. lia. } 1:{ exact RBV. } 1:{ exact RPD. } 1:{ lia. } 1:{ exact OK1. }
        clear MU WM MI EMH HBB.
        ast_fin s t T mc n1 curlen nextlen' f R m0 ER OK2 FRS SPs SPb SPH; try assumption; try lia.
        { repeat (apply sbF_BV_range; [|first [assumption| lia]]). exact RBV. }
        { repeat apply sbF_PD_nonneg. exact RPD. }
    +
      zstep. br_cases_s K4.
      *
        assert (ESC : st_calls (upd4 s PB PD BB BV) mn curlen prevlen (count + 1)
                      = [(arr_get bfc curlen, arr_get bdl curlen); (arr_get bfc 16, arr_get bdl 16); (count - 3, 2)]).
        { unfold st_calls, REP_3_6. rewrite (proj2 (Z.ltb_ge _ _)) by lia. rewrite (proj2 (Z.eqb_neq curlen 0)) by lia.
          rewrite (proj2 (Z.eqb_neq curlen prevlen)) by lia. cbn [negb app]. rewrite !blc_flat, <- Ebfc, <- Ebdl. replace (count + 1 - 1 - 3) with (count - 3) by lia. reflexivity. }
        rewrite ESC in ER, OK1, OK2. clear ESC. rewrite !sbs_run_cons_flat in ER, OK2. cbn [sbs_run] in ER, OK2.
        apply sbs_ok_cons_flat in OK1. destruct OK1 as (Rl1 & ROOM1 & OK1).
        pose proof OK1 as OKc. apply sbs_ok_cons_flat in OKc. destruct OKc as (Rl2 & _ & _).
        callA (astB RT AF Σ L LAY INs INb s bfc bdl T mc n1 nextlen' curlen count (arr_get bfc curlen) (arr_get bdl curlen) PB PD BB BV wbb m0).
        1:{ reflexivity. } 1:{ reflexivity. } 1:{ exact EMH. } 1:{ exact HBB. } 1:{ exact MI. } 1:{ exact MU. } 1:{ exact WM. } 1:{ exact AM. }
        1:{ exact FRS. } 1:{ exact SPs. } 1:{ exact SPb. } 1:{ exact SPH. } 1:{ exact RDB. } 1:{ lia. }
        1:{ apply RBf. lia. } 1:{ exact Rl1. } 1:{ exact RBV. } 1:{ exact RPD. } 1:{ exact ROOM1. }
        clear MU WM MI EMH HBB.
        pose proof (sbF_BV_range BV (arr_get bdl curlen) RBV Rl1) as RBV1. pose proof (sbF_PD_range PD BV (arr_get bdl curlen) RPD) as RPD1.
        match goal with H : EM ?mm _ _ ?pb ?pd ?wb (wz ?bv), HB : bv_unsigned ?wb mod _ = ?bb mod _, MUr : munch _ m0 ?mm, WMr : wmono bsegs m0 ?mm |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
          callA (astR36 RT AF Σ L LAY INs INb s bfc bdl T mc n1 nextlen' curlen count (arr_get bfc 16) (arr_get bdl 16) pb pd bb bv wb m0);
          [reflexivity| reflexivity| exact H| exact HB| eassumption| exact MUr| exact WMr| exact AM| exact FRS| exact SPs| exact SPb| exact SPH| exact RDB
          | apply RBf; lia| exact RBV1| lia| lia| exact OK1|] end.
        match goal with MUo : munch _ m0 ?mb, MUc : munch _ m0 ?mc |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
          lazymatch mb with mc => fail | _ => clear MUo; try match goal with H : wmono bsegs m0 mb |- _ => clear H end;
            try match goal with H : mem_inv bsegs mb |- _ => clear H end; try match goal with H : EM mb _ _ _ _ _ _ |- _ => clear H end;
            try match goal with H : bv_unsigned _ mod _ = sbF_BB BB _ _ _ mod _ |- _ => clear H end end end.
        ast_fin s t T mc n1 curlen nextlen' f R m0 ER OK2 FRS SPs SPb SPH; try assumption; try lia.
        { repeat (apply sbF_BV_range; [|first [assumption| lia]]). exact RBV. }
        { repeat apply sbF_PD_nonneg. exact RPD. }
      *
        assert (ESC : st_calls (upd4 s PB PD BB BV) mn curlen prevlen (count + 1) = [(arr_get bfc 16, arr_get bdl 16); (count + 1 - 3, 2)]).
        { unfold st_calls, REP_3_6. rewrite (proj2 (Z.ltb_ge _ _)) by lia. rewrite (proj2 (Z.eqb_neq curlen 0)) by lia.
          rewrite (proj2 (Z.eqb_eq curlen prevlen)) by lia. cbn [negb app]. rewrite !blc_flat, <- Ebfc, <- Ebdl. reflexivity. }
        rewrite ESC in ER, OK1, OK2. clear ESC. rewrite !sbs_run_cons_flat in ER, OK2. cbn [sbs_run] in ER, OK2.
        pose proof OK1 as OKc. apply sbs_ok_cons_flat in OKc. destruct OKc as (Rl1 & _ & _).
        apply (rw_cells_transport bsegs _ _ _ _ _ FRS) in MU as FR; [| exact WM| cbn [disjoint_from cells_size csize Nat.add ast_slots]; lia]. unfold ast_slots in FR.
        zstep. zstep. gTi. clear FR.
        callA (astR36 RT AF Σ L LAY INs INb s bfc bdl T mc n1 nextlen' curlen (count + 1) (arr_get bfc 16) (arr_get bdl 16) PB PD BB BV wbb m0).
        1:{ reflexivity. } 1:{ reflexivity. } 1:{ exact EMH. } 1:{ exact HBB. } 1:{ exact MI. } 1:{ exact MU. } 1:{ exact WM. } 1:{ exact AM. }
        1:{ exact FRS. } 1:{ exact SPs. } 1:{ exact SPb. } 1:{ exact SPH. } 1:{ exact RDB. }
        1:{ apply RBf. lia. } 1:{ exact RBV. } 1:{ exact RPD. } 1:{ lia. } 1:{ exact OK1. }
        clear MU WM MI EMH HBB.
        ast_fin s t T mc n1 curlen nextlen' f R m0 ER OK2 FRS SPs SPb SPH; try assumption; try lia.
        { repeat (apply sbF_BV_range; [|first [assumption| lia]]). exact RBV. }
        { repeat apply sbF_PD_nonneg. exact RPD. }
  -
    assert (ESC : st_calls (upd4 s PB PD BB BV) mn curlen prevlen (count + 1) = repeat (arr_get bfc curlen, arr_get bdl curlen) (S (Z.to_nat count))).
    { unfold st_calls. rewrite (proj2 (Z.ltb_lt _ _)) by lia. rewrite blc_flat, <- Ebfc, <- Ebdl. f_equal. lia. }
    rewrite ESC in ER, OK1, OK2. clear ESC.
    apply (rw_cells_transport bsegs _ _ _ _ _ FRS) in MU as FR; [| exact WM| cbn [disjoint_from cells_size csize Nat.add ast_slots]; lia]. unfold ast_slots in FR.
    zstep. gTi. zstep. gTi. zstep. shl_norm. zstep. zstep. gTi. zstep. clear FR.
    reg_as (count + 1) (Z.of_nat (S (Z.to_nat count))).
    callA (astA_rep RT AF Σ L LAY INs INb (Z.to_nat count) s bfc bdl n1 nextlen' curlen (arr_get bfc curlen) (arr_get bdl curlen)
                 (sbs_run (upd4 s PB PD BB BV) (repeat (arr_get bfc curlen, arr_get bdl curlen) (S (Z.to_nat count)))) m0 PB PD BB BV wbb).
    1:{ reflexivity. } 1:{ reflexivity. } 1:{ exact EMH. } 1:{ exact HBB. } 1:{ exact MI. } 1:{ exact MU. } 1:{ exact WM. } 1:{ exact AM. }
    1:{ exact RDB. } 1:{ lia. } 1:{ apply RBf. lia. } 1:{ exact RBV. } 1:{ exact RPD. } 1:{ lia. } 1:{ exact OK1. } 1:{ reflexivity. }
    clear MU WM MI EMH HBB.
    match goal with E : sbs_run _ _ = upd4 _ _ _ _ _ |- _ => rewrite E in ER, OK2 end.
    ast_fin s t T mc n1 curlen nextlen' f R m0 ER OK2 FRS SPs SPb SPH; try assumption; try lia.
Qed.
End STT.
