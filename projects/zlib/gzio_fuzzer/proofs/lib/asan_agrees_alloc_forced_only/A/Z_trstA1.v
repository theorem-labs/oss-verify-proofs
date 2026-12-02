(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/U/Z_tr_st1.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names, addresses and numbers changed; 110 of its 158 lines of code are new or changed and 82 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/A/Z_trstA1.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees TreesTab SendModel BitsModel BitsModel2 FillWinModel TrSmallModel CompressModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZA_kit Z_dimgA ZG_dkit ZA_trkit ZA_trrod ZA_tremit Z_trcbA1 Z_trcbA4.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shzo ].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.simpl_arr_sizes ::=
  try match goal with |- context [length (u32s _)] => rewrite !u32s_length end;
  try match goal with |- context [length (u64s _)] => rewrite !u64s_length end;
  try match goal with |- context [length (upd _ _ _)] => rewrite !upd_length end.

Local Notation wz := (Z_to_bv 64).

Definition ZA_SEND_TREE : Z := 0xa15b0.
Definition ST_LOOP : Z := 0xa16ac.
Definition ST_CONT : Z := 0xa169c.
Definition ST_LATCH : Z := 0xa16a0.
Definition ST_EMIT : Z := 0xa16e0.
Definition ST_REP : Z := 0xa1704.
Definition ST_TAILZ : Z := 0xa1f80.
Definition ST_EXIT : Z := 0xa22c4.

Definition astR (L : dlay) (T mcp1 : Z) (x1 x5 x6 x7 x8 x9 x12 x16 x17 x19 x22 x24 x25 x26 x27 x28 x29 x31 : word) (sp gp tp : word) :=
  mkR x1 sp gp tp x5 x6 x7 x8 x9 (wz (dl_As L + 5936)) (wz T) x12 (wz (dl_As L + 2812)) (wz (dl_As L + 16)) (wz (dl_As L + 40)) x16 x17
      (wz (dl_As L + 2818)) x19 (wz mcp1) (wz 16) x22 (wz SHB) x24 x25 x26 x27 x28 x29 (wz (dl_As L + 5940)) x31.

Definition ast_slots (L : dlay) : list cell :=
  [C8 (wz (dl_As L + 2816)); C8 (wz (dl_As L + 2822)); C8 (wz (dl_As L + 2820)); C8 (wz (dl_As L + 2814)); C8 (wz (dl_As L + 2748)); C8 (wz 65535)].

Local Notation G_BV L := (wz (Z.shiftr (dl_As L + 5940) 3)) (only parsing).
Local Notation G_BB L := (wz (Z.shiftr (dl_As L + 5936) 3)) (only parsing).
Local Notation G_PD L := (wz (Z.shiftr (dl_As L + 40) 3)) (only parsing).
Local Notation G_PB L := (wz (Z.shiftr (dl_As L + 16) 3)) (only parsing).

Section STA.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Hypothesis LAY : dlay_okA haI L.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).
Hypothesis INb : In (dl_Ab L, 65536) (rt_live RT Σ).

Definition astA_post (L : dlay) (s : deflate_state) (T mcp1 n1 nextlen curlen k : Z) (PB : arr) (PD BB BV : Z)
    (sp gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x5 x6 x12 x16 x17 x19 x22 x31 wbb pcx m',
    ms' = MS (astR L T mcp1 (G_BV L) x5 x6 (G_BB L) (wz nextlen) (wz n1) x12 x16 x17 x19 x22 (G_PD L) (G_PB L)
                (wz (dl_As L + 2748 + curlen * 4 + 2)) (wz curlen) (wz (dl_As L + 2748 + curlen * 4)) (wz (k - 1)) x31 sp gp tp) F (wz pcx) fc None m' (seg_rom asegs)
    /\ munch (Wem L) m0 m' /\ wmono asegs m0 m' /\ mem_inv asegs m'
    /\ EM m' L s PB PD wbb (wz BV) /\ bv_unsigned wbb mod 2^16 = BB mod 2^16
    /\ ((pcx = ST_REP /\ k - 1 <> 0) \/ (pcx = ST_TAILZ /\ k - 1 = 0)).

Lemma astA_iter : forall (s : deflate_state) (bfc bdl : arr) (T mcp1 n1 nextlen curlen k V l : Z) (PB : arr) (PD BB BV : Z) (wbb : word) (m0 : mem)
    (x5 x6 x12 x16 x17 x19 x22 x31 sp gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  V = arr_get bfc curlen -> l = arr_get bdl curlen ->
  EM m L s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv asegs m ->
  munch (Wem L) m0 m -> wmono asegs m0 m -> (forall m', munch (Wem L) m0 m' -> wmono asegs m0 m' -> ART RT Σ m') ->
  ct_readable (Wem L) m0 (dl_As L + 2748) bfc bdl 39 -> 0 <= curlen < 39 ->
  0 <= V < 65536 -> 0 <= l <= 16 -> 0 <= BV <= 16 -> 0 <= PD -> (16 - l < BV -> PD + 2 <= 65536) -> 1 <= k < 2^31 ->
  evt asegs (astA_post L s T mcp1 n1 nextlen curlen k (sbF_PB PB PD BB BV V l) (sbF_PD PD BV l) (sbF_BB BB BV V l) (sbF_BV BV l) sp gp tp F fc m0)
      (MS (astR L T mcp1 (G_BV L) x5 x6 (G_BB L) (wz nextlen) (wz n1) x12 x16 x17 x19 x22 (G_PD L) (G_PB L)
               (wz (dl_As L + 2748 + curlen * 4 + 2)) (wz curlen) (wz (dl_As L + 2748 + curlen * 4)) (wz k) x31 sp gp tp) F (wz ST_REP) fc None m (seg_rom asegs)).
Proof using AF INs INb LAY.
  intros until m. intros EV El EMH HBB MI MU WM AM RDB Rcl RV Rl RBV RPD ROOM Rk. unfold astR, ST_REP.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (la_sb _ _ LAY) as SEPb. unfold apart in SEPb.
  open_EM EMH.
  destruct (RDB m MU WM MI curlen Rcl) as [RDc RDl]. rewrite <- EV in RDc. rewrite <- El in RDl.
  replace (dl_As L + 2748 + 4 * curlen) with (dl_As L + 2748 + curlen * 4) in RDc, RDl by lia.
  clear EV El.

  ck3. sl. zstep. zstep.
  zs. rewrite (zx16_small l) by lia. sl.
  ck3. zs2. sl.
  zstep. zstep. zs. rewrite (zx16_small V) by lia. sl.
  zs. zs. zs2. zs.
  sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
  zs.
  zstep. br_cases K.
  -
    zstep. zstep. sl. zs2. reg_as (k + -1) (k - 1). zs.
    zstep. br_cases_s K2.
    + reg_as (BV + l) (BV + l).
      apply evt_done. unfold astA_post, astR, ST_REP, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_ge (16 - l) BV)) by lia. do 11 eexists.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
      split; [close_EM GA GD Gpend|]. split; [exact LO|]. left. split; [reflexivity| lia].
    + zstep. apply evt_done. unfold astA_post, astR, ST_TAILZ, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_ge (16 - l) BV)) by lia. do 11 eexists.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
      split; [close_EM GA GD Gpend|]. split; [exact LO|]. right. split; [reflexivity| lia].
  -
    zstep. zstep. sl. zstep. zstep. sl. zs. zs. zs. zs. zs.
    ck3. sl.
    pb_store Gpend PB 65536 (dl_Ab L) PD (wrap8 (Z.land (nbv BB BV V) 255)) ltac:(apply lo8_wrap8_land; exact LO).
    zstep. sl. zs. zs. zs. zs. zs.
    ck3. rd_c2 GD 55%nat 1. zsb. sl.
    pb_store Gpend (arr_set PB PD (wrap8 (Z.land (nbv BB BV V) 255))) 65536 (dl_Ab L) (PD + 1) (wrap8 (Z.shiftr (wrap16 (nbv BB BV V)) 8)) ltac:(apply hi8_lo16; exact LO).
    zstep. sl. zs. zs2. zs.
    zs2. rewrite srlw_val16 by lia.
    pose proof (shiftr_wrap16_range V (16 - BV) ltac:(lia)) as RSH.
    zs. zs. zstep.
    zstep. sl. zs2. reg_as (k + -1) (k - 1). zs.
    reg_as (l + BV + -16) (BV + l - 16).
    zstep. br_cases_s K2.
    + apply evt_done. unfold astA_post, astR, ST_REP, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_lt (16 - l) BV)) by lia. do 11 eexists.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
      split; [close_EM GA GD Gpend|]. split; [apply lo16_unsigned_wz|]. left. split; [reflexivity| lia].
    + zstep. apply evt_done. unfold astA_post, astR, ST_TAILZ, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_lt (16 - l) BV)) by lia. do 11 eexists.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
      split; [close_EM GA GD Gpend|]. split; [apply lo16_unsigned_wz|]. right. split; [reflexivity| lia].
Qed.

Definition astA_rep_post (L : dlay) (s : deflate_state) (T mcp1 n1 nextlen curlen : Z) (R : deflate_state)
    (sp gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x5 x6 x12 x16 x17 x19 x22 x31 wbb PB' PD' BB' BV' m',
    ms' = MS (astR L T mcp1 (G_BV L) x5 x6 (G_BB L) (wz nextlen) (wz n1) x12 x16 x17 x19 x22 (G_PD L) (G_PB L)
                (wz (dl_As L + 2748 + curlen * 4 + 2)) (wz curlen) (wz (dl_As L + 2748 + curlen * 4)) (wz 0) x31 sp gp tp) F (wz ST_TAILZ) fc None m' (seg_rom asegs)
    /\ munch (Wem L) m0 m' /\ wmono asegs m0 m' /\ mem_inv asegs m'
    /\ EM m' L s PB' PD' wbb (wz BV') /\ bv_unsigned wbb mod 2^16 = BB' mod 2^16
    /\ R = upd4 s PB' PD' BB' BV' /\ 0 <= BV' <= 16 /\ 0 <= PD'.

Lemma astA_rep : forall (k : nat) (s : deflate_state) (bfc bdl : arr) (T mcp1 n1 nextlen curlen V l : Z) (R : deflate_state) (m0 : mem)
    (PB : arr) (PD BB BV : Z) (wbb : word)
    (x5 x6 x12 x16 x17 x19 x22 x31 sp gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  V = arr_get bfc curlen -> l = arr_get bdl curlen ->
  EM m L s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv asegs m ->
  munch (Wem L) m0 m -> wmono asegs m0 m -> (forall m', munch (Wem L) m0 m' -> wmono asegs m0 m' -> ART RT Σ m') ->
  ct_readable (Wem L) m0 (dl_As L + 2748) bfc bdl 39 -> 0 <= curlen < 39 ->
  0 <= V < 65536 -> 0 <= BV <= 16 -> 0 <= PD -> Z.of_nat (S k) < 2^31 ->
  sbs_ok 65536 (upd4 s PB PD BB BV) (repeat (V, l) (S k)) ->
  R = sbs_run (upd4 s PB PD BB BV) (repeat (V, l) (S k)) ->
  evt asegs (astA_rep_post L s T mcp1 n1 nextlen curlen R sp gp tp F fc m0)
      (MS (astR L T mcp1 (G_BV L) x5 x6 (G_BB L) (wz nextlen) (wz n1) x12 x16 x17 x19 x22 (G_PD L) (G_PB L)
               (wz (dl_As L + 2748 + curlen * 4 + 2)) (wz curlen) (wz (dl_As L + 2748 + curlen * 4)) (wz (Z.of_nat (S k))) x31 sp gp tp) F (wz ST_REP) fc None m (seg_rom asegs)).
Proof using AF INs INb LAY.
  induction k as [|k IH]; intros until m; intros EV El EMH HBB MI MU WM AM RDB Rcl RV RBV RPD Rk HSB ER.
  all: cbn [repeat] in HSB, ER; apply sbs_ok_cons_flat in HSB; destruct HSB as (Rl & ROOM & HSB2); rewrite sbs_run_cons_flat in ER.
  - callA (astA_iter s bfc bdl T mcp1 n1 nextlen curlen (Z.of_nat 1) V l PB PD BB BV wbb m0).
    1:{ exact EV. } 1:{ exact El. } 1:{ exact EMH. } 1:{ exact HBB. } 1:{ exact MI. } 1:{ exact MU. } 1:{ exact WM. } 1:{ exact AM. }
    1:{ exact RDB. } 1:{ exact Rcl. } 1:{ exact RV. } 1:{ exact Rl. } 1:{ exact RBV. } 1:{ exact RPD. } 1:{ exact ROOM. } 1:{ lia. }
    match goal with H : _ \/ _ |- _ => destruct H as [[-> X]|[-> X]] end; [exfalso; lia|].
    cbn [repeat sbs_run] in ER. change (Z.of_nat 1 - 1) with 0.
    apply evt_done. unfold astA_rep_post. do 14 eexists.
    split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
    split; [exact ER|]. split; [apply sbF_BV_range; assumption| pose proof (sbF_PD_range PD BV l RPD); lia].
  - callA (astA_iter s bfc bdl T mcp1 n1 nextlen curlen (Z.of_nat (S (S k))) V l PB PD BB BV wbb m0).
    1:{ exact EV. } 1:{ exact El. } 1:{ exact EMH. } 1:{ exact HBB. } 1:{ exact MI. } 1:{ exact MU. } 1:{ exact WM. } 1:{ exact AM. }
    1:{ exact RDB. } 1:{ exact Rcl. } 1:{ exact RV. } 1:{ exact Rl. } 1:{ exact RBV. } 1:{ exact RPD. } 1:{ exact ROOM. } 1:{ lia. }
    match goal with H : _ \/ _ |- _ => destruct H as [[-> X]|[-> X]] end; [|exfalso; lia].
    replace (Z.of_nat (S (S k)) - 1) with (Z.of_nat (S k)) by lia.
    clear MU WM MI EMH HBB.
    eapply (IH s bfc bdl T mcp1 n1 nextlen curlen V l R m0); try eassumption; try lia.
    + apply sbF_BV_range; assumption.
    + pose proof (sbF_PD_range PD BV l RPD). lia.
Qed.
End STA.
