(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/pem/proofs/lib/A/X_close.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 77 of its 93 lines of code are new or changed and 110 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/Z_trfbA10.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_slow_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_tr_fbpure.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees TreesTab SendModel BitsModel BitsModel2 FillWinModel TrSmallModel TreeModel ScanModel FlushBlockModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_libiface D_clx L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_env ZA_trkit ZA_trrod ZA_tremit Z_bkit Z_trees_iface Z_trbtA_iface Z_trscA1 Z_trscA2 Z_trfbA1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_dkit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.Tac.simpl_arr_sizes ::=
  try match goal with |- context [length (u32s _)] => rewrite !u32s_length end;
  try match goal with |- context [length (u64s _)] => rewrite !u64s_length end;
  try match goal with |- context [length (upd _ _ _)] => rewrite !upd_length end.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Notation Wscn lo r L := [(lo%Z, bv_unsigned (r_sp r) + -128); (dl_As L + 212, dl_As L + 2904)] (only parsing).

Section STAGE.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay) (buf : option Z) (len last lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : tfb_ctxA RT Σ0 L buf len last lo r me.

Lemma tfb_scanA : forall Σ c Q X2 X3 X4,
  (0 <= ds_l_max_code X2 /\ ds_l_max_code X2 + 1 < 573) -> (forall i, 0 <= i <= ds_l_max_code X2 -> 0 <= Len X2 TL i <= 15) ->
  (forall i, 0 <= i < 573 -> 0 <= arr_get (tree_dl X2 TL) i < 65536) -> (forall i, 0 <= i < 39 -> 0 <= arr_get (ds_bl_tree_fc X2) i < 65536) ->
  (0 <= ds_d_max_code X3 /\ ds_d_max_code X3 + 1 < 61) -> (forall i, 0 <= i <= ds_d_max_code X3 -> 0 <= Len X3 TD i <= 15) ->
  (forall i, 0 <= i < 61 -> 0 <= arr_get (tree_dl X3 TD) i < 65536) -> (forall i, 0 <= i < 39 -> 0 <= arr_get (ds_bl_tree_fc X3) i < 65536) ->
  X3 = scan_tree X2 TL (ds_l_max_code X2) -> X4 = scan_tree X3 TD (ds_d_max_code X3) ->
  TK_BT RT Σ0 L buf len last lo r me TB TFB_R3 Σ c Q X4 -> TK_R RT Σ0 L buf len last lo r me TFB_R2 Σ c Q X2.
Proof using AF CTX.
  intros Σ c Q X2 X3 X4 (Rlm0 & Rlm1) RLl RLn RBf2 (Rdm0 & Rdm1) RDl RDn RBf3 E3 E4 K. unfold TK_R. intros F fc. intros until j. intros m TI0. unfold TFB_R2.
  pose proof (tctx_geom RT Σ0 L buf len last lo r me CTX) as (LO & SPH & LOS & LAY & BEL & EU).
  pose proof TI0 as (DR & FR & ENV & PR & WM0 & ZS). pose proof ZS as (LVe & FRe & SPe & CRe).
  pose proof CTX as [_ _ TOP _ _ BEL' _ _ LV _ _ _ _ BOK RL RLA]. below_openA BEL'.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (rewrite LVe; apply LV; do 4 right; left; reflexivity).
  assert (INb : In (dl_Ab L, 65536) (rt_live RT Σ)) by (rewrite LVe; apply LV; left; reflexivity).
  destruct DR as [DZ ST]. lay_openA LAY. pose proof (la_Ss _ _ LAY) as SPs. pose proof (la_Sb _ _ LAY) as SPb. unfold apart in SPs, SPb.
  pose proof ENV as [HA MI STK LOW TOPe AL SP0 LVx FRM ZSH FRS LB].
  assert (SUB1 : sub_fp (Wscn lo r L) (tfW L lo r)) by (intros xx Hxx; unfold tfW in Hxx; cbn [outside] in *; lia).
  assert (AM1 : forall m', munch (Wscn lo r L) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. exact (tinvA_AM RT Σ0 L buf len last lo r me AF CTX Σ c X2 j m TI0 m' (munch_weaken _ _ _ _ SUB1 MU') WM'). }
  pose proof (munch_refl (Wscn lo r L) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  pose proof ST as STc. open_DST STc. pose proof GB as (hB1 & hB2 & hB3 & GBr). unfold dsB_cells in GBr.
  assert (RL31 : ds_l_max_code X2 < 2^31) by lia.

  zstep. reg_as (dl_As L + 2750 + 162) (dl_As L + 2912). ck3. sl. zs2. zstep. zstep. zstep.
  clear GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS GBr.
  eapply evt_cut; [eapply (scan_tree_specA RT AF Σ L X2 TL (ds_l_max_code X2) lo);
    [exact ST| exact MI| exact (af_client_consts RT AF Σ m HA)| exact HA| exact LOW| exact LVx| rewrite EU; exact STK| rewrite EU; unfold ZB_SC_STACK; lia
    | rewrite EU; unfold USTACK_TOP in *; lia| left; reflexivity| lia| cbn [tsize]; lia| cbn [tsize]; exact RLn| exact RLl| reflexivity| reflexivity| reflexivity]|].
  intros ms1 (y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & m1 & -> & MU1 & WM1 & MI1 & STK1 & ST1).
  replace (ret_pc (wz TFB_RS1)) with (wz TFB_RS1) by (symmetry; apply ret_pc_even; [unfold TFB_RS1; lia| reflexivity]). unfold TFB_RS1.
  rewrite EU in MU1. rewrite <- E3 in ST1.
  assert (HA1 : ART RT Σ m1) by (exact (AM1 m1 MU1 WM1)).
  assert (AM2 : forall m', munch (Wscn lo r L) m1 m' -> wmono bsegs m1 m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (AM1 m'); [eapply munch_trans; [exact MU1| exact MU']| exact (wmono_trans _ _ _ _ WM1 WM')]. }
  pose proof (munch_refl (Wscn lo r L) m1) as MU1r. pose proof (wmono_refl bsegs m1) as WM1r.
  pose proof ST1 as ST1c. open_DST ST1c. pose proof GB as (hC1 & hC2 & hC3 & GBr). unfold dsB_cells in GBr.
  assert (RD31 : ds_d_max_code X3 < 2^31) by lia.

  zstep. reg_as (dl_As L + 2750 + 186) (dl_As L + 2936). ck3. sl. zs2. zstep. reg_as (dl_As L + 2047 + 457) (dl_As L + 2504). zstep. zstep.
  clear GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS GBr.
  eapply evt_cut; [eapply (scan_tree_specA RT AF Σ L X3 TD (ds_d_max_code X3) lo);
    [exact ST1| exact MI1| exact (af_client_consts RT AF Σ m1 HA1)| exact HA1| exact LOW| exact LVx| exact STK1| rewrite EU; unfold ZB_SC_STACK; lia
    | rewrite EU; unfold USTACK_TOP in *; lia| right; reflexivity| lia| cbn [tsize]; lia| cbn [tsize]; exact RDn| exact RDl| reflexivity| reflexivity| reflexivity]|].
  intros ms2 (z5 & z6 & z7 & z10 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z28 & z29 & z30 & z31 & m2 & -> & MU2 & WM2 & MI2 & STK2 & ST2).
  replace (ret_pc (wz TFB_RS2)) with (wz TFB_RS2) by (symmetry; apply ret_pc_even; [unfold TFB_RS2; lia| reflexivity]). unfold TFB_RS2.
  rewrite EU in MU2, STK2. rewrite <- E4 in ST2.

  zstep. reg_as (dl_As L + 2047 + 905) (dl_As L + 2952). zstep. zstep.
  change (wz (dl_As L + 2952)) with (wz (dl_As L + bt_desc TB)). unfold TFB_R3 in K. eapply K.
  apply (tinvA_silent RT Σ0 L buf len last lo r me AF CTX Σ c X2 j m m2 X4 j TI0).
  - eapply munch_trans; [exact (munch_weaken _ _ _ _ SUB1 MU1)| exact (munch_weaken _ _ _ _ SUB1 MU2)].
  - exact (wmono_trans _ _ _ _ WM1 WM2).
  - exact MI2.
  - exact STK2.
  - split; [| exact ST2].
    rewrite E4, (k_scan_tree _ _ _ keeps_strm), E3, (k_scan_tree _ _ _ keeps_strm).
    eapply (dzs_munch haI bsegs m1 m2 L _ (ds_strm X2)); [eapply (dzs_munch haI bsegs m m1 L _ (ds_strm X2)); [exact DZ| exact MU1| cbn [disjoint_from]; lia]| exact MU2| cbn [disjoint_from]; lia].
  - eapply rw_cells_transport; [eapply rw_cells_transport; [exact FR| exact MU1| exact WM1| cbn [cells_size csize Nat.add disjoint_from]; lia]| exact MU2| exact WM2| cbn [cells_size csize Nat.add disjoint_from]; lia].
Qed.
End STAGE.
