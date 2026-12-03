(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/pem/proofs/lib/A/X_close.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 62 of its 78 lines of code are new or changed and 110 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/Z_trfbA3.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_slow_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_tr_fbtail Z_tr_fb1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees TreesTab SendModel BitsModel BitsModel2 FillWinModel TrSmallModel FlushBlockModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_libiface D_clx L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_env ZA_trkit ZA_trrod ZA_tremit Z_trees_iface Z_trbtA_iface Z_trbtA_pbk Z_trwuA Z_trfbA1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_dkit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image ].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section STAGE.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay) (buf : option Z) (len last lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : tfb_ctxA RT Σ0 L buf len last lo r me.

Lemma tfb_windA : forall Σ c X,
  BINV 65536 X -> ds_pending (bi_windup X) <= 65536 ->
  TK_FIN RT Σ0 L buf len last lo r me TFB_WIND Σ c (tfb_retA RT Σ0 L buf len last lo r me Σ c (bi_windup X)) X.
Proof using AF CTX.
  intros Σ c X BI ROOM. unfold TK_FIN. intros F fc. intros until j. intros m TI0. unfold TFB_WIND.
  pose proof (tctx_geom RT Σ0 L buf len last lo r me CTX) as (LO & SPH & LOS & LAY & BEL & EU).
  pose proof TI0 as (DR & FR & ENV & PR & WM0 & ZS). pose proof ZS as (LVe & FRe & SPe & CRe).
  pose proof BEL as BEL'. below_openA BEL'. lay_openA LAY.
  pose proof CTX as [_ SP16 TOP _ _ _ _ _ LV _ _ _ _ _ _ _].
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (rewrite LVe; apply LV; do 4 right; left; reflexivity).
  assert (INb : In (dl_Ab L, 65536) (rt_live RT Σ)) by (rewrite LVe; apply LV; left; reflexivity).
  destruct DR as [DZ ST]. pose proof BI as (RBV & RBB & RPD).
  rewrite P.Z_tr_fb1.bi_windup_flat in ROOM. rewrite upd4_pending in ROOM. rewrite P.Z_tr_fb1.bi_windup_flat.
  pose proof ENV as [HA MI STK LOW TOPe AL SP0 LVx FRM ZSH FRS LB].

  pose proof (proj1 (Zh_kit.rw_cells_app m _ [CB 24 j] (tfA_saved r)) FR) as [_ FRS']. cbn [cells_size csize Nat.add] in FRS'. unfold tfA_saved in FRS'.
  replace (bv_unsigned (r_sp r) + -128 + Z.of_nat 24) with (bv_unsigned (r_sp r) + -104) in FRS' by lia.
  zstep. do 13 zstep.
  eapply stk_release in FR; [| exact STK| lia]. change (cells_size (CB 24 j :: tfA_saved r)) with 128%nat in FR.
  replace (bv_unsigned (r_sp r) + -128 + Z.of_nat 128) with (bv_unsigned (r_sp r)) in FR by lia.
  zstep. zstep.

  open_DST ST. pose proof (ln_pend _ LENS) as LNP.
  pose proof (EM_of_groups _ _ _ GA GD Gpend LNP) as EMH.
  assert (SUB : sub_fp (Wwu L (r_sp r)) (tfW L lo r)) by (intros xx Hxx; unfold tfW in Hxx; cbn [outside] in *; lia).
  assert (AM : forall m', munch (Wwu L (r_sp r)) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. exact (tinvA_AM RT Σ0 L buf len last lo r me AF CTX Σ c X j m TI0 m' (munch_weaken _ _ _ _ SUB MU') WM'). }
  eapply evt_mono.
  { eapply (bi_windup_specA RT AF Σ L LAY INs INb X (ds_pending_buf X) (ds_pending X) (ds_bi_buf X) (ds_bi_valid X) lo (wz (ds_bi_buf X)));
      [exact EMH| exact MI| exact (af_client_consts RT AF Σ m HA)| exact FR| lia| unfold USTACK_TOP in *; lia| exact LOW| exact AM
      | apply lo16_unsigned_wz| exact RBV| lia| exact ROOM| reflexivity]. }
  intros ms' (y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & m' & -> & MU & WM & MI' & STK' & EMf).
  destruct (EM_to_groups _ _ _ _ _ _ _ 0 0 EMf eq_refl eq_refl) as (HA' & HD' & HP'). clear GA GD Gpend EMH.
  unfold tfb_retA. do 17 eexists. exists m'. split; [reflexivity|].
  split.
  { split; [exact (AM m' MU WM)|]. split; [exact MI'|]. split; [exact (wmono_trans _ _ _ _ WM0 WM)| exact STK']. }
  split.
  { intros a Ha Ho. rewrite (MU a (SUB _ Ho)). exact (PR a Ha Ho). }
  split; [exact ZS|].
  split.
  - change (ds_strm (upd4 X _ _ _ _)) with (ds_strm X). eapply (dzs_munch haI bsegs m m' L _ (ds_strm X) DZ MU).
    pose proof (la_Ss _ _ LAY) as SPa; pose proof (la_Sb _ _ LAY) as SPb; unfold apart in SPa, SPb.
    cbn [disjoint_from]. lia.
  - tr_groupsA MU.
    constructor; [exact HA'| exact GB| exact GC| exact HD'| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | exact Gwin| exact Gprev| exact Ghead| exact HP'| | exact LAY0].
    destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13]. constructor; unfold upd4; dsred; rewrite ?P.Z_tr_fb1.wuF_PB_len; assumption.
Qed.
End STAGE.
