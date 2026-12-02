(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_dinit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 75 of its 94 lines of code are new or changed and 1718 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzDAA/DAA_Disp4.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_slow_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_defl_iface Z_defl_path.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel FillWinModel DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_libiface D_clx L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZA_kit Z_dimgA ZG_dkit ZA_env Z_trees_iface Z_defl_iface Z_defl_kitA Zg_defl_kitA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Zg_defl_hdrA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzWA Require Import WA_GzHdr.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz | solve_load_shlit ].
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac closed_br := let K := fresh "K" in if_cases K; try (exfalso; revert K; vm_compute; intros K; discriminate K); clear K.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefDeflFast1 RefDeflFastM.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_defl_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZA_trkit Z_adler32 Zg_defl_armsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac brFs := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?signed_wz, ?unsigned_lit in K by lia; [exfalso; lia | clear K].
Local Ltac brTs := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?signed_wz, ?unsigned_lit in K by lia; [clear K | exfalso; lia].

Section HDRG4.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : defl_ctxG RT Σ0 L flush inp rest0 lo r me.
Let DI := DINVA RT Σ0 L rest0 lo r me.
Lemma defl_dispG4 : forall Σ c (Q : machine_state -> Prop) (X : deflate_state),
  (ds_status X = 42 \/ ds_status X = 57 \/ ds_status X = 113 \/ ds_status X = 666) -> 0 <= cs_avail_in (ds_strm X) < 2^31 ->
  (ds_status X = 42 -> DKHG RT Σ0 L flush rest0 lo r me Σ c Q X) ->
  (ds_status X = 57 -> DKGZG RT Σ0 L flush rest0 lo r me Σ c Q X) ->
  (ds_status X = 113 -> DKC RT Σ0 L flush rest0 lo r me Σ c Q X) ->
  (ds_status X = 666 -> cs_avail_in (ds_strm X) = 0 -> DK98 RT Σ0 L flush rest0 lo r me Σ c Q X) ->
  (ds_status X = 666 -> cs_avail_in (ds_strm X) <> 0 -> DKE RT Σ0 L rest0 lo r me Σ c Q (wz (-5)) (fst (err_return X Z_BUF_ERROR))) ->
  DKB RT Σ0 L flush rest0 lo r me Σ c Q X.
Proof.
  intros Σ c Q X HST RAI KH KGZ K113 K98 KERR. unfold DKB. intros F fc. intros until j208. intros m DI0.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM).
  destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'. pose proof IO as IO'. io_openA IO'.
  unfold zlength in *. cbn [di_top haI] in RS. unfold ZA_SEGTOP in RS.
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU352 : bv_unsigned (wz (sp + -336)) = sp + -336) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  pose proof (munch_refl (deflA_W L rest0 lo r) m) as MU. unfold deflA_W, slow_W in MU. fold sp in MU. pose proof (wmono_refl asegs m) as WM.
  pose proof (munch_refl [(lo, sp)] m) as MUf.
  pose proof DR as [ZS ST]. open_zs ZS. cbn [msg_ptr di_zcalloc di_zcfree haI] in ZS. unfold ZA_ZCALLOC, ZA_ZCFREE in ZS.
  pose proof (st_A _ _ _ _ _ _ ST) as GA. open_A GA.
  pose proof (unbox _ ROOM) as RM0.
  assert (RST : - 2^31 <= ds_status X < 2^31) by lia.
  unfold spP, deflA_saved in FR. cbn [app] in FR. unfold ZA_DEFL_DISP.
  pose proof FR as FRW. destruct FRW as [[FWW _] _]. cbn [cells_wf] in FWW. destruct FWW as (FW1 & _ & _ & _ & _ & FW6 & _). cbn [cell_wf] in FW1, FW6.
  assert (LJ : length j128 = 32%nat) by exact FW6. assert (LJ0 : length j0 = 96%nat) by exact FW1.
  zhide.
  zstep. slT. zs. zstep. zs. zs. zs. zs. zs. zs. name_mem mF.

  assert (DIF : DI Σ c X (spF L flush j0 (firstn 16 j128 ++ le8 (wz (dl_S L + 24)) ++ skipn 24 j128)) mF).
  { apply (dinvG_silent RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X _ m mF _ _ DI0 MU WM); [assumption| exact STK| assumption| | | exact ROOM|].
    - apply (DREP_agree haI asegs m mF L X DR).
      + eapply (ag_blocks_munch haI); [exact LAY| exact MUf| | | | |]; cbn [disjoint_from]; slia.
      + apply (agree_iv_of_munch _ m mF _ _ MUf); [lia| lia| cbn [disjoint_from]; slia].
    - apply (dout_agree asegs m mF L rest0 _ DOUT RM0). apply (agree_iv_of_munch _ m mF _ _ MUf); [lia| lia| cbn [disjoint_from]; slia].
    - unfold spF, deflA_saved. cbn [app]. eapply rw_cells_recast; [exact FR | cbn [cells_wf cell_wf]; repeat split; try exact I; try (rewrite ?length_app, ?length_firstn, ?length_skipn, ?length_le8, ?LJ, ?LJ0; lia) | cbn [cells_bytes cbytes]; rewrite ?app_assoc; reflexivity]. }
  destruct HST as [E|[E|[E|E]]]; rewrite E in *.
  -
    zstep. closed_br. unfold DKHG in KH. eapply (KH eq_refl). all: first [exact DIF | (apply fsk8_midH; [rewrite length_firstn, LJ; reflexivity | reflexivity]) | exact (wz 0)].
  -
    zstep. closed_br. zstep. zstep. closed_br. unfold DKGZG in KGZ. rewrite E in KGZ. eapply (KGZ eq_refl).
    all: first [exact DIF | (unfold fr144; apply fsk8_mid; [rewrite length_firstn, LJ; reflexivity | rewrite ?length_le8; reflexivity]) | exact (wz 0)].
  -
    zstep. closed_br. zstep. zstep. closed_br. unfold DKC, DKG in K113. rewrite E in K113. eapply (K113 eq_refl). exact DIF.
  -
    zstep. closed_br. zstep. zstep. closed_br.
    zstep. zstep. slT. zstep. zs. zstep. if_cases KI; zify_cond KI; rewrite ?unsigned_lit in KI by lia.
    + eapply (defl_buferrG RT AF Σ0 L flush inp rest0 lo r me CTX Σ c Q X 0x8ea64); [right; right; split; reflexivity| exact DIF| reflexivity| apply (KERR eq_refl); lia].
    + zstep. unfold DK98, DKG in K98. eapply (K98 eq_refl ltac:(lia)). exact DIF.
Qed.
End HDRG4.
