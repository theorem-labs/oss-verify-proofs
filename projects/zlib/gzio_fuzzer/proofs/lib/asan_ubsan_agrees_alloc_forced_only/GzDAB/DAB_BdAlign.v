(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/bndiv/proofs/lib/B/R_qcbrec_S.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 72 of its 87 lines of code are new or changed and 267 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/GzDAB/DAB_BdAlign.v of this fuzz target, with its module paths changed. *)
(** * GzDAB.DAB_BdAlign: deflate()'s Z_PARTIAL_FLUSH block_done arm on gzio's both image, the B twin of projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzDAA/DAA_BdAlign.v

    From [DAB_Bstate.DKTAG] (the _tr_align call at 0xa0740) to flush_pending's call at 0xa08dc
    ([B.Zg_defl_blocksA.DKFP3G]) on [tr_align X1]: [GzDAB.DAB_TrAlign.tr_align_stmtA], then 0xa0744 .. 0xa08dc
    (ld a2,144(sp); j 0xa08d8; mv a0,a2; jal flush_pending). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_slow_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_defl_iface Z_defl_path.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel FillWinModel
  FlushBlockModel TrSmallModel DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_libiface D_clx L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_env Z_trees_iface Z_defl_iface Z_bkit Zg_defl_ifaceA Z_defl_kitA Zg_defl_kitA Zg_defl_armsA Zg_defl_pendA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_defl_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZG_dinit_kit Zg_defl_blocksA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAB Require Import DAB_TrAlign DAB_Bstate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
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

Lemma ta_strmB : forall s, ds_strm (tr_align s) = ds_strm s.
Proof.
  intros s. unfold tr_align, send_code.
  rewrite (k_bi_flush _ _ _ keeps_strm eq_refl), !(k_send_bits _ _ _ keeps_strm eq_refl). reflexivity.
Qed.

Section BDALIGN.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis HTA : tr_align_stmtA RT.
Variables (Σ0 : rts RT) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : defl_ctxG RT Σ0 L flush inp rest0 lo r me.
Let DI := DINVA RT Σ0 L rest0 lo r me.

Lemma defl_taG : forall Σ c (Q : machine_state -> Prop) (X1 : deflate_state),
  BINV DS_PEND X1 -> ds_pending (tr_align X1) <= DS_PEND ->
  DKFP3G RT Σ0 L flush rest0 lo r me Σ c Q (tr_align X1) ->
  DKTAG RT Σ0 L flush rest0 lo r me Σ c Q X1.
Proof using HTA CTX AF.
  intros Σ c Q X1 BI ROOMT KFP. unfold DKTAG. intros z9_ F fc. intros until j128. intros m DI0.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM).
  destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'. pose proof IO as IO'. io_openA IO'.
  unfold zlength in *. cbn [di_top haI] in RS. unfold ZA_SEGTOP in RS.
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU256 : bv_unsigned (wz (sp + -256)) = sp + -256) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (la_Ss _ _ LAY) as SEPSs. pose proof (la_zS _ _ LAY) as SEPzS. pose proof (la_zs _ _ LAY) as SEPzs. pose proof (la_zb _ _ LAY) as SEPzb.
  pose proof (la_sb _ _ LAY) as SEPsb. pose proof (la_Sb _ _ LAY) as SEPSb. unfold apart, sh_apart in SEPSs, SEPzS, SEPzs, SEPzb, SEPsb, SEPSb.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  assert (INb : In (dl_Ab L, 65536) (rt_live RT Σ)) by (apply LVf; left; reflexivity).
  pose proof (munch_refl (deflA_W L rest0 lo r) m) as MU. unfold deflA_W, slow_W in MU. fold sp in MU. pose proof (wmono_refl bsegs m) as WM.
  pose proof (dinvG_AM RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X1 _ m DI0) as AM. unfold deflA_W, slow_W in AM. fold sp in AM.
  pose proof (munch_refl [(lo, sp); (dl_As L, dl_As L + 5968); (dl_Ab L, dl_Ab L + 65536)] m) as MUf2.
  pose proof DR as [ZS ST]. open_zs ZS. cbn [msg_ptr di_zcalloc di_zcfree haI] in ZS. unfold ZA_ZCALLOC, ZA_ZCFREE in ZS.
  pose proof (unbox _ ROOM) as RM0.
  unfold spF, deflA_saved in FR. cbn [app] in FR. unfold ZA_TR_ALIGN_D.
  zhide.
  call (HTA Σ L X1 lo).
  1:{ exact ST. } 1:{ assumption. } 1:{ apply (af_client_consts RT AF Σ). apply AM; assumption. } 1:{ apply AM; assumption. } 1:{ exact LOWf. } 1:{ exact LVf. }
  1:{ rewrite EU256. assumption. } 1:{ rewrite EU256. unfold ZA_TRALIGN_STACK. lia. } 1:{ rewrite EU256. unfold USTACK_TOP. lia. }
  1:{ exact BI. } 1:{ exact ROOMT. } 1:{ reflexivity. }
  rewrite EU256 in PC. name_mem mC.
  pose proof (ta_strmB X1) as ES1.
  assert (DI2 : DI Σ c (tr_align X1) (spF L flush j0 j128) mC).
  { apply (dinvG_silent RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X1 _ m mC _ _ DI0 MU WM); [assumption| exact PC| assumption| | | |].
    - split; [exists zp1, zp2, zp3, zresv; rewrite ES1; exact ZS| exact POST].
    - unfold dout. rewrite ES1. apply (dout_agree bsegs m mC L rest0 _ DOUT RM0). apply (agree_iv_of_munch _ m mC _ _ MUf2); [lia| lia| cbn [disjoint_from]; slia].
    - rewrite ES1. exact ROOM.
    - unfold spF, deflA_saved. cbn [app]. exact FR. }
  zstep. zstep. zstep. zstep.
  unfold DKFP3G in KFP. eapply KFP. exact DI2.
Qed.
End BDALIGN.
