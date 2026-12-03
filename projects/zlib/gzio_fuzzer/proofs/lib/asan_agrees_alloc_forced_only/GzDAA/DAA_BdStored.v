(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/X_close.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 118 of its 138 lines of code are new or changed and 241 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzDAA/DAA_BdStored.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_slow_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_defl_iface Z_defl_path.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel FillWinModel
  FlushBlockModel DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_libiface D_clx L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZA_kit Z_dimgA ZG_dkit ZA_env Z_trees_iface Z_defl_iface Z_defl_kitA Zg_defl_kitA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_defl_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dinit_kit Zg_defl_ifaceA Zg_defl_armsA Zg_defl_blocksA Zg_deflA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzDAA Require Import DAA_Kit DAA_Bstate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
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

Lemma tsb_strm0 : forall s, ds_strm (tr_stored_block s None 0 0) = ds_strm s.
Proof. intros s. exact (k_tr_stored_block _ _ _ keeps_strm eq_refl s None 0 0). Qed.

Section RET.
Variable RT : rt_sig.
Variables (Σ0 : rts RT) (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Let DI := DINVA RT Σ0 L rest0 lo r me.

(** back from the empty stored block at 0x8fe98 (the callee kept s0..s11) *)
Definition DKTSRG (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (z9_ : word) (F : bvmap 5 word) (fc : fcsr0) (y1 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y23 y24 y25 y28 y29 y30 y31 : word)
         (j0 j128 : list byte) (m : mem),
    DI Σ c X (spF L flush j0 j128) m ->
    evt asegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -336)) (r_gp r) (r_tp r) y5 y6 y7 y8 z9_ y10
                         y11 y12 y13 y14 y15 y16 y17 (wz SHB) y19 y20 (wz (dl_As L + 76))
                         (wz (Z.shiftr (dl_As L + 40) 3 + SHB)) (wz (dl_S L + 56)) (wz (dl_S L + 24)) (wz (dl_As L + 40)) (wz (dl_S L + 32)) (wz (dl_As L)) y28 y29 y30 y31)
                    F (wz 0x90c04) fc None m (seg_rom asegs)).
End RET.

Section TSBRET.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : defl_ctxG RT Σ0 L flush inp rest0 lo r me.
Let DI := DINVA RT Σ0 L rest0 lo r me.

(** 0x8fe98 .. 0x8fea4: on to flush_pending, or (Z_FULL_FLUSH) CLEAR_HASH at 0x8fea8 *)
Lemma defl_tsbretG : forall Σ c (Q : machine_state -> Prop) (X : deflate_state),
  (flush <> 3 -> DKFP3G RT Σ0 L flush rest0 lo r me Σ c Q X) ->
  (flush = 3 -> forall x10, DKG RT Σ0 L flush rest0 lo r me 0x90c14 Σ c Q x10 X) ->
  DKTSRG RT Σ0 L flush rest0 lo r me Σ c Q X.
Proof.
  intros Σ c Q X KFP KFULL. unfold DKTSRG. intros z9_ F fc. intros until j128. intros m DI0.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof CTX as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HFL _ _]. unfold Z_BLOCK in HFL.
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM).
  destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU352 : bv_unsigned (wz (sp + -352)) = sp + -352) by (apply unsigned_lit; lia).
  unfold spF, deflA_saved in FR. cbn [app] in FR.
  zhide.
  zstep. zstep. zstep. zstep. if_cases K3; zify_cond K3; rewrite ?unsigned_lit in K3 by lia.
  - zstep. zstep. unfold DKFP3G in KFP. eapply (KFP ltac:(lia)). exact DI0.
  - replace (wz 3) with (wz flush) by (f_equal; lia).
    unfold DKG in KFULL. eapply (KFULL ltac:(lia)). exact DI0.
Qed.
End TSBRET.

Section TSBCALL.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis HTSB : tr_stored_block_cpsAg RT.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis FDO : fdfs_only PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis CTX : defl_ctxG RT Σ0 L flush inp rest0 lo r me.
Variable B : Z.
Hypothesis CRB : B <= rt_credit RT Σ0.
Variable POST : config -> Prop.
Let DI := DINVA RT Σ0 L rest0 lo r me.
Local Notation fbw := (Z_to_bv 64 (bv_unsigned (r_sp r) + -336)).
Local Notation CK' := (CK RT PMc POST).

(** the call at 0x8fe94: _tr_stored_block(s, NULL, 0, 0), back at 0x8fe98 *)
Lemma cut_tsbG : forall Σ c X,
  BINV 65536 X -> ds_pending (tr_stored_block X None 0 0) <= 65536 -> c <= B ->
  (forall Σ', DKTSRG RT Σ0 L flush rest0 lo r me Σ' c (CK' Σ') (tr_stored_block X None 0 0)) ->
  DKTSBG RT Σ0 L flush rest0 lo r me Σ c (CK' Σ) X.
Proof.
  intros Σ c X BI RP HC KR. unfold DKTSBG. intros z9_ F fc. intros until m. intros DI0. apply evt_done. unfold CK.
  intros T cfg Hc Hk.
  pose proof CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC HFL CR TP].
  unfold ZA_DEFL_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  pose proof DI0 as (DR & DOUT & ROOMX & FR & ENV & PR & WM0 & ZS). pose proof ZS as (LVe & FRe & SPe & CRe).
  pose proof DR as [ZSc ST].
  assert (EU : bv_unsigned fbw = bv_unsigned (r_sp r) + -336) by (apply unsigned_lit; lia).
  apply (HTSB Σ PMc (wz 0x90c04) fbw (r_gp r) (r_tp r) y5 y6 y7 y8 z9_ (wz (dl_As L)) (wz 0) (wz 0) (wz 0) y14 y15 y16 y17
           (wz SHB) y19 y20 (wz (dl_As L + 76)) (wz (gsh (dl_As L + 40))) (wz (dl_S L + 56)) (wz (dl_S L + 24)) (wz (dl_As L + 40)) (wz (dl_S L + 32)) (wz (dl_As L)) y28 y29 y30 y31 F fc m L X None 0 0 lo
           FDO MST TP eq_refl eq_refl eq_refl eq_refl).
  - exact ST.
  - rewrite EU. exact ENV.
  - rewrite EU. unfold ZA_TSB_STACK_G, RT_STACK. lia.
  - exact BI.
  - exact RP.
  - intros C. exfalso. apply C. reflexivity.
  - cbn [fb_buf_ok]. first [exact I | lia | reflexivity | constructor].
  - lia.
  - lia.
  - exact Hc.
  - intros c2 (Σ' & Hc2 & SAME'). clear Hc.
    destruct (ASTA_unpack RT Σ' _ _ c2 Hc2) as (ms2 & (v & m1 & RST & RA & PRESc & ST1) & Hc2'). clear Hc2.
    destruct RST as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F1 & fc1 & ->).
    rewrite EU in RA, PRESc. rewrite (ret_pc_even 0x90c04) in Hc2' by lia.
    pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). cbn [di_top haI] in RS. unfold ZA_SEGTOP in RS.
    pose proof BEL as BEL'. below_openA BEL'. pose proof IO as IO'. io_openA IO'.
    pose proof ENV as [HAe _ _ LOWe _ _ _ LVf HOME _ _ _].
    pose proof (shome_range RT AF Σ m _ _ HAe HOME) as (FR0 & FRr1).
    assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
    assert (INb : In (dl_Ab L, 65536) (rt_live RT Σ)) by (apply LVf; left; reflexivity).
    pose proof (la_Ss _ _ LAY) as SEPfs. pose proof (la_Sb _ _ LAY) as SEPfb. unfold apart in SEPfs, SEPfb.
    pose proof (dinvG_tcall RT AF Σ0 L flush inp rest0 lo r me CTX Σ Σ' c 0 X _ m m1 (tr_stored_block X None 0 0)
                  [(lo, bv_unsigned (r_sp r) + -336); (dl_As L, dl_As L + DS_SIZE); (dl_Ab L, dl_Ab L + DS_PEND)]
                  DI0 eq_refl RA SAME' PRESc) as DI1.
    rewrite Z.add_0_r in DI1.
    specialize (DI1 ltac:(intros x Hx; unfold deflA_W, slow_W in Hx; cbn [outside] in Hx |- *;
                          destruct Hx as (H1 & H2 & H3 & _ & _ & _ & H7 & _); refine (conj _ (conj H3 (conj H7 I))); clear - H1; lia)).
    specialize (DI1 ltac:(intros x Hx; cbn [outside]; clear - Hx LO Bs Bb BS IOo; repeat split; lia)).
    specialize (DI1 ltac:(intros x Hx; cbn [outside]; unfold STACK_WIN in *; clear - Hx FRr1 LOWe SEPfs SEPfb; repeat split; lia)).
    specialize (DI1 ltac:(intros x Hx; cbn [outside]; pose proof (io_no _ _ _ _ _ _ IO) as NO0; pose proof (io_os _ _ _ _ _ _ IO) as SEPos;
                          pose proof (io_ob _ _ _ _ _ _ IO) as SEPob; unfold apart in SEPos, SEPob;
                          clear - Hx NO0 LO SEPos SEPob; repeat split; lia)).
    specialize (DI1 ST1 (tsb_strm0 X)).
    pose proof (KR Σ' z9_ F1 fc1 (wz 0x90c04) u0 u1 u2 y8 v b1 b2 b3 b4 b5 b6 b7 y18 y19 y20 y23 y24 y25 u3 u4 u5 u6 j0 j128 m1 DI1) as W.
    exact (cps_of_evtK RT AF Σ' PMc POST _ MST W T c2 Hc2' Hk).
Qed.
End TSBCALL.
