(* reloc-zl14c 4e0c49d531b6f61489fe4ef3149f92b1 *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs, library module names changed. *)
(* reloc_lits: moved to the unpatched link (asan) *)

(* Modified by Theorem Labs, 2026-12. Share the stream return and frame rules. *)
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.Contracts.Stream Require ReturnFrame.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_slow_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_defl_iface Z_defl_path Zg_defl_path Z_flushpend Z_slow_model Z_dkit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_defl_model Zg_defl_hdr.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel FillWinModel DeflateSafe RefDeflFast1 RefDeflFastM RefDeflSlow6 RefDeflSafeS.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require RefDeflSafeL0 DeflateTaintStored.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_libiface D_clx L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZA_kit Z_dimgA ZG_dkit ZA_env Z_trees_iface Z_defl_iface Z_defl_kitA Zg_defl_ifaceA Zg_defl_kitA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import D_rlkit Zg_defl_armsA Zg_defl_entryA Zg_defl_pendA Zg_defl_pend2A Zg_defl_hdrA Zg_defl_hdr2A Zg_defl_hdr3A Zg_defl_blocksA Zg_defl_finA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Notation body_pathg := P.Zg_defl_path.body_pathg.
Notation blocks_pathg := P.Zg_defl_path.blocks_pathg.
Notation dblk := P.Zg_defl_path.dblk.
Notation fin_path := P.Z_defl_path.fin_path.
Notation ole := P.Z_defl_path.ole.
Notation blk_cond := P.Z_defl_path.blk_cond.

Lemma zhdr_lbsg : forall X, ds_w_bits X = 15 -> 0 <= ds_strategy X <= 1 -> ds_lit_bufsize (zhdr_st X) = ds_lit_bufsize X.
Proof. intros X WB SG. rewrite (zhdr_eqg X WB SG). cbv zeta. destruct (ds_strstart X =? 0); reflexivity. Qed.

Lemma zhdr_avail_outg : forall X, ds_w_bits X = 15 -> 0 <= ds_strategy X <= 1 -> cs_avail_out (ds_strm (zhdr_st X)) = cs_avail_out (ds_strm X).
Proof. intros X WB SG. rewrite (zhdr_eqg X WB SG). cbv zeta. destruct (ds_strstart X =? 0); reflexivity. Qed.

Lemma put_adler_lbs : forall X, ds_lit_bufsize (put_adler X) = ds_lit_bufsize X.
Proof. intros X. reflexivity. Qed.

Lemma put_adler_strm : forall X, ds_strm (put_adler X) = ds_strm X.
Proof. intros X. reflexivity. Qed.

Lemma sym_end_flush_pending : forall s, ds_sym_end (flush_pending s) = ds_sym_end s.
Proof.
  intros s. destruct (RefDeflSafeL0.SF_fields s (flush_pending s) (DeflateTaintStored.SF_flush_pending s)) as (_ & _ & _ & _ & (_ & _ & _ & _ & E & _) & _). exact E.
Qed.
Lemma sym_end_zhdrg : forall X, ds_w_bits X = 15 -> 0 <= ds_strategy X <= 1 -> ds_sym_end (zhdr_st X) = ds_sym_end X.
Proof. intros X WB SG. rewrite (zhdr_eqg X WB SG). cbv zeta. destruct (ds_strstart X =? 0); reflexivity. Qed.

Lemma lookahead_flush_pending : forall s, ds_lookahead (flush_pending s) = ds_lookahead s.
Proof.
  intros s. destruct (RefDeflSafeL0.SF_fields s (flush_pending s) (DeflateTaintStored.SF_flush_pending s)) as (_ & (_ & _ & _ & _ & _ & _ & E & _) & _). exact E.
Qed.
Lemma avail_in_flush_pending : forall s, cs_avail_in (ds_strm (flush_pending s)) = cs_avail_in (ds_strm s).
Proof.
  intros s. pose proof (flush_pending_eq s) as E. cbv zeta in E. rewrite E. clear E.
  destruct (fp_len (tr_flush_bits s) =? 0).
  - rewrite P.Z_slow_model.tr_flush_bits_strm'. reflexivity.
  - unfold fp_tail. cbv zeta. destruct (_ =? 0); cbn [ds_strm set_strm set_pending set_pending_out cs_avail_in cset_total_out cset_avail_out cs_emit cset_out_rev];
      rewrite P.Z_slow_model.tr_flush_bits_strm'; reflexivity.
Qed.
Lemma costg_flush_pending : forall s, ZA_DEFL_COSTG (flush_pending s) = ZA_DEFL_COSTG s.
Proof. intros s. unfold ZA_DEFL_COSTG. rewrite lookahead_flush_pending, avail_in_flush_pending. reflexivity. Qed.
Lemma costg_zhdr : forall X, ds_w_bits X = 15 -> 0 <= ds_strategy X <= 1 -> ZA_DEFL_COSTG (zhdr_st X) = ZA_DEFL_COSTG X.
Proof. intros X WB SG. unfold ZA_DEFL_COSTG. rewrite (zhdr_eqg X WB SG). cbv zeta. destruct (ds_strstart X =? 0); reflexivity. Qed.
Lemma costg_set_last_flush : forall s f, ZA_DEFL_COSTG (set_last_flush s f) = ZA_DEFL_COSTG s.
Proof. intros s f. reflexivity. Qed.

Lemma za_slow_costg_nonneg : forall la ai, 0 <= la -> 0 <= ai -> 0 <= za_slow_costg la ai.
Proof. intros la ai H1 H2. unfold za_slow_costg. apply Z.add_nonneg_nonneg; [| lia]. apply Z.mul_nonneg_nonneg; [lia|]. apply Z.div_pos; lia. Qed.

Lemma room_of_ole' : forall (R : deflate_state * Z) (rest0 : list byte) X,
  (length (cs_out_rev (ds_strm (fst R))) <= length rest0)%nat -> ole R X -> Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat.
Proof. intros R rest0 X RM [OL _]. apply box. lia. Qed.

Section ASMG.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis TRFB : tr_flush_bits_stmtA RT.
Hypothesis MCPY : memcpy_icontract RT e_asan_memcpy.
Hypothesis HFP : flush_pending_cpsA RT.
Hypothesis HSTO : deflate_stored_cpsA RT.
Hypothesis HSLOW : deflate_slow_cpsG RT.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis FDO : fdfs_only PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis CTX : defl_ctxG RT Σ0 L flush inp rest0 lo r me.

Variable B : Z.
Hypothesis CRB : B <= rt_credit RT Σ0.
Variable POST : config -> Prop.
Let DI := DINVA RT Σ0 L rest0 lo r me.
Local Notation fbw := (Z_to_bv 64 (bv_unsigned (r_sp r) + -336)).

Definition CK (Σ : rts RT) : machine_state -> Prop := fun ms => cps asegs (ASTA RT Σ PMc (eq ms)) POST.

Lemma CK_evt : forall Σ ms, evt asegs (CK Σ) ms -> CK Σ ms.
Proof. intros Σ ms W. unfold CK. exact (cps_of_evtK RT AF Σ PMc POST ms MST W). Qed.

Lemma HFL05 : 0 <= flush <= 5.
Proof. pose proof CTX as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HFL _ _]. unfold Z_NO_FLUSH, Z_FINISH, Z_BLOCK in HFL. lia. Qed.

Lemma call_fpG : forall Σ c X (ra : Z) (x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (j0 j128 j136 j152 : list byte) (m : mem),
  0 <= ra < 2^64 -> ra mod 2 = 0 ->
  fp_ok X -> ds_lit_bufsize X = 16384 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm (flush_pending X))) <= length rest0)%nat -> c <= B ->
  DI Σ c X (spF L flush j0 j128 j136 j152) m ->
  (forall (Σ' : rts RT) (F' : bvmap 5 word) (fc' : bv 32) (u0 u1 u2 v b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 : word) (m' : mem),
     DI Σ' c (flush_pending X) (spF L flush j0 j128 j136 j152) m' ->
     cps asegs (ASTA RT Σ' PMc (eq (MS (mkR (wz ra) fbw (r_gp r) (r_tp r) u0 u1 u2 x8 x9 v b1 b2 b3 b4 b5 b6 b7 x18 x19 x20 x21 x22
                                            x23 x24 x25 x26 x27 u3 u4 u5 u6) F' (wz ra) fc' None m' (seg_rom asegs)))) POST) ->
  cps asegs (ASTA RT Σ PMc (eq (MS (mkR (wz ra) fbw (r_gp r) (r_tp r) t0 t1 t2 x8 x9 (wz (dl_S L)) a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22
                                         x23 x24 x25 x26 x27 t3 t4 t5 t6) F (wz ZA_FLUSH_PENDING) fc None m (seg_rom asegs)))) POST.
Proof.
  intros until m. intros RA0 RA2 FPOK LBS RAO ROOM HC DI0 K. intros T cfg Hc Hk.
  pose proof CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC HFL CR TP].
  unfold ZA_DEFL_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  pose proof DI0 as (DR & DOUT & ROOMX & FR & ENV & PR & WM0 & ZS). pose proof ZS as (LVe & FRe & SPe & CRe).
  assert (EU : bv_unsigned fbw = bv_unsigned (r_sp r) + -336) by (apply unsigned_lit; lia).
  apply (HFP Σ PMc (wz ra) fbw (r_gp r) (r_tp r) t0 t1 t2 x8 x9 (wz (dl_S L)) a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25
           x26 x27 t3 t4 t5 t6 F fc m L X rest0 (zlength inp) lo FDO MST eq_refl TP).
  - exact DR.
  - exact DOUT.
  - rewrite EU. exact ENV.
  - rewrite EU. unfold ZA_FP_STACK, RT_STACK. lia.
  - unfold ZA_FP_COST. lia.
  - rewrite EU. unfold dlay_below in BEL |- *. lia.
  - exact IO.
  - rewrite LVe. exact OUC.
  - exact FPOK.
  - rewrite LBS. reflexivity.
  - exact RAO.
  - exact ROOM.
  - exact Hc.
  - intros c1 (Σ' & Hc1 & ZS'). clear Hc.
    destruct (ASTA_unpack RT Σ' _ _ c1 Hc1) as (ms1 & (v & m1 & RST & RA & PRES & DR1 & DOUT1) & Hc1'). clear Hc1.
    destruct RST as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F1 & fc1 & ->).
    rewrite EU in RA, PRES. rewrite (ret_pc_even ra) in Hc1' by lia.
    apply (K Σ' F1 fc1 u0 u1 u2 v b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 m1); [| exact Hc1'| exact Hk].
    pose proof BEL as BEL'. below_openA BEL'. pose proof IO as IO'. io_openA IO'.
    pose proof (dinvG_call RT Σ0 L flush inp rest0 lo r me AF CTX Σ Σ' c 0 X _ m m1 (flush_pending X) _ DI0 eq_refl RA
                  ltac:(unfold ZA_FP_COST in ZS'; exact ZS') PRES) as DI1.
    rewrite Z.add_0_r in DI1. apply DI1.
    + intros x Hx. unfold deflA_W, slow_W in Hx. unfold fp_W. cbn [outside] in Hx |- *. destruct Hx as (H1 & H2 & H3 & _ & _ & _ & H7 & H8 & _).
      refine (conj _ (conj H2 (conj H3 (conj H7 (conj H8 I))))). clear - H1. lia.
    + intros x Hx. unfold fp_W. cbn [outside]. clear - Hx LO Bs Bb BS IOo. repeat split; lia.
    + exact DR1.
    + exact DOUT1.
    + apply box. exact ROOM.
Qed.

Lemma cut_fpG : forall Σ c X,
  fp_ok X -> ds_lit_bufsize X = 16384 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm (flush_pending X))) <= length rest0)%nat -> c <= B ->
  (forall Σ', DKFRG RT Σ0 L flush rest0 lo r me Σ' c (CK Σ') (flush_pending X)) ->
  DKFPG RT Σ0 L flush rest0 lo r me Σ c (CK Σ) X.
Proof.
  intros Σ c X FPOK LBS RAO ROOM HC KR. unfold DKFPG. intros F fc. intros until m. intros DI0. apply evt_done. unfold CK.
  apply (call_fpG Σ c X 0x87f00 y8 y9 (wz SHB) y19 y20 (wz (dl_As L + 76)) (wz (gsh (dl_As L + 40))) y23 y24 (wz (dl_As L + 40)) (wz (dl_S L + 32)) (wz (dl_As L))
           F fc y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 j0 j128 j136 j152 m ltac:(lia) eq_refl FPOK LBS RAO ROOM HC DI0).
  intros Σ' F' fc' u0 u1 u2 v b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 m' DI1. apply CK_evt.
  exact (KR Σ' F' fc' u0 u1 u2 y8 y9 v b1 b2 b3 b4 b5 b6 b7 y19 y20 y23 y24 u3 u4 u5 u6 j0 j128 j136 j152 m' DI1).
Qed.

Lemma cut_fp2G : forall Σ c X,
  fp_ok X -> ds_lit_bufsize X = 16384 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm (flush_pending X))) <= length rest0)%nat -> c <= B ->
  (forall Σ', DKFR2G RT Σ0 L flush rest0 lo r me Σ' c (CK Σ') (flush_pending X)) ->
  DKFP2G RT Σ0 L flush rest0 lo r me Σ c (CK Σ) X.
Proof.
  intros Σ c X FPOK LBS RAO ROOM HC KR. unfold DKFP2G. intros F fc. intros until m. intros DI0. apply evt_done. unfold CK.
  apply (call_fpG Σ c X 0x8a284 (wz (gsh (dl_As L + 48))) y9 (wz SHB) (wz (dl_As L + 48)) y20 (wz (dl_As L + 76)) y22 y23 y24 y25 (wz (dl_S L + 32)) (wz (dl_As L))
           F fc y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 j0 j128 j136 j152 m ltac:(lia) eq_refl FPOK LBS RAO ROOM HC DI0).
  intros Σ' F' fc' u0 u1 u2 v b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 m' DI1. apply CK_evt.
  exact (KR Σ' F' fc' u0 u1 u2 y9 v b1 b2 b3 b4 b5 b6 b7 y20 y22 y23 y24 y25 u3 u4 u5 u6 j0 j128 j136 j152 m' DI1).
Qed.

Lemma cut_fp3G : forall Σ c X,
  fp_ok X -> ds_lit_bufsize X = 16384 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm (flush_pending X))) <= length rest0)%nat -> c <= B ->
  (forall Σ', DKFR3G RT Σ0 L flush rest0 lo r me Σ' c (CK Σ') (flush_pending X)) ->
  DKFP3G RT Σ0 L flush rest0 lo r me Σ c (CK Σ) X.
Proof.
  intros Σ c X FPOK LBS RAO ROOM HC KR. unfold DKFP3G. intros F fc. intros until m. intros DI0. apply evt_done. unfold CK.
  apply (call_fpG Σ c X 0x89ed8 y8 y9 (wz SHB) y19 y20 (wz (dl_As L + 76)) y22 y23 y24 y25 (wz (dl_S L + 32)) (wz (dl_As L))
           F fc y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 j0 j128 j136 j152 m ltac:(lia) eq_refl FPOK LBS RAO ROOM HC DI0).
  intros Σ' F' fc' u0 u1 u2 v b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 m' DI1. apply CK_evt.
  exact (KR Σ' F' fc' u0 u1 u2 y8 y9 v b1 b2 b3 b4 b5 b6 b7 y19 y20 y22 y23 y24 y25 u3 u4 u5 u6 j0 j128 j136 j152 m' DI1).
Qed.

Lemma blkW_out : forall x, outside (deflA_W L rest0 lo r) x -> outside (slow_W L rest0 lo (bv_unsigned (r_sp r) + -336)) x.
Proof.
  intros x Hx. unfold deflA_W, slow_W in Hx. unfold slow_W. cbn [outside] in Hx |- *. destruct Hx as (H1 & Hrest). split; [clear - H1; lia| exact Hrest].
Qed.
Lemma blkW_frame : forall x, bv_unsigned (r_sp r) + -336 <= x < bv_unsigned (r_sp r) -> outside (slow_W L rest0 lo (bv_unsigned (r_sp r) + -336)) x.
Proof.
  intros x Hx. pose proof CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC HFL CR TP]. unfold ZA_DEFL_STACK, RT_STACK in LO.
  pose proof BEL as BEL'. below_openA BEL'. pose proof IO as IO'. io_openA IO'.
  unfold slow_W. cbn [outside]. clear - Hx LO Bs Bw Bp Bh Bb BS IOo. repeat split; lia.
Qed.

Lemma cut_slowG : forall Σ c X,
  P.Z_defl_iface.din_tie inp X -> slow_safe X flush ->
  ds_w_size X = 32768 -> ds_hash_size X = 32768 -> ds_lit_bufsize X = 16384 -> ds_sym_end X = 49149 -> ds_wrap X <> 2 -> ds_wrap X <> 0 ->
  cs_avail_in (ds_strm X) < 2^31 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm (fst (deflate_slow X flush)))) <= length rest0)%nat -> c + ZA_SLOW_COSTG X <= B ->
  - 2 <= ds_wrap X <= 2 ->
  (forall Σ', DKSRG RT Σ0 L flush rest0 lo r me Σ' (c + ZA_SLOW_COSTG X) (CK Σ') (fst (deflate_slow X flush)) (snd (deflate_slow X flush))) ->
  DKSLG RT Σ0 L flush rest0 lo r me Σ c (CK Σ) X.
Proof.
  intros Σ c X TIE SAFE WS HS LBS SYE W2 W0 RAI RAO ROOM HC WRP KR. unfold DKSLG. intros F fc. intros until m. intros DI0. apply evt_done. unfold CK.
  intros T cfg Hc Hk.
  pose proof CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC HFL CR TP].
  unfold ZA_DEFL_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  pose proof DI0 as (DR & DOUT & ROOMX & FR & ENV & PR & WM0 & ZS). pose proof ZS as (LVe & FRe & SPe & CRe).
  assert (EU : bv_unsigned fbw = bv_unsigned (r_sp r) + -336) by (apply unsigned_lit; lia).
  apply (HSLOW Σ PMc (wz 0x8994c) fbw (r_gp r) (r_tp r) y5 y6 y7 y8 y9 (wz (dl_As L)) (wz flush) (wz ZA_DEFLATE_SLOW) y13 y14 y15 y16 y17
           (wz SHB) y19 y20 (wz (dl_As L + 76)) y22 y23 y24 y25 (wz (dl_S L + 32)) (wz (dl_As L)) y28 y29 y30 y31 F fc m L X flush inp rest0 lo
           FDO MST eq_refl eq_refl TP).
  - exact DR.
  - exact (defl_dinG RT Σ0 L flush inp rest0 lo r me CTX m PR).
  - exact TIE.
  - exact DOUT.
  - rewrite EU. exact ENV.
  - rewrite EU. unfold ZA_SLOW_STACK, RT_STACK. lia.
  - lia.
  - rewrite EU. unfold dlay_below in BEL |- *. lia.
  - exact IO.
  - rewrite LVe. exact INC.
  - rewrite LVe. exact OUC.
  - exact SAFE.
  - exact HFL05.
  - exact WS.
  - exact HS.
  - exact LBS.
  - exact SYE.
  - exact W2.
  - exact W0.
  - exact RAI.
  - exact RAO.
  - exact ROOM.
  - exact WRP.
  - exact Hc.
  - intros c1 (Σ' & Hc1 & ZS'). clear Hc.
    destruct (ASTA_unpack RT Σ' _ _ c1 Hc1) as (ms1 & (v & m1 & RST & Returned) & Hc1'). clear Hc1.
    ReturnFrame.shadow_return Returned.
    destruct Returned as (RA & PRES & EV & Block).
    unfold ReturnFrame.status in EV. subst v.
    ReturnFrame.read_block Block. destruct Block as [DR1 DOUT1].
    destruct RST as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F1 & fc1 & ->).
    rewrite EU in RA, PRES. rewrite (ret_pc_even 0x8994c) in Hc1' by lia.
    pose proof (dinvG_call RT Σ0 L flush inp rest0 lo r me AF CTX Σ Σ' c (ZA_SLOW_COSTG X) X _ m m1 (fst (deflate_slow X flush)) _ DI0 eq_refl RA ZS' PRES
                  blkW_out blkW_frame DR1 DOUT1 ltac:(apply box; exact ROOM)) as DI2.
    pose proof (KR Σ' F1 fc1 (wz 0x8994c) u0 u1 u2 y8 y9 b1 b2 b3 b4 b5 b6 b7 y19 y20 y22 y23 y24 y25 u3 u4 u5 u6 j0 j128 j136 j152 m1 DI2) as W.
    exact (cps_of_evtK RT AF Σ' PMc POST _ MST W T c1 Hc1' Hk).
Qed.

Lemma cut_stoG : forall Σ c X,
  P.Z_defl_iface.din_tie inp X -> st_entry X ->
  ds_w_size X = 32768 -> ds_lit_bufsize X = 16384 -> ds_pending_buf_size X = 65536 -> ds_wrap X <> 2 ->
  cs_avail_in (ds_strm X) < 2^31 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm (fst (deflate_stored X flush)))) <= length rest0)%nat -> c <= B ->
  (forall Σ', DKSRG RT Σ0 L flush rest0 lo r me Σ' c (CK Σ') (fst (deflate_stored X flush)) (snd (deflate_stored X flush))) ->
  DKSTG RT Σ0 L flush rest0 lo r me Σ c (CK Σ) X.
Proof.
  intros Σ c X TIE SEN WS LBS PBS W2 RAI RAO ROOM HC KR. unfold DKSTG. intros F fc. intros until m. intros DI0. apply evt_done. unfold CK.
  intros T cfg Hc Hk.
  pose proof CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC HFL CR TP].
  unfold ZA_DEFL_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  pose proof DI0 as (DR & DOUT & ROOMX & FR & ENV & PR & WM0 & ZS). pose proof ZS as (LVe & FRe & SPe & CRe).
  assert (EU : bv_unsigned fbw = bv_unsigned (r_sp r) + -336) by (apply unsigned_lit; lia).
  apply (HSTO Σ PMc (wz 0x898e0) fbw (r_gp r) (r_tp r) y5 y6 y7 y8 y9 (wz (dl_As L)) (wz flush) y12 y13 y14 y15 y16 y17
           (wz SHB) y19 y20 (wz (dl_As L + 76)) y22 y23 y24 y25 (wz (dl_S L + 32)) (wz (dl_As L)) y28 y29 y30 y31 F fc m L X flush inp rest0 lo
           FDO MST eq_refl eq_refl TP).
  - exact DR.
  - exact (defl_dinG RT Σ0 L flush inp rest0 lo r me CTX m PR).
  - exact TIE.
  - exact DOUT.
  - rewrite EU. exact ENV.
  - rewrite EU. unfold ZA_STO_STACK, RT_STACK. lia.
  - unfold ZA_STO_COST. lia.
  - rewrite EU. unfold dlay_below in BEL |- *. lia.
  - exact IO.
  - rewrite LVe. exact INC.
  - rewrite LVe. exact OUC.
  - exact SEN.
  - exact HFL05.
  - exact WS.
  - exact LBS.
  - exact PBS.
  - exact W2.
  - exact RAI.
  - exact RAO.
  - exact ROOM.
  - exact Hc.
  - intros c1 (Σ' & Hc1 & ZS'). clear Hc.
    destruct (ASTA_unpack RT Σ' _ _ c1 Hc1) as (ms1 & (v & m1 & RST & Returned) & Hc1'). clear Hc1.
    ReturnFrame.shadow_return Returned.
    destruct Returned as (RA & PRES & EV & Block).
    unfold ReturnFrame.status in EV. subst v.
    ReturnFrame.read_block Block. destruct Block as [DR1 DOUT1].
    destruct RST as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F1 & fc1 & ->).
    rewrite EU in RA, PRES. rewrite (ret_pc_even 0x898e0) in Hc1' by lia.
    pose proof (dinvG_call RT Σ0 L flush inp rest0 lo r me AF CTX Σ Σ' c ZA_STO_COST X _ m m1 (fst (deflate_stored X flush)) _ DI0 eq_refl RA ZS' PRES
                  blkW_out blkW_frame DR1 DOUT1 ltac:(apply box; exact ROOM)) as DI2.
    unfold ZA_STO_COST in DI2. rewrite Z.add_0_r in DI2.
    pose proof (defl_storedretG RT Σ0 L flush rest0 lo r me Σ' c (CK Σ') _ _ (KR Σ')
                  F1 fc1 u0 u1 u2 y8 y9 b1 b2 b3 b4 b5 b6 b7 y19 y20 y22 y23 y24 y25 u3 u4 u5 u6 j0 j128 j136 j152 m1 DI2) as W.
    exact (cps_of_evtK RT AF Σ' PMc POST _ MST W T c1 Hc1' Hk).
Qed.

Lemma cut_mcpyG : forall Σ c d (X1 : deflate_state) (flen : Z),
  X1 = tr_flush_bits (set_last_flush d flush) -> flen = fp_len X1 -> 0 < flen ->
  fp_ok (set_last_flush d flush) -> ds_lit_bufsize d = 16384 -> 0 <= cs_avail_out (ds_strm d) < 2^31 ->
  (length (cs_out_rev (ds_strm (flush_pending (set_last_flush d flush)))) <= length rest0)%nat ->
  (cs_avail_out (ds_strm (flush_pending (set_last_flush d flush))) = 0 ->
   DKE RT Σ0 L rest0 lo r me Σ c (CK Σ) (wz 0) (set_last_flush (flush_pending (set_last_flush d flush)) (-1))) ->
  (cs_avail_out (ds_strm (flush_pending (set_last_flush d flush))) <> 0 -> DKB RT Σ0 L flush rest0 lo r me Σ c (CK Σ) (flush_pending (set_last_flush d flush))) ->
  DKMG RT Σ0 L flush rest0 lo r me Σ c (CK Σ) X1 flen.
Proof.
  intros Σ c d X1 flen EX1 Eflen FP FPOK LBS RAO ROOM KLF KB. unfold DKMG. intros F fc. intros until m1. intros DI0. apply evt_done. unfold CK.
  intros T cfg Hc Hk. unfold pendM_stG in Hc.
  pose proof CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC HFL CR TP].
  unfold ZA_DEFL_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  pose proof DI0 as (DR & DOUT & ROOMX & FR & ENV & PR & WM0 & ZS). pose proof ZS as (LVe & FRe & SPe & CRe).
  pose proof ENV as [ART1 MI1 ST1 LOWf TOPf ALf SP0f LVf (f & k & INf & Ff1 & Ff2) ZSH1 FRSf LIB1].
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof BEL as BEL'. below_openA BEL'. pose proof IO as IO'. io_openA IO'. unfold zlength in *.
  pose proof (af_frames_range RT AF Σ m1 f k ART1 INf) as (FR0 & FRr1 & _). pose proof (fs_size_nonneg k) as FSZ.
  assert (EU : bv_unsigned fbw = bv_unsigned (r_sp r) + -336) by (apply unsigned_lit; lia).
  set (sp := bv_unsigned (r_sp r)) in *.

  remember (set_last_flush d flush) as s1 eqn:Es1.
  assert (ESS : ds_strm s1 = ds_strm d) by (rewrite Es1; reflexivity).
  pose proof (P.Z_slow_model.tr_flush_bits_strm' s1) as ES. rewrite <- EX1 in ES. rewrite ESS in ES. rewrite ES in Hc.
  assert (EF : flush_pending s1 = fp_tail X1 flen).
  { pose proof (flush_pending_eq s1) as E. cbv zeta in E. rewrite <- EX1, <- Eflen in E. rewrite E.
    replace (flen =? 0) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity. }
  pose proof FPOK as [BI FPK]. assert (LBS1 : ds_lit_bufsize s1 = 16384) by (rewrite Es1; exact LBS).
  rewrite LBS1 in BI, FPK. change (16384 * 4) with 65536 in BI, FPK. cbv zeta in FPK. rewrite <- ?EX1 in FPK. rewrite <- ?Eflen in FPK.
  destruct FPK as (RP & RPB & RPO0 & RPO1 & RTO).
  assert (FL : 0 <= flen <= cs_avail_out (ds_strm d) /\ flen <= ds_pending X1).
  { rewrite Eflen. unfold fp_len. rewrite ES, wrap32_id by lia. destruct (Z.ltb_spec (cs_avail_out (ds_strm d)) (ds_pending X1)); lia. }

  pose proof DR as [ZSg DST1]. destruct ZSg as (zp1 & zp2 & zp3 & zresv & ZS1). rewrite ES in ZS1.
  destruct (st_A _ _ _ _ _ _ DST1) as (h1 & h2 & h3 & h4 & h5 & GA1).
  set (kk := length (cs_out_rev (ds_strm d))) in *.
  set (sl := arr_slice (ds_pending_buf X1) (ds_pending_out X1) flen).
  pose proof (st_pend _ _ _ _ _ _ DST1) as Gpend. unfold dpend in Gpend.
  pose proof (u8arr_sub_bytes asegs m1 (dl_Ab L) _ (Z.to_nat (ds_pending_out X1)) (Z.to_nat flen) Gpend ltac:(rewrite av8_length; lia)) as SRC.
  rewrite av8_slice in SRC by lia. rewrite Z2Nat.id in SRC by lia. fold sl in SRC. fold (zb8 sl) in SRC.
  assert (LBSl : length (zb8 sl) = Z.to_nat flen) by (unfold zb8; rewrite length_map; subst sl; apply P.Z_dkit.arr_slice_length').
  assert (LBZ : Z.of_nat (length (zb8 sl)) = flen) by (rewrite LBSl; lia).
  unfold dout in DOUT. rewrite ES in DOUT.
  assert (OL0 : (kk <= length rest0)%nat).
  { pose proof ROOM as RM. rewrite EF in RM. unfold fp_tail in RM. cbv zeta in RM. rewrite ES in RM.
    destruct (ds_pending X1 - flen =? 0); dsred in RM; unfold cs_emit in RM; dsred in RM; rewrite rev_append_rev, length_app, length_rev in RM; lia. }
  assert (KL : (kk + Z.to_nat flen <= length rest0)%nat).
  { pose proof ROOM as RM. rewrite EF in RM. unfold fp_tail in RM. cbv zeta in RM. rewrite ES in RM.
    destruct (ds_pending X1 - flen =? 0); dsred in RM; unfold cs_emit in RM; dsred in RM; rewrite rev_append_rev, length_app, length_rev, P.Z_dkit.arr_slice_length' in RM; lia. }
  pose proof (outv_length rest0 (ds_strm d) OL0) as OL.
  destruct (u8arr_split3 asegs m1 (dl_NO L) _ kk (Z.to_nat flen) DOUT ltac:(rewrite OL; exact KL)) as (O1 & _ & O3).
  pose proof (proj2 DOUT) as WR1. rewrite OL in WR1.
  assert (NE : rest0 <> []) by (intros E; rewrite E in KL; cbn in KL; lia).
  destruct OUC as [E|(p & pk & INp & P1 & P2)]; [exact (False_ind _ (NE E))|]. rewrite <- LVe in INp.
  pose proof (io_ob _ _ _ _ _ IO) as SEPob. pose proof (io_os _ _ _ _ _ IO) as SEPos. pose proof (io_oS _ _ _ _ _ IO) as SEPoS. pose proof (io_zo _ _ _ _ _ IO) as SEPzo.
  unfold apart, sh_apart in SEPob, SEPos, SEPoS, SEPzo.
  assert (INb : In (dl_Ab L, 65536) (rt_live RT Σ)) by (apply LVf; left; reflexivity).
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  apply (MCPY Σ PMc (wz 0x87a60) fbw (r_gp r) (r_tp r) y5 y6 y7 y8 (wz flen)
           (wz (dl_NO L + Z.of_nat kk)) (wz (dl_Ab L + ds_pending_out X1)) (wz flen) (wz (dl_S L)) y14 y15 y16 y17
           (wz SHB) (wz (dl_As L + 32)) (wz (gsh (dl_As L + 32))) (wz (dl_As L + 76)) (wz (gsh (dl_As L + 40))) y23 (wz (dl_S L + 24)) (wz (dl_As L + 40))
           (wz (dl_S L + 32)) (wz (dl_As L)) y28 y29 y30 y31 F fc m1
           (dl_NO L + Z.of_nat kk) (dl_Ab L + ds_pending_out X1) (zb8 sl) lo FDO MST).
  - reflexivity.
  - reflexivity.
  - rewrite LBZ. reflexivity.
  - lia.
  - lia.
  - lia.
  - exact SRC.
  - rewrite LBZ. exact (checked_src_live RT AF Σ m1 fbw lo (dl_Ab L) 65536 (dl_Ab L + ds_pending_out X1) flen ART1 INb ltac:(lia) ltac:(lia) LOWf).
  - rewrite LBZ. exact (checked_dst_live RT AF Σ m1 fbw p pk (dl_NO L + Z.of_nat kk) flen ART1 INp ltac:(lia) ltac:(lia) ltac:(lia)).
  - rewrite LBZ. lia.
  - exact ART1.
  - exact MI1.
  - unfold call_ok. rewrite EU. split; [exact ST1|]. split; [exact LOWf|]. unfold RT_STACK, USTACK_TOP. split; [lia|]. split; [lia| exact ALf].
  - exact Hc.
  - intros c3 Hc3. clear Hc.
    destruct (ASTA_unpack RT Σ _ _ c3 Hc3) as (ms3 & (m2 & RS3 & (ART2 & MI2 & WM2 & ST2) & PRES2 & BS2) & Hc3'). clear Hc3.
    destruct RS3 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F3 & fc3 & ->).
    rewrite EU in ST2, PRES2. rewrite LBZ in PRES2. rewrite (ret_pc_even 0x87a60) in Hc3' by lia.
    set (dd := dl_NO L + Z.of_nat kk) in *.
    assert (PW : forall a : word, (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (sp + -336) x /\ ~ (dd <= x < dd + flen)) (bv_unsigned a) -> m2 a = m1 a)
      by (intros a [H1 H2]; exact (PRES2 a H1 H2)).
    assert (FR2 : rw_cells asegs m2 (sp + -336) (spP L flush j0 j120 j128 j136 j144 j152 j192 j200 j208 ++ deflA_saved r)).
    { apply (rw_cells_agree asegs m1 m2 _ _ FR). apply (agree_iv_of_pw _ m1 m2 _ _ PW); [lia| |].
      - unfold spP, deflA_saved. cbn [cells_size csize Nat.add app]. lia.
      - intros x Hx. unfold spP, deflA_saved in Hx. cbn [cells_size csize Nat.add app] in Hx. split; [left; unfold USTACK_TOP in *; lia| lia]. }
    assert (ZS2 : rw_cells asegs m2 (dl_S L) (zs_call_cells haI L (ds_strm d) zp1 zp2 zp3 zresv)).
    { apply (rw_cells_agree asegs m1 m2 _ _ ZS1). apply (agree_iv_of_pw _ m1 m2 _ _ PW); [lia| |].
      - unfold zs_call_cells, zs_priv_cells. cbn [cells_size csize Nat.add app]. lia.
      - intros x Hx. unfold zs_call_cells, zs_priv_cells in Hx. cbn [cells_size csize Nat.add app] in Hx.
        split; [right; right; right; left; exists f, k; split; [exact INf| lia]| lia]. }
    assert (GA2 : rw_cells asegs m2 (dl_As L) (dsA_cells L X1 h1 h2 h3 h4 h5)).
    { apply (rw_cells_agree asegs m1 m2 _ _ GA1). apply (agree_iv_of_pw _ m1 m2 _ _ PW); [lia| |].
      - unfold dsA_cells. cbn [cells_size csize Nat.add]. lia.
      - intros x Hx. unfold dsA_cells in Hx. cbn [cells_size csize Nat.add] in Hx.
        split; [right; right; left; exists (dl_As L), 5968; split; [exact INs| lia]| lia]. }
    assert (DST2 : DST haI asegs m2 L X1).
    { apply (DST_agree haI asegs m1 m2 L X1 DST1). apply (ag_blocks_of_pw haI _ m1 m2 L LAY PW).
      intros x Hx. destruct (in_dchunks L x Hx) as (q & qn & INq & Rq). split.
      - right; right; left. exists q, qn. split; [apply LVf; exact INq| exact Rq].
      - pose proof (io_ow _ _ _ _ _ IO) as S1. pose proof (io_op _ _ _ _ _ IO) as S2. pose proof (io_oh _ _ _ _ _ IO) as S3.
        unfold apart in S1, S2, S3. unfold in_dblocks in Hx. lia. }
    assert (O1' : u8arr asegs m2 (dl_NO L) (firstn kk (outv rest0 (ds_strm d)))).
    { apply (u8arr_agree asegs m1 m2 _ _ O1). rewrite length_firstn, OL, Nat.min_l by lia.
      apply (agree_iv_of_pw _ m1 m2 _ _ PW); [lia| lia|]. intros x Hx. split; [right; right; left; exists p, pk; split; [exact INp| lia]| lia]. }
    assert (O3' : u8arr asegs m2 (dd + flen) (skipn (kk + Z.to_nat flen) (outv rest0 (ds_strm d)))).
    { replace (dd + flen) with (dl_NO L + Z.of_nat kk + Z.of_nat (Z.to_nat flen)) by lia.
      apply (u8arr_agree asegs m1 m2 _ _ O3). rewrite length_skipn, OL.
      apply (agree_iv_of_pw _ m1 m2 _ _ PW); [lia| lia|]. intros x Hx. split; [right; right; left; exists p, pk; split; [exact INp| lia]| lia]. }
    assert (NEW : u8arr asegs m2 dd (zb8 sl)).
    { split; [exact BS2|]. rewrite LBZ. apply (wr_at_transport asegs m1 m2); [| exact WM2].
      apply (wr_at_sub m1 (dl_NO L) (Z.of_nat (length rest0))); [exact WR1| lia| lia| lia]. }
    assert (OUT2 : dout asegs m2 L rest0 (cs_emit (ds_strm d) sl)).
    { unfold dout. rewrite outv_emit by (subst sl kk; rewrite P.Z_dkit.arr_slice_length'; exact KL).
      apply u8arr_app. split; [exact O1'|]. rewrite length_firstn, OL, Nat.min_l by lia.
      apply u8arr_app. split; [exact NEW|]. rewrite LBZ. subst sl. rewrite P.Z_dkit.arr_slice_length'. exact O3'. }
    clear O1 O3 O1' O3' NEW WR1.

    assert (ENV2 : denvA RT Σ m2 L (sp + -336) lo).
    { apply (denvA_icpt RT AF Σ m1 m2 L (sp + -336) lo dd flen ENV ltac:(lia) (conj ART2 (conj MI2 (conj WM2 ST2))) PRES2).
      - intros x Hx. pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR. lia.
      - intros x Hx. pose proof (deflG_W_lib RT Σ0 L flush inp rest0 lo r me CTX x Hx) as Ho. unfold deflA_W, slow_W in Ho. cbn [outside] in Ho.
        destruct Ho as (_ & _ & _ & _ & _ & _ & _ & HNO & _). clear - HNO KL FP. lia. }
    assert (PR2 : rt_pres_fp (rt_live RT Σ0) (rt_frames RT Σ0) sp (deflA_W L rest0 lo r) me m2).
    { intros a Ha Ho. rewrite (PRES2 a); [exact (PR a Ha Ho)| |].
      - rewrite LVe, FRe. apply (aclient_mono (rt_live RT Σ0) (rt_frames RT Σ0) sp); [exact Ha| auto| auto| lia].
      - unfold deflA_W, slow_W in Ho. cbn [outside] in Ho. destruct Ho as (_ & _ & _ & _ & _ & _ & _ & HNO & _). clear - HNO KL FP. lia. }
    subst s1.
    pose proof (defl_pend2G RT AF Σ0 L flush inp rest0 lo r me CTX Σ c (CK Σ) d X1 flen sl F3 fc3
                  u0 u1 u2 y8 (wz dd) b1 b2 b3 b4 b5 b6 b7 y23 u3 u4 u5 u6 j0 j120 j128 j136 j144 j152 j192 j200 j208 m2 zp1 zp2 zp3 zresv h1 h2 h3 h4 h5
                  EX1 Eflen FP eq_refl FPOK LBS RAO MI2 ENV2 PR2 (wmono_trans _ _ _ _ WM0 WM2) ZS FR2 ZS2 GA2 DST2 OUT2
                  ltac:(apply box; exact ROOM) KLF KB) as W.
    exact (cps_of_evtK RT AF Σ PMc POST _ MST W T c3 Hc3' Hk).
Qed.

Variables (R : deflate_state * Z).
Hypothesis EXIT : forall Σ c X rc, c <= B -> R = (X, rc) -> DKE RT Σ0 L rest0 lo r me Σ c (CK Σ) (wz rc) X.
Hypothesis ROOMR : (length (cs_out_rev (ds_strm (fst R))) <= length rest0)%nat.

End ASMG.

Section DEFLG.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis TRFB : tr_flush_bits_stmtA RT.
Hypothesis MCPY : memcpy_icontract RT e_asan_memcpy.
Hypothesis HFP : flush_pending_cpsA RT.
Hypothesis HSTO : deflate_stored_cpsA RT.
Hypothesis HSLOW : deflate_slow_cpsG RT.

End DEFLG.
