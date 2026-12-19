(* reloc-zl14c 1ef9fc8dcfbdfd961ca89746232d4394 *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs, library module names changed. *)
(* reloc_lits: moved to the unpatched link (both) *)

(* Modified by Theorem Labs, 2026-12. Share the stream return and frame rules. *)
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.Contracts.Stream Require ReturnFrame.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_slow_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_defl_iface Z_defl_path Z_flushpend Z_slow_model Z_dkit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_defl_model Zg_defl_hdr.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel FillWinModel DeflateSafe RefDeflFast1 RefDeflFastM RefDeflSlow6 RefDeflSafeS.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require RefDeflSafeL0 DeflateTaintStored.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_libiface D_clx L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_env Z_trees_iface Z_defl_iface Z_defl_kitA Zg_defl_ifaceA Zg_defl_kitA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import D_rlkit Zg_defl_armsA Zg_defl_entryA Zg_defl_pendA Zg_defl_hdrA Zg_defl_pshortA Zg_defl_hdr2A Zg_defl_blocksA Zg_defl_finA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Notation body_pathg := B.Zg_defl_path.body_pathg.
Notation blocks_pathg := B.Zg_defl_path.blocks_pathg.
Notation dblk := B.Zg_defl_path.dblk.
Notation fin_path := B.Z_defl_path.fin_path.
Notation ole := B.Z_defl_path.ole.
Notation blk_cond := B.Z_defl_path.blk_cond.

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

Lemma fp_avail_out : forall s, 0 <= cs_avail_out (ds_strm s) ->
  0 <= cs_avail_out (ds_strm (flush_pending s)) <= cs_avail_out (ds_strm s).
Proof.
  intros s RA. rewrite flush_pending_eq. cbv zeta. pose proof (P.Z_slow_model.tr_flush_bits_strm' s) as ES.
  assert (EL : 0 <= fp_len (tr_flush_bits s) <= cs_avail_out (ds_strm s)).
  { unfold fp_len. rewrite ES. pose proof (wrap32_range (ds_pending (tr_flush_bits s))).
    destruct (Z.ltb_spec (cs_avail_out (ds_strm s)) (wrap32 (ds_pending (tr_flush_bits s)))); lia. }
  destruct (fp_len (tr_flush_bits s) =? 0); [rewrite ES; lia|].
  unfold fp_tail. cbv zeta.
  assert (EA : forall c l v w, cs_avail_out (cset_total_out (cset_avail_out (cs_emit c l) v) w) = v) by (intros [] l v w; reflexivity).
  destruct (_ - _ =? 0); dsred; rewrite ?EA, ?ES; lia.
Qed.

Section ASMG.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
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
Local Notation fbw := (Z_to_bv 64 (bv_unsigned (r_sp r) + -256)).

Definition CK (Σ : rts RT) : machine_state -> Prop := fun ms => cps bsegs (ASTA RT Σ PMc (eq ms)) POST.

Lemma CK_evt : forall Σ ms, evt bsegs (CK Σ) ms -> CK Σ ms.
Proof. intros Σ ms W. unfold CK. exact (cps_of_evtK RT AF Σ PMc POST ms MST W). Qed.

Lemma HFL05 : 0 <= flush <= 5.
Proof. pose proof CTX as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HFL _ _]. unfold Z_NO_FLUSH, Z_FINISH, Z_BLOCK in HFL. lia. Qed.

Lemma call_fpG : forall Σ c X (ra : Z) (x9 x18 x20 x22 x23 x24 x25 x26 x27 : word) (spc : list cell) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  0 <= ra < 2^64 -> ra mod 2 = 0 ->
  fp_ok X -> ds_lit_bufsize X = 16384 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm (flush_pending X))) <= length rest0)%nat -> c <= B ->
  DI Σ c X spc m -> cells_size spc = 152%nat ->
  (forall (Σ' : rts RT) (F' : bvmap 5 word) (fc' : bv 32) (u0 u1 u2 v b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 : word) (m' : mem),
     DI Σ' c (flush_pending X) spc m' ->
     cps bsegs (ASTA RT Σ' PMc (eq (MS (mkR (wz ra) fbw (r_gp r) (r_tp r) u0 u1 u2 (wz (dl_As L + 40)) x9 v b1 b2 b3 b4 b5 b6 b7 x18 (wz (dl_As L)) x20 (wz SHB) x22
                                            x23 x24 x25 x26 x27 u3 u4 u5 u6) F' (wz ra) fc' None m' (seg_rom bsegs)))) POST) ->
  cps bsegs (ASTA RT Σ PMc (eq (MS (mkR (wz ra) fbw (r_gp r) (r_tp r) t0 t1 t2 (wz (dl_As L + 40)) x9 (wz (dl_S L)) a1 a2 a3 a4 a5 a6 a7 x18 (wz (dl_As L)) x20 (wz SHB) x22
                                         x23 x24 x25 x26 x27 t3 t4 t5 t6) F (wz ZA_FLUSH_PENDING) fc None m (seg_rom bsegs)))) POST.
Proof.
  intros until m. intros RA0 RA2 FPOK LBS RAO ROOM HC DI0 SZ K. intros T cfg Hc Hk.
  pose proof CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC HFL CR TP].
  unfold ZA_DEFL_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  pose proof DI0 as (DR & DOUT & ROOMX & FR & ENV & PR & WM0 & ZS). pose proof ZS as (LVe & FRe & SPe & CRe).
  assert (EU : bv_unsigned fbw = bv_unsigned (r_sp r) + -256) by (apply unsigned_lit; lia).
  apply (HFP Σ PMc (wz ra) fbw (r_gp r) (r_tp r) t0 t1 t2 (wz (dl_As L + 40)) x9 (wz (dl_S L)) a1 a2 a3 a4 a5 a6 a7 x18 (wz (dl_As L)) x20 (wz SHB) x22 x23 x24 x25 x26 x27
           t3 t4 t5 t6 F fc m L X rest0 (zlength inp) lo FDO MST eq_refl TP).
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
    pose proof (dinvG_call RT Σ0 L flush inp rest0 lo r me AF CTX Σ Σ' c 0 X _ m m1 (flush_pending X) _ DI0 SZ RA
                  ltac:(unfold ZA_FP_COST in ZS'; exact ZS') PRES) as DI1.
    rewrite Z.add_0_r in DI1. apply DI1.
    + intros x Hx. unfold deflA_W, slow_W in Hx. unfold fp_W. cbn [outside] in Hx |- *. destruct Hx as (H1 & H2 & H3 & _ & _ & _ & H7 & H8 & _).
      refine (conj _ (conj H2 (conj H3 (conj H7 (conj H8 I))))). clear - H1. lia.
    + intros x Hx. unfold fp_W. cbn [outside]. clear - Hx LO Bs Bb BS IOo. repeat split; lia.
    + exact DR1.
    + exact DOUT1.
    + apply box. exact ROOM.
Qed.

Lemma cut_p1G : forall Σ c X,
  fp_ok X -> ds_lit_bufsize X = 16384 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm (flush_pending X))) <= length rest0)%nat -> c <= B ->
  (forall Σ', cs_avail_out (ds_strm (flush_pending X)) <> 0 -> DKB RT Σ0 L flush rest0 lo r me Σ' c (CK Σ') (flush_pending X)) ->
  (forall Σ', cs_avail_out (ds_strm (flush_pending X)) = 0 -> DKE RT Σ0 L rest0 lo r me Σ' c (CK Σ') (wz 0) (set_last_flush (flush_pending X) (-1))) ->
  DKP1G RT Σ0 L flush rest0 lo r me Σ c (CK Σ) X.
Proof.
  intros Σ c X FPOK LBS RAO ROOM HC KB KLF. unfold DKP1G. intros F fc. intros until j128. intros m1 DI0. apply evt_done. unfold CK.
  apply (call_fpG Σ c X 0x87ca4 y9 y18 (wz (dl_S L + 32)) (wz (gsh (dl_S L + 32))) (wz (dl_As L + 8)) (wz (gsh (dl_As L + 8))) y25 y26 y27 (spP L flush j0 j88 j128) F fc
           y5 y6 y7 (wz flush) y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 m1 ltac:(lia) eq_refl FPOK LBS RAO ROOM HC DI0 eq_refl).
  intros Σ' F' fc' u0 u1 u2 v b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 m' DI1. apply CK_evt.
  pose proof (fp_avail_out X ltac:(lia)) as RAO2.
  apply (defl_pend2G RT AF Σ0 L flush inp rest0 lo r me CTX Σ' c (CK Σ') (flush_pending X) F' fc' (wz 0x87ca4) u0 u1 u2 y9 v b1 b2 b3 b4 b5 b6 b7 y18 y25 y26 y27 u3 u4 u5 u6 j0 j88 j128 m' DI1 ltac:(lia)).
  - intros AN. exact (KB Σ' AN).
  - intros A0. exact (KLF Σ' A0).
Qed.

Lemma cut_fpG : forall Σ c X,
  fp_ok X -> ds_lit_bufsize X = 16384 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm (flush_pending X))) <= length rest0)%nat -> c <= B ->
  (forall Σ', DKFRG RT Σ0 L flush rest0 lo r me Σ' c (CK Σ') (flush_pending X)) ->
  DKFPG RT Σ0 L flush rest0 lo r me Σ c (CK Σ) X.
Proof.
  intros Σ c X FPOK LBS RAO ROOM HC KR. unfold DKFPG. intros F fc. intros until j128. intros m DI0. apply evt_done. unfold CK.
  apply (call_fpG Σ c X 0x8808c y9 y18 y20 y22 (wz (dl_As L + 8)) (wz (gsh (dl_As L + 8))) y25 y26 y27 (spF L flush j0 j128) F fc y5 y6 y7 y11 y12 y13 y14 y15 y16 y17
           y28 y29 y30 y31 m ltac:(lia) eq_refl FPOK LBS RAO ROOM HC DI0 eq_refl).
  intros Σ' F' fc' u0 u1 u2 v b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 m' DI1. apply CK_evt.
  exact (KR Σ' F' fc' u0 u1 u2 y9 v b1 b2 b3 b4 b5 b6 b7 y18 y20 y22 y25 y26 y27 u3 u4 u5 u6 j0 j128 m' DI1).
Qed.

Lemma cut_fp2G : forall Σ c X,
  fp_ok X -> ds_lit_bufsize X = 16384 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm (flush_pending X))) <= length rest0)%nat -> c <= B ->
  (forall Σ', DKFR2G RT Σ0 L flush rest0 lo r me Σ' c (CK Σ') (flush_pending X)) ->
  DKFP2G RT Σ0 L flush rest0 lo r me Σ c (CK Σ) X.
Proof.
  intros Σ c X FPOK LBS RAO ROOM HC KR. unfold DKFP2G. intros F fc. intros until j128. intros m DI0. apply evt_done. unfold CK.
  apply (call_fpG Σ c X 0x8a640 y9 (wz (dl_As L + 48)) y20 y22 (wz (gsh (dl_As L + 48))) (wz (gsh (dl_As L + 8))) y25 y26 y27 (spF L flush j0 j128) F fc y5 y6 y7 y11 y12 y13 y14 y15 y16 y17
           y28 y29 y30 y31 m ltac:(lia) eq_refl FPOK LBS RAO ROOM HC DI0 eq_refl).
  intros Σ' F' fc' u0 u1 u2 v b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 m' DI1. apply CK_evt.
  exact (KR Σ' F' fc' u0 u1 u2 y9 v b1 b2 b3 b4 b5 b6 b7 y20 y22 y25 y26 y27 u3 u4 u5 u6 j0 j128 m' DI1).
Qed.

Lemma cut_fp3G : forall Σ c X,
  fp_ok X -> ds_lit_bufsize X = 16384 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm (flush_pending X))) <= length rest0)%nat -> c <= B ->
  (forall Σ', DKFR3G RT Σ0 L flush rest0 lo r me Σ' c (CK Σ') (flush_pending X)) ->
  DKFP3G RT Σ0 L flush rest0 lo r me Σ c (CK Σ) X.
Proof.
  intros Σ c X FPOK LBS RAO ROOM HC KR. unfold DKFP3G. intros F fc. intros until j128. intros m DI0. apply evt_done. unfold CK.
  apply (call_fpG Σ c X 0x8a1c0 y9 y18 (wz (dl_S L + 32)) (wz (gsh (dl_S L + 32))) (wz (dl_As L + 8)) (wz (gsh (dl_As L + 8))) y25 y26 y27 (spF L flush j0 j128) F fc y5 y6 y7 y11 y12 y13 y14 y15 y16 y17
           y28 y29 y30 y31 m ltac:(lia) eq_refl FPOK LBS RAO ROOM HC DI0 eq_refl).
  intros Σ' F' fc' u0 u1 u2 v b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 m' DI1. apply CK_evt.
  exact (KR Σ' F' fc' u0 u1 u2 y9 v b1 b2 b3 b4 b5 b6 b7 y18 y25 y26 y27 u3 u4 u5 u6 j0 j128 m' DI1).
Qed.

Lemma blkW_out : forall x, outside (deflA_W L rest0 lo r) x -> outside (slow_W L rest0 lo (bv_unsigned (r_sp r) + -256)) x.
Proof.
  intros x Hx. unfold deflA_W, slow_W in Hx. unfold slow_W. cbn [outside] in Hx |- *. destruct Hx as (H1 & Hrest). split; [clear - H1; lia| exact Hrest].
Qed.
Lemma blkW_frame : forall x, bv_unsigned (r_sp r) + -256 <= x < bv_unsigned (r_sp r) -> outside (slow_W L rest0 lo (bv_unsigned (r_sp r) + -256)) x.
Proof.
  intros x Hx. pose proof CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC HFL CR TP]. unfold ZA_DEFL_STACK, RT_STACK in LO.
  pose proof BEL as BEL'. below_openA BEL'. pose proof IO as IO'. io_openA IO'.
  unfold slow_W. cbn [outside]. clear - Hx LO Bs Bw Bp Bh Bb BS IOo. repeat split; lia.
Qed.

Lemma cut_slowG : forall Σ c X,
  din_tie inp X -> slow_safe X flush -> sbs_ok (lz_fuel X) X flush -> slow_fe X flush ->
  ds_w_size X = 32768 -> ds_hash_size X = 32768 -> ds_lit_bufsize X = 16384 -> ds_sym_end X = 49149 -> ds_wrap X <> 2 -> ds_wrap X <> 0 ->
  cs_avail_in (ds_strm X) < 2^31 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm (fst (deflate_slow X flush)))) <= length rest0)%nat -> c + ZA_SLOW_COSTG X <= B ->
  - 2 <= ds_wrap X <= 2 ->  (* 1.4: deflate_slow_cpsG's wrap range (large A's [14]) *)
  (forall Σ', DKSRG RT Σ0 L flush rest0 lo r me Σ' (c + ZA_SLOW_COSTG X) (CK Σ') (fst (deflate_slow X flush)) (snd (deflate_slow X flush))) ->
  DKSLG RT Σ0 L flush rest0 lo r me Σ c (CK Σ) X.
Proof.
  intros Σ c X TIE SAFE SBS SFE WS HS LBS SYE W2 W0 RAI RAO ROOM HC WRP KR. unfold DKSLG. intros F fc. intros until j128. intros m DI0. apply evt_done. unfold CK.
  intros T cfg Hc Hk.
  pose proof CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC HFL CR TP].
  unfold ZA_DEFL_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  pose proof DI0 as (DR & DOUT & ROOMX & FR & ENV & PR & WM0 & ZS). pose proof ZS as (LVe & FRe & SPe & CRe).
  assert (EU : bv_unsigned fbw = bv_unsigned (r_sp r) + -256) by (apply unsigned_lit; lia).
  apply (HSLOW Σ PMc (wz 0x89fa4) fbw (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L + 40)) y9 (wz (dl_As L)) (wz flush) (wz ZA_DEFLATE_SLOW) y13 y14 y15 y16 y17
           y18 (wz (dl_As L)) (wz (dl_S L + 32)) (wz SHB) (wz (gsh (dl_S L + 32))) (wz (dl_As L + 8)) (wz (gsh (dl_As L + 8))) y25 y26 y27 y28 y29 y30 y31 F fc m L X flush inp rest0 lo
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
  - exact SBS.
  - exact SFE.
  - exact WRP.
  - exact Hc.
  - intros c1 (Σ' & Hc1 & ZS'). clear Hc.
    destruct (ASTA_unpack RT Σ' _ _ c1 Hc1) as (ms1 & (v & m1 & RST & Returned) & Hc1'). clear Hc1.
    ReturnFrame.shadow_return Returned.
    destruct Returned as (RA & PRES & EV & Block).
    unfold ReturnFrame.status in EV. subst v.
    ReturnFrame.read_block Block. destruct Block as [DR1 DOUT1].
    destruct RST as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F1 & fc1 & ->).
    rewrite EU in RA, PRES. rewrite (ret_pc_even 0x89fa4) in Hc1' by lia.
    pose proof (dinvG_call RT Σ0 L flush inp rest0 lo r me AF CTX Σ Σ' c (ZA_SLOW_COSTG X) X _ m m1 (fst (deflate_slow X flush)) _ DI0 eq_refl RA ZS' PRES
                  blkW_out blkW_frame DR1 DOUT1 ltac:(apply box; exact ROOM)) as DI2.
    pose proof (KR Σ' F1 fc1 (wz 0x89fa4) u0 u1 u2 y9 b1 b2 b3 b4 b5 b6 b7 y18 y25 y26 y27 u3 u4 u5 u6 j0 j128 m1 DI2) as W.
    exact (cps_of_evtK RT AF Σ' PMc POST _ MST W T c1 Hc1' Hk).
Qed.

Lemma cut_stoG : forall Σ c X,
  din_tie inp X -> st_entry X ->
  ds_w_size X = 32768 -> ds_lit_bufsize X = 16384 -> ds_pending_buf_size X = 65536 -> ds_wrap X <> 2 ->
  cs_avail_in (ds_strm X) < 2^31 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm (fst (deflate_stored X flush)))) <= length rest0)%nat -> c <= B ->
  (forall Σ', DKSRG RT Σ0 L flush rest0 lo r me Σ' c (CK Σ') (fst (deflate_stored X flush)) (snd (deflate_stored X flush))) ->
  DKSTG RT Σ0 L flush rest0 lo r me Σ c (CK Σ) X.
Proof.
  intros Σ c X TIE SEN WS LBS PBS W2 RAI RAO ROOM HC KR. unfold DKSTG. intros F fc. intros until j128. intros m DI0. apply evt_done. unfold CK.
  intros T cfg Hc Hk.
  pose proof CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC HFL CR TP].
  unfold ZA_DEFL_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  pose proof DI0 as (DR & DOUT & ROOMX & FR & ENV & PR & WM0 & ZS). pose proof ZS as (LVe & FRe & SPe & CRe).
  assert (EU : bv_unsigned fbw = bv_unsigned (r_sp r) + -256) by (apply unsigned_lit; lia).
  apply (HSTO Σ PMc (wz 0x89f20) fbw (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L + 40)) y9 (wz (dl_As L)) (wz flush) y12 y13 y14 y15 y16 y17
           y18 (wz (dl_As L)) (wz (dl_S L + 32)) (wz SHB) (wz (gsh (dl_S L + 32))) (wz (dl_As L + 8)) (wz (gsh (dl_As L + 8))) y25 y26 y27 y28 y29 y30 y31 F fc m L X flush inp rest0 lo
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
    rewrite EU in RA, PRES. rewrite (ret_pc_even 0x89f20) in Hc1' by lia.
    pose proof (dinvG_call RT Σ0 L flush inp rest0 lo r me AF CTX Σ Σ' c ZA_STO_COST X _ m m1 (fst (deflate_stored X flush)) _ DI0 eq_refl RA ZS' PRES
                  blkW_out blkW_frame DR1 DOUT1 ltac:(apply box; exact ROOM)) as DI2.
    unfold ZA_STO_COST in DI2. rewrite Z.add_0_r in DI2.
    pose proof (defl_storedretG RT Σ0 L flush rest0 lo r me Σ' c (CK Σ') _ _ (KR Σ')
                  F1 fc1 u0 u1 u2 y9 b1 b2 b3 b4 b5 b6 b7 y18 y25 y26 y27 u3 u4 u5 u6 j0 j128 m1 DI2) as W.
    exact (cps_of_evtK RT AF Σ' PMc POST _ MST W T c1 Hc1' Hk).
Qed.

Variables (R : deflate_state * Z).
Hypothesis EXIT : forall Σ c X rc, c <= B -> R = (X, rc) -> DKE RT Σ0 L rest0 lo r me Σ c (CK Σ) (wz rc) X.
Hypothesis ROOMR : (length (cs_out_rev (ds_strm (fst R))) <= length rest0)%nat.

End ASMG.

Section DEFLG.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis HFP : flush_pending_cpsA RT.
Hypothesis HSTO : deflate_stored_cpsA RT.
Hypothesis HSLOW : deflate_slow_cpsG RT.

End DEFLG.
