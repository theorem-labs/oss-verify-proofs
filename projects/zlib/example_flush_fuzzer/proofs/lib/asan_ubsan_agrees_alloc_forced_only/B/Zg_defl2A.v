(* reloc-zl14c b74bcd9003704358c44fbe57720692c9 *)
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
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel FillWinModel DeflateSafe RefDeflFast1 RefDeflFastM RefDeflFast6 RefDeflSlow6 RefDeflSafeS.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require RefDeflSafeL0 DeflateTaintStored.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_libiface D_clx L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_env Z_trees_iface Z_defl_iface Z_defl_kitA Zg_defl_ifaceA Zg_defl_kitA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import D_rlkit Zg_defl_armsA Zg_defl_entryA Zg_defl_pendA Zg_defl_hdrA Zg_defl_pshortA Zg_defl_hdr2A Zg_defl_blocksA Zg_defl_finA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Zg_fast_fe Zg_deflA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Zg_defl_path2.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Zg_defl_iface2A Zg_defl_blocks2A.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Notation body_pathg2 := B.Zg_defl_path2.body_pathg2.
Notation blocks_pathg2 := B.Zg_defl_path2.blocks_pathg2.
Notation dblk2 := B.Zg_defl_path2.dblk2.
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

Section ASMG2.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis HFP : flush_pending_cpsA RT.
Hypothesis HSTO : deflate_stored_cpsA RT.
Hypothesis HFAST : deflate_fast_cpsG RT.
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
Local Notation CK' := (CK RT PMc POST).

Local Notation cut_fpG' := (cut_fpG RT AF HFP Σ0 PMc L flush inp rest0 lo r me FDO MST CTX B CRB POST).
Local Notation cut_fp2G' := (cut_fp2G RT AF HFP Σ0 PMc L flush inp rest0 lo r me FDO MST CTX B CRB POST).
Local Notation cut_fp3G' := (cut_fp3G RT AF HFP Σ0 PMc L flush inp rest0 lo r me FDO MST CTX B CRB POST).
Local Notation cut_stoG' := (cut_stoG RT AF HSTO Σ0 PMc L flush inp rest0 lo r me FDO MST CTX B CRB POST).
Local Notation cut_slowG' := (cut_slowG RT AF HSLOW Σ0 PMc L flush inp rest0 lo r me FDO MST CTX B CRB POST).
Local Notation cut_p1G' := (cut_p1G RT AF HFP Σ0 PMc L flush inp rest0 lo r me FDO MST CTX B CRB POST).

Lemma HFL05' : 0 <= flush <= 5.
Proof. pose proof CTX as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HFL _ _]. unfold Z_NO_FLUSH, Z_FINISH, Z_BLOCK in HFL. lia. Qed.

Lemma cut_fastG : forall Σ c X,
  din_tie inp X -> fast_safe X flush -> fbs_ok (lz_fuel X) X flush -> fast_fe X flush ->
  ds_w_size X = 32768 -> ds_hash_size X = 32768 -> ds_lit_bufsize X = 16384 -> ds_sym_end X = 49149 -> ds_wrap X <> 2 -> ds_wrap X <> 0 ->
  cs_avail_in (ds_strm X) < 2^31 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm (fst (deflate_fast X flush)))) <= length rest0)%nat -> c + ZA_FAST_COSTG X <= B ->
  - 2 <= ds_wrap X <= 2 ->
  (forall Σ', DKSRG RT Σ0 L flush rest0 lo r me Σ' (c + ZA_FAST_COSTG X) (CK' Σ') (fst (deflate_fast X flush)) (snd (deflate_fast X flush))) ->
  DKFAG RT Σ0 L flush rest0 lo r me Σ c (CK' Σ) X.
Proof.
  intros Σ c X TIE SAFE FBS FFE WS HS LBS SYE W2 W0 RAI RAO ROOM HC WRP KR. unfold DKFAG. intros F fc. intros until j128. intros m DI0. apply evt_done. unfold CK.
  intros T cfg Hc Hk.
  pose proof CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC HFL CR TP].
  unfold ZA_DEFL_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  pose proof DI0 as (DR & DOUT & ROOMX & FR & ENV & PR & WM0 & ZS). pose proof ZS as (LVe & FRe & SPe & CRe).
  assert (EU : bv_unsigned fbw = bv_unsigned (r_sp r) + -256) by (apply unsigned_lit; lia).
  apply (HFAST Σ PMc (wz 0x89fa4) fbw (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L + 40)) y9 (wz (dl_As L)) (wz flush) (wz ZA_DEFLATE_FAST) y13 y14 y15 y16 y17
           y18 (wz (dl_As L)) (wz (dl_S L + 32)) (wz SHB) (wz (gsh (dl_S L + 32))) (wz (dl_As L + 8)) (wz (gsh (dl_As L + 8))) y25 y26 y27 y28 y29 y30 y31 F fc m L X flush inp rest0 lo
           FDO MST eq_refl eq_refl TP).
  - exact DR.
  - exact (defl_dinG RT Σ0 L flush inp rest0 lo r me CTX m PR).
  - exact TIE.
  - exact DOUT.
  - rewrite EU. exact ENV.
  - rewrite EU. unfold ZA_FAST_STACK, RT_STACK. lia.
  - unfold ZA_FAST_COSTG in *. lia.
  - rewrite EU. unfold dlay_below in BEL |- *. lia.
  - exact IO.
  - rewrite LVe. exact INC.
  - rewrite LVe. exact OUC.
  - exact SAFE.
  - exact FBS.
  - exact FFE.
  - exact HFL05'.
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
    rewrite EU in RA, PRES. rewrite (ret_pc_even 0x89fa4) in Hc1' by lia.
    pose proof (dinvG_call RT Σ0 L flush inp rest0 lo r me AF CTX Σ Σ' c (ZA_FAST_COSTG X) X _ m m1 (fst (deflate_fast X flush)) _ DI0 eq_refl RA ZS' PRES
                  (blkW_out L rest0 lo r) (blkW_frame RT Σ0 L flush inp rest0 lo r me CTX) DR1 DOUT1 ltac:(apply box; exact ROOM)) as DI2.
    pose proof (KR Σ' F1 fc1 (wz 0x89fa4) u0 u1 u2 y9 b1 b2 b3 b4 b5 b6 b7 y18 y25 y26 y27 u3 u4 u5 u6 j0 j128 m1 DI2) as W.
    exact (cps_of_evtK RT AF Σ' PMc POST _ MST W T c1 Hc1' Hk).
Qed.

Variables (R : deflate_state * Z).
Hypothesis EXIT : forall Σ c X rc, c <= B -> R = (X, rc) -> DKE RT Σ0 L rest0 lo r me Σ c (CK' Σ) (wz rc) X.
Hypothesis ROOMR : (length (cs_out_rev (ds_strm (fst R))) <= length rest0)%nat.

Lemma room_of_ole2 : forall X, ole R X -> Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat.
Proof. intros X OL. exact (room_of_ole' R rest0 X ROOMR OL). Qed.

Lemma asmg2_fin : forall Σ c X, c <= B -> fin_path flush R X -> DKF RT Σ0 L flush rest0 lo r me Σ c (CK' Σ) X.
Proof.
  intros Σ c X HC (OL & RW & W2 & E0 & E1 & TR).
  apply (defl_fin1G RT AF Σ0 L flush inp rest0 lo r me CTX Σ c (CK' Σ) X RW W2).
  - intros F4 WP. destruct (TR F4 WP) as (A1 & A2 & A3 & A4 & _). split; [exact A1|]. split; [exact A2|]. split; [exact A3| exact A4].
  - intros F4. exact (EXIT _ _ _ _ HC (E0 F4)).
  - intros F4 WN. exact (EXIT _ _ _ _ HC (E1 F4 WN)).
  - intros F4 WP. destruct (TR F4 WP) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & T1 & T0).
    apply (cut_fp2G' Σ c (put_adler X) A6); [rewrite put_adler_lbs; exact A4| rewrite put_adler_strm; exact A5| exact (unbox _ (room_of_ole2 _ A9))| exact HC|].
    intros Σ'. apply (defl_fin2G RT AF Σ0 L flush inp rest0 lo r me CTX Σ' c (CK' Σ') (flush_pending (put_adler X))); [lia| exact A8| |].
    + intros P0. exact (EXIT _ _ _ _ HC (T1 P0)).
    + intros PN. exact (EXIT _ _ _ _ HC (T0 PN)).
Qed.

Lemma asmg2_run : forall Σ c X, c <= B -> c + ZA_DEFL_COSTG X <= B -> ds_sym_end X = 49149 -> blocks_pathg2 inp flush R X -> blk_cond X flush = true ->
  forall y10, DKG RT Σ0 L flush rest0 lo r me 0x89ec8 Σ c (CK' Σ) y10 (wz (dl_S L + 32)) (wz (gsh (dl_S L + 32))) X.
Proof.
  intros Σ c X HC0 HC SYE (OL & RAI & RLA & RST & PT & _) HCN y10.
  destruct (PT HCN) as (LV & SG & TIE & WS & HS & LBS & W2 & W0 & WRP & RAO & SE & SAFEF & SAFES & OL1 & RAO2 & ENM0 & ENM1 & EFS0 & EFS1 & KF & KBD).

  assert (LADDER : forall Σ' c', c' <= B ->
    DKSRG RT Σ0 L flush rest0 lo r me Σ' c' (CK' Σ') (fst (dblk2 X flush)) (snd (dblk2 X flush))).
  { intros Σ' c' HC'. apply (defl_run2G RT AF Σ0 L flush inp rest0 lo r me CTX Σ' c' (CK' Σ') _ _ RAO2).
    - intros Hb A0. apply (EXIT _ _ _ _ HC'). destruct Hb as [Hb|Hb]; rewrite Hb; unfold blk2G; cbn [block_state_eqb orb]; [exact (ENM0 Hb A0)| exact (EFS0 Hb A0)].
    - intros Hb AN. apply (EXIT _ _ _ _ HC'). destruct Hb as [Hb|Hb]; rewrite Hb; unfold blk2G; cbn [block_state_eqb orb]; [exact (ENM1 Hb AN)| exact (EFS1 Hb AN)].
    - intros Hb. rewrite Hb. unfold blk2G. cbn [block_state_eqb orb]. exact (asmg2_fin Σ' c' _ HC' (KF Hb)).
    - intros Hb. destruct (KBD Hb) as (F5 & FP & LB1 & OLF & RAOF & E0 & E1). split; [exact F5|].
      apply (cut_fp3G' Σ' c' _ FP LB1 RAO2 (unbox _ (room_of_ole2 _ OLF)) HC').
      intros Σ''. apply (defl_bdretG RT AF Σ0 L flush inp rest0 lo r me CTX Σ'' c' (CK' Σ'') _ RAOF).
      + intros A0. exact (EXIT _ _ _ _ HC' (E0 A0)).
      + intros AN. exact (asmg2_fin Σ'' c' _ HC' (E1 AN)). }
  pose proof (za_slow_costg_nonneg (ds_lookahead X) (cs_avail_in (ds_strm X)) (proj1 RLA) (proj1 RAI)) as CP.
  apply (defl_run1G2 RT AF Σ0 L flush inp rest0 lo r me CTX Σ c (CK' Σ) X y10 LV SG).
  -
    intros L0. destruct (SE L0) as [SEN PBS].
    rewrite (B.Zg_defl_path2.dblk2_stored X flush L0) in LADDER, OL1.
    apply (cut_stoG' Σ c X TIE SEN WS LBS PBS W2 (proj2 RAI) RAO (unbox _ (room_of_ole2 _ OL1)) HC0).
    intros Σ'. exact (LADDER Σ' c HC0).
  -
    intros L13. destruct (SAFEF L13) as (SAFEF' & FBS & FFE).
    rewrite (B.Zg_defl_path2.dblk2_fast X flush L13) in LADDER, OL1.
    apply (cut_fastG Σ c X TIE SAFEF' FBS FFE WS HS LBS SYE W2 W0 (proj2 RAI) RAO (unbox _ (room_of_ole2 _ OL1)) ltac:(rewrite ZA_FAST_COSTG_eq; exact HC) WRP).
    intros Σ'. exact (LADDER Σ' (c + ZA_FAST_COSTG X) ltac:(rewrite ZA_FAST_COSTG_eq; exact HC)).
  -
    intros L4. destruct (SAFES L4) as (SAFES' & SBS & SFE).
    rewrite (B.Zg_defl_path2.dblk2_slow X flush L4) in LADDER, OL1.
    apply (cut_slowG' Σ c X TIE SAFES' SBS SFE WS HS LBS SYE W2 W0 (proj2 RAI) RAO (unbox _ (room_of_ole2 _ OL1)) HC WRP).
    intros Σ'. exact (LADDER Σ' (c + ZA_SLOW_COSTG X) HC).
Qed.

Lemma asmg2_blk98 : forall Σ c X, c <= B -> c + ZA_DEFL_COSTG X <= B -> ds_sym_end X = 49149 -> blocks_pathg2 inp flush R X -> cs_avail_in (ds_strm X) = 0 ->
  DK98 RT Σ0 L flush rest0 lo r me Σ c (CK' Σ) X.
Proof.
  intros Σ c X HC0 HC SYE BP A0 x10. pose proof BP as (OL & RAI & RLA & RST & PT & PF).
  assert (EC : blk_cond X flush = negb (ds_lookahead X =? 0) || (negb (flush =? Z_NO_FLUSH) && negb (ds_status X =? FINISH_STATE)))
    by (unfold blk_cond; rewrite A0; reflexivity).
  apply (defl_blk98G RT AF Σ0 L flush inp rest0 lo r me CTX Σ c (CK' Σ) X x10 A0 RLA RST).
  - intros C. apply (asmg2_run Σ c X HC0 HC SYE BP). rewrite EC. exact C.
  - intros C F0. destruct (PF ltac:(rewrite EC; exact C)) as (_ & _ & _ & E0 & _). apply (EXIT Σ c _ _ HC0). apply E0. lia.
  - intros C FN. apply (asmg2_fin Σ c _ HC0). apply PF. rewrite EC. exact C.
Qed.

Lemma asmg2_blk90 : forall Σ c X, c <= B -> c + ZA_DEFL_COSTG X <= B -> ds_sym_end X = 49149 -> blocks_pathg2 inp flush R X ->
  DK90 RT Σ0 L flush rest0 lo r me Σ c (CK' Σ) X.
Proof.
  intros Σ c X HC0 HC SYE BP x10. pose proof BP as (OL & RAI & _).
  apply (defl_blk90G RT Σ0 L flush inp rest0 lo r me CTX Σ c (CK' Σ) X x10 RAI).
  - intros AN. apply (asmg2_run Σ c X HC0 HC SYE BP). unfold blk_cond.
    replace (cs_avail_in (ds_strm X) =? 0) with false by (symmetry; apply Z.eqb_neq; exact AN). reflexivity.
  - intros A0. exact (asmg2_blk98 Σ c X HC0 HC SYE BP A0).
Qed.

Lemma asmg2_chain : forall Σ c X, c <= B -> c + ZA_DEFL_COSTG X <= B -> ds_sym_end X = 49149 -> ds_status X = 113 -> blocks_pathg2 inp flush R X ->
  DKC RT Σ0 L flush rest0 lo r me Σ c (CK' Σ) X.
Proof.
  intros Σ c X HC0 HC SYE ST BP. apply (defl_chainG RT AF Σ0 L flush inp rest0 lo r me CTX Σ c (CK' Σ) X ST). exact (asmg2_blk90 Σ c X HC0 HC SYE BP).
Qed.

Lemma asmg2_body : forall Σ c X, c <= B -> c + ZA_DEFL_COSTG X <= B -> ds_sym_end X = 49149 -> body_pathg2 inp flush R X ->
  DKB RT Σ0 L flush rest0 lo r me Σ c (CK' Σ) X.
Proof.
  intros Σ c X HC0 HC SYE (OL & HST & RAI & EERR & B98 & B90 & HDR).
  apply (defl_dispG RT AF Σ0 L flush inp rest0 lo r me CTX Σ c (CK' Σ) X HST RAI).
  - intros E42. pose proof (HDR E42) as HH. cbv zeta in HH.
    destruct HH as (W1 & WB & LV & SG & RSS & RP0 & RP6 & LBS & RAD & RAO & FPOK & ST5 & RP5 & OL5 & E5 & B5).
    apply (defl_hdrG RT AF Σ0 L flush inp rest0 lo r me CTX Σ c (CK' Σ) X E42 W1 WB LV SG RSS RP0 RP6 LBS RAD).
    apply (cut_fpG' Σ c (zhdr_st X) FPOK); [rewrite (zhdr_lbsg X WB SG); exact LBS| rewrite (zhdr_avail_outg X WB SG); exact RAO
                                           | exact (unbox _ (room_of_ole2 _ OL5))| exact HC0|].
    intros Σ'. apply (defl_hdr_retG RT AF Σ0 L flush inp rest0 lo r me CTX Σ' c (CK' Σ') (flush_pending (zhdr_st X)) RP5 ltac:(lia)).
    + intros PN. exact (EXIT Σ' c _ _ HC0 (E5 PN)).
    + intros P0. apply (asmg2_chain Σ' c _ HC0); [rewrite costg_flush_pending, (costg_zhdr X WB SG); exact HC
                 | rewrite sym_end_flush_pending, (sym_end_zhdrg X WB SG); exact SYE| exact ST5| exact (B5 P0)].
  - intros E113. exact (asmg2_chain Σ c _ HC0 HC SYE E113 (B90 E113)).
  - intros E666 A0. exact (asmg2_blk98 Σ c _ HC0 HC SYE (B98 E666 A0) A0).
  - intros E666 AN. exact (EXIT Σ c _ _ HC0 (EERR E666 AN)).
Qed.

Lemma asmg2_top : forall (d : deflate_state) (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  0 <= B -> ZA_DEFL_COSTG d <= B -> ds_sym_end d = 49149 ->
  B.Zg_defl_path2.defl_pathg2 inp flush R d -> DREP haI bsegs me L d -> dout bsegs me L rest0 (ds_strm d) -> denvA RT Σ0 me L (bv_unsigned (r_sp r)) lo ->
  evt bsegs (CK' Σ0) (MS (mkR (r_ra r) (r_sp r) (r_gp r) (r_tp r) t0 t1 t2 (r_s0 r) (r_s1 r) (wz (dl_S L)) (wz flush) a2 a3 a4 a5 a6 a7
                           (r_s2 r) (r_s3 r) (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) t3 t4 t5 t6)
                      F (wz ZA_DEFLATE) fc None me (seg_rom bsegs)).
Proof.
  intros until fc. intros B0 BD SYE PATH DR DOUT ENV. cbv zeta in PATH. destruct PATH as (OL & HST & RAI & RNI & PERR & POK).
  assert (SYE1 : ds_sym_end (set_last_flush d flush) = 49149) by exact SYE.
  assert (SYE2 : ds_sym_end (flush_pending (set_last_flush d flush)) = 49149) by (rewrite sym_end_flush_pending; exact SYE).
  assert (HC1 : 0 + ZA_DEFL_COSTG (set_last_flush d flush) <= B) by (rewrite costg_set_last_flush; lia).
  assert (HC2 : 0 + ZA_DEFL_COSTG (flush_pending (set_last_flush d flush)) <= B) by (rewrite costg_flush_pending, costg_set_last_flush; lia).
  apply (defl_entryG RT AF Σ0 L flush inp rest0 lo r me CTX (CK' Σ0) d t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc DR DOUT (room_of_ole2 _ OL) ENV HST RAI RNI).
  - intros C. exact (EXIT Σ0 0 _ _ B0 (PERR C)).
  - intros NE. destruct (POK NE) as (RAO & RLF & RP & LBS & EBUF & PGO).
    apply (defl_pendG RT AF Σ0 L flush inp rest0 lo r me CTX Σ0 0 (CK' Σ0) d RAO RAI RLF RP).
    + intros A0. exact (EXIT Σ0 0 _ _ B0 (EBUF A0)).
    + intros AN P0 RK. exact (EXIT Σ0 0 _ _ B0 (proj1 (proj2 (PGO AN) P0) RK)).
    + intros AN P0 NRK. exact (asmg2_body Σ0 0 _ B0 HC1 SYE1 (proj2 (proj2 (PGO AN) P0) NRK)).
    + intros AN PN. destruct (proj1 (PGO AN) PN) as (FPOK & RST & OL2 & E2 & B2).
      apply (cut_p1G' Σ0 0 (set_last_flush d flush) FPOK LBS RAO (unbox _ (room_of_ole2 _ OL2)) B0).
      * intros Σ' A2. exact (asmg2_body Σ' 0 _ B0 HC2 SYE2 (B2 A2)).
      * intros Σ' A2. exact (EXIT Σ' 0 _ _ B0 (E2 A2)).
Qed.
End ASMG2.

Section DEFLG2.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis HFP : flush_pending_cpsA RT.
Hypothesis HSTO : deflate_stored_cpsA RT.
Hypothesis HFAST : deflate_fast_cpsG RT.
Hypothesis HSLOW : deflate_slow_cpsG RT.

Theorem deflate_in_proofG2 : deflate_in_cpsG2 RT.
Proof.
  unfold deflate_in_cpsG2.
  intros Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m L d flush inp rest0 lo.
  intros FDO MST -> -> TP DR DIN DOUT ENV DEPTH CRED BEL IO INC OUC HFL SYE RLA PATH ROOM.
  set (r := mkSR ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
  pose proof (denvA_geom RT AF Σ m L _ lo ENV) as (G_LOS & _).
  assert (RAI : 0 <= cs_avail_in (ds_strm d)) by (cbv zeta in PATH; destruct PATH as (_ & _ & RAI & _); lia).
  pose proof (za_slow_costg_nonneg (ds_lookahead d) (cs_avail_in (ds_strm d)) RLA RAI) as B0. fold (ZA_DEFL_COSTG d) in B0.
  assert (CTX : defl_ctxG RT Σ L flush inp rest0 lo r m).
  { pose proof ENV as [HA MI ST LOW TOP AL SP0 LV FRM ZSH FRS LB].
    constructor; [exact DEPTH| exact AL| exact TOP| exact G_LOS| exact (st_lay _ _ _ _ _ _ (proj2 DR))| exact BEL| exact IO| exact DIN| exact LOW| exact SP0
                | exact LV| exact FRM| exact FRS| exact INC| exact OUC| tauto| lia| exact TP]. }
  revert PATH ROOM. generalize (deflate_core d flush). intros R PATH ROOM.
  intros T c Hc Hk.
  set (POST := dpostA RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (slow_W L rest0 lo (bv_unsigned sp)) (ZA_DEFL_COSTG d) m
                  (fun v m' => v = wz (snd R mod 2^64) /\ DREP haI bsegs m' L (fst R) /\ dout bsegs m' L rest0 (ds_strm (fst R)))) in Hk.
  assert (EXIT : forall Σ' c' X rc, c' <= ZA_DEFL_COSTG d -> R = (X, rc) -> DKE RT Σ L rest0 lo r m Σ' c' (CK RT PMc POST Σ') (wz rc) X).
  { intros Σ' c' X rc HC ER. unfold DKE. intros F0 fc0. intros until m'. intros DI SZ.
    eapply evt_mono; [exact (defl_epiG RT Σ L flush inp rest0 lo r m AF CTX Σ' c' X (wz rc) F0 fc0 y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 spc m' DI SZ)|].
    intros ms' RET. unfold CK. intros T' c2 Hc2 Hk2. apply Hk2. unfold POST, dpostA. exists Σ'.
    destruct RET as (v0 & v1 & v2 & w1 & w2 & w3 & w4 & w5 & w6 & w7 & v3 & v4 & v5 & v6 & F' & fc' & m'' & -> & RA & PR & ZS & DR' & DIN' & DOUT').
    split.
    - eapply ASTA_conseq; [exact Hc2|]. intros ms <-. exists (wz rc), m''. split; [unfold ret_st; do 16 eexists; reflexivity|].
      split; [exact RA|]. split; [exact PR|]. subst R. cbn [fst snd]. split; [symmetry; apply Z_to_bv_mod64| split; [exact DR'| exact DOUT']].
    - unfold za_same in ZS |- *. destruct ZS as (Z1 & Z2 & Z3 & Z4). repeat split; try assumption. lia. }
  pose proof (asmg2_top RT AF HFP HSTO HFAST HSLOW Σ PMc L flush inp rest0 lo r m FDO MST CTX (ZA_DEFL_COSTG d) CRED POST R EXIT ROOM
                d t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc B0 ltac:(lia) SYE PATH DR DOUT ENV) as W.
  exact (cps_of_evtK RT AF Σ PMc POST _ MST W T c Hc Hk).
Qed.
End DEFLG2.
