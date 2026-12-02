(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Zg_defl2.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 87 of its 158 lines of code are new or changed and 58 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzDA/DA_Top4.v of this fuzz target, with its module paths changed. *)
(* reloc-zl14g5 f9f8acb1852f3286c3e20d3ee7d44853 *)
                                                  
(** * GzDA.DA_Top4: deflate() on gzio_fuzzer's image for any flush 0..5 and strategy 0..4
(* reloc_lits: moved to the unpatched link (inv3) *)

    [DA_Stmt.deflate_in_stmtg4], composed as [GzW.DeflTop3] composes [deflate_in_stmtg3], with the
    flush-0..5 arms: [DA_Pend4.defl_pendg4] (pending flush, RANK test), [DA_Arms4.defl_blk98g4] (the avail_in == 0
    block test), [DA_Run4.defl_run4] (the dispatch, all five block functions), [DA_Bstate.defl_bstate4] (the block
    states, block_done for any flush) and [DA_Arms4.defl_fing4] (the finish test and the trailers).  The entry, the
    status dispatch and the two header arms are GzW's and the kit's, which take any flush already.
    [deflate_in_specg4] has the callees as hypotheses; [deflate_in_g4_hr] closes all but deflate_huff and
    deflate_rle, and [deflate_in_g4] closes those two with [Hf_closed] and [Rl_closed] (rows 5, 6). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_dkit Z_trees_iface Z_defl_iface Z_slow_kit
  Z_defl_model Z_defl_kit Z_defl_path Z_defl_entry Z_defl_arms Z_defl_pend Z_defl_hdr Z_defl_blocks Z_defl_fin
  Z_adler32 Zg_adler32_iface Zg_defl_iface Zg_defl_iface2 Zg_defl_path Zg_defl_path2 Zg_defl_entry Zg_defl_pend
  Zg_defl_hdr Zg_defl_blocks Zg_defl_blocks2 Zg_defl_fin Zg_defl Zg_defl2 Zg_defl_closed Zg_defl_closed2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel
  FillWinModel RefDeflFast6 RefDeflSlow6 RefDeflSafeS DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW Require Import DeflGzHdr DeflDisp3 DeflGzTrl DeflTop3.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDA Require Import DA_Model DA_Stmt DA_Bstate DA_TrAlign DA_Pend4 DA_Arms4 DA_Run4 Hf_closed
  Rl_closed.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section ASMG4.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : defl_ctx L inp rest0 lo r me.
Hypothesis HSTO : deflate_stored_stmt.
Hypothesis HFAST : deflate_fast_stmtg.
Hypothesis HSLOW : deflate_slow_stmtg.
Hypothesis HTFB : tr_flush_bits_stmt.
Hypothesis HTAL : tr_align_stmt.
Hypothesis HHUFF : deflate_huff_stmtg.
Hypothesis HRLE : deflate_rle_stmtg.
Hypothesis HFL : 0 <= flush <= 5.

Variables (R : deflate_state * Z) (Q : machine_state -> Prop).
Hypothesis EXIT : forall X rc, R = (X, rc) -> DKE L rest0 lo r F fc me Q (wz rc) X.
Hypothesis ROOMR : (length (cs_out_rev (ds_strm (fst R))) <= length rest0)%nat.

Lemma room4 : forall X, ole R X -> Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat.
Proof. intros X [OL _]. apply box. lia. Qed.

Lemma asmg4_lf : forall X, R = (set_last_flush X (-1), 0) -> DKL L flush rest0 lo r F fc me Q X.
Proof. intros X ER. apply (defl_lf L flush inp rest0 lo r F fc me CTX). exact (EXIT _ _ ER). Qed.

Lemma asmg4_fin : forall X, fin_path3 flush R X -> DK L flush rest0 lo r F fc me Q 0x1a50c X.
Proof.
  intros X (OL & RW & E0 & E1 & TR1 & TR2).
  apply (defl_fing4 L flush inp rest0 lo r F fc me CTX HTFB Q X HFL RW).
  - intros F4 WP W2. destruct (TR1 F4 WP W2) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & _).
    split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [exact A4|]. split; [exact A5|]. split; [exact A6|].
    split; [exact A7|]. split; [exact A8|]. exact (room4 _ A9).
  - intros F4 W2. destruct (TR2 F4 W2) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & _).
    split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [exact A4|]. split; [exact A5|]. split; [exact A6|].
    split; [exact A7|]. split; [exact A8|]. split; [exact A9|]. exact (room4 _ A10).
  - intros F4. exact (EXIT _ _ (E0 F4)).
  - intros F4 WN. exact (EXIT _ _ (E1 F4 WN)).
  - intros F4 WP W2 P0. destruct (TR1 F4 WP W2) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & T1 & _). exact (EXIT _ _ (T1 P0)).
  - intros F4 WP W2 PN. destruct (TR1 F4 WP W2) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & T0). exact (EXIT _ _ (T0 PN)).
  - intros F4 W2 P0. destruct (TR2 F4 W2) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & T1 & _). exact (EXIT _ _ (T1 P0)).
  - intros F4 W2 PN. destruct (TR2 F4 W2) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & T0). exact (EXIT _ _ (T0 PN)).
Qed.

Lemma asmg4_run : forall X, blocks_pathg4 inp flush R X -> blk_cond X flush = true -> DK L flush rest0 lo r F fc me Q 0x1a394 X.
Proof.
  intros X (OL & RAI & RLA & RST & W0 & WRG & PT & _) HC.
  destruct (PT HC) as (LV & SG & TIE & WS & HS & LBS & RAO & SE & SAFEH & SAFER & SAFEF & SAFES & OL1 & RAO2 & ENM0 & ENM1 & EFS0 & EFS1 & KF & KBD).
  apply (defl_run4 L flush inp rest0 lo r F fc me CTX HSTO HFAST HSLOW HHUFF HRLE Q X HFL LV SG TIE WS HS LBS W0 WRG (proj2 RAI) RAO SE
           SAFEH SAFER SAFEF SAFES (room4 _ OL1) RAO2).
  intros mA y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y18 y19 y21 y22 y28 y29 y30 y31 DIA.
  apply (defl_bstate4 L flush inp rest0 lo r F fc me CTX HTFB HTAL Q (fst (run_compress_func X flush)) (snd (run_compress_func X flush))
           y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y18 y19 y21 y22 y28 y29 y30 y31 mA DIA RAO2 HFL).
  - intros Hb A0. exact (asmg4_lf _ (ENM0 Hb A0)).
  - intros Hb AN. exact (EXIT _ _ (ENM1 Hb AN)).
  - intros Hb A0. exact (asmg4_lf _ (EFS0 Hb A0)).
  - intros Hb AN. exact (EXIT _ _ (EFS1 Hb AN)).
  - intros Hb. exact (asmg4_fin _ (KF Hb)).
  - intros Hb. cbv zeta. destruct (KBD Hb) as (BOK & FP & LB2 & OLF & RAOF & E0 & E1).
    split; [exact BOK|]. split; [exact FP|]. split; [exact LB2|]. split; [exact (room4 _ OLF)|]. split; [exact RAOF|].
    split; [intros A0; exact (EXIT _ _ (E0 A0))| intros AN; exact (asmg4_fin _ (E1 AN))].
Qed.

Lemma asmg4_blk98 : forall X, blocks_pathg4 inp flush R X -> cs_avail_in (ds_strm X) = 0 -> DK L flush rest0 lo r F fc me Q 0x1a38c X.
Proof.
  intros X BP A0. pose proof BP as (OL & RAI & RLA & RST & W0 & WRG & PT & PF).
  assert (EC : blk_cond X flush = negb (ds_lookahead X =? 0) || (negb (flush =? Z_NO_FLUSH) && negb (ds_status X =? FINISH_STATE)))
    by (unfold blk_cond; rewrite A0; reflexivity).
  apply (defl_blk98g4 L flush rest0 lo r F fc me Q X HFL A0 RLA RST).
  - intros C. apply (asmg4_run X BP). rewrite EC. exact C.
  - intros C F0. destruct (PF ltac:(rewrite EC; exact C)) as (_ & _ & E0 & _). exact (EXIT _ _ (E0 ltac:(lia))).
  - intros C FN. apply asmg4_fin. apply PF. rewrite EC. exact C.
Qed.

Lemma asmg4_blk90 : forall X, blocks_pathg4 inp flush R X -> DK L flush rest0 lo r F fc me Q 0x1a384 X.
Proof.
  intros X BP. pose proof BP as (OL & RAI & _).
  apply (defl_blk90g L flush rest0 lo r F fc me Q X RAI).
  - intros AN. apply (asmg4_run X BP). unfold blk_cond.
    replace (cs_avail_in (ds_strm X) =? 0) with false by (symmetry; apply Z.eqb_neq; exact AN). reflexivity.
  - intros A0. exact (asmg4_blk98 X BP A0).
Qed.

Lemma asmg4_body : forall X, body_pathg4 inp flush R X -> DKB L flush rest0 lo r F fc me Q X.
Proof.
  intros X (OL & HST & RAI & EERR & B98 & B90 & HDR & GZH).
  apply (defl_dispg3 L inp rest0 lo r F fc me CTX flush Q X HST RAI).
  - intros E42. pose proof (HDR E42) as HH. cbv zeta in HH.
    destruct HH as (W1 & WB & LV & SG & RSS & RP0 & RP6 & LBS & RAD & RAO & FPOK & ST5 & RP5 & OL5 & E5 & B5).
    apply (defl_hdrg L flush inp rest0 lo r F fc me CTX HTFB Q X W1 WB LV SG RSS RP0 RP6 LBS RAD RAO FPOK ST5 RP5 (room4 _ OL5)).
    + intros PN. exact (asmg4_lf _ (E5 PN)).
    + intros P0. exact (asmg4_blk90 _ (B5 P0)).
  - intros E57. pose proof (GZH E57) as HG. cbv zeta in HG.
    destruct HG as (GZ0 & LV & SG & RP0 & RP10 & LBS & RAO & FPOK & ST5 & RP5 & OL5 & E5 & B5).
    apply (defl_gzhdr L flush inp rest0 lo r F fc me CTX HTFB Q X E57 GZ0 LV SG RP0 RP10 LBS RAO FPOK ST5 RP5 (room4 _ OL5)).
    + intros PN. exact (asmg4_lf _ (E5 PN)).
    + intros P0. exact (asmg4_blk90 _ (B5 P0)).
  - intros E113. exact (asmg4_blk90 _ (B90 E113)).
  - intros E666 A0. exact (asmg4_blk98 _ (B98 E666 A0) A0).
  - intros E666 AN. exact (EXIT _ _ (EERR E666 AN)).
Qed.

Lemma asmg4_top : forall (d : deflate_state) (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
  defl_pathg4 inp flush R d -> DREP me L d -> dout me L rest0 (ds_strm d) -> stk psegs me lo (bv_unsigned (r_sp r)) -> mem_inv psegs me ->
  evt psegs Q (MS (mkR (r_ra r) (r_sp r) (r_gp r) (r_tp r) t0 t1 t2 (r_s0 r) (r_s1 r) (wz (dl_S L)) (wz flush) a2 a3 a4 a5 a6 a7
                       (r_s2 r) (r_s3 r) (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) t3 t4 t5 t6)
                  F (wz Z_DEFLATE_PC) fc None me (seg_rom psegs)).
Proof.
  intros until t6. intros PATH DR DOUT STK MI. cbv zeta in PATH. destruct PATH as (OL & HST & RAI & RNI & PERR & POK).
  apply (defl_entryg3 L inp rest0 lo r F fc me CTX Q d flush t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 DR DOUT (room4 _ OL)
           STK MI HST HFL RAI RNI).
  - intros C. exact (EXIT _ _ (PERR C)).
  - intros NE. destruct (POK NE) as (RAO & RLF & RP & LBS & EBUF & PGO).
    intros y1 y5 y6 y7 y9 y12 y15 y16 y17 y28 y29 y30 y31 m' DI.
    apply (defl_pendg4 L flush inp rest0 lo r F fc me CTX HTFB Q d y1 y5 y6 y7 y9 y12 y15 y16 y17 y28 y29 y30 y31 m' DI HFL RAO RAI RLF RP LBS).
    + intros AN PN. exact (proj1 (proj1 (PGO AN) PN)).
    + intros AN PN. exact (proj1 (proj2 (proj1 (PGO AN) PN))).
    + intros AN PN. exact (room4 _ (proj1 (proj2 (proj2 (proj1 (PGO AN) PN))))).
    + intros A0. exact (EXIT _ _ (EBUF A0)).
    + intros AN PN A2. exact (asmg4_lf _ (proj1 (proj2 (proj2 (proj2 (proj1 (PGO AN) PN)))) A2)).
    + intros AN PN A2. exact (asmg4_body _ (proj2 (proj2 (proj2 (proj2 (proj1 (PGO AN) PN)))) A2)).
    + intros AN P0 RK. exact (EXIT _ _ (proj1 (proj2 (PGO AN) P0) RK)).
    + intros AN P0 NRK. exact (asmg4_body _ (proj2 (proj2 (PGO AN) P0) NRK)).
Qed.
End ASMG4.

Section DEFLG4.
Hypothesis HSTO : deflate_stored_stmt.
Hypothesis HFAST : deflate_fast_stmtg.
Hypothesis HSLOW : deflate_slow_stmtg.
Hypothesis HTFB : tr_flush_bits_stmt.
Hypothesis HTAL : tr_align_stmt.
Hypothesis HHUFF : deflate_huff_stmtg.
Hypothesis HRLE : deflate_rle_stmtg.

Theorem deflate_in_specg4 : deflate_in_stmtg4.
Proof.
  unfold deflate_in_stmtg4. intros until m. intros DR DIN DOUT MI RL STK LO SP16 BEL IO HFL PATH ROOM -> ->.
  set (r := mkSR ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
  assert (CTX : defl_ctx L inp rest0 lo r m).
  { constructor; [exact LO| exact SP16| exact (st_lay _ _ _ _ (proj2 DR))| exact BEL| exact IO| exact RL| exact DIN]. }
  revert PATH ROOM. generalize (deflate_core d flush). intros R PATH ROOM.
  assert (EXIT : forall X rc, R = (X, rc) ->
            DKE L rest0 lo r F fc m (deflate_in_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L (fst R) (snd R) inp rest0 lo m) (wz rc) X).
  { intros X rc ER. subst R. cbn [fst snd]. unfold DKE.
    intros y1 y5 y6 y7 y8 y9 y10 y11 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y28 y29 y30 y31 m' DI.
    eapply evt_mono; [exact (defl_epi L inp rest0 lo r F fc m CTX X (wz rc) y1 y5 y6 y7 y8 y9 y10 y11 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y28 y29 y30 y31 m' DI)|].
    intros ms' P. unfold deflate_in_post. rewrite Z_to_bv_mod64. exact P. }
  unfold Z_BLOCK in HFL.
  exact (asmg4_top L flush inp rest0 lo r F fc m CTX HSTO HFAST HSLOW HTFB HTAL HHUFF HRLE HFL R _ EXIT ROOM d t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 PATH DR DOUT STK MI).
Qed.
End DEFLG4.

(** closed with the kit's closed arms and [DA_TrAlign.tr_align_g]: deflate_huff and deflate_rle still hypotheses *)
Theorem deflate_in_g4_hr : deflate_huff_stmtg -> deflate_rle_stmtg -> deflate_in_stmtg4.
Proof. intros HH HR. exact (deflate_in_specg4 deflate_stored_g deflate_fast_g deflate_slow_g tr_flush_bits_g tr_align_g HH HR). Qed.

(** with [Hf_closed.deflate_huff_g] (row 5) and [Rl_closed.deflate_rle_g] (row 6) *)
Theorem deflate_in_g4 : deflate_in_stmtg4.
Proof. exact (deflate_in_g4_hr deflate_huff_g deflate_rle_g). Qed.
