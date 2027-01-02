
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)
(* reloc_lits: moved to the unpatched link (take-Pgziou14) *)
(** * GzUW.UW_DA_Top4 — deflate() on the patched UBSan link for any flush 0..5 and strategy 0..4 (U-B2 row 14,
    learnings-courier, 2026-10-22)

    The U twin of GzDA.DA_Top4.  [UW_DA_Path4.deflate_in_stmtg4], composed as [UW_DeflTop3] composes
    [deflate_in_stmtg3], with the flush-0..5 arms: [UW_DA_Pend4.defl_pendg4] (pending flush, RANK test),
    [UW_DA_Arms4.defl_blk98g4] (the avail_in == 0 block test), [UW_DA_Run4.defl_run4] (the dispatch, all five block
    functions), [UW_DA_Bstate.defl_bstate4] (the block states, block_done for any flush) and [UW_DA_Arms4.defl_fing4]
    (the finish test and the trailers).  The entry, the status dispatch and the two header arms are UW_DeflDisp3's,
    U's [defl_hdrg] and row 13's gzip header arm, which take any flush already.
    [deflate_in_specg4] has the callees as hypotheses.  The plain file's closures wait: [deflate_in_g4_hr] for rows
    7-8 (U's closed stored / fast / slow arms import Zg_fast_fill and Zg_slow_fill), [deflate_in_g4] for row 15
    (huff and rle closed).  The gzip header arm is [GzUW.UW_GzHdr.defl_gzhdrU] (t1-uncompress). *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Z_kit Z_defl_model.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_dview Z_drep Z_dkit Z_trees_iface Z_defl_iface Z_slow_kit Z_defl_kit
  Z_defl_path Z_defl_arms Zg_adler32_iface Zg_defl_iface Zg_defl_path Zg_defl_entry Zg_defl_pend Zg_defl_hdr Zg_defl_blocks
  Zg_defl_fin Z_ukit Zg_fast_fe Zg_defl_iface2 Zg_defl_path2 Zg_defl_blocks2 Zg_defl.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel
  FillWinModel RefDeflFast6 RefDeflSlow6 RefDeflSafeS DeflateSafe RefDeflSafeFB.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzDA Require Import DA_Model.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzUW Require Import UCrc_kit UCrc_top UW_GzHdrModel UW_GzHdr UW_DeflDisp3 UW_GzTrl
  UW_DeflTop3 UW_DA_Stmt UW_DA_Bstate UW_DA_Pend4 UW_DA_Arms4 UW_DA_Run4 UW_DA_Path4 UW_DA_BdTail.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import Usegs.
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
Hypothesis EXIT : forall X rc, R = (X, rc) -> DKE3 L rest0 lo r F fc me Q (wz rc) X.
Hypothesis ROOMR : (length (cs_out_rev (ds_strm (fst R))) <= length rest0)%nat.

Lemma room4 : forall X, ole R X -> Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat.
Proof using ROOMR. intros X [OL _]. apply box. lia. Qed.

Lemma exit4 : forall X rc, R = (X, rc) -> DKE L rest0 lo r F fc me Q (wz rc) X.
Proof using EXIT. intros X rc ER. exact (DKE_of3 _ _ _ _ _ _ _ _ _ _ (EXIT _ _ ER)). Qed.

Lemma asmg4_lf : forall w3 X, R = (set_last_flush X (-1), 0) -> DKL3 L flush rest0 lo r F fc me w3 Q X.
Proof using EXIT CTX inp. intros w3 X ER. apply (defl_lf_w L flush inp rest0 lo r F fc me w3 CTX). exact (EXIT _ _ ER). Qed.

Lemma asmg4_fin : forall w3 X, fin_path3 flush R X -> DKS3 L flush rest0 lo r F fc me w3 Q (symaddr (Symbols.Ubsan.s_deflate + 0xfec)%Z) X.
Proof using ROOMR EXIT HFL HTFB CTX inp.
  intros w3 X (OL & RW & E0 & E1 & TR1 & TR2).
  apply (defl_fing4_w L flush inp rest0 lo r F fc me w3 CTX HTFB Q X HFL RW).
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

Lemma asmg4_run : forall w3 X, blocks_pathg4 inp flush R X -> blk_cond X flush = true -> DKS3 L flush rest0 lo r F fc me w3 Q (symaddr (Symbols.Ubsan.s_deflate + 0xe44)%Z) X.
Proof using ROOMR EXIT HFL HRLE HHUFF HTAL HTFB HSLOW HFAST HSTO CTX.
  intros w3 X (OL & RAI & RLA & RST & WR0 & WR2 & PT & _) HC.
  destruct (PT HC) as (LV & SG & TIE & WS & HS & LBS & RAO & SE & SAFEH & SAFER & SAFEF & SAFES & OL1 & RAO2 & ENM0 & ENM1 & EFS0 & EFS1 & KF & KBD).
  apply (defl_run4 L flush inp rest0 lo r F fc me CTX HSTO HFAST HSLOW HHUFF HRLE Q X w3 HFL LV SG TIE WS HS LBS WR0 WR2 (proj2 RAI) RAO SE
           SAFEH SAFER SAFEF SAFES (room4 _ OL1) RAO2).
  intros mA y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 DIA.
  apply (defl_bstate4 L flush inp rest0 lo r F fc me CTX HTFB HTAL Q (fst (run_compress_func X flush)) (snd (run_compress_func X flush)) w3
           y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 mA DIA RAO2 HFL).
  - intros Hb A0. exact (asmg4_lf w3 _ (ENM0 Hb A0)).
  - intros Hb AN. exact (EXIT _ _ (ENM1 Hb AN)).
  - intros Hb A0. exact (asmg4_lf w3 _ (EFS0 Hb A0)).
  - intros Hb AN. exact (EXIT _ _ (EFS1 Hb AN)).
  - intros Hb. exact (asmg4_fin w3 _ (KF Hb)).
  - intros Hb. cbv zeta. destruct (KBD Hb) as (BOK & FP & LB2 & OLF & RAOF & E0 & E1).
    split; [exact BOK|]. split; [exact FP|]. split; [exact LB2|]. split; [exact (room4 _ OLF)|]. split; [exact RAOF|].
    split; [intros A0; exact (EXIT _ _ (E0 A0))| intros AN; exact (asmg4_fin w3 _ (E1 AN))].
  - intros Hb F3. cbv zeta. destruct (KBD Hb) as (BOK & FP & LB2 & OLF & RAOF & E0 & E1).
    split; [intros A0; exact (EXIT _ _ (E0 A0))|].
    intros AN. destruct (E1 AN) as (_ & _ & EF0 & _). exact (EXIT _ _ (EF0 ltac:(lia))).
Qed.

Lemma asmg4_blk98 : forall w3 X, blocks_pathg4 inp flush R X -> cs_avail_in (ds_strm X) = 0 -> DKS3 L flush rest0 lo r F fc me w3 Q (symaddr (Symbols.Ubsan.s_deflate + 0xe3c)%Z) X.
Proof using ROOMR EXIT HFL HRLE HHUFF HTAL HTFB HSLOW HFAST HSTO CTX.
  intros w3 X BP A0. pose proof BP as (OL & RAI & RLA & RST & _ & _ & PT & PF).
  assert (EC : blk_cond X flush = negb (ds_lookahead X =? 0) || (negb (flush =? Z_NO_FLUSH) && negb (ds_status X =? FINISH_STATE)))
    by (unfold blk_cond; rewrite A0; reflexivity).
  apply (defl_blk98g4_w L flush rest0 lo r F fc me w3 Q X HFL A0 RLA RST).
  - intros C. apply (asmg4_run w3 X BP). rewrite EC. exact C.
  - intros C F0. destruct (PF ltac:(rewrite EC; exact C)) as (_ & _ & E0 & _). exact (EXIT _ _ (E0 ltac:(lia))).
  - intros C FN. apply asmg4_fin. apply PF. rewrite EC. exact C.
Qed.

Lemma asmg4_blk90 : forall w3 X, blocks_pathg4 inp flush R X -> DK3 L flush rest0 lo r F fc me w3 Q (symaddr (Symbols.Ubsan.s_deflate + 0xe2c)%Z) X.
Proof using ROOMR EXIT HFL HRLE HHUFF HTAL HTFB HSLOW HFAST HSTO CTX.
  intros w3 X BP. pose proof BP as (OL & RAI & _).
  apply (defl_blk90g_w L flush rest0 lo r F fc me w3 Q X RAI).
  - intros AN. apply (asmg4_run w3 X BP). unfold blk_cond.
    replace (cs_avail_in (ds_strm X) =? 0) with false by (symmetry; apply Z.eqb_neq; exact AN). reflexivity.
  - intros A0. exact (asmg4_blk98 w3 X BP A0).
Qed.

Lemma asmg4_body : forall X, body_pathg4 inp flush R X -> DKB L flush rest0 lo r F fc me Q X.
Proof using ROOMR EXIT HFL HRLE HHUFF HTAL HTFB HSLOW HFAST HSTO CTX.
  intros X (OL & HST & RAI & EERR & B98 & B90 & HDR & GZH).
  apply (defl_dispg3 L inp rest0 lo r F fc me CTX flush Q X HST RAI).
  - intros E42. pose proof (HDR E42) as HH. cbv zeta in HH.
    destruct HH as (W1 & WB & LV & SG & RSS & RP0 & RP6 & LBS & RAD & RAO & FPOK & ST5 & RP5 & OL5 & E5 & B5).
    apply (defl_hdrg L flush inp rest0 lo r F fc me CTX HTFB Q X W1 WB LV SG RSS RP0 RP6 LBS RAD RAO FPOK ST5 RP5 (room4 _ OL5)).
    + intros PN. exact (asmg4_lf (r_s3 r) _ (E5 PN)).
    + intros P0. exact (asmg4_blk90 (r_s3 r) _ (B5 P0)).
  - intros E57. pose proof (GZH E57) as HG. cbv zeta in HG.
    destruct HG as (GZ0 & LV & SG & RP0 & RP10 & LBS & RAO & FPOK & ST5 & RP5 & OL5 & E5 & B5).
    apply (defl_gzhdrU L flush inp rest0 lo r F fc me CTX HTFB crc32_null_specU Q X E57 GZ0 LV SG RP0 RP10 LBS RAO FPOK ST5 RP5 (room4 _ OL5)).
    + intros PN. exact (asmg4_lf (wz (dl_S L)) _ (E5 PN)).
    + intros P0. exact (asmg4_blk90 (wz (dl_S L)) _ (B5 P0)).
  - intros E113. exact (asmg4_blk90 (r_s3 r) _ (B90 E113)).
  - intros E666 A0. exact (asmg4_blk98 (r_s3 r) _ (B98 E666 A0) A0).
  - intros E666 AN. exact (exit4 _ _ (EERR E666 AN)).
Qed.

Lemma asmg4_top : forall (d : deflate_state) (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
  defl_pathg4 inp flush R d -> DREP me L d -> dout me L rest0 (ds_strm d) -> stk usegs me lo (bv_unsigned (r_sp r)) ->
  mem_inv usegs me ->
  evt usegs Q (MS (mkR (r_ra r) (r_sp r) (r_gp r) (r_tp r) t0 t1 t2 (r_s0 r) (r_s1 r) (wz (dl_S L)) (wz flush) a2 a3 a4 a5 a6 a7
                       (r_s2 r) (r_s3 r) (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) t3 t4 t5 t6)
                  F (wz Z_DEFLATE_PC) fc None me (seg_rom usegs)).
Proof using ROOMR EXIT HFL HRLE HHUFF HTAL HTFB HSLOW HFAST HSTO CTX.
  intros until t6. intros PATH DR DOUT STK MI. cbv zeta in PATH. destruct PATH as (OL & HST & RAI & RNI & PERR & POK).
  apply (defl_entryg3 L inp rest0 lo r F fc me CTX Q d flush t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 DR DOUT (room4 _ OL)
           STK MI HST HFL RAI RNI).
  - intros C. exact (exit4 _ _ (PERR C)).
  - intros NE. destruct (POK NE) as (RAO & RLF & RP & LBS & EBUF & PGO).
    assert (RST : 0 <= ds_status d < 1000) by lia.
    intros y1 y5 y6 y7 y12 y15 y16 y17 y28 y29 y30 y31 m' DI.
    apply (defl_pendg4 L flush inp rest0 lo r F fc me CTX HTFB Q d y1 y5 y6 y7 y12 y15 y16 y17 y28 y29 y30 y31 m' DI HFL RAO RAI RLF RP
             LBS RST).
    + intros AN PN. exact (proj1 (proj1 (PGO AN) PN)).
    + intros AN PN. exact (proj1 (proj2 (proj1 (PGO AN) PN))).
    + intros AN PN. exact (room4 _ (proj1 (proj2 (proj2 (proj1 (PGO AN) PN))))).
    + intros A0. exact (exit4 _ _ (EBUF A0)).
    + intros AN PN A2. exact (asmg4_lf (r_s3 r) _ (proj1 (proj2 (proj2 (proj2 (proj1 (PGO AN) PN)))) A2)).
    + intros AN PN A2. exact (asmg4_body _ (proj2 (proj2 (proj2 (proj2 (proj1 (PGO AN) PN)))) A2)).
    + intros AN P0 RK. exact (exit4 _ _ (proj1 (proj2 (PGO AN) P0) RK)).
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
Proof using HRLE HHUFF HTAL HTFB HSLOW HFAST HSTO.
  unfold deflate_in_stmtg4. intros until m. intros DR DIN DOUT MI RL STK LO SP16 BEL IO HFL PATH ROOM -> ->.
  set (r := mkSR ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
  assert (CTX : defl_ctx L inp rest0 lo r m).
  { constructor; [exact LO| exact SP16| exact (st_lay _ _ _ _ (proj2 DR))| exact BEL| exact IO| exact RL| exact DIN]. }
  revert PATH ROOM. generalize (deflate_core d flush). intros R PATH ROOM.
  assert (EXIT : forall X rc, R = (X, rc) ->
            DKE3 L rest0 lo r F fc m (deflate_in_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L (fst R) (snd R) inp rest0 lo m) (wz rc) X).
  { intros X rc ER. subst R. cbn [fst snd]. unfold DKE3.
    intros y1 y5 y6 y7 y8 y9 y10 y11 y13 y14 y15 y16 y17 y18 y19 y28 y29 y30 y31 m' DI.
    eapply evt_mono; [exact (defl_epi3 L inp rest0 lo r F fc m CTX X (wz rc) y1 y5 y6 y7 y8 y9 y10 y11 y13 y14 y15 y16 y17 y18 y19 y28 y29 y30 y31 m' DI)|].
    intros ms' P. unfold deflate_in_post. rewrite Z_to_bv_mod64. exact P. }
  unfold Z_BLOCK in HFL.
  exact (asmg4_top L flush inp rest0 lo r F fc m CTX HSTO HFAST HSLOW HTFB HTAL HHUFF HRLE HFL R _ EXIT ROOM d t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 PATH DR DOUT STK MI).
Qed.
End DEFLG4.
