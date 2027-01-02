(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5V.U.Dp6_topG — deflate() closed on the UBSan round-trip image at every geometry, flush 0..5, strategy 0..4 and
      wrapper (                  , roots step 2; the U twin of plain               's [deflate_in_specG]).

    ONE unit, the closing theorem under the block functions' contracts (Section hypotheses, as plain's DEFLG);
    helper lemmas are the prover's (in this file).  Its parts, all frozen:
    - the s3-free deflate() kit [Z_defl_kitG3] (U deflate() sets s3 = strm in its GZIP_STATE arm at        ) and its
      small arms [Zg_defl_arms3G] (buffer error, last_flush return, the zlib / raw finish [defl_fingG3]);
    - the arms: [DeflDisp3G] (entry, dispatch), [DA_Pend4G] (pending, flush 0..5), [Dp4_hdrG] (zlib header at
      windowBits 9..15), [DeflRaw42G] (raw), [DeflGzHdrG] (gzip header, crc32 by W5W.GzUW.UCrc_top), [Dp6_runG] (the
      block function, all strategies, with the U path facts), [DA_BstateG] / [DA_BdFullG] / [DA_BdTailG] (block_done
      at every flush), [DA_Arms4G] / [DeflGzTrlG] (finish, both trailers), [defl_epiG3] (epilogue);
    - the path: [Dp6_pathGU.defl_pathGU] (plain's defl_pathG with GzUW UW_DA_Path4's U conditions).
    plain [ZL2D6/Dp6_topG] (asmG_*: one per arm, over [ole]) is the composition; GzUW [UW_DeflTop3] / [UW_DA_Top4]
    (w5u/guw1) are its U twins at the fixed geometry.  NEW. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.InitMem ubsan_halts.P.Z_kit
  ubsan_halts.P.Z_defl_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_ukit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_defl_kitG3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_flushpendG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5H.U.Z_defl_ifaceGw.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.Deflate ubsan_halts.Z.SendModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.RefDeflFast6
  ubsan_halts.Z.RefDeflSlow6 ubsan_halts.Z.RefDeflSafeS ubsan_halts.Z.DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzDA.DA_Model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D6.Dp6_pathG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.D6_models.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.U_fe_models.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Dp6_pathGU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_defl_path.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Zg_defl_path.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Hf_stmtG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Rl_stmtG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Fl_stmtG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Zg_defl_arms3G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.DeflDisp3G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.DA_Pend4G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Dp4_hdrG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.DeflRaw42G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.DeflGzHdrG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Dp6_runG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.DA_BstateG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.DA_BdFullG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.DA_BdTailG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.DA_Arms4G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.DeflGzTrlG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Dp6_stmtG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Ltac closed_brU := let K := fresh "K" in if_cases K; try (exfalso; revert K; vm_compute; intros K; discriminate K); clear K.

Section DISPU.
Variables (L : dlay) (WS HS LB : Z) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : defl_ctxG L WS HS LB inp rest0 lo r me.

Lemma defl_dispU : forall (Q : machine_state -> Prop) (X : deflate_state),
  (ds_status X = 42 \/ ds_status X = 57 \/ ds_status X = 113 \/ ds_status X = 666) -> 0 <= cs_avail_in (ds_strm X) < 2^31 ->
  (ds_status X = 42 -> DKSG3 L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Ubsan.s_deflate + 0x174)%Z) X) ->
  (ds_status X = 57 -> DKGG L WS HS LB flush rest0 lo r F fc me Q X) ->
  (ds_status X = 113 -> DKG3 L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Ubsan.s_deflate + 0xe2c)%Z) X) ->
  (ds_status X = 666 -> cs_avail_in (ds_strm X) = 0 -> DKSG3 L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Ubsan.s_deflate + 0xe3c)%Z) X) ->
  (ds_status X = 666 -> cs_avail_in (ds_strm X) <> 0 -> DKEG3 L WS HS LB rest0 lo r F fc me Q (wz (-5)) (fst (err_return X Z_BUF_ERROR))) ->
  DKBG3 L WS HS LB flush rest0 lo r F fc me Q X.
Proof using L WS HS LB flush inp rest0 lo r F fc me CTX.
  intros Q X HST RAI KH KG K90 K98 KERR. unfold DKBG3. intros until m'. intros DI.
  unfold deflR3.
  destruct HST as [E|[E|[E|E]]].
  - specialize (KH E). clear KG K90 K98 KERR. rewrite E. zs. zstep. closed_brU.
    unfold DKSG3, deflR3 in KH. eapply KH. exact DI.
  - specialize (KG E). clear KH K90 K98 KERR. unfold DKGG, deflR3 in KG. rewrite E in KG |- *.
    zs. zstep. closed_brU. zs. zstep. closed_brU.
    eapply KG. exact DI.
  - specialize (K90 E). clear KH KG K98 KERR. rewrite E. zs. zstep. closed_brU.
    zs. zstep. closed_brU. zs. zstep. closed_brU. zs. zstep. closed_brU. zs. zstep. closed_brU. zs. zstep. closed_brU. zs.
    unfold DKG3, deflR3 in K90. eapply K90. exact DI.
  - specialize (K98 E). specialize (KERR E). clear KH KG K90. rewrite E. zs. zstep. closed_brU.
    zs. zstep. closed_brU.
    pose proof DI as DI0. destruct DI as (DR & _). destruct DR as [ZS _]. open_zs ZS.
    zs. zstep. if_cases KI; zify_cond KI; rewrite ?unsigned_lit in KI by lia.
    + unfold DKSG3, deflR3 in K98. eapply (K98 ltac:(lia)). exact DI0.
    + eapply (defl_buferrG3 L WS HS LB flush inp rest0 lo r F fc me CTX Q X (symaddr (Symbols.Ubsan.s_deflate + 0x168)%Z)); [right; left; reflexivity| exact DI0| apply KERR; lia].
Qed.
End DISPU.

Section ASMG.
Variables (L : dlay) (WS HS LB : Z) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : defl_ctxG L WS HS LB inp rest0 lo r me.
Hypothesis HSTO : deflate_stored_stmtG.
Hypothesis HFAST : deflate_fast_stmtgG.
Hypothesis HSLOW : deflate_slow_stmtgG.
Hypothesis HTFB : tr_flush_bits_stmtG.
Hypothesis HHUFF : deflate_huff_stmtgG.
Hypothesis HRLE : deflate_rle_stmtgG.
Hypothesis HTAL : tr_align_stmtG.
Hypothesis HFL : 0 <= flush <= 5.

Variables (R : deflate_state * Z) (Q : machine_state -> Prop).
Hypothesis EXIT : forall X rc, R = (X, rc) -> DKEG3 L WS HS LB rest0 lo r F fc me Q (wz rc) X.
Hypothesis ROOMR : (length (cs_out_rev (ds_strm (fst R))) <= length rest0)%nat.

Lemma room_of_oleG : forall X, ole R X -> Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat.
Proof. intros X [OL _]. apply box. lia. Qed.

Lemma asmG_lf : forall X, R = (set_last_flush X (-1), 0) -> DKLG3 L WS HS LB flush rest0 lo r F fc me Q X.
Proof.
  intros X ER. pose proof (EXIT _ _ ER) as HK. unfold DKLG3, DKG3. intros y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y28 y29 y30 y31 m' DI.
  unfold deflR3. zs.
  eapply (defl_lf0gG3 L WS HS LB flush inp rest0 lo r F fc me CTX); [exact DI| exact HK].
Qed.

(** the finish at any wrap, through [fin_path3G] and [DA_Arms4G.defl_fing4G] *)
Lemma asmG_fin : forall X, fin_path3G LB flush R X -> DKSG3 L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Ubsan.s_deflate + 0xfec)%Z) X.
Proof.
  intros X (OL & RW & E0 & E1 & TR & TG).
  apply (defl_fing4G L WS HS LB flush inp rest0 lo r F fc me CTX HTFB Q X HFL RW).
  - intros F4 WP W2. destruct (TR F4 WP W2) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & _).
    split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [exact A4|]. split; [exact A5|]. split; [exact A6|].
    split; [exact A7|]. split; [exact A8|]. exact (room_of_oleG _ A9).
  - intros F4 W2. destruct (TG F4 W2) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & _).
    split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [exact A4|]. split; [exact A5|]. split; [exact A6|].
    split; [exact A7|]. split; [exact A8|]. split; [exact A9|]. exact (room_of_oleG _ A10).
  - intros F4. exact (EXIT _ _ (E0 F4)).
  - intros F4 WN. exact (EXIT _ _ (E1 F4 WN)).
  - intros F4 WP W2 P0. destruct (TR F4 WP W2) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & T1 & _). exact (EXIT _ _ (T1 P0)).
  - intros F4 WP W2 PN. destruct (TR F4 WP W2) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & T0). exact (EXIT _ _ (T0 PN)).
  - intros F4 W2 P0. destruct (TG F4 W2) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & T1 & _). exact (EXIT _ _ (T1 P0)).
  - intros F4 W2 PN. destruct (TG F4 W2) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & T0). exact (EXIT _ _ (T0 PN)).
Qed.

Lemma asmG_run : forall X, blocks_pathGU WS HS LB inp flush R X -> blk_cond X flush = true -> DKSG3 L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Ubsan.s_deflate + 0xe44)%Z) X.
Proof.
  intros X (OL & RAI & RLA & RST & PT & _ & WRNG) HC. (* mmap-port 1.4: blocks_pathGU's appended wrap range *)
  destruct (PT HC) as (LV & SG & TIE & EWS & EHS & LBS & RAO & SE & SAFEH & SAFER & SAFEF & SAFES & OL1 & RAO2 & ENM0 & ENM1 & EFS0 & EFS1 & KF & KBD).
  apply (defl_rung5G L WS HS LB flush inp rest0 lo r F fc me CTX HTFB HSTO HFAST HSLOW HHUFF HRLE HTAL Q X HFL LV SG TIE EWS EHS LBS WRNG (proj2 RAI) RAO SE
           SAFEH SAFER SAFEF SAFES (room_of_oleG _ OL1) RAO2).
  - intros Hb A0. exact (asmG_lf _ (ENM0 Hb A0)).
  - intros Hb AN. exact (EXIT _ _ (ENM1 Hb AN)).
  - intros Hb A0. exact (asmG_lf _ (EFS0 Hb A0)).
  - intros Hb AN. exact (EXIT _ _ (EFS1 Hb AN)).
  - intros Hb. exact (asmG_fin _ (KF Hb)).
  - intros Hb. cbv zeta. destruct (KBD Hb) as (BOK & FP & LB2 & OLF & RAOF & E0 & E1).
    split; [exact BOK|]. split; [exact FP|]. split; [exact LB2|]. split; [exact (room_of_oleG _ OLF)|]. split; [exact RAOF|].
    split; [intros A0; exact (EXIT _ _ (E0 A0))| intros AN; exact (asmG_fin _ (E1 AN))].
Qed.

Lemma asmG_blk98 : forall X, blocks_pathGU WS HS LB inp flush R X -> cs_avail_in (ds_strm X) = 0 -> DKSG3 L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Ubsan.s_deflate + 0xe3c)%Z) X.
Proof.
  intros X BP A0. pose proof BP as (OL & RAI & RLA & RST & PT & PF & _). (* mmap-port 1.4: the appended wrap range *)
  assert (EC : blk_cond X flush = negb (ds_lookahead X =? 0) || (negb (flush =? Z_NO_FLUSH) && negb (ds_status X =? FINISH_STATE)))
    by (unfold blk_cond; rewrite A0; reflexivity).
  apply (defl_blk98g4G L WS HS LB flush inp rest0 lo r F fc me CTX HTFB Q X HFL A0 RLA RST).
  - intros C. apply (asmG_run X BP). rewrite EC. exact C.
  - intros C F0. destruct (PF ltac:(rewrite EC; exact C)) as (_ & _ & E0 & _). exact (EXIT _ _ (E0 ltac:(lia))).
  - intros C FN. apply asmG_fin. apply PF. rewrite EC. exact C.
Qed.

Lemma asmG_blk90 : forall X, blocks_pathGU WS HS LB inp flush R X -> DKG3 L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Ubsan.s_deflate + 0xe2c)%Z) X.
Proof.
  intros X BP. pose proof BP as (OL & RAI & _).
  assert (KRUN : cs_avail_in (ds_strm X) <> 0 -> DKSG3 L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Ubsan.s_deflate + 0xe44)%Z) X).
  { intros AN. apply (asmG_run X BP). unfold blk_cond.
    replace (cs_avail_in (ds_strm X) =? 0) with false by (symmetry; apply Z.eqb_neq; exact AN). reflexivity. }
  assert (K98 : cs_avail_in (ds_strm X) = 0 -> DKSG3 L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Ubsan.s_deflate + 0xe3c)%Z) X) by (intros A0; exact (asmG_blk98 X BP A0)).
  clear BP. unfold DKG3. intros until m'. intros DI.
  pose proof DI as DI0. destruct DI as (DR & _). destruct DR as [ZS _]. open_zs ZS.
  unfold deflR3. zs. zstep. zs. zstep. if_cases KAI; zify_cond KAI; rewrite ?unsigned_lit in KAI by lia.
  - unfold DKSG3, deflR3 in KRUN. eapply (KRUN ltac:(lia)). exact DI0.
  - unfold DKSG3, deflR3 in K98. eapply (K98 ltac:(lia)). exact DI0.
Qed.

Lemma asmG_body : forall X, body_pathGU WS HS LB inp flush R X -> DKBG3 L WS HS LB flush rest0 lo r F fc me Q X.
Proof.
  intros X (OL & HST & RAI & EERR & B98 & B90 & RAW & HDR & GZ).
  apply (defl_dispU L WS HS LB flush inp rest0 lo r F fc me CTX Q X HST RAI).
  - intros E42. apply (defl_hdr42G L WS HS LB flush inp rest0 lo r F fc me CTX Q X).
    + (* raw: status 113, then the blocks *)
      intros W0. exact (asmG_blk90 _ (RAW E42 W0)).
    + intros WN. pose proof (HDR E42 WN) as HH. cbv zeta in HH.
      destruct HH as (W1 & (WB & _ & _) & LV & SG & RSS & RP0 & RP6 & LBS & RAD & RAO & FPOK & ST5 & RP5 & OL5 & E5 & B5).
      apply (defl_hdrg4G L WS HS LB flush inp rest0 lo r F fc me CTX HTFB Q X W1 WB LV SG RSS RP0 RP6 LBS RAD RAO FPOK ST5 RP5 (room_of_oleG _ OL5)).
      * intros PN. exact (asmG_lf _ (E5 PN)).
      * intros P0. exact (asmG_blk90 _ (B5 P0)).
  - (* gzip: status 57 writes the header (ZL2D6.DeflGzHdrG) *)
    intros E57. pose proof (GZ E57) as HG. cbv zeta in HG.
    destruct HG as (GZH & LV & SG & RP0 & RP10 & LBS & RAO & FPOK & ST5 & RP5 & OL5 & E5 & B5).
    apply (defl_gzhdrG L WS HS LB flush inp rest0 lo r F fc me CTX HTFB Q X E57 GZH LV SG RP0 RP10 LBS RAO FPOK ST5 RP5 (room_of_oleG _ OL5)).
    + intros PN. exact (asmG_lf _ (E5 PN)).
    + intros P0. exact (asmG_blk90 _ (B5 P0)).
  - intros E113. exact (asmG_blk90 _ (B90 E113)).
  - intros E666 A0. exact (asmG_blk98 _ (B98 E666 A0) A0).
  - intros E666 AN. exact (EXIT _ _ (EERR E666 AN)).
Qed.

Lemma asmG_top : forall (d : deflate_state) (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
  defl_pathGU WS HS LB inp flush R d -> DREPG me L d -> dszG d WS HS LB -> dout me L rest0 (ds_strm d) ->
  stk usegs me lo (bv_unsigned (r_sp r)) -> mem_inv usegs me ->
  evt usegs Q (MS (mkR (r_ra r) (r_sp r) (r_gp r) (r_tp r) t0 t1 t2 (r_s0 r) (r_s1 r) (wz (dl_S L)) (wz flush) a2 a3 a4 a5 a6 a7
                       (r_s2 r) (r_s3 r) (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) t3 t4 t5 t6)
                  F (wz Z_DEFLATE_PC) fc None me (seg_rom usegs)).
Proof using L WS HS LB flush inp rest0 lo r F fc me CTX HSTO HFAST HSLOW HTFB HHUFF HRLE HTAL HFL R Q EXIT ROOMR.
  intros until t6. intros PATH DR SZ DOUT STK MI. cbv zeta in PATH. destruct PATH as (OL & HST & RAI & RNI & PERR & POK).
  apply (defl_entryg3G L WS HS LB inp rest0 lo r F fc me CTX Q d flush t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 DR SZ DOUT (room_of_oleG _ OL) STK MI HST ltac:(lia) RAI RNI).
  - intros C. exact (EXIT _ _ (PERR C)).
  - intros NE. destruct (POK NE) as (RAO & RLF & RP & LBS & EBUF & PGO).
    intros y1 y5 y6 y7 y12 y15 y16 y17 y19 y28 y29 y30 y31 m' DI.
    apply (defl_pendg4G L WS HS LB flush inp rest0 lo r F fc me CTX HTFB Q d y1 y5 y6 y7 y12 y15 y16 y17 y19 y28 y29 y30 y31 m' DI HFL RAO RAI RLF RP ltac:(lia)).
    + intros AN PN. exact (proj1 (proj1 (PGO AN) PN)).
    + intros AN PN. exact (proj1 (proj2 (proj1 (PGO AN) PN))).
    + intros AN PN. exact (room_of_oleG _ (proj1 (proj2 (proj2 (proj1 (PGO AN) PN))))).
    + intros A0. exact (EXIT _ _ (EBUF A0)).
    + intros AN PN A2. exact (asmG_lf _ (proj1 (proj2 (proj2 (proj2 (proj1 (PGO AN) PN)))) A2)).
    + intros AN PN A2. exact (asmG_body _ (proj2 (proj2 (proj2 (proj2 (proj1 (PGO AN) PN)))) A2)).
    + intros AN P0 RK. exact (EXIT _ _ (proj1 (proj2 (PGO AN) P0) RK)).
    + intros AN P0 NRK. exact (asmG_body _ (proj2 (proj2 (PGO AN) P0) NRK)).
Qed.
End ASMG.

Section DEFLG.
Hypothesis HSTO :
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5H.U.Z_defl_ifaceGw.deflate_stored_stmtG.
Hypothesis HFAST :
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5H.U.Z_defl_ifaceGw.deflate_fast_stmtgG.
Hypothesis HSLOW :
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5H.U.Z_defl_ifaceGw.deflate_slow_stmtgG.
Hypothesis HTFB : tr_flush_bits_stmtG.
Hypothesis HHUFF : deflate_huff_stmtgG.
Hypothesis HRLE : deflate_rle_stmtgG.
Hypothesis HTAL : tr_align_stmtG.

Theorem deflate_in_specG : deflate_in_stmtG.
Proof using All.
  unfold deflate_in_stmtG. intros until m. intros DR SZ DIN DOUT MI RL STK LO SP16 BEL IO HFL PATH ROOM -> ->.
  set (r := mkSR ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
  pose proof (stg_lay _ _ _ _ (proj2 DR)) as LAY.
  pose proof SZ as (SZw & SZh & SZl). rewrite SZw, SZh, SZl in LAY.
  assert (CTX : defl_ctxG L WS HS LB inp rest0 lo r m).
  { constructor; [exact LO| exact SP16| exact LAY| exact BEL| exact IO| exact RL| exact DIN]. }
  revert PATH ROOM. generalize (deflate_core d flush). intros R PATH ROOM.
  assert (EXIT : forall X rc, R = (X, rc) ->
            DKEG3 L WS HS LB rest0 lo r F fc m (deflate_in_postG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L WS HS LB (fst R) (snd R) inp rest0 lo m) (wz rc) X).
  { intros X rc ER. subst R. cbn [fst snd]. unfold DKEG3.
    intros y1 y5 y6 y7 y8 y9 y10 y11 y13 y14 y15 y16 y17 y18 y19 y28 y29 y30 y31 m' DI.
    eapply evt_mono; [exact (defl_epiG3 L WS HS LB inp rest0 lo r F fc m CTX X (wz rc) y1 y5 y6 y7 y8 y9 y10 y11 y13 y14 y15 y16 y17 y18 y19 y28 y29 y30 y31 m' DI)|].
    intros ms' P. unfold deflate_in_postG. rewrite Z_to_bv_mod64. exact P. }
  unfold Z_BLOCK in HFL.
  exact (asmG_top L WS HS LB flush inp rest0 lo r F fc m CTX HSTO HFAST HSLOW HTFB HHUFF HRLE HTAL HFL R _ EXIT ROOM d t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 PATH DR SZ DOUT STK MI).
Qed.
End DEFLG.
