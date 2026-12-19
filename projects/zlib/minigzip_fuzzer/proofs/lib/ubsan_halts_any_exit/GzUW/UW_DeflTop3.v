
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)
(* reloc_lits: moved to the unpatched link (take-Pgziou14) *)
(** * GzUW.UW_DeflTop3 — deflate() at any wrap on the patched UBSan link (zlib, raw and gzip streams) (U-B2 row 13,
    learnings-courier, 2026-10-22)

    The U twin of GzW.DeflTop3.  U/Zg_defl2's [deflate_in_specg2] composes deflate()'s machine arms under
    U/Zg_defl_path2's [defl_pathg2], which keeps the stream off wrap 2.  This file restates the path at any wrap
    ([defl_pathg3]) and composes the same arms with three more:
    - the entry and the status dispatch also take GZIP_STATE (57) ([GzUW.UW_DeflDisp3]);
    - status 57 writes the gzip header ([GzUW.UW_GzHdr.defl_gzhdrU], t1-uncompress; [gzhdr_st] is
      [GzUW.UW_GzHdrModel]'s);
    - at Z_FINISH the trailer at wrap 2 is the gzip one ([fin_path3], [GzUW.UW_GzTrl.defl_fing3]).
    The block arms (stored, fast, slow, and fill_window under them) run at any wrap since the wrap-2 edits of the U-B2
    donors (as plain patches 400-480).  The plain file's closure [deflate_in_g3] (with the closed arms of
    U/Zg_defl_closed and Zg_defl_closed2) waits for rows 7-8: those files import U/Zg_fast_fill and Zg_slow_fill,
    which break on the new fill_window statement until their donors come.

    Differences from the plain file: usegs and the U addresses (fin 0x20898, run 0x206f4, avail_in == 0 test 0x206ec,
    blocks 0x206dc); U's own path conditions (fbs_ok / fast_fe and sbs_ok / slow_fe under the fast and slow safety
    facts, and U's next_in bound [0 <= next_in <= length inp]); s3 free in deflR. *)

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
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzUW Require Import UCrc_kit UCrc_top UW_GzHdrModel UW_GzHdr UW_DeflDisp3 UW_GzTrl UW_DA_BdTail.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import Usegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section PathDefs3.
  Variables (inp : list Z) (flush : Z) (R : deflate_state * Z).

  (** U/Z_defl_path's [fin_path] at any wrap: at wrap 2 the trailer is the gzip one ([put_gztrl]) *)
  Definition fin_path3 (X : deflate_state) : Prop :=
    ole R X /\ - 2 <= ds_wrap X <= 2
    /\ (flush <> 4 -> R = (X, 0))
    /\ (flush = 4 -> ds_wrap X <= 0 -> R = (X, 1))
    /\ (flush = 4 -> 0 < ds_wrap X -> ds_wrap X <> 2 ->
        let s2 := flush_pending (put_adler X) in
        0 <= ds_pending X /\ ds_pending X + 4 <= 65536 /\ 0 <= cs_adler (ds_strm X) < 2^64 /\ ds_lit_bufsize X = 16384
        /\ 0 <= cs_avail_out (ds_strm X) < 2^31 /\ fp_ok (put_adler X)
        /\ ds_wrap s2 = ds_wrap X /\ 0 <= ds_pending s2 < 2^64 /\ ole R s2
        /\ (ds_pending s2 = 0 -> R = (set_wrap s2 (- ds_wrap s2), 1))
        /\ (ds_pending s2 <> 0 -> R = (set_wrap s2 (- ds_wrap s2), 0)))
    /\ (flush = 4 -> ds_wrap X = 2 ->
        let s2 := flush_pending (put_gztrl X) in
        0 <= ds_pending X /\ ds_pending X + 8 <= 65536 /\ 0 <= cs_adler (ds_strm X) < 2^64
        /\ 0 <= cs_total_in (ds_strm X) < 2^64 /\ ds_lit_bufsize X = 16384
        /\ 0 <= cs_avail_out (ds_strm X) < 2^31 /\ fp_ok (put_gztrl X)
        /\ ds_wrap s2 = 2 /\ 0 <= ds_pending s2 < 2^64 /\ ole R s2
        /\ (ds_pending s2 = 0 -> R = (set_wrap s2 (- ds_wrap s2), 1))
        /\ (ds_pending s2 <> 0 -> R = (set_wrap s2 (- ds_wrap s2), 0))).

  (** U/Zg_defl_path2's [blocks_pathg2] without [ds_wrap X <> 2], finishing through [fin_path3] *)
  Definition blocks_pathg3 (X : deflate_state) : Prop :=
    ole R X /\ 0 <= cs_avail_in (ds_strm X) < 2^31 /\ 0 <= ds_lookahead X < 2^31 /\ 0 <= ds_status X < 1000
    /\ ds_wrap X <> 0 /\ - 2 <= ds_wrap X <= 2  (* 1.4: the block functions' finish tests read wrap *)
    /\ (blk_cond X flush = true ->
        let X1 := fst (dblk2 X flush) in
        0 <= ds_level X <= 9 /\ 0 <= ds_strategy X <= 1 /\ din_tieg inp X
        /\ ds_w_size X = 32768 /\ ds_hash_size X = 32768 /\ ds_lit_bufsize X = 16384
        /\ 0 <= cs_avail_out (ds_strm X) < 2^31
        /\ (ds_level X = 0 -> st_entry X /\ ds_pending_buf_size X = 65536)
        /\ (1 <= ds_level X <= 3 -> fast_safe X flush /\ fbs_ok (lz_fuel X) X flush /\ fast_fe X flush)
        /\ (4 <= ds_level X -> slow_safe X flush /\ Z_defl_iface.sbs_ok (lz_fuel X) X flush /\ slow_fe X flush)
        /\ ole R X1 /\ 0 <= cs_avail_out (ds_strm X1) < 2^31
        /\ (snd (dblk2 X flush) = need_more -> cs_avail_out (ds_strm X1) = 0 -> R = (set_last_flush X1 (-1), 0))
        /\ (snd (dblk2 X flush) = need_more -> cs_avail_out (ds_strm X1) <> 0 -> R = (X1, 0))
        /\ (snd (dblk2 X flush) = finish_started -> cs_avail_out (ds_strm X1) = 0 -> R = (set_last_flush (set_status X1 FINISH_STATE) (-1), 0))
        /\ (snd (dblk2 X flush) = finish_started -> cs_avail_out (ds_strm X1) <> 0 -> R = (set_status X1 FINISH_STATE, 0))
        /\ (snd (dblk2 X flush) = finish_done -> fin_path3 (set_status X1 FINISH_STATE))
        /\ (snd (dblk2 X flush) = block_done ->
            flush = 5 /\ fp_ok X1 /\ ds_lit_bufsize X1 = 16384 /\ ole R (flush_pending X1)
            /\ 0 <= cs_avail_out (ds_strm (flush_pending X1)) < 2^31
            /\ (cs_avail_out (ds_strm (flush_pending X1)) = 0 -> R = (set_last_flush (flush_pending X1) (-1), 0))
            /\ (cs_avail_out (ds_strm (flush_pending X1)) <> 0 -> fin_path3 (flush_pending X1))))
    /\ (blk_cond X flush = false -> fin_path3 X).

  (** U/Zg_defl_path2's [body_pathg2] with GZIP_STATE: status 57 writes the gzip header ([gzhdr_st]) *)
  Definition body_pathg3 (X : deflate_state) : Prop :=
    ole R X /\ (ds_status X = 42 \/ ds_status X = 57 \/ ds_status X = 113 \/ ds_status X = 666)
    /\ 0 <= cs_avail_in (ds_strm X) < 2^31
    /\ (ds_status X = 666 -> cs_avail_in (ds_strm X) <> 0 -> R = (fst (err_return X Z_BUF_ERROR), -5))
    /\ (ds_status X = 666 -> cs_avail_in (ds_strm X) = 0 -> blocks_pathg3 X)
    /\ (ds_status X = 113 -> blocks_pathg3 X)
    /\ (ds_status X = 42 ->
        let X5 := flush_pending (zhdr_st X) in
        ds_wrap X = 1 /\ ds_w_bits X = 15 /\ 0 <= ds_level X <= 9 /\ 0 <= ds_strategy X <= 1 /\ 0 <= ds_strstart X < 2^31
        /\ 0 <= ds_pending X /\ ds_pending X + 6 <= 65536 /\ ds_lit_bufsize X = 16384 /\ 0 <= cs_adler (ds_strm X) < 2^64
        /\ 0 <= cs_avail_out (ds_strm X) < 2^31 /\ fp_ok (zhdr_st X) /\ ds_status X5 = 113 /\ 0 <= ds_pending X5 < 2^64 /\ ole R X5
        /\ (ds_pending X5 <> 0 -> R = (set_last_flush X5 (-1), 0))
        /\ (ds_pending X5 = 0 -> blocks_pathg3 X5))
    /\ (ds_status X = 57 ->
        let X5 := flush_pending (gzhdr_st X) in
        ds_gzhead X = 0 /\ 0 <= ds_level X <= 9 /\ 0 <= ds_strategy X <= 4
        /\ 0 <= ds_pending X /\ ds_pending X + 10 <= 65536 /\ ds_lit_bufsize X = 16384
        /\ 0 <= cs_avail_out (ds_strm X) < 2^31 /\ fp_ok (gzhdr_st X) /\ ds_status X5 = 113 /\ 0 <= ds_pending X5 < 2^64 /\ ole R X5
        /\ (ds_pending X5 <> 0 -> R = (set_last_flush X5 (-1), 0))
        /\ (ds_pending X5 = 0 -> blocks_pathg3 X5)).

  (** U/Zg_defl_path2's [defl_pathg2] with status 57 admitted and [body_pathg3] *)
  Definition defl_pathg3 (d : deflate_state) : Prop :=
    let s1 := set_last_flush d flush in
    ole R d /\ (ds_status d = 42 \/ ds_status d = 57 \/ ds_status d = 113 \/ ds_status d = 666)
    /\ 0 <= cs_avail_in (ds_strm d) < 2^31
    /\ (0 <= cs_next_in (ds_strm d) /\ cs_next_in (ds_strm d) + cs_avail_in (ds_strm d) <= Z.of_nat (length inp))
    /\ (ds_status d = 666 /\ flush <> 4 -> R = (fst (err_return d Z_STREAM_ERROR), -2))
    /\ (~ (ds_status d = 666 /\ flush <> 4) ->
        0 <= cs_avail_out (ds_strm d) < 2^31 /\ - 2 <= ds_last_flush d <= 5 /\ 0 <= ds_pending d <= 65536 /\ ds_lit_bufsize d = 16384
        /\ (cs_avail_out (ds_strm d) = 0 -> R = (fst (err_return d Z_BUF_ERROR), -5))
        /\ (cs_avail_out (ds_strm d) <> 0 ->
            (ds_pending d <> 0 ->
             let s2 := flush_pending s1 in
             fp_ok s1 /\ 0 <= ds_status s2 < 1000 /\ ole R s2
             /\ (cs_avail_out (ds_strm s2) = 0 -> R = (set_last_flush s2 (-1), 0))
             /\ (cs_avail_out (ds_strm s2) <> 0 -> body_pathg3 s2))
            /\ (ds_pending d = 0 ->
                (rank_err d flush -> R = (fst (err_return s1 Z_BUF_ERROR), -5))
                /\ (~ rank_err d flush -> body_pathg3 s1)))).
End PathDefs3.

(** U/Zg_defl_iface2's [deflate_in_stmtg2] under [defl_pathg3] *)
Definition deflate_in_stmtg3 : Prop :=
  forall (L : dlay) (d : deflate_state) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
  DREP m L d -> din m L inp -> dout m L rest0 (ds_strm d) -> mem_inv usegs m -> relro_clean m ->
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - Z_DEFLATE_IN_STACK -> bv_unsigned sp mod 16 = 0 ->
  dlay_below L lo (bv_unsigned sp) -> dio_sep L (zlength inp) (Z.of_nat (length rest0)) lo ->
  (flush = Z_NO_FLUSH \/ flush = Z_FINISH \/ flush = Z_BLOCK) ->
  defl_pathg3 inp flush (deflate_core d flush) d ->
  (length (cs_out_rev (ds_strm (fst (deflate_core d flush)))) <= length rest0)%nat ->
  a0 = wz (dl_S L) -> a1 = wz flush ->
  evt usegs (deflate_in_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L (fst (deflate_core d flush)) (snd (deflate_core d flush)) inp rest0 lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_DEFLATE_PC) fc None m (seg_rom usegs)).

Section ASMG3.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : defl_ctx L inp rest0 lo r me.
Hypothesis HSTO : deflate_stored_stmt.
Hypothesis HFAST : deflate_fast_stmtg.
Hypothesis HSLOW : deflate_slow_stmtg.
Hypothesis HTFB : tr_flush_bits_stmt.
Hypothesis HFL : flush = 0 \/ flush = 4 \/ flush = 5.

Variables (R : deflate_state * Z) (Q : machine_state -> Prop).
Hypothesis EXIT : forall X rc, R = (X, rc) -> DKE3 L rest0 lo r F fc me Q (wz rc) X.
Hypothesis ROOMR : (length (cs_out_rev (ds_strm (fst R))) <= length rest0)%nat.

Lemma room3 : forall X, ole R X -> Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat.
Proof using ROOMR. intros X [OL _]. apply box. lia. Qed.

Lemma exit3 : forall X rc, R = (X, rc) -> DKE L rest0 lo r F fc me Q (wz rc) X.
Proof using EXIT. intros X rc ER. exact (DKE_of3 _ _ _ _ _ _ _ _ _ _ (EXIT _ _ ER)). Qed.

Lemma asmg3_lf : forall w3 X, R = (set_last_flush X (-1), 0) -> DKL3 L flush rest0 lo r F fc me w3 Q X.
Proof using EXIT CTX inp. intros w3 X ER. apply (defl_lf_w L flush inp rest0 lo r F fc me w3 CTX). exact (EXIT _ _ ER). Qed.

Lemma asmg3_fin : forall w3 X, fin_path3 flush R X -> DKS3 L flush rest0 lo r F fc me w3 Q (symaddr (Symbols.Ubsan.s_deflate + 0xfec)%Z) X.
Proof using ROOMR EXIT HFL HTFB CTX inp.
  intros w3 X (OL & RW & E0 & E1 & TR1 & TR2).
  apply (defl_fing3_w L flush inp rest0 lo r F fc me w3 CTX HTFB Q X HFL RW).
  - intros F4 WP W2. destruct (TR1 F4 WP W2) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & _).
    split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [exact A4|]. split; [exact A5|]. split; [exact A6|].
    split; [exact A7|]. split; [exact A8|]. exact (room3 _ A9).
  - intros F4 W2. destruct (TR2 F4 W2) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & _).
    split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [exact A4|]. split; [exact A5|]. split; [exact A6|].
    split; [exact A7|]. split; [exact A8|]. split; [exact A9|]. exact (room3 _ A10).
  - intros F4. exact (EXIT _ _ (E0 F4)).
  - intros F4 WN. exact (EXIT _ _ (E1 F4 WN)).
  - intros F4 WP W2 P0. destruct (TR1 F4 WP W2) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & T1 & _). exact (EXIT _ _ (T1 P0)).
  - intros F4 WP W2 PN. destruct (TR1 F4 WP W2) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & T0). exact (EXIT _ _ (T0 PN)).
  - intros F4 W2 P0. destruct (TR2 F4 W2) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & T1 & _). exact (EXIT _ _ (T1 P0)).
  - intros F4 W2 PN. destruct (TR2 F4 W2) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & T0). exact (EXIT _ _ (T0 PN)).
Qed.

Lemma asmg3_run : forall w3 X, blocks_pathg3 inp flush R X -> blk_cond X flush = true -> DKS3 L flush rest0 lo r F fc me w3 Q (symaddr (Symbols.Ubsan.s_deflate + 0xe44)%Z) X.
Proof using ROOMR EXIT HFL HTFB HSLOW HFAST HSTO CTX.
  intros w3 X (OL & RAI & RLA & RST & WR0 & WR2 & PT & _) HC.
  destruct (PT HC) as (LV & SG & TIE & WS & HS & LBS & RAO & SE & SAFEF & SAFES & OL1 & RAO2 & ENM0 & ENM1 & EFS0 & EFS1 & KF & KBD).
  apply (defl_rung2_w L flush inp rest0 lo r F fc me w3 CTX HTFB HSTO HFAST HSLOW Q X HFL LV SG TIE WS HS LBS WR0 WR2 (proj2 RAI) RAO SE SAFEF SAFES
           (room3 _ OL1) RAO2).
  - intros Hb A0. exact (asmg3_lf w3 _ (ENM0 Hb A0)).
  - intros Hb AN. exact (EXIT _ _ (ENM1 Hb AN)).
  - intros Hb A0. exact (asmg3_lf w3 _ (EFS0 Hb A0)).
  - intros Hb AN. exact (EXIT _ _ (EFS1 Hb AN)).
  - intros Hb. exact (asmg3_fin w3 _ (KF Hb)).
  - intros Hb. destruct (KBD Hb) as (F5 & FP & LB1 & OLF & RAOF & E0 & E1).
    split; [exact F5|]. split; [exact FP|]. split; [exact LB1|]. split; [exact (room3 _ OLF)|]. split; [exact RAOF|].
    split; [intros A0; exact (EXIT _ _ (E0 A0))| intros AN; exact (asmg3_fin w3 _ (E1 AN))].
Qed.

Lemma asmg3_blk98 : forall w3 X, blocks_pathg3 inp flush R X -> cs_avail_in (ds_strm X) = 0 -> DKS3 L flush rest0 lo r F fc me w3 Q (symaddr (Symbols.Ubsan.s_deflate + 0xe3c)%Z) X.
Proof using ROOMR EXIT HFL HTFB HSLOW HFAST HSTO CTX.
  intros w3 X BP A0. pose proof BP as (OL & RAI & RLA & RST & _ & _ & PT & PF).
  assert (EC : blk_cond X flush = negb (ds_lookahead X =? 0) || (negb (flush =? Z_NO_FLUSH) && negb (ds_status X =? FINISH_STATE)))
    by (unfold blk_cond; rewrite A0; reflexivity).
  apply (defl_blk98g_w L flush rest0 lo r F fc me w3 Q X HFL A0 RLA RST).
  - intros C. apply (asmg3_run w3 X BP). rewrite EC. exact C.
  - intros C F0. destruct (PF ltac:(rewrite EC; exact C)) as (_ & _ & E0 & _). exact (EXIT _ _ (E0 ltac:(lia))).
  - intros C FN. apply asmg3_fin. apply PF. rewrite EC. exact C.
Qed.

Lemma asmg3_blk90 : forall w3 X, blocks_pathg3 inp flush R X -> DK3 L flush rest0 lo r F fc me w3 Q (symaddr (Symbols.Ubsan.s_deflate + 0xe2c)%Z) X.
Proof using ROOMR EXIT HFL HTFB HSLOW HFAST HSTO CTX.
  intros w3 X BP. pose proof BP as (OL & RAI & _).
  apply (defl_blk90g_w L flush rest0 lo r F fc me w3 Q X RAI).
  - intros AN. apply (asmg3_run w3 X BP). unfold blk_cond.
    replace (cs_avail_in (ds_strm X) =? 0) with false by (symmetry; apply Z.eqb_neq; exact AN). reflexivity.
  - intros A0. exact (asmg3_blk98 w3 X BP A0).
Qed.

Lemma asmg3_body : forall X, body_pathg3 inp flush R X -> DKB L flush rest0 lo r F fc me Q X.
Proof using ROOMR EXIT HFL HTFB HSLOW HFAST HSTO CTX.
  intros X (OL & HST & RAI & EERR & B98 & B90 & HDR & GZH).
  apply (defl_dispg3 L inp rest0 lo r F fc me CTX flush Q X HST RAI).
  - intros E42. pose proof (HDR E42) as HH. cbv zeta in HH.
    destruct HH as (W1 & WB & LV & SG & RSS & RP0 & RP6 & LBS & RAD & RAO & FPOK & ST5 & RP5 & OL5 & E5 & B5).
    apply (defl_hdrg L flush inp rest0 lo r F fc me CTX HTFB Q X W1 WB LV SG RSS RP0 RP6 LBS RAD RAO FPOK ST5 RP5 (room3 _ OL5)).
    + intros PN. exact (asmg3_lf (r_s3 r) _ (E5 PN)).
    + intros P0. exact (asmg3_blk90 (r_s3 r) _ (B5 P0)).
  - intros E57. pose proof (GZH E57) as HG. cbv zeta in HG.
    destruct HG as (GZ0 & LV & SG & RP0 & RP10 & LBS & RAO & FPOK & ST5 & RP5 & OL5 & E5 & B5).
    apply (defl_gzhdrU L flush inp rest0 lo r F fc me CTX HTFB crc32_null_specU Q X E57 GZ0 LV SG RP0 RP10 LBS RAO FPOK ST5 RP5 (room3 _ OL5)).
    + intros PN. exact (asmg3_lf (wz (dl_S L)) _ (E5 PN)).
    + intros P0. exact (asmg3_blk90 (wz (dl_S L)) _ (B5 P0)).
  - intros E113. exact (asmg3_blk90 (r_s3 r) _ (B90 E113)).
  - intros E666 A0. exact (asmg3_blk98 (r_s3 r) _ (B98 E666 A0) A0).
  - intros E666 AN. exact (exit3 _ _ (EERR E666 AN)).
Qed.

Lemma asmg3_top : forall (d : deflate_state) (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
  defl_pathg3 inp flush R d -> DREP me L d -> dout me L rest0 (ds_strm d) -> stk usegs me lo (bv_unsigned (r_sp r)) -> mem_inv usegs me ->
  evt usegs Q (MS (mkR (r_ra r) (r_sp r) (r_gp r) (r_tp r) t0 t1 t2 (r_s0 r) (r_s1 r) (wz (dl_S L)) (wz flush) a2 a3 a4 a5 a6 a7
                       (r_s2 r) (r_s3 r) (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) t3 t4 t5 t6)
                  F (wz Z_DEFLATE_PC) fc None me (seg_rom usegs)).
Proof using ROOMR EXIT HFL HTFB HSLOW HFAST HSTO CTX.
  intros until t6. intros PATH DR DOUT STK MI. cbv zeta in PATH. destruct PATH as (OL & HST & RAI & RNI & PERR & POK).
  apply (defl_entryg3 L inp rest0 lo r F fc me CTX Q d flush t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 DR DOUT (room3 _ OL)
           STK MI HST ltac:(lia) RAI RNI).
  - intros C. exact (exit3 _ _ (PERR C)).
  - intros NE. destruct (POK NE) as (RAO & RLF & RP & LBS & EBUF & PGO).
    assert (RST : 0 <= ds_status d < 1000) by lia.
    intros y1 y5 y6 y7 y12 y15 y16 y17 y28 y29 y30 y31 m' DI.
    apply (defl_pendg L flush inp rest0 lo r F fc me CTX HTFB Q d y1 y5 y6 y7 y12 y15 y16 y17 y28 y29 y30 y31 m' DI HFL RAO RAI RLF RP LBS RST).
    + intros AN PN. exact (proj1 (proj1 (PGO AN) PN)).
    + intros AN PN. exact (proj1 (proj2 (proj1 (PGO AN) PN))).
    + intros AN PN. exact (room3 _ (proj1 (proj2 (proj2 (proj1 (PGO AN) PN))))).
    + intros A0. exact (exit3 _ _ (EBUF A0)).
    + intros AN PN A2. exact (asmg3_lf (r_s3 r) _ (proj1 (proj2 (proj2 (proj2 (proj1 (PGO AN) PN)))) A2)).
    + intros AN PN A2. exact (asmg3_body _ (proj2 (proj2 (proj2 (proj2 (proj1 (PGO AN) PN)))) A2)).
    + intros AN P0 RK. exact (exit3 _ _ (proj1 (proj2 (PGO AN) P0) RK)).
    + intros AN P0 NRK. exact (asmg3_body _ (proj2 (proj2 (PGO AN) P0) NRK)).
Qed.
End ASMG3.

Section DEFLG3.
Hypothesis HSTO : deflate_stored_stmt.
Hypothesis HFAST : deflate_fast_stmtg.
Hypothesis HSLOW : deflate_slow_stmtg.
Hypothesis HTFB : tr_flush_bits_stmt.

Theorem deflate_in_specg3 : deflate_in_stmtg3.
Proof using HTFB HSLOW HFAST HSTO.
  unfold deflate_in_stmtg3. intros until m. intros DR DIN DOUT MI RL STK LO SP16 BEL IO HFL PATH ROOM -> ->.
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
  unfold Z_NO_FLUSH, Z_FINISH, Z_BLOCK in HFL.
  exact (asmg3_top L flush inp rest0 lo r F fc m CTX HSTO HFAST HSLOW HTFB HFL R _ EXIT ROOM d t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 PATH DR DOUT STK MI).
Qed.
End DEFLG3.
