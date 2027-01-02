(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5V.U.Dp6_runG - the U twin (UBSan round-trip image RtImageU) of plain live                  (md5 of record in the unit table),
(* reloc_lits: moved to the unpatched link (v14-ubsan-dry) *)
    drafted by                           r2            (          s3   , step 2): imports to the U kits; the
    deflate() register file is the s3-free [deflR3] (W5V/U/Z_defl_kitG3; s2, s5 .. s8 fixed as in W5V);
    image proofs stubbed; addresses and U-only premises by hand from the GzUW donor (w5u/guw1, RT
    addresses).  NEW. *)

(** * ZL2D6.Dp6_runG — geometry unit (mmap-port's template r2) of live ZL2D6.Dp6_run (md5                                 ), drafted by
                       (                       ,           s4); the window / hash / lit_bufsize sizes are
    the section's WS HS LB.  NEW; live Dp6_run unchanged. *)
(* D6 wrap-any carry (                       ,                ) of rtw/ZL2D3/Dp5_run.v md5                                   my carried D3 / D4 modules -> ZL2D6, the patched kit cone -> W5G; wrap premises dropped by hand where marked *)
(** * ZL2D3.Dp5_run: [Dp4_run.defl_rung4] at every flush 0..5 (row D4)

                            (                 from Dp4_run.v): the block-state continuation is the ported
    [DA_Bstate.defl_bstate4] (block_done through [DA_Model.bd_st] at any flush) in place of W5P's defl_bstate (flush 0 /
    4 / 5); the flush premise and the block_done premise change with it, nothing else.  Dp4_run's header follows.

    ZL2D3.Dp4_run: deflate()'s dispatch to its block function on rt292, all five, at         (row D3, the dispatch)

                              W5P's [Zg_defl_blocks2.defl_rung2] (strategy 0..1: stored / fast / slow) with the two
    arms it closed by [exfalso] now walked: strategy 3 (Z_RLE) calls deflate_rle at         ([Rl_stmt]), strategy 2
    (Z_HUFFMAN_ONLY) calls deflate_huff at         ([Hf_stmt]); strategy 4 (Z_FIXED) goes through the configuration
    table like 0 and 1 (its one difference, in _tr_flush_block, is in W5P's walk already).  The arms are live
    GzDA/DA_Run4's [defl_run4] (gzio's image, dispatch at        ), re-walked here at rt292's addresses in W5P's form
    (the block-state continuation [Zg_defl_blocks.defl_bstate] inside, as [defl_rung2] has it). *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Contracts.Stream.ReturnFrame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.InitMem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_slow_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_defl_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_flushpend.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_arms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_adler32.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zg_adler32_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_defl_iface2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_path.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_defl_path.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_defl_blocks.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_defl_blocks2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.Deflate ubsan_halts.Z.SendModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.RefDeflFast6
  ubsan_halts.Z.RefDeflSlow6 ubsan_halts.Z.RefDeflSafeS ubsan_halts.Z.DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzDA.DA_Model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D3.Dp4_path. (* D6: D3's, unchanged
  (no kit cone, no wrap use) *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.U_fe_models.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_defl_kitG3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_defl_armsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_flushpendG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5H.U.Z_defl_ifaceGw.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Zg_defl_blocksG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Zg_defl_blocks2G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Hf_stmtG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Rl_stmtG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Fl_stmtG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D6.Dp6_pathG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.DA_BstateG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkMem.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section BLOCKSG5.
Variables (L : dlay) (WS HS LB : Z) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : defl_ctxG L WS HS LB inp rest0 lo r me.
Hypothesis HTFB : tr_flush_bits_stmtG.
Hypothesis HSTO : deflate_stored_stmtG.
Hypothesis HFAST : deflate_fast_stmtgG.
Hypothesis HSLOW : deflate_slow_stmtgG.
Hypothesis HHUFF : deflate_huff_stmtgG.
Hypothesis HRLE : deflate_rle_stmtgG.
Hypothesis HTAL : tr_align_stmtG.

Lemma defl_rung5G : forall (Q : machine_state -> Prop) (X : deflate_state),
  0 <= flush <= 5 -> 0 <= ds_level X <= 9 -> 0 <= ds_strategy X <= 4 ->
  din_tie inp X -> ds_w_size X = WS -> ds_hash_size X = HS -> ds_lit_bufsize X = LB -> (* D6: wrap any *)
  - 2 <= ds_wrap X <= 2 -> (* mmap-port           , 1.4 MODEL (as plain ZL2D6/Dp6_runG): the block functions' finish arms read wrap; all four G statements take the range right after the flush range (      's            , my Hf_stmtG / Rl_stmtG) *)
  cs_avail_in (ds_strm X) < 2^31 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (ds_level X = 0 -> st_entry X /\ ds_pending_buf_size X = 4 * LB) ->
  (* U only (GzUW UW_DA_Run4.defl_run4's): each block function's path facts beside its safety *)
  (1 <= ds_level X -> ds_strategy X = Z_HUFFMAN_ONLY -> huff_safe X flush /\ hbs_ok (lz_fuel X) X flush /\ huff_fe X flush) ->
  (1 <= ds_level X -> ds_strategy X = Z_RLE -> rle_safe X flush /\ rbs_ok (lz_fuel X) X flush /\ rle_fe X flush) ->
  (1 <= ds_level X <= 3 -> ds_strategy X <> Z_HUFFMAN_ONLY -> ds_strategy X <> Z_RLE ->
     fast_safe X flush /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5U.U.Zg_fast_fe.fbs_ok
       (lz_fuel X) X flush
     /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5U.U.Zg_fast_fe.fast_fe X flush) ->
  (4 <= ds_level X -> ds_strategy X <> Z_HUFFMAN_ONLY -> ds_strategy X <> Z_RLE ->
     slow_safe X flush /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Z_defl_iface.sbs_ok
       (lz_fuel X) X flush
     /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Z_defl_iface.slow_fe X flush) ->
  Box (length (cs_out_rev (ds_strm (fst (run_compress_func X flush)))) <= length rest0)%nat ->
  0 <= cs_avail_out (ds_strm (fst (run_compress_func X flush))) < 2^31 ->
  (snd (run_compress_func X flush) = need_more -> cs_avail_out (ds_strm (fst (run_compress_func X flush))) = 0 ->
     DKLG3 L WS HS LB flush rest0 lo r F fc me Q (fst (run_compress_func X flush))) ->
  (snd (run_compress_func X flush) = need_more -> cs_avail_out (ds_strm (fst (run_compress_func X flush))) <> 0 ->
     DKEG3 L WS HS LB rest0 lo r F fc me Q (wz 0) (fst (run_compress_func X flush))) ->
  (snd (run_compress_func X flush) = finish_started -> cs_avail_out (ds_strm (fst (run_compress_func X flush))) = 0 ->
     DKLG3 L WS HS LB flush rest0 lo r F fc me Q (set_status (fst (run_compress_func X flush)) FINISH_STATE)) ->
  (snd (run_compress_func X flush) = finish_started -> cs_avail_out (ds_strm (fst (run_compress_func X flush))) <> 0 ->
     DKEG3 L WS HS LB rest0 lo r F fc me Q (wz 0) (set_status (fst (run_compress_func X flush)) FINISH_STATE)) ->
  (snd (run_compress_func X flush) = finish_done ->
     DKSG3 L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Ubsan.s_deflate + 0xfec)%Z) (set_status (fst (run_compress_func X flush)) FINISH_STATE)) ->
  (snd (run_compress_func X flush) = block_done ->
     let X2 := bd_st (fst (run_compress_func X flush)) flush in
     bd_okG LB HS (fst (run_compress_func X flush)) flush /\ fp_ok X2 /\ ds_lit_bufsize X2 = LB
     /\ Box (length (cs_out_rev (ds_strm (flush_pending X2))) <= length rest0)%nat
     /\ 0 <= cs_avail_out (ds_strm (flush_pending X2)) < 2^31
     /\ (cs_avail_out (ds_strm (flush_pending X2)) = 0 -> DKEG3 L WS HS LB rest0 lo r F fc me Q (wz 0) (set_last_flush (flush_pending X2) (-1)))
     /\ (cs_avail_out (ds_strm (flush_pending X2)) <> 0 -> DKSG3 L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Ubsan.s_deflate + 0xfec)%Z) (flush_pending X2))) ->
  DKSG3 L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Ubsan.s_deflate + 0xe44)%Z) X.
Proof using All.
  intros Q X HFL LV SG TIE EWS EHS LBS WRNG RAI RAO SE SAFEH SAFER SAFEF SAFES ROOMF RAO2 KNM0 KNM1 KFS0 KFS1 KFD KBD.
  unfold DKSG3. intros until m'. intros DI. pose proof DI as (DR & SZ & DOUT & ROOM & FR & STK & MU & WM & MI). rename m' into m.
  pose proof CTX as CTX'. destruct CTX' as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in LOsp.
  assert (RL : relro_clean m) by (apply (defl_relroG L WS HS LB inp rest0 lo r me CTX); exact MU).
  assert (DINm : din m L inp) by (apply (defl_dinG L WS HS LB inp rest0 lo r me CTX); exact MU).
  pose proof DR as DR0. destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1 GEO]. pose proof SZ as (SZw & SZh & SZl). pose proof (geoG_ranges _ GEO) as (Rgw & Rgh & Rgl).
  open_A GA. lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.
  unfold deflR3. unfold defl_frame in FR. unfold defl_WG in MU.
  assert (RLV : - 2^31 <= ds_level X < 2^31) by lia. assert (RSG : - 2^31 <= ds_strategy X < 2^31) by lia.
  assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -64)) = bv_unsigned (r_sp r) + -64) by (apply unsigned_lit; lia).
  assert (F05 : 0 <= flush <= 5) by lia.

  assert (AFTER : forall (mA : mem) (y1' y5' y6' y7' y11' y12' y13' y14' y15' y16' y17' y19' y28' y29' y30' y31' : word),
    DINVG L WS HS LB rest0 lo r me (fst (run_compress_func X flush)) mA ->
    evt usegs Q (MS (deflR3 L flush r y1' y5' y6' y7' (wz (bs_code (snd (run_compress_func X flush)))) y11' y12' y13' y14' y15' y16' y17' y19' y28' y29' y30' y31')
                    F (wz (symaddr (Symbols.Ubsan.s_deflate + 0xec8)%Z)) fc None mA (seg_rom usegs))).
  { intros. eapply (defl_bstate4G L WS HS LB flush inp rest0 lo r F fc me CTX HTFB HTAL); eassumption. }
  zs. zstep. if_cases KL; zify_cond KL; rewrite ?signed_wz in KL by lia.
  - (* level 0: deflate_stored *)
    destruct (SE ltac:(lia)) as [SEN PBS].
    rewrite (rcf4_stored X flush ltac:(lia)) in *.
    clear GA ZS GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend.
    pose proof (proj2 (stk_split usegs _ _ (bv_unsigned (r_sp r) + -64) _ STK ltac:(lia))) as STKB1. (* mmap-port 1.4: deflate()'s stack ends at sp - 56; the call takes lo .. sp - 64 *)
    zs. zstep. call (HSTO L WS HS LB X flush inp rest0 lo).
    1:{ exact DR0. } 1:{ exact SZ. } 1:{ exact DINm. } 1:{ exact TIE. } 1:{ exact DOUT. } 1:{ exact MI. } 1:{ rewrite ESP. exact (proj1 (stk_split usegs _ _ (bv_unsigned (r_sp r) + -64) _ STK ltac:(lia))). }
    1:{ rewrite ESP. unfold Z_STORED_STACK. lia. } 1:{ rewrite ESP. Z.div_mod_to_equations. lia. } 1:{ rewrite ESP. unfold dlay_belowG. lia. }
    1:{ exact IO. } 1:{ exact SEN. } 1:{ exact F05. } 1:{ exact PBS. }    1:{ exact RAI. } 1:{ exact RAO. } 1:{ exact (unbox _ ROOMF). } 1:{ reflexivity. } 1:{ reflexivity. }
    name_mem mA.
    lazymatch goal with H : stk usegs mA lo _ |- _ => rename H into STKA end. rewrite ESP in STKA.
    lazymatch goal with H : ReturnFrame.block (DREPG mA L) _ None _ |- _ =>
      ReturnFrame.read_block H; destruct H as (DRA & SZA & ? & DOA) end.
    zstep. apply AFTER.
    split; [exact DRA|]. split; [exact SZA|]. split; [exact DOA|]. split; [exact ROOMF|]. split; [exact FR|]. split; [first [exact STKA | exact (stk_merge usegs _ lo (bv_unsigned (r_sp r) + -64) (bv_unsigned (r_sp r) + -56) STKA STKB1 ltac:(lia))]|]. split; [exact MU|]. split; [exact WM| eassumption].
  -
    zs. zs. zstep. if_cases KS3; zify_cond KS3; rewrite ?signed_wz in KS3 by lia.
    + (* strategy 3, Z_RLE: deflate_rle *)
      assert (S3 : ds_strategy X = Z_RLE) by (unfold Z_RLE; lia).
      destruct (SAFER ltac:(lia) S3) as (SAFE3 & RBS & RFE).
      rewrite (rcf4_rle X flush ltac:(lia) S3) in *.
      clear GA ZS GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend.
      pose proof (proj2 (stk_split usegs _ _ (bv_unsigned (r_sp r) + -64) _ STK ltac:(lia))) as STKB2. (* mmap-port 1.4: deflate()'s stack ends at sp - 56; the call takes lo .. sp - 64 *)
      zs. zstep. call (HRLE L WS HS LB X flush inp rest0 lo).
      1:{ exact DR0. } 1:{ exact SZ. } 1:{ exact DINm. } 1:{ exact TIE. } 1:{ exact DOUT. } 1:{ exact MI. } 1:{ exact RL. } 1:{ rewrite ESP. exact (proj1 (stk_split usegs _ _ (bv_unsigned (r_sp r) + -64) _ STK ltac:(lia))). }
      1:{ rewrite ESP. unfold Z_RLE_STACKU, Z_SLOW_STACK. lia. } 1:{ rewrite ESP. Z.div_mod_to_equations. lia. } 1:{ rewrite ESP. unfold dlay_belowG. lia. }
      1:{ exact IO. } 1:{ exact SAFE3. } 1:{ exact F05. } 1:{ exact WRNG. } 1:{ exact RAI. } 1:{ exact RAO. } 1:{ exact RBS. } 1:{ exact RFE. } 1:{ exact (unbox _ ROOMF). } 1:{ reflexivity. } 1:{ reflexivity. }
      name_mem mA.
      lazymatch goal with H : stk usegs mA lo _ |- _ => rename H into STKA end. rewrite ESP in STKA.
      lazymatch goal with H : ReturnFrame.block (DREPG mA L) _ None _ |- _ =>
        ReturnFrame.read_block H; destruct H as (DRA & SZA & ? & DOA) end.
      zstep. apply AFTER.
      split; [exact DRA|]. split; [exact SZA|]. split; [exact DOA|]. split; [exact ROOMF|]. split; [exact FR|]. split; [first [exact STKA | exact (stk_merge usegs _ lo (bv_unsigned (r_sp r) + -64) (bv_unsigned (r_sp r) + -56) STKA STKB2 ltac:(lia))]|]. split; [exact MU|]. split; [exact WM| eassumption].
    + zs. zstep. if_cases KS2; zify_cond KS2; rewrite ?signed_wz in KS2 by lia.
      * (* strategy 0, 1, 4: the configuration table *)
        assert (S2 : ds_strategy X <> Z_HUFFMAN_ONLY) by (unfold Z_HUFFMAN_ONLY; lia).
        assert (S3 : ds_strategy X <> Z_RLE) by (unfold Z_RLE; lia).
        zs. zstep. if_cases KG9; zify_cond KG9; rewrite ?signed_wz, ?unsigned_lit in KG9 by lia; try (exfalso; lia).
        zs. zs. zs. zs.
        rewrite ?(Z.shiftl_mul_pow2 (ds_level X) 4) by lia. change (2^4) with 16.
        zstep. if_cases KGP; zify_cond KGP; rewrite ?signed_wz, ?unsigned_lit in KGP by lia; try (exfalso; lia).
        destruct (Z_le_gt_dec (ds_level X) 3) as [LV3 | LV4].
        --
          destruct (SAFEF ltac:(lia) S2 S3) as (SAFE1 & FBS & FFE).
          rewrite (rcf4_fast X flush ltac:(lia) S2 S3) in *.
          pose proof (cfg_cell_fastG m (ds_level X) RL ltac:(lia)) as CFG. unfold Z_CFG_TABLE, Z_DEFLATE_FAST in CFG.
          replace ((symaddr Symbols.Ubsan.s_configuration_table) + 16 * ds_level X + 8) with ((symaddr Symbols.Ubsan.s_configuration_table) + ds_level X * 16 + 8) in CFG by lia.
          zs. zs. zs. zs.
          clear GA ZS GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend CFG.
          pose proof (proj2 (stk_split usegs _ _ (bv_unsigned (r_sp r) + -64) _ STK ltac:(lia))) as STKB3. (* mmap-port 1.4: deflate()'s stack ends at sp - 56; the call takes lo .. sp - 64 *)
          zstep. call (HFAST L WS HS LB X flush inp rest0 lo).
          1:{ exact DR0. } 1:{ exact SZ. } 1:{ exact DINm. } 1:{ exact TIE. } 1:{ exact DOUT. } 1:{ exact MI. } 1:{ exact RL. } 1:{ rewrite ESP. exact (proj1 (stk_split usegs _ _ (bv_unsigned (r_sp r) + -64) _ STK ltac:(lia))). }
          1:{ rewrite ESP. unfold Z_FAST_STACK. lia. } 1:{ rewrite ESP. Z.div_mod_to_equations. lia. } 1:{ rewrite ESP. unfold dlay_belowG. lia. }
          1:{ exact IO. } 1:{ exact SAFE1. } 1:{ exact F05. } 1:{ exact WRNG. } 1:{ exact RAI. } 1:{ exact RAO. } 1:{ exact (unbox _ ROOMF). } 1:{ exact FBS. } 1:{ exact FFE. } 1:{ reflexivity. } 1:{ reflexivity. }
          name_mem mA.
          lazymatch goal with H : stk usegs mA lo _ |- _ => rename H into STKA end. rewrite ESP in STKA.
          lazymatch goal with H : ReturnFrame.block (DREPG mA L) _ None _ |- _ =>
            ReturnFrame.read_block H; destruct H as (DRA & SZA & ? & DOA) end.
          apply AFTER.
          split; [exact DRA|]. split; [exact SZA|]. split; [exact DOA|]. split; [exact ROOMF|]. split; [exact FR|]. split; [first [exact STKA | exact (stk_merge usegs _ lo (bv_unsigned (r_sp r) + -64) (bv_unsigned (r_sp r) + -56) STKA STKB3 ltac:(lia))]|]. split; [exact MU|]. split; [exact WM| eassumption].
        --
          destruct (SAFES ltac:(lia) S2 S3) as (SAFE4 & SBS & SFE).
          rewrite (rcf4_slow X flush ltac:(lia) S2 S3) in *.
          pose proof (cfg_cell m (ds_level X) RL ltac:(lia)) as CFG. unfold Z_CFG_TABLE, Z_DEFLATE_SLOW in CFG.
          replace ((symaddr Symbols.Ubsan.s_configuration_table) + 16 * ds_level X + 8) with ((symaddr Symbols.Ubsan.s_configuration_table) + ds_level X * 16 + 8) in CFG by lia.
          zs. zs. zs. zs.
          clear GA ZS GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend CFG.
          pose proof (proj2 (stk_split usegs _ _ (bv_unsigned (r_sp r) + -64) _ STK ltac:(lia))) as STKB4. (* mmap-port 1.4: deflate()'s stack ends at sp - 56; the call takes lo .. sp - 64 *)
          zstep. call (HSLOW L WS HS LB X flush inp rest0 lo).
          1:{ exact DR0. } 1:{ exact SZ. } 1:{ exact DINm. } 1:{ exact TIE. } 1:{ exact DOUT. } 1:{ exact MI. } 1:{ exact RL. } 1:{ rewrite ESP. exact (proj1 (stk_split usegs _ _ (bv_unsigned (r_sp r) + -64) _ STK ltac:(lia))). }
          1:{ rewrite ESP. unfold Z_SLOW_STACK. lia. } 1:{ rewrite ESP. Z.div_mod_to_equations. lia. } 1:{ rewrite ESP. unfold dlay_belowG. lia. }
          1:{ exact IO. } 1:{ exact SAFE4. } 1:{ exact F05. } 1:{ exact WRNG. } 1:{ exact RAI. } 1:{ exact RAO. } 1:{ exact (unbox _ ROOMF). } 1:{ exact SBS. } 1:{ exact SFE. } 1:{ reflexivity. } 1:{ reflexivity. }
          name_mem mA.
          lazymatch goal with H : stk usegs mA lo _ |- _ => rename H into STKA end. rewrite ESP in STKA.
          lazymatch goal with H : ReturnFrame.block (DREPG mA L) _ None _ |- _ =>
            ReturnFrame.read_block H; destruct H as (DRA & SZA & ? & DOA) end.
          apply AFTER.
          split; [exact DRA|]. split; [exact SZA|]. split; [exact DOA|]. split; [exact ROOMF|]. split; [exact FR|]. split; [first [exact STKA | exact (stk_merge usegs _ lo (bv_unsigned (r_sp r) + -64) (bv_unsigned (r_sp r) + -56) STKA STKB4 ltac:(lia))]|]. split; [exact MU|]. split; [exact WM| eassumption].
      * (* strategy 2, Z_HUFFMAN_ONLY: deflate_huff *)
        assert (S2 : ds_strategy X = Z_HUFFMAN_ONLY) by (unfold Z_HUFFMAN_ONLY; lia).
        destruct (SAFEH ltac:(lia) S2) as (SAFE2 & HBS & HFE).
        rewrite (rcf4_huff X flush ltac:(lia) S2) in *.
        clear GA ZS GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend.
        pose proof (proj2 (stk_split usegs _ _ (bv_unsigned (r_sp r) + -64) _ STK ltac:(lia))) as STKB5. (* mmap-port 1.4: deflate()'s stack ends at sp - 56; the call takes lo .. sp - 64 *)
        zs. zstep. call (HHUFF L WS HS LB X flush inp rest0 lo).
        1:{ exact DR0. } 1:{ exact SZ. } 1:{ exact DINm. } 1:{ exact TIE. } 1:{ exact DOUT. } 1:{ exact MI. } 1:{ exact RL. } 1:{ rewrite ESP. exact (proj1 (stk_split usegs _ _ (bv_unsigned (r_sp r) + -64) _ STK ltac:(lia))). }
        1:{ rewrite ESP. unfold Z_HUFF_STACKU, Z_SLOW_STACK. lia. } 1:{ rewrite ESP. Z.div_mod_to_equations. lia. } 1:{ rewrite ESP. unfold dlay_belowG. lia. }
        1:{ exact IO. } 1:{ exact SAFE2. } 1:{ exact F05. } 1:{ exact WRNG. } 1:{ exact RAI. } 1:{ exact RAO. } 1:{ exact HBS. } 1:{ exact HFE. } 1:{ exact (unbox _ ROOMF). } 1:{ reflexivity. } 1:{ reflexivity. }
        name_mem mA.
        lazymatch goal with H : stk usegs mA lo _ |- _ => rename H into STKA end. rewrite ESP in STKA.
        lazymatch goal with H : ReturnFrame.block (DREPG mA L) _ None _ |- _ =>
          ReturnFrame.read_block H; destruct H as (DRA & SZA & ? & DOA) end.
        zstep. apply AFTER.
        split; [exact DRA|]. split; [exact SZA|]. split; [exact DOA|]. split; [exact ROOMF|]. split; [exact FR|]. split; [first [exact STKA | exact (stk_merge usegs _ lo (bv_unsigned (r_sp r) + -64) (bv_unsigned (r_sp r) + -56) STKA STKB5 ltac:(lia))]|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.
End BLOCKSG5.
