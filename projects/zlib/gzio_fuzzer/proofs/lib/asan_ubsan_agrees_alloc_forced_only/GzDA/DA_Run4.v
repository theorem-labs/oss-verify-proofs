(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Zg_defl_blocks2.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed; 119 of its 173 lines of code are new or changed and 81 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzDA/DA_Run4.v of this fuzz target, with its module paths changed. *)
(* reloc-zl14g5 fa6e5f414888da8ab1e72450316b4726 *)
                                                  
(** * GzDA.DA_Run4: deflate()'s dispatch to its block function, all five, at 0x19fb0 (rows 4-6)
(* reloc_lits: moved to the unpatched link (inv3) *)

    level 0 runs deflate_stored, strategy Z_HUFFMAN_ONLY deflate_huff, strategy Z_RLE deflate_rle, and any other the
    configuration table's function for the level ([Deflate.run_compress_func]).  [P.Zg_defl_blocks2.defl_rung2] takes strategy 0..1; [defl_run4] adds Z_FIXED (4,
    through the configuration table like 0 and 1: its one difference, in _tr_flush_block, is in the kit's machine
    proof already) and the calls to deflate_huff (2) and deflate_rle (3) ([DA_Stmt.deflate_huff_stmtg],
    [DA_Stmt.deflate_rle_stmtg], section hypotheses until rows 5 and 6). *)

(* Modified by Theorem Labs, 2026-12. Use the shared stream postcondition. *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.Contracts.Stream Require ReturnFrame.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import InitMem Z_kit Z_dview Z_drep Z_dkit Z_trees_iface Z_defl_iface Z_slow_model Z_slow_kit Z_defl_model Z_defl_kit
     Z_flushpend Z_defl_arms Z_adler32 Zg_adler32_iface Zg_defl_iface Zg_defl_iface2 Z_defl_path Zg_defl_path Zg_defl_path2 Zg_defl_blocks Zg_defl_blocks2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel FillWinModel RefDeflFast6 RefDeflSlow6 RefDeflSafeS DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDA Require Import DA_Model DA_Stmt.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma rcf_stored : forall X flush, ds_level X = 0 -> run_compress_func X flush = deflate_stored X flush.
Proof. intros X flush E. unfold run_compress_func. rewrite E. reflexivity. Qed.

Lemma rcf_huff : forall X flush, ds_level X <> 0 -> ds_strategy X = Z_HUFFMAN_ONLY -> run_compress_func X flush = deflate_huff X flush.
Proof.
  intros X flush E S. unfold run_compress_func. replace (ds_level X =? 0) with false by (symmetry; apply Z.eqb_neq; exact E).
  rewrite S. reflexivity.
Qed.

Lemma rcf_rle : forall X flush, ds_level X <> 0 -> ds_strategy X = Z_RLE -> run_compress_func X flush = deflate_rle X flush.
Proof.
  intros X flush E S. unfold run_compress_func. replace (ds_level X =? 0) with false by (symmetry; apply Z.eqb_neq; exact E).
  rewrite S. reflexivity.
Qed.

Lemma rcf_fast : forall X flush, 1 <= ds_level X <= 3 -> ds_strategy X <> Z_HUFFMAN_ONLY -> ds_strategy X <> Z_RLE ->
  run_compress_func X flush = deflate_fast X flush.
Proof.
  intros X flush E S2 S3. unfold run_compress_func. replace (ds_level X =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  replace (ds_strategy X =? Z_HUFFMAN_ONLY) with false by (symmetry; apply Z.eqb_neq; exact S2).
  replace (ds_strategy X =? Z_RLE) with false by (symmetry; apply Z.eqb_neq; exact S3).
  replace (ds_level X <=? 3) with true by (symmetry; apply Z.leb_le; lia). reflexivity.
Qed.

Lemma rcf_slow : forall X flush, 4 <= ds_level X -> ds_strategy X <> Z_HUFFMAN_ONLY -> ds_strategy X <> Z_RLE ->
  run_compress_func X flush = deflate_slow X flush.
Proof.
  intros X flush E S2 S3. unfold run_compress_func. replace (ds_level X =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  replace (ds_strategy X =? Z_HUFFMAN_ONLY) with false by (symmetry; apply Z.eqb_neq; exact S2).
  replace (ds_strategy X =? Z_RLE) with false by (symmetry; apply Z.eqb_neq; exact S3).
  replace (ds_level X <=? 3) with false by (symmetry; apply Z.leb_gt; lia). reflexivity.
Qed.

Section RUN4.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : defl_ctx L inp rest0 lo r me.
Hypothesis HSTO : deflate_stored_stmt.
Hypothesis HFAST : deflate_fast_stmtg.
Hypothesis HSLOW : deflate_slow_stmtg.
Hypothesis HHUFF : deflate_huff_stmtg.
Hypothesis HRLE : deflate_rle_stmtg.

Lemma defl_run4 : forall (Q : machine_state -> Prop) (X : deflate_state),
  0 <= flush <= 5 -> 0 <= ds_level X <= 9 -> 0 <= ds_strategy X <= 4 ->
  din_tie inp X -> ds_w_size X = 32768 -> ds_hash_size X = 32768 -> ds_lit_bufsize X = 16384 -> ds_wrap X <> 0 -> - 2 <= ds_wrap X <= 2 ->
  cs_avail_in (ds_strm X) < 2^31 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (ds_level X = 0 -> st_entry X /\ ds_pending_buf_size X = 65536) ->
  (1 <= ds_level X -> ds_strategy X = Z_HUFFMAN_ONLY -> huff_safe X flush) ->
  (1 <= ds_level X -> ds_strategy X = Z_RLE -> rle_safe X flush) ->
  (1 <= ds_level X <= 3 -> ds_strategy X <> Z_HUFFMAN_ONLY -> ds_strategy X <> Z_RLE -> fast_safe X flush) ->
  (4 <= ds_level X -> ds_strategy X <> Z_HUFFMAN_ONLY -> ds_strategy X <> Z_RLE -> slow_safe X flush) ->
  Box (length (cs_out_rev (ds_strm (fst (run_compress_func X flush)))) <= length rest0)%nat ->
  0 <= cs_avail_out (ds_strm (fst (run_compress_func X flush))) < 2^31 ->
  (forall (mA : mem) (y1' y5' y6' y7' y11' y12' y13' y14' y15' y16' y17' y18' y19' y21' y22' y28' y29' y30' y31' : word),
     DINV L rest0 lo r me (fst (run_compress_func X flush)) mA ->
     evt psegs Q (MS (deflR L flush r y1' y5' y6' y7' (wz (bs_code (snd (run_compress_func X flush)))) y11' y12' y13' y14' y15' y16' y17'
                            y18' y19' y21' y22' y28' y29' y30' y31')
                     F (wz 0x1a404) fc None mA (seg_rom psegs))) ->
  DK L flush rest0 lo r F fc me Q 0x1a394 X.
Proof.
  intros Q X HFL LV SG TIE WS HS LBS W0 WRG RAI RAO SE SAFEH SAFER SAFEF SAFES ROOMF RAO2 AFTER.
  unfold deflR in AFTER.
  unfold DK. intros until m'. intros DI. pose proof DI as (DR & DOUT & ROOM & FR & STK & MU & WM & MI). rename m' into m.
  pose proof CTX as CTX'. destruct CTX' as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in LOsp.
  assert (RL : relro_clean m) by (apply (defl_relro L inp rest0 lo r me CTX); exact MU).
  assert (DINm : din m L inp) by (apply (defl_din L inp rest0 lo r me CTX); exact MU).
  pose proof DR as DR0. destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1].
  open_A GA. lay_open LAY. below_open BEL. pose proof IO as I0. io_open I0.
  unfold deflR. unfold defl_frame in FR. unfold defl_W in MU.
  assert (RLV : - 2^31 <= ds_level X < 2^31) by lia. assert (RSG : - 2^31 <= ds_strategy X < 2^31) by lia.
  assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -64)) = bv_unsigned (r_sp r) + -64) by (apply unsigned_lit; lia).
  assert (F05 : 0 <= flush <= 5) by lia.
  zs. zstep. if_cases KL; zify_cond KL; rewrite ?signed_wz in KL by lia.
  - (* level 0: deflate_stored *)
    destruct (SE ltac:(lia)) as [SEN PBS].
    rewrite (rcf_stored X flush ltac:(lia)) in *.
    clear GA ZS GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend.
    zs. zstep. call (HSTO L X flush inp rest0 lo).
    1:{ exact DR0. } 1:{ exact DINm. } 1:{ exact TIE. } 1:{ exact DOUT. } 1:{ exact MI. } 1:{ rewrite ESP. exact STK. }
    1:{ rewrite ESP. unfold Z_STORED_STACK. lia. } 1:{ rewrite ESP. Z.div_mod_to_equations. lia. } 1:{ rewrite ESP. below_close. }
    1:{ exact IO. } 1:{ exact SEN. } 1:{ exact F05. } 1:{ exact WS. } 1:{ exact LBS. } 1:{ exact PBS. }
    1:{ exact RAI. } 1:{ exact RAO. } 1:{ exact (unbox _ ROOMF). } 1:{ reflexivity. } 1:{ reflexivity. }
    name_mem mA.
    lazymatch goal with H : stk psegs mA _ _ |- _ => rename H into STKA end. rewrite ESP in STKA.
    lazymatch goal with H : ReturnFrame.block (DREP mA L) _ _ _ |- _ =>
      ReturnFrame.read_block H; destruct H as [DRA DOA] end.
    zstep. apply AFTER.
    split; [exact DRA|]. split; [exact DOA|]. split; [exact ROOMF|]. split; [exact FR|]. split; [exact STKA|]. split; [exact MU|]. split; [exact WM| eassumption].
  -
    zs. zs. zstep. if_cases KS3; zify_cond KS3; rewrite ?signed_wz in KS3 by lia.
    + (* Z_RLE: deflate_rle *)
      assert (S3 : ds_strategy X = Z_RLE) by (unfold Z_RLE; lia).
      specialize (SAFER ltac:(lia) S3).
      rewrite (rcf_rle X flush ltac:(lia) S3) in *.
      clear GA ZS GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend.
      zs. zstep. call (HRLE L X flush inp rest0 lo).
      1:{ exact DR0. } 1:{ exact DINm. } 1:{ exact TIE. } 1:{ exact DOUT. } 1:{ exact MI. } 1:{ exact RL. } 1:{ rewrite ESP. exact STK. }
      1:{ rewrite ESP. unfold Z_RLE_STACK. lia. } 1:{ rewrite ESP. Z.div_mod_to_equations. lia. } 1:{ rewrite ESP. below_close. }
      1:{ exact IO. } 1:{ exact SAFER. } 1:{ exact F05. } 1:{ exact WS. } 1:{ exact HS. } 1:{ exact LBS. } 1:{ exact W0. } 1:{ exact WRG. }
      1:{ exact RAI. } 1:{ exact RAO. } 1:{ exact (unbox _ ROOMF). } 1:{ reflexivity. } 1:{ reflexivity. }
      name_mem mA.
      lazymatch goal with H : stk psegs mA _ _ |- _ => rename H into STKA end. rewrite ESP in STKA.
      lazymatch goal with H : ReturnFrame.block (DREP mA L) _ _ _ |- _ =>
        ReturnFrame.read_block H; destruct H as [DRA DOA] end.
      zstep. apply AFTER.
      split; [exact DRA|]. split; [exact DOA|]. split; [exact ROOMF|]. split; [exact FR|]. split; [exact STKA|]. split; [exact MU|]. split; [exact WM| eassumption].
    + zs. zstep. if_cases KS2; zify_cond KS2; rewrite ?signed_wz in KS2 by lia.
      * (* strategy 0, 1, 4: the configuration table *)
        assert (S2 : ds_strategy X <> Z_HUFFMAN_ONLY) by (unfold Z_HUFFMAN_ONLY; lia).
        assert (S3 : ds_strategy X <> Z_RLE) by (unfold Z_RLE; lia).
        zs. zs. zs. zs.
        rewrite (Z.shiftl_mul_pow2 (ds_level X) 4) by lia. change (2^4) with 16.
        destruct (Z_lt_le_dec (ds_level X) 4) as [LF|LS].
        --
          specialize (SAFEF ltac:(lia) S2 S3).
          rewrite (rcf_fast X flush ltac:(lia) S2 S3) in *.
          pose proof (cfg_cell_fast m (ds_level X) RL ltac:(lia)) as CFG. unfold Z_CFG_TABLE, Z_DEFLATE_FAST in CFG.
          replace (185712 + 16 * ds_level X + 8) with (185712 + ds_level X * 16 + 8) in CFG by lia.
          zs. zs.
          clear GA ZS GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend CFG.
          zstep. call (HFAST L X flush inp rest0 lo).
          1:{ exact DR0. } 1:{ exact DINm. } 1:{ exact TIE. } 1:{ exact DOUT. } 1:{ exact MI. } 1:{ exact RL. } 1:{ rewrite ESP. exact STK. }
          1:{ rewrite ESP. unfold Z_FAST_STACK. lia. } 1:{ rewrite ESP. Z.div_mod_to_equations. lia. } 1:{ rewrite ESP. below_close. }
          1:{ exact IO. } 1:{ exact SAFEF. } 1:{ exact F05. } 1:{ exact WS. } 1:{ exact HS. } 1:{ exact LBS. } 1:{ exact W0. } 1:{ exact WRG. }
          1:{ exact RAI. } 1:{ exact RAO. } 1:{ exact (unbox _ ROOMF). } 1:{ reflexivity. } 1:{ reflexivity. }
          name_mem mA.
          lazymatch goal with H : stk psegs mA _ _ |- _ => rename H into STKA end. rewrite ESP in STKA.
          lazymatch goal with H : ReturnFrame.block (DREP mA L) _ _ _ |- _ =>
            ReturnFrame.read_block H; destruct H as [DRA DOA] end.
          apply AFTER.
          split; [exact DRA|]. split; [exact DOA|]. split; [exact ROOMF|]. split; [exact FR|]. split; [exact STKA|]. split; [exact MU|]. split; [exact WM| eassumption].
        --
          specialize (SAFES ltac:(lia) S2 S3).
          rewrite (rcf_slow X flush ltac:(lia) S2 S3) in *.
          pose proof (cfg_cell m (ds_level X) RL ltac:(lia)) as CFG. unfold Z_CFG_TABLE, Z_DEFLATE_SLOW in CFG.
          replace (185712 + 16 * ds_level X + 8) with (185712 + ds_level X * 16 + 8) in CFG by lia.
          zs. zs.
          clear GA ZS GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend CFG.
          zstep. call (HSLOW L X flush inp rest0 lo).
          1:{ exact DR0. } 1:{ exact DINm. } 1:{ exact TIE. } 1:{ exact DOUT. } 1:{ exact MI. } 1:{ exact RL. } 1:{ rewrite ESP. exact STK. }
          1:{ rewrite ESP. unfold Z_SLOW_STACK. lia. } 1:{ rewrite ESP. Z.div_mod_to_equations. lia. } 1:{ rewrite ESP. below_close. }
          1:{ exact IO. } 1:{ exact SAFES. } 1:{ exact F05. } 1:{ exact WS. } 1:{ exact HS. } 1:{ exact LBS. } 1:{ exact W0. } 1:{ exact WRG. }
          1:{ exact RAI. } 1:{ exact RAO. } 1:{ exact (unbox _ ROOMF). } 1:{ reflexivity. } 1:{ reflexivity. }
          name_mem mA.
          lazymatch goal with H : stk psegs mA _ _ |- _ => rename H into STKA end. rewrite ESP in STKA.
          lazymatch goal with H : ReturnFrame.block (DREP mA L) _ _ _ |- _ =>
            ReturnFrame.read_block H; destruct H as [DRA DOA] end.
          apply AFTER.
          split; [exact DRA|]. split; [exact DOA|]. split; [exact ROOMF|]. split; [exact FR|]. split; [exact STKA|]. split; [exact MU|]. split; [exact WM| eassumption].
      * (* Z_HUFFMAN_ONLY: deflate_huff *)
        assert (S2 : ds_strategy X = Z_HUFFMAN_ONLY) by (unfold Z_HUFFMAN_ONLY; lia).
        specialize (SAFEH ltac:(lia) S2).
        rewrite (rcf_huff X flush ltac:(lia) S2) in *.
        clear GA ZS GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend.
        zs. zstep. call (HHUFF L X flush inp rest0 lo).
        1:{ exact DR0. } 1:{ exact DINm. } 1:{ exact TIE. } 1:{ exact DOUT. } 1:{ exact MI. } 1:{ exact RL. } 1:{ rewrite ESP. exact STK. }
        1:{ rewrite ESP. unfold Z_HUFF_STACK. lia. } 1:{ rewrite ESP. Z.div_mod_to_equations. lia. } 1:{ rewrite ESP. below_close. }
        1:{ exact IO. } 1:{ exact SAFEH. } 1:{ exact F05. } 1:{ exact WS. } 1:{ exact HS. } 1:{ exact LBS. } 1:{ exact W0. } 1:{ exact WRG. }
        1:{ exact RAI. } 1:{ exact RAO. } 1:{ exact (unbox _ ROOMF). } 1:{ reflexivity. } 1:{ reflexivity. }
        name_mem mA.
        lazymatch goal with H : stk psegs mA _ _ |- _ => rename H into STKA end. rewrite ESP in STKA.
        lazymatch goal with H : ReturnFrame.block (DREP mA L) _ _ _ |- _ =>
          ReturnFrame.read_block H; destruct H as [DRA DOA] end.
        zstep. apply AFTER.
        split; [exact DRA|]. split; [exact DOA|]. split; [exact ROOMF|]. split; [exact FR|]. split; [exact STKA|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.
End RUN4.
