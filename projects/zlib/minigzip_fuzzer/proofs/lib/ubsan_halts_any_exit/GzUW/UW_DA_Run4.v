
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)
(* reloc_lits: moved to the unpatched link (take-Pgziou14) *)
(** * GzUW.UW_DA_Run4 — deflate()'s dispatch to its block function, all five, on the patched UBSan link (U-B2 row 14,
    learnings-courier, 2026-10-22)

    The U twin of GzDA.DA_Run4, at 0x206f4: level 0 runs deflate_stored (0x20cf8), strategy Z_RLE deflate_rle
    (0x217f0), strategy Z_HUFFMAN_ONLY deflate_huff (0x21490), and any other the configuration table's function for
    the level (0x20748: UBSan's level bound and pointer checks, then [jalr]).  The walk is U/Zg_defl_blocks2's
    [defl_rung2] (strategy 0..1) with the two new calls and Z_FIXED (4), which goes through the table like 0 and 1.
    The arm statements are UW_DA_Stmt's (huff / rle, with hbs_ok / rbs_ok) and U's (stored / fast / slow, wrap-free in
    the U donors), as section hypotheses. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.Contracts.Stream Require ReturnFrame.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import InitMem Z_kit Z_defl_model.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_dview Z_drep Z_dkit Z_trees_iface Z_defl_iface Z_slow_model Z_slow_kit
  Z_defl_kit Z_flushpend Z_defl_arms Zg_adler32_iface Zg_defl_iface Zg_fast_fe Zg_defl_iface2 Z_defl_path Zg_defl_path
  Zg_defl_path2 Zg_defl_blocks Zg_defl_blocks2 Z_ukit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel
  FillWinModel RefDeflFast6 RefDeflSlow6 RefDeflSafeS DeflateSafe RefDeflSafeFB.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzDA Require Import DA_Model.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzUW Require Import UW_DA_Stmt UW_Hf_fe UW_Rl_fe UW_DA_BdTail.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import Usegs.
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

Lemma defl_run4 : forall (Q : machine_state -> Prop) (X : deflate_state) (w3 : word),
  0 <= flush <= 5 -> 0 <= ds_level X <= 9 -> 0 <= ds_strategy X <= 4 ->
  din_tie inp X -> ds_w_size X = 32768 -> ds_hash_size X = 32768 -> ds_lit_bufsize X = 16384 -> ds_wrap X <> 0 -> - 2 <= ds_wrap X <= 2 ->
  cs_avail_in (ds_strm X) < 2^31 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (ds_level X = 0 -> st_entry X /\ ds_pending_buf_size X = 65536) ->
  (1 <= ds_level X -> ds_strategy X = Z_HUFFMAN_ONLY -> huff_safe X flush /\ hbs_ok (lz_fuel X) X flush /\ huff_fe X flush) ->
  (1 <= ds_level X -> ds_strategy X = Z_RLE -> rle_safe X flush /\ rbs_ok (lz_fuel X) X flush /\ rle_fe X flush) ->
  (1 <= ds_level X <= 3 -> ds_strategy X <> Z_HUFFMAN_ONLY -> ds_strategy X <> Z_RLE ->
     fast_safe X flush /\ fbs_ok (lz_fuel X) X flush /\ fast_fe X flush) ->
  (4 <= ds_level X -> ds_strategy X <> Z_HUFFMAN_ONLY -> ds_strategy X <> Z_RLE ->
     slow_safe X flush /\ Z_defl_iface.sbs_ok (lz_fuel X) X flush /\ slow_fe X flush) ->
  Box (length (cs_out_rev (ds_strm (fst (run_compress_func X flush)))) <= length rest0)%nat ->
  0 <= cs_avail_out (ds_strm (fst (run_compress_func X flush))) < 2^31 ->
  (forall (mA : mem) (y1' y5' y6' y7' y11' y12' y13' y14' y15' y16' y17' y28' y29' y30' y31' : word),
     DINV L rest0 lo r me (fst (run_compress_func X flush)) mA ->
     evt usegs Q (MS (deflR3 L flush r w3 y1' y5' y6' y7' (wz (bs_code (snd (run_compress_func X flush)))) y11' y12' y13' y14' y15' y16'
                            y17' y28' y29' y30' y31')
                     F (wz (symaddr (Symbols.Ubsan.s_deflate + 0xec8)%Z)) fc None mA (seg_rom usegs))) ->
  DKS3 L flush rest0 lo r F fc me w3 Q (symaddr (Symbols.Ubsan.s_deflate + 0xe44)%Z) X.
Proof using HRLE HHUFF HSLOW HFAST HSTO CTX.
  intros Q X w3 HFL LV SG TIE WS HS LBS WR0 WR2 RAI RAO SE SAFEH SAFER SAFEF SAFES ROOMF RAO2 AFTER.
  unfold DKS3. intros until m'. intros DI. pose proof DI as (DR & DOUT & ROOM & (j0 & FR) & STK & MU & WM & MI). rename m' into m.
  pose proof CTX as CTX'. destruct CTX' as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in LOsp.
  assert (RL : relro_clean m) by (apply (defl_relro L inp rest0 lo r me CTX); exact MU).
  assert (DINm : din m L inp) by (apply (defl_din L inp rest0 lo r me CTX); exact MU).
  pose proof DR as DR0. destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1].
  open_A GA. lay_open LAY. below_open BEL. pose proof IO as I0. io_open I0.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  unfold deflR3. unfold defl_frame in FR. unfold defl_W in MU. unfold deflR3 in AFTER.
  assert (RLV : - 2^31 <= ds_level X < 2^31) by lia. assert (RSG : - 2^31 <= ds_strategy X < 2^31) by lia.
  assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -64)) = bv_unsigned (r_sp r) + -64) by (apply unsigned_lit; lia).
  assert (F05 : 0 <= flush <= 5) by lia.
  zs. zstep. if_cases KL; zify_cond KL; rewrite ?signed_wz, ?unsigned_lit in KL by lia.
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
    lazymatch goal with H : stk usegs mA _ _ |- _ => rewrite ?ESP in H; rename H into STKA end.
    lazymatch goal with H : ReturnFrame.block (DREP mA L) _ _ _ |- _ =>
      ReturnFrame.read_block H; destruct H as [DRA DOA] end.
    lazymatch goal with H : mem_inv usegs mA |- _ => rename H into MIA end.
    zstep. apply AFTER.
    split; [exact DRA|]. split; [exact DOA|]. split; [exact ROOMF|]. split; [eexists; exact FR|]. split; [exact STKA|]. split; [exact MU|]. split; [exact WM| exact MIA].
  - zs. zs. zstep. if_cases KS3; zify_cond KS3; rewrite ?signed_wz, ?unsigned_lit in KS3 by lia.
    + (* Z_RLE: deflate_rle *)
      assert (S3 : ds_strategy X = Z_RLE) by (unfold Z_RLE; lia).
      destruct (SAFER ltac:(lia) S3) as (SAFE3 & RBS & RFE).
      rewrite (rcf_rle X flush ltac:(lia) S3) in *.
      clear GA ZS GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend.
      zs. zstep. call (HRLE L X flush inp rest0 lo).
      1:{ exact DR0. } 1:{ exact DINm. } 1:{ exact TIE. } 1:{ exact DOUT. } 1:{ exact MI. } 1:{ exact RL. } 1:{ rewrite ESP. exact STK. }
      1:{ rewrite ESP. unfold Z_RLE_STACK. lia. } 1:{ rewrite ESP. Z.div_mod_to_equations. lia. } 1:{ rewrite ESP. below_close. }
      1:{ exact IO. } 1:{ exact SAFE3. } 1:{ exact F05. } 1:{ exact WS. } 1:{ exact HS. } 1:{ exact LBS. } 1:{ exact WR0. } 1:{ exact WR2. }
      1:{ exact RAI. } 1:{ exact RAO. } 1:{ exact (unbox _ ROOMF). } 1:{ exact RBS. } 1:{ exact RFE. } 1:{ reflexivity. } 1:{ reflexivity. }
      name_mem mA.
      lazymatch goal with H : stk usegs mA _ _ |- _ => rewrite ?ESP in H; rename H into STKA end.
      lazymatch goal with H : ReturnFrame.block (DREP mA L) _ _ _ |- _ =>
        ReturnFrame.read_block H; destruct H as [DRA DOA] end.
      lazymatch goal with H : mem_inv usegs mA |- _ => rename H into MIA end.
      zstep. apply AFTER.
      split; [exact DRA|]. split; [exact DOA|]. split; [exact ROOMF|]. split; [eexists; exact FR|]. split; [exact STKA|]. split; [exact MU|]. split; [exact WM| exact MIA].
    + zs. zstep. if_cases KS2; zify_cond KS2; rewrite ?signed_wz, ?unsigned_lit in KS2 by lia.
      * (* strategy 0, 1, 4: the configuration table *)
        assert (S2 : ds_strategy X <> Z_HUFFMAN_ONLY) by (unfold Z_HUFFMAN_ONLY; lia).
        assert (S3 : ds_strategy X <> Z_RLE) by (unfold Z_RLE; lia).
        zs. zstep. if_cases KG9; zify_cond KG9; rewrite ?signed_wz, ?unsigned_lit in KG9 by lia; try (exfalso; lia).
        zs. zs. zs. zs.
        rewrite ?(Z.shiftl_mul_pow2 (ds_level X) 4) by lia. change (2^4) with 16.
        zstep. if_cases KGP; zify_cond KGP; rewrite ?signed_wz, ?unsigned_lit in KGP by lia; try (exfalso; lia).
        destruct (Z_le_gt_dec (ds_level X) 3) as [LV3 | LV4].
        -- (* levels 1..3: deflate_fast *)
          destruct (SAFEF ltac:(lia) S2 S3) as (SAFE1 & FBS & FFE).
          rewrite (rcf_fast X flush ltac:(lia) S2 S3) in *.
          pose proof (cfg_cell_fast m (ds_level X) RL ltac:(lia)) as CFG. unfold Z_CFG_TABLE, Z_DEFLATE_FAST in CFG.
          replace ((symaddr Symbols.Ubsan.s_configuration_table) + 16 * ds_level X + 8) with ((symaddr Symbols.Ubsan.s_configuration_table) + ds_level X * 16 + 8) in CFG by lia.
          zs. zs. zs. zs.
          clear GA ZS GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend CFG.
          zstep. call (HFAST L X flush inp rest0 lo).
          1:{ exact DR0. } 1:{ exact DINm. } 1:{ exact TIE. } 1:{ exact DOUT. } 1:{ exact MI. } 1:{ exact RL. } 1:{ rewrite ESP. exact STK. }
          1:{ rewrite ESP. unfold Z_FAST_STACK. lia. } 1:{ rewrite ESP. Z.div_mod_to_equations. lia. } 1:{ rewrite ESP. below_close. }
          1:{ exact IO. } 1:{ exact SAFE1. } 1:{ exact F05. } 1:{ exact WS. } 1:{ exact HS. } 1:{ exact LBS. } 1:{ exact WR0. } 1:{ exact WR2. }
          1:{ exact RAI. } 1:{ exact RAO. } 1:{ exact (unbox _ ROOMF). } 1:{ exact FBS. } 1:{ exact FFE. } 1:{ reflexivity. } 1:{ reflexivity. }
          name_mem mA.
          lazymatch goal with H : stk usegs mA _ _ |- _ => rewrite ?ESP in H; rename H into STKA end.
          lazymatch goal with H : ReturnFrame.block (DREP mA L) _ _ _ |- _ =>
            ReturnFrame.read_block H; destruct H as [DRA DOA] end.
          lazymatch goal with H : mem_inv usegs mA |- _ => rename H into MIA end.
          apply AFTER.
          split; [exact DRA|]. split; [exact DOA|]. split; [exact ROOMF|]. split; [eexists; exact FR|]. split; [exact STKA|]. split; [exact MU|]. split; [exact WM| exact MIA].
        -- (* levels 4..9: deflate_slow *)
          destruct (SAFES ltac:(lia) S2 S3) as (SAFE4 & SBS & SFE).
          rewrite (rcf_slow X flush ltac:(lia) S2 S3) in *.
          pose proof (cfg_cell m (ds_level X) RL ltac:(lia)) as CFG. unfold Z_CFG_TABLE, Z_DEFLATE_SLOW in CFG.
          replace ((symaddr Symbols.Ubsan.s_configuration_table) + 16 * ds_level X + 8) with ((symaddr Symbols.Ubsan.s_configuration_table) + ds_level X * 16 + 8) in CFG by lia.
          zs. zs. zs. zs.
          clear GA ZS GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend CFG.
          zstep. call (HSLOW L X flush inp rest0 lo).
          1:{ exact DR0. } 1:{ exact DINm. } 1:{ exact TIE. } 1:{ exact DOUT. } 1:{ exact MI. } 1:{ exact RL. } 1:{ rewrite ESP. exact STK. }
          1:{ rewrite ESP. unfold Z_SLOW_STACK. lia. } 1:{ rewrite ESP. Z.div_mod_to_equations. lia. } 1:{ rewrite ESP. below_close. }
          1:{ exact IO. } 1:{ exact SAFE4. } 1:{ exact F05. } 1:{ exact WS. } 1:{ exact HS. } 1:{ exact LBS. } 1:{ exact WR0. } 1:{ exact WR2. }
          1:{ exact RAI. } 1:{ exact RAO. } 1:{ exact (unbox _ ROOMF). } 1:{ exact SBS. } 1:{ exact SFE. } 1:{ reflexivity. } 1:{ reflexivity. }
          name_mem mA.
          lazymatch goal with H : stk usegs mA _ _ |- _ => rewrite ?ESP in H; rename H into STKA end.
          lazymatch goal with H : ReturnFrame.block (DREP mA L) _ _ _ |- _ =>
            ReturnFrame.read_block H; destruct H as [DRA DOA] end.
          lazymatch goal with H : mem_inv usegs mA |- _ => rename H into MIA end.
          apply AFTER.
          split; [exact DRA|]. split; [exact DOA|]. split; [exact ROOMF|]. split; [eexists; exact FR|]. split; [exact STKA|]. split; [exact MU|]. split; [exact WM| exact MIA].
      * (* Z_HUFFMAN_ONLY: deflate_huff *)
        assert (S2 : ds_strategy X = Z_HUFFMAN_ONLY) by (unfold Z_HUFFMAN_ONLY; lia).
        destruct (SAFEH ltac:(lia) S2) as (SAFE2 & HBS & HFE).
        rewrite (rcf_huff X flush ltac:(lia) S2) in *.
        clear GA ZS GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend.
        zs. zstep. call (HHUFF L X flush inp rest0 lo).
        1:{ exact DR0. } 1:{ exact DINm. } 1:{ exact TIE. } 1:{ exact DOUT. } 1:{ exact MI. } 1:{ exact RL. } 1:{ rewrite ESP. exact STK. }
        1:{ rewrite ESP. unfold Z_HUFF_STACK. lia. } 1:{ rewrite ESP. Z.div_mod_to_equations. lia. } 1:{ rewrite ESP. below_close. }
        1:{ exact IO. } 1:{ exact SAFE2. } 1:{ exact F05. } 1:{ exact WS. } 1:{ exact HS. } 1:{ exact LBS. } 1:{ exact WR0. } 1:{ exact WR2. }
        1:{ exact RAI. } 1:{ exact RAO. } 1:{ exact (unbox _ ROOMF). } 1:{ exact HBS. } 1:{ exact HFE. } 1:{ reflexivity. } 1:{ reflexivity. }
        name_mem mA.
        lazymatch goal with H : stk usegs mA _ _ |- _ => rewrite ?ESP in H; rename H into STKA end.
        lazymatch goal with H : ReturnFrame.block (DREP mA L) _ _ _ |- _ =>
          ReturnFrame.read_block H; destruct H as [DRA DOA] end.
        lazymatch goal with H : mem_inv usegs mA |- _ => rename H into MIA end.
        zstep. apply AFTER.
        split; [exact DRA|]. split; [exact DOA|]. split; [exact ROOMF|]. split; [eexists; exact FR|]. split; [exact STKA|]. split; [exact MU|]. split; [exact WM| exact MIA].
Qed.
End RUN4.
