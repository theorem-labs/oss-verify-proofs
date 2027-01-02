(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

(* Modified by Theorem Labs, 2026-12. Use the shared stream postcondition. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* Modified by Theorem Labs, 2027-01: files of asan_agrees_alloc_forced_only are loaded in place of their namesakes in
   plain_halts_any_exit; the faster step tactics of asan_agrees_alloc_forced_only/Lib/WalkMem.v are loaded; a comment
   that says nothing about the proof is taken out. *)
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.Contracts.Stream Require ReturnFrame.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.Tac
  asan_agrees_alloc_forced_only.Lib.Image asan_agrees_alloc_forced_only.Lib.ZBridge
  asan_agrees_alloc_forced_only.Lib.Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.P.InitMem
  asan_agrees_alloc_forced_only.P.Z_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_defl_model.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_dview Zp_drep Zp_dkit Zp_trees_iface Zp_defl_iface Zp_slow_model Zp_slow_kit Zp_defl_kit
     Zp_flushpend Zp_defl_arms Zg_adler32_iface Zgp_defl_iface Zg_fast_fe Zgp_defl_iface2 Zgp_defl_path2 Zgp_defl_path2 Zgp_defl_path2 Zgp_defl_blocks Zp_ukit Zgp_hr_fe Zgp_defl_iface3 Zgp_defl_path3 Zgp_huff_model Zgp_rle_model Zgp_defl_blocks2.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel FillWinModel RefDeflFast6 RefDeflSlow6 RefDeflSafeS DeflateSafe RefDeflSafeFB.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.WalkMem.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section BLOCKSG3.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : defl_ctx L inp rest0 lo r me.
Hypothesis HTFB : tr_flush_bits_stmt.
Hypothesis HFAST : deflate_fast_stmtg.
Hypothesis HSLOW : deflate_slow_stmtg.
Hypothesis HHUFF : deflate_huff_stmtg.
Hypothesis HRLE : deflate_rle_stmtg.

Lemma defl_rung3 : forall (Q : machine_state -> Prop) (X : deflate_state),
  (flush = 0 \/ flush = 4 \/ flush = 5) -> 1 <= ds_level X <= 9 -> 0 <= ds_strategy X <= 4 ->
  din_tie inp X -> ds_w_size X = dl_ws L -> ds_hash_size X = dl_hs L -> ds_lit_bufsize X = dl_lb L -> ds_wrap X <> 2 -> ds_wrap X <> 0 -> - 2 <= ds_wrap X <= 2 ->
  cs_avail_in (ds_strm X) < 2^31 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (ds_strategy X = 2 -> huff_safe X flush /\ hbs_ok (lz_fuel X) X flush /\ huff_fe X flush) ->
  (ds_strategy X = 3 -> rle_safe X flush /\ rbs_ok (lz_fuel X) X flush /\ rle_fe X flush) ->
  (ds_strategy X <> 2 -> ds_strategy X <> 3 -> 1 <= ds_level X <= 3 -> fast_safe X flush /\ fbs_ok (lz_fuel X) X flush /\ fast_fe X flush) ->
  (ds_strategy X <> 2 -> ds_strategy X <> 3 -> 4 <= ds_level X -> slow_safe X flush /\ Zp_defl_iface.sbs_ok (lz_fuel X) X flush /\ slow_fe X flush) ->
  Box (length (cs_out_rev (ds_strm (fst (dblk3 X flush)))) <= length rest0)%nat ->
  0 <= cs_avail_out (ds_strm (fst (dblk3 X flush))) < 2^31 ->
  (snd (dblk3 X flush) = need_more -> cs_avail_out (ds_strm (fst (dblk3 X flush))) = 0 -> DKL L flush rest0 lo r F fc me Q (fst (dblk3 X flush))) ->
  (snd (dblk3 X flush) = need_more -> cs_avail_out (ds_strm (fst (dblk3 X flush))) <> 0 -> DKE L rest0 lo r F fc me Q (wz 0) (fst (dblk3 X flush))) ->
  (snd (dblk3 X flush) = finish_started -> cs_avail_out (ds_strm (fst (dblk3 X flush))) = 0 -> DKL L flush rest0 lo r F fc me Q (set_status (fst (dblk3 X flush)) FINISH_STATE)) ->
  (snd (dblk3 X flush) = finish_started -> cs_avail_out (ds_strm (fst (dblk3 X flush))) <> 0 -> DKE L rest0 lo r F fc me Q (wz 0) (set_status (fst (dblk3 X flush)) FINISH_STATE)) ->
  (snd (dblk3 X flush) = finish_done -> DKS L flush rest0 lo r F fc me Q 0x1834c (set_status (fst (dblk3 X flush)) FINISH_STATE)) ->
  (snd (dblk3 X flush) = block_done -> flush = 5 /\ fp_ok (fst (dblk3 X flush)) /\ ds_lit_bufsize (fst (dblk3 X flush)) = dl_lb L
     /\ Box (length (cs_out_rev (ds_strm (flush_pending (fst (dblk3 X flush))))) <= length rest0)%nat
     /\ 0 <= cs_avail_out (ds_strm (flush_pending (fst (dblk3 X flush)))) < 2^31
     /\ (cs_avail_out (ds_strm (flush_pending (fst (dblk3 X flush)))) = 0 -> DKE L rest0 lo r F fc me Q (wz 0) (set_last_flush (flush_pending (fst (dblk3 X flush))) (-1)))
     /\ (cs_avail_out (ds_strm (flush_pending (fst (dblk3 X flush)))) <> 0 -> DKS L flush rest0 lo r F fc me Q 0x1834c (flush_pending (fst (dblk3 X flush))))) ->
  DKS L flush rest0 lo r F fc me Q 0x181a4 X.
Proof.
  intros Q X HFL LV SG TIE WS HS LBS WR W0 WRG RAI RAO SAFEH SAFER SAFEF SAFES ROOMF RAO2 KNM0 KNM1 KFS0 KFS1 KFD KBD.
  unfold DKS. intros until m'. intros DI. pose proof DI as (DR & DOUT & ROOM & (j0 & FR) & STK & MU & WM & MI). rename m' into m.
  pose proof CTX as CTX'. destruct CTX' as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in LOsp.
  assert (RL : relro_clean m) by (apply (defl_relro L inp rest0 lo r me CTX); exact MU).
  assert (DINm : din m L inp) by (apply (defl_din L inp rest0 lo r me CTX); exact MU).
  pose proof DR as DR0. destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1].
  open_A GA. lay_open LAY. below_open BEL. pose proof IO as I0. io_open I0.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  unfold deflR. unfold defl_frame in FR. unfold defl_W in MU.
  assert (RLV : - 2^31 <= ds_level X < 2^31) by lia. assert (RSG : - 2^31 <= ds_strategy X < 2^31) by lia.
  assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -64)) = bv_unsigned (r_sp r) + -64) by (apply unsigned_lit; lia).
  assert (F05 : 0 <= flush <= 5) by lia.

  assert (AFTER : forall (mA : mem) (y1' y5' y6' y7' y11' y12' y13' y14' y15' y16' y17' y28' y29' y30' y31' : word),
    DINV L rest0 lo r me (fst (dblk3 X flush)) mA ->
    evt usegs Q (MS (deflR L flush r y1' y5' y6' y7' (wz (bs_code (snd (dblk3 X flush)))) y11' y12' y13' y14' y15' y16' y17' y28' y29' y30' y31')
                    F (wz 0x18228) fc None mA (seg_rom usegs))).
  { intros. eapply defl_bstateg; eassumption. }
  zs. zstep. if_cases KL; zify_cond KL; rewrite ?signed_wz, ?unsigned_lit in KL by lia.
  -
    exfalso; lia.
  -
    zs. zs. zstep. if_cases KS3; zify_cond KS3; rewrite ?signed_wz, ?unsigned_lit in KS3 by lia.
    {
      destruct (SAFER ltac:(lia)) as (SAFE1 & XBS & XFE). rewrite (dblk3_rle X flush ltac:(lia)) in *.
      zs. clear GA ZS GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend.
      zstep. call (HRLE L X flush inp rest0 lo).
      1:{ exact DR0. } 1:{ exact DINm. } 1:{ exact TIE. } 1:{ exact DOUT. } 1:{ exact MI. } 1:{ exact RL. } 1:{ rewrite ESP. exact STK. }
      1:{ rewrite ESP. unfold Z_RLE_STACK. lia. } 1:{ rewrite ESP. Z.div_mod_to_equations. lia. } 1:{ rewrite ESP. unfold dlay_below. lia. }
      1:{ exact IO. } 1:{ exact SAFE1. } 1:{ exact F05. } 1:{ exact WS. } 1:{ exact HS. } 1:{ exact LBS. } 1:{ exact WR. } 1:{ exact W0. } 1:{ exact WRG. }
       1:{ exact RAI. } 1:{ exact RAO. } 1:{ exact (unbox _ ROOMF). } 1:{ exact XBS. } 1:{ exact XFE. } 1:{ reflexivity. } 1:{ reflexivity. }
      name_mem mA.
      lazymatch goal with H : stk usegs mA _ _ |- _ => rewrite ?ESP in H; rename H into STKA end.
      lazymatch goal with H : ReturnFrame.block (DREP mA L) _ _ _ |- _ =>
        ReturnFrame.read_block H; destruct H as [DRA DOA] end.
      lazymatch goal with H : mem_inv usegs mA |- _ => rename H into MIA end.
      zs.
      apply AFTER.
      split; [exact DRA|]. split; [exact DOA|]. split; [exact ROOMF|]. split; [eexists; exact FR|]. split; [exact STKA|]. split; [exact MU|]. split; [exact WM| exact MIA]. }
    zs. zstep. if_cases KS2; zify_cond KS2; rewrite ?signed_wz, ?unsigned_lit in KS2 by lia.
    2:{
      destruct (SAFEH ltac:(lia)) as (SAFE1 & XBS & XFE). rewrite (dblk3_huff X flush ltac:(lia)) in *.
      zs. clear GA ZS GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend.
      zstep. call (HHUFF L X flush inp rest0 lo).
      1:{ exact DR0. } 1:{ exact DINm. } 1:{ exact TIE. } 1:{ exact DOUT. } 1:{ exact MI. } 1:{ exact RL. } 1:{ rewrite ESP. exact STK. }
      1:{ rewrite ESP. unfold Z_HUFF_STACK. lia. } 1:{ rewrite ESP. Z.div_mod_to_equations. lia. } 1:{ rewrite ESP. unfold dlay_below. lia. }
      1:{ exact IO. } 1:{ exact SAFE1. } 1:{ exact F05. } 1:{ exact WS. } 1:{ exact HS. } 1:{ exact LBS. } 1:{ exact WR. } 1:{ exact W0. } 1:{ exact WRG. }
       1:{ exact RAI. } 1:{ exact RAO. } 1:{ exact (unbox _ ROOMF). } 1:{ exact XBS. } 1:{ exact XFE. } 1:{ reflexivity. } 1:{ reflexivity. }
      name_mem mA.
      lazymatch goal with H : stk usegs mA _ _ |- _ => rewrite ?ESP in H; rename H into STKA end.
      lazymatch goal with H : ReturnFrame.block (DREP mA L) _ _ _ |- _ =>
        ReturnFrame.read_block H; destruct H as [DRA DOA] end.
      lazymatch goal with H : mem_inv usegs mA |- _ => rename H into MIA end.
      zs.
      apply AFTER.
      split; [exact DRA|]. split; [exact DOA|]. split; [exact ROOMF|]. split; [eexists; exact FR|]. split; [exact STKA|]. split; [exact MU|]. split; [exact WM| exact MIA]. }

    zs. zstep. if_cases KG9; zify_cond KG9; rewrite ?signed_wz, ?unsigned_lit in KG9 by lia; try (exfalso; lia).
    zs. zs. zs. zs.
    rewrite ?(Z.shiftl_mul_pow2 (ds_level X) 4) by lia. change (2^4) with 16.
    zstep. if_cases KGP; zify_cond KGP; rewrite ?signed_wz, ?unsigned_lit in KGP by lia; try (exfalso; lia).
    destruct (Z_lt_le_dec (ds_level X) 4) as [LF|LS].
    +
      destruct (SAFEF ltac:(lia) ltac:(lia) ltac:(lia)) as (SAFEF1 & FBS & FFE).
      rewrite (dblk3_fast X flush ltac:(lia) ltac:(lia) ltac:(lia)) in *.
      pose proof (cfg_cell_fast m (ds_level X) RL ltac:(lia)) as CFG. unfold Z_CFG_TABLE, Z_DEFLATE_FAST in CFG.
      replace (181808 + 16 * ds_level X + 8) with (181808 + ds_level X * 16 + 8) in CFG by lia.
      zs. zs. zs. zs.
      clear GA ZS GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend CFG.
      zstep. call (HFAST L X flush inp rest0 lo).
      1:{ exact DR0. } 1:{ exact DINm. } 1:{ exact TIE. } 1:{ exact DOUT. } 1:{ exact MI. } 1:{ exact RL. } 1:{ rewrite ESP. exact STK. }
      1:{ rewrite ESP. unfold Z_FAST_STACK. lia. } 1:{ rewrite ESP. Z.div_mod_to_equations. lia. } 1:{ rewrite ESP. unfold dlay_below. lia. }
      1:{ exact IO. } 1:{ exact SAFEF1. } 1:{ exact F05. } 1:{ exact WS. } 1:{ exact HS. } 1:{ exact LBS. } 1:{ exact WR. } 1:{ exact W0. } 1:{ exact WRG. }
       1:{ exact RAI. } 1:{ exact RAO. } 1:{ exact (unbox _ ROOMF). } 1:{ exact FBS. } 1:{ exact FFE. } 1:{ reflexivity. } 1:{ reflexivity. }
      name_mem mA.
      lazymatch goal with H : stk usegs mA _ _ |- _ => rewrite ?ESP in H; rename H into STKA end.
      lazymatch goal with H : ReturnFrame.block (DREP mA L) _ _ _ |- _ =>
        ReturnFrame.read_block H; destruct H as [DRA DOA] end.
      lazymatch goal with H : mem_inv usegs mA |- _ => rename H into MIA end.
      apply AFTER.
      split; [exact DRA|]. split; [exact DOA|]. split; [exact ROOMF|]. split; [eexists; exact FR|]. split; [exact STKA|]. split; [exact MU|]. split; [exact WM| exact MIA].
    +
      destruct (SAFES ltac:(lia) ltac:(lia) ltac:(lia)) as (SAFE4 & SBS & SFE).
      rewrite (dblk3_slow X flush ltac:(lia) ltac:(lia) ltac:(lia)) in *.
      pose proof (cfg_cell m (ds_level X) RL ltac:(lia)) as CFG. unfold Z_CFG_TABLE, Z_DEFLATE_SLOW in CFG.
      replace (181808 + 16 * ds_level X + 8) with (181808 + ds_level X * 16 + 8) in CFG by lia.
      zs. zs. zs. zs.
      clear GA ZS GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend CFG.
      zstep. call (HSLOW L X flush inp rest0 lo).
      1:{ exact DR0. } 1:{ exact DINm. } 1:{ exact TIE. } 1:{ exact DOUT. } 1:{ exact MI. } 1:{ exact RL. } 1:{ rewrite ESP. exact STK. }
      1:{ rewrite ESP. unfold Z_SLOW_STACK. lia. } 1:{ rewrite ESP. Z.div_mod_to_equations. lia. } 1:{ rewrite ESP. unfold dlay_below. lia. }
      1:{ exact IO. } 1:{ exact SAFE4. } 1:{ exact F05. } 1:{ exact WS. } 1:{ exact HS. } 1:{ exact LBS. } 1:{ exact WR. } 1:{ exact W0. } 1:{ exact WRG. }
       1:{ exact RAI. } 1:{ exact RAO. } 1:{ exact (unbox _ ROOMF). } 1:{ exact SBS. } 1:{ exact SFE. } 1:{ reflexivity. } 1:{ reflexivity. }
      name_mem mA.
      lazymatch goal with H : stk usegs mA _ _ |- _ => rewrite ?ESP in H; rename H into STKA end.
      lazymatch goal with H : ReturnFrame.block (DREP mA L) _ _ _ |- _ =>
        ReturnFrame.read_block H; destruct H as [DRA DOA] end.
      lazymatch goal with H : mem_inv usegs mA |- _ => rename H into MIA end.
      apply AFTER.
      split; [exact DRA|]. split; [exact DOA|]. split; [exact ROOMF|]. split; [eexists; exact FR|]. split; [exact STKA|]. split; [exact MU|]. split; [exact WM| exact MIA].
Qed.
End BLOCKSG3.
