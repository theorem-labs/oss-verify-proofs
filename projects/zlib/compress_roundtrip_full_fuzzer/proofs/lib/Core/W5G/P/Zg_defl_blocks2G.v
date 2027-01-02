(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5G.P.Zg_defl_blocks2G — geometry unit (mmap-port's template r2) of live W5G.P.Zg_defl_blocks2 (md5                                 ), drafted by
                       (                       ,           s4); the window / hash / lit_bufsize sizes are
    the section's WS HS LB.  NEW; live Zg_defl_blocks2 unchanged. *)
(* W5G at zlib 1.4 (                       ,        1.4 round 5): the 1.4 text of W5R/P/Zg_defl_blocks2.v (md5                                 ) with the 1.3.1 W5G wrap-2 edits merged from live W5G/P/Zg_defl_blocks2.v md5                                  (base W5R/P/Zg_defl_blocks2.v md5                                 ); the W5G modules' paths moved to W5G (                   ) *)
(* W5R at 1.4 (                       ,                         after unit-d's               ): copy of                         md5                                 ; module paths of W5P's Z_drep / Z_irep dependents moved to W5R; Z_ZCALLOC / Z_ZCFREE are the harness's 1.4 rt_zalloc         / rt_zfree        . *)
(* w5-carry r2 (unit-d): P/Zg_defl_blocks2.v, source md5                                 , mover md5                                  *)
(* reloc-w5rt d144b6d268246233a93653f937df4c10 *)
                                               
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Contracts.Stream.ReturnFrame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.InitMem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_slow_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_defl_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_defl_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_flushpend.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_defl_arms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_adler32.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Zg_adler32_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_defl_iface2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_defl_path.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Zg_defl_path.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Zg_defl_path2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_defl_blocks.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.Deflate ubsan_halts.Z.SendModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.RefDeflFast6
  ubsan_halts.Z.RefDeflSlow6 ubsan_halts.Z.RefDeflSafeS ubsan_halts.Z.DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_slow_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_defl_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_defl_armsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_flushpendG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Z_defl_ifaceGw.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_defl_blocksG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkMem.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma cfg_cell_fast_atG : forall m a, relro_clean m ->
  (a = (symaddr (Symbols.Plain.s_configuration_table + 0x18)%Z) \/ a = (symaddr (Symbols.Plain.s_configuration_table + 0x28)%Z) \/ a = (symaddr (Symbols.Plain.s_configuration_table + 0x38)%Z)) ->
  rw_cells psegs m a [C8 (wz Z_DEFLATE_FAST)].
Proof.
  intros m a RC Ha. unfold relro_clean, RELRO_LO, RELRO_HI in RC. unfold Z_DEFLATE_FAST.
  pose (cs := [C8 (wz (symaddr Symbols.Plain.s_deflate_fast))]).
  destruct Ha as [-> |[-> | ->]];
  (lazymatch goal with |- rw_cells _ _ ?b _ =>
     apply (ubsan_halts.P.InitMem.rw_cells_recast psegs m b [CB 8 (cells_bytes cs)] cs);
     [ apply (ubsan_halts.P.InitMem.rw_cells_image0 psegs m b (cells_bytes cs));
       [ intros x Hx; apply RC; change (Z.of_nat (length (cells_bytes cs))) with 8 in Hx; lia
       | vm_compute; reflexivity | lia | change (Z.of_nat (length (cells_bytes cs))) with 8; lia ]
     | cbn; repeat split; exact I | vm_compute; reflexivity | reflexivity ] end).
Qed.

Lemma cfg_cell_fastG : forall m lv, relro_clean m -> 1 <= lv <= 3 -> rw_cells psegs m (Z_CFG_TABLE + 16 * lv + 8) [C8 (wz Z_DEFLATE_FAST)].
Proof.
  intros m lv RC H. apply cfg_cell_fast_atG; [exact RC|]. unfold Z_CFG_TABLE.
  assert (C : lv = 1 \/ lv = 2 \/ lv = 3) by lia.
  destruct C as [-> |[-> | ->]]; cbn; tauto.
Qed.

Section BLOCKSG2.
Variables (L : dlay) (WS HS LB : Z) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : defl_ctxG L WS HS LB inp rest0 lo r me.
Hypothesis HTFB : tr_flush_bits_stmtG.
Hypothesis HSTO : deflate_stored_stmtG.
Hypothesis HFAST : deflate_fast_stmtgG.
Hypothesis HSLOW : deflate_slow_stmtgG.

Lemma defl_rung2G : forall (Q : machine_state -> Prop) (X : deflate_state),
  (flush = 0 \/ flush = 4 \/ flush = 5) -> 0 <= ds_level X <= 9 -> 0 <= ds_strategy X <= 1 ->
  din_tie inp X -> ds_w_size X = WS -> ds_hash_size X = HS -> ds_lit_bufsize X = LB -> - 2 <= ds_wrap X <= 2 ->
  cs_avail_in (ds_strm X) < 2^31 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (ds_level X = 0 -> st_entry X /\ ds_pending_buf_size X = 4 * LB) ->
  (1 <= ds_level X <= 3 -> fast_safe X flush) ->
  (4 <= ds_level X -> slow_safe X flush) ->
  Box (length (cs_out_rev (ds_strm (fst (dblk2 X flush)))) <= length rest0)%nat ->
  0 <= cs_avail_out (ds_strm (fst (dblk2 X flush))) < 2^31 ->
  (snd (dblk2 X flush) = need_more -> cs_avail_out (ds_strm (fst (dblk2 X flush))) = 0 -> DKLG L WS HS LB flush rest0 lo r F fc me Q (fst (dblk2 X flush))) ->
  (snd (dblk2 X flush) = need_more -> cs_avail_out (ds_strm (fst (dblk2 X flush))) <> 0 -> DKEG L WS HS LB rest0 lo r F fc me Q (wz 0) (fst (dblk2 X flush))) ->
  (snd (dblk2 X flush) = finish_started -> cs_avail_out (ds_strm (fst (dblk2 X flush))) = 0 -> DKLG L WS HS LB flush rest0 lo r F fc me Q (set_status (fst (dblk2 X flush)) FINISH_STATE)) ->
  (snd (dblk2 X flush) = finish_started -> cs_avail_out (ds_strm (fst (dblk2 X flush))) <> 0 -> DKEG L WS HS LB rest0 lo r F fc me Q (wz 0) (set_status (fst (dblk2 X flush)) FINISH_STATE)) ->
  (snd (dblk2 X flush) = finish_done -> DKG L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Plain.s_deflate + 0xe4c)%Z) (set_status (fst (dblk2 X flush)) FINISH_STATE)) ->
  (snd (dblk2 X flush) = block_done -> flush = 5 /\ fp_ok (fst (dblk2 X flush)) /\ ds_lit_bufsize (fst (dblk2 X flush)) = LB
     /\ Box (length (cs_out_rev (ds_strm (flush_pending (fst (dblk2 X flush))))) <= length rest0)%nat
     /\ 0 <= cs_avail_out (ds_strm (flush_pending (fst (dblk2 X flush)))) < 2^31
     /\ (cs_avail_out (ds_strm (flush_pending (fst (dblk2 X flush)))) = 0 -> DKEG L WS HS LB rest0 lo r F fc me Q (wz 0) (set_last_flush (flush_pending (fst (dblk2 X flush))) (-1)))
     /\ (cs_avail_out (ds_strm (flush_pending (fst (dblk2 X flush)))) <> 0 -> DKG L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Plain.s_deflate + 0xe4c)%Z) (flush_pending (fst (dblk2 X flush))))) ->
  DKG L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Plain.s_deflate + 0xcd4)%Z) X.
Proof.
  intros Q X HFL LV SG TIE EWS EHS LBS WRG RAI RAO SE SAFEF SAFES ROOMF RAO2 KNM0 KNM1 KFS0 KFS1 KFD KBD.
  unfold DKG. intros until m'. intros DI. pose proof DI as (DR & SZ & DOUT & ROOM & FR & STK & MU & WM & MI). rename m' into m.
  pose proof CTX as CTX'. destruct CTX' as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in LOsp.
  assert (RL : relro_clean m) by (apply (defl_relroG L WS HS LB inp rest0 lo r me CTX); exact MU).
  assert (DINm : din m L inp) by (apply (defl_dinG L WS HS LB inp rest0 lo r me CTX); exact MU).
  pose proof DR as DR0. destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1 GEO]. pose proof SZ as (SZw & SZh & SZl). pose proof (geoG_ranges _ GEO) as (Rgw & Rgh & Rgl).
  open_A GA. lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.
  unfold deflR. unfold defl_frame in FR. unfold defl_WG in MU.
  assert (RLV : - 2^31 <= ds_level X < 2^31) by lia. assert (RSG : - 2^31 <= ds_strategy X < 2^31) by lia.
  assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -64)) = bv_unsigned (r_sp r) + -64) by (apply unsigned_lit; lia).
  assert (F05 : 0 <= flush <= 5) by lia.

  assert (AFTER : forall (mA : mem) (y1' y5' y6' y7' y11' y12' y13' y14' y15' y16' y17' y28' y29' y30' y31' : word),
    DINVG L WS HS LB rest0 lo r me (fst (dblk2 X flush)) mA ->
    evt psegs Q (MS (deflR L flush r y1' y5' y6' y7' (wz (bs_code (snd (dblk2 X flush)))) y11' y12' y13' y14' y15' y16' y17' y18 y19 y21 y22 y28' y29' y30' y31')
                    F (wz (symaddr (Symbols.Plain.s_deflate + 0xd44)%Z)) fc None mA (seg_rom psegs))).
  { intros. eapply defl_bstateG; eassumption. }
  zs. zstep. if_cases KL; zify_cond KL; rewrite ?signed_wz in KL by lia.
  -
    destruct (SE ltac:(lia)) as [SEN PBS].
    rewrite (dblk2_stored X flush ltac:(lia)) in *.
    clear GA ZS GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend.
    zs. zstep. call (HSTO L WS HS LB X flush inp rest0 lo).
    1:{ exact DR0. } 1:{ exact SZ. } 1:{ exact DINm. } 1:{ exact TIE. } 1:{ exact DOUT. } 1:{ exact MI. } 1:{ rewrite ESP. exact STK. }
    1:{ rewrite ESP. unfold Z_STORED_STACK. lia. } 1:{ rewrite ESP. Z.div_mod_to_equations. lia. } 1:{ rewrite ESP. unfold dlay_belowG. lia. }
    1:{ exact IO. } 1:{ exact SEN. } 1:{ exact F05. } 1:{ exact PBS. }
    1:{ exact RAI. } 1:{ exact RAO. } 1:{ exact (unbox _ ROOMF). } 1:{ reflexivity. } 1:{ reflexivity. }
    name_mem mA.
    lazymatch goal with H : stk psegs mA _ _ |- _ => rename H into STKA end. rewrite ESP in STKA.
    lazymatch goal with H : ReturnFrame.block (DREPG mA L) _ None _ |- _ =>
      ReturnFrame.read_block H; destruct H as (DRA & SZA & ? & DOA) end.
    zstep. apply AFTER.
    split; [exact DRA|]. split; [exact SZA|]. split; [exact DOA|]. split; [exact ROOMF|]. split; [exact FR|]. split; [exact STKA|]. split; [exact MU|]. split; [exact WM| eassumption].
  -
    zs. zs. zstep. if_cases KS3; zify_cond KS3; rewrite ?signed_wz in KS3 by lia; [exfalso; lia|].
    zs. zstep. if_cases KS2; zify_cond KS2; rewrite ?signed_wz in KS2 by lia; [| exfalso; lia].
    zs. zs. zs. zs.
    rewrite (Z.shiftl_mul_pow2 (ds_level X) 4) by lia. change (2^4) with 16.
    destruct (Z_lt_le_dec (ds_level X) 4) as [LF|LS].
    +
      specialize (SAFEF ltac:(lia)).
      rewrite (dblk2_fast X flush ltac:(lia)) in *.
      pose proof (cfg_cell_fastG m (ds_level X) RL ltac:(lia)) as CFG. unfold Z_CFG_TABLE, Z_DEFLATE_FAST in CFG.
      replace ((symaddr Symbols.Plain.s_configuration_table) + 16 * ds_level X + 8) with ((symaddr Symbols.Plain.s_configuration_table) + ds_level X * 16 + 8) in CFG by lia.
      zs. zs.
      clear GA ZS GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend CFG.
      zstep. call (HFAST L WS HS LB X flush inp rest0 lo).
      1:{ exact DR0. } 1:{ exact SZ. } 1:{ exact DINm. } 1:{ exact TIE. } 1:{ exact DOUT. } 1:{ exact MI. } 1:{ exact RL. } 1:{ rewrite ESP. exact STK. }
      1:{ rewrite ESP. unfold Z_FAST_STACK. lia. } 1:{ rewrite ESP. Z.div_mod_to_equations. lia. } 1:{ rewrite ESP. unfold dlay_belowG. lia. }
      1:{ exact IO. } 1:{ exact SAFEF. } 1:{ exact F05. } 1:{ exact WRG. }
      1:{ exact RAI. } 1:{ exact RAO. } 1:{ exact (unbox _ ROOMF). } 1:{ reflexivity. } 1:{ reflexivity. }
      name_mem mA.
      lazymatch goal with H : stk psegs mA _ _ |- _ => rename H into STKA end. rewrite ESP in STKA.
      lazymatch goal with H : ReturnFrame.block (DREPG mA L) _ None _ |- _ =>
        ReturnFrame.read_block H; destruct H as (DRA & SZA & ? & DOA) end.
      apply AFTER.
      split; [exact DRA|]. split; [exact SZA|]. split; [exact DOA|]. split; [exact ROOMF|]. split; [exact FR|]. split; [exact STKA|]. split; [exact MU|]. split; [exact WM| eassumption].
    +
      specialize (SAFES ltac:(lia)).
      rewrite (dblk2_slow X flush ltac:(lia)) in *.
      pose proof (cfg_cell m (ds_level X) RL ltac:(lia)) as CFG. unfold Z_CFG_TABLE, Z_DEFLATE_SLOW in CFG.
      replace ((symaddr Symbols.Plain.s_configuration_table) + 16 * ds_level X + 8) with ((symaddr Symbols.Plain.s_configuration_table) + ds_level X * 16 + 8) in CFG by lia.
      zs. zs.
      clear GA ZS GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend CFG.
      zstep. call (HSLOW L WS HS LB X flush inp rest0 lo).
      1:{ exact DR0. } 1:{ exact SZ. } 1:{ exact DINm. } 1:{ exact TIE. } 1:{ exact DOUT. } 1:{ exact MI. } 1:{ exact RL. } 1:{ rewrite ESP. exact STK. }
      1:{ rewrite ESP. unfold Z_SLOW_STACK. lia. } 1:{ rewrite ESP. Z.div_mod_to_equations. lia. } 1:{ rewrite ESP. unfold dlay_belowG. lia. }
      1:{ exact IO. } 1:{ exact SAFES. } 1:{ exact F05. } 1:{ exact WRG. }
      1:{ exact RAI. } 1:{ exact RAO. } 1:{ exact (unbox _ ROOMF). } 1:{ reflexivity. } 1:{ reflexivity. }
      name_mem mA.
      lazymatch goal with H : stk psegs mA _ _ |- _ => rename H into STKA end. rewrite ESP in STKA.
      lazymatch goal with H : ReturnFrame.block (DREPG mA L) _ None _ |- _ =>
        ReturnFrame.read_block H; destruct H as (DRA & SZA & ? & DOA) end.
      apply AFTER.
      split; [exact DRA|]. split; [exact SZA|]. split; [exact DOA|]. split; [exact ROOMF|]. split; [exact FR|]. split; [exact STKA|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.
End BLOCKSG2.
