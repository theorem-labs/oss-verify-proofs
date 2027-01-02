(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5V.U.DA_BdTailG - the U twin (UBSan round-trip image RtImageU) of plain live                    (md5 of record in the unit table),
    drafted by                           r2            (          s3   , step 2): imports to the U kits; the
    deflate() register file is the s3-free [deflR3] (W5V/U/Z_defl_kitG3; s2, s5 .. s8 fixed as in W5V);
    image proofs stubbed; addresses and U-only premises by hand from the GzUW donor (w5u/guw1, RT
    addresses).  NEW. *)

(** * ZL2D6.DA_BdTailG — geometry unit (mmap-port's template r2) of live ZL2D6.DA_BdTail (md5                                 ), drafted by
                       (                       ,           s4); the window / hash / lit_bufsize sizes are
    the section's WS HS LB.  NEW; live DA_BdTail unchanged. *)
(* D6 wrap-any carry (                       ,                ) of rtw/ZL2D3/DA_BdTail.v md5                                   my carried D3 / D4 modules -> ZL2D6, the patched kit cone -> W5G; wrap premises dropped by hand where marked *)
(*              D3 port (                     ) of live GzDA/DA_BdTail.v md5                                  onto rt292 *)
(** * GzDA.DA_BdTail: the end of deflate()'s block_done arm,         to the avail_out test

    flush_pending(strm), then [if (strm->avail_out == 0) { s->last_flush = -1; return Z_OK; }]: every flush's
    block_done arm ([DA_Model.bd_st]) ends here.  Taken from the tail of [P.Zg_defl_blocks.defl_bstate]'s
    Z_BLOCK arm, for any state. *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_defl_blocks.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.Deflate ubsan_halts.Z.SendModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_defl_kitG3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_defl_armsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_flushpendG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Zg_defl_blocksG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Zg_defl_arms3G.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section BDTAIL.
Variables (L : dlay) (WS HS LB : Z) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : defl_ctxG L WS HS LB inp rest0 lo r me.
Hypothesis HTFB : tr_flush_bits_stmtG.

Lemma bd_tailG : forall (Q : machine_state -> Prop) (X2 : deflate_state)
    (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y28 y29 y30 y31 : word) (m : mem),
  DINVG L WS HS LB rest0 lo r me X2 m -> 0 <= cs_avail_out (ds_strm X2) < 2^31 -> fp_ok X2 -> ds_lit_bufsize X2 = LB ->
  Box (length (cs_out_rev (ds_strm (flush_pending X2))) <= length rest0)%nat ->
  0 <= cs_avail_out (ds_strm (flush_pending X2)) < 2^31 ->
  (cs_avail_out (ds_strm (flush_pending X2)) = 0 -> DKEG3 L WS HS LB rest0 lo r F fc me Q (wz 0) (set_last_flush (flush_pending X2) (-1))) ->
  (cs_avail_out (ds_strm (flush_pending X2)) <> 0 -> DKSG3 L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Ubsan.s_deflate + 0xfec)%Z) (flush_pending X2)) ->
  evt usegs Q (MS (deflR3 L flush r y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y28 y29 y30 y31)
                  F (wz (symaddr (Symbols.Ubsan.s_deflate + 0xfd4)%Z)) fc None m (seg_rom usegs)).
Proof using All.
  intros until m. intros DI RAO FPOK LBS ROOMF RAOF KB0 KB1.
  pose proof CTX as CTX'. destruct CTX' as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in LOsp.
  pose proof DI as (DR & SZ & DOUT & ROOM & FR & STK & MU & WM & MI).
  lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.
  unfold deflR3. unfold defl_frame in FR. unfold defl_WG in MU.
  zs.
  assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -64)) = bv_unsigned (r_sp r) + -64) by (apply unsigned_lit; lia).
  pose proof (proj2 (stk_split usegs _ _ (bv_unsigned (r_sp r) + -64) _ STK ltac:(lia))) as STKB. (* mmap-port 1.4: deflate()'s stack ends at sp - 56; the call takes lo .. sp - 64 *)
  zstep. call (flush_pending_specG HTFB L WS HS LB X2 rest0 (zlength inp) lo).
  1:{ exact DR. } 1:{ exact SZ. } 1:{ exact DOUT. } 1:{ exact MI. } 1:{ rewrite ESP. exact (proj1 (stk_split usegs _ _ (bv_unsigned (r_sp r) + -64) _ STK ltac:(lia))). } 1:{ rewrite ESP. lia. } 1:{ rewrite ESP. unfold dlay_belowG. lia. }
  1:{ exact IO. } 1:{ exact FPOK. } 1:{ exact RAO. } 1:{ exact (unbox _ ROOMF). } 1:{ reflexivity. }
  name_mem mD.
  lazymatch goal with H : stk usegs mD lo _ |- _ => rename H into STKF end. rewrite ESP in STKF.
  lazymatch goal with H : DREPG mD L _ |- _ => rename H into DRF end.
  lazymatch goal with H : dszG (flush_pending _) _ _ _ |- _ => rename H into SZF end.
  lazymatch goal with H : dout mD L _ _ |- _ => rename H into DOF end.
  assert (DIF : DINVG L WS HS LB rest0 lo r me (flush_pending X2) mD).
  { split; [exact DRF|]. split; [exact SZF|]. split; [exact DOF|]. split; [exact ROOMF|]. split; [exact FR|]. split; [first [exact STKF | exact (stk_merge usegs _ lo (bv_unsigned (r_sp r) + -64) (bv_unsigned (r_sp r) + -56) STKF STKB ltac:(lia))]|]. split; [exact MU|]. split; [exact WM| eassumption]. }
  pose proof DRF as [ZSF _]. open_zs ZSF.
  zs. zs. zs. zstep. if_cases KA1; zify_cond KA1; rewrite ?unsigned_lit in KA1 by lia.
  - rewrite KA1. eapply (defl_lf0gG3 L WS HS LB flush inp rest0 lo r F fc me CTX Q (flush_pending X2)); [exact DIF| exact (KB0 KA1)].
  - unfold DKSG3, deflR3 in KB1. eapply (KB1 ltac:(lia)). exact DIF.
Qed.
End BDTAIL.
