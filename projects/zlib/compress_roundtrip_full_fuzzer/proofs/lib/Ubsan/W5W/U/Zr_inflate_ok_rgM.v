(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5W (pc-inflate           , the UBSan bridge,                s1): the U twin of                           md5                                  by                   , then by hand where marked [U]. *)
(* W5N (                  , the iinit re-point,           s3): twin of unit-d's                           md5                                 ; 3-way merged with                          (N4 + N6 + W6); module paths of W5N's files and twins moved W5R / W6 -> W5N (                     ). Edits marked [RG]. *)
(* [RG] merged by git merge-file          base = unit-d's r6 W5R/P/Zr_inflate_ok_fl.v, ours = W5N/P/Zr_inflate_ok_fl.v (N4 + N6 + W6), theirs = this file; 2 conflicts resolved by hand (headers; the Requires: theirs' rg chain plus N6's Zn_infl_harms). *)
(* W5N (                  , N4: inflate at every window 8..15 and the header window 0): copy of                          md5                                 ; module paths of the copied set moved to W5N (                  ). N4's window edits are marked [N4]. *)
(* unit-d            (W6 restate,          ): copy of                           md5                                  by                   ; module paths of the W6 cone moved W5R -> W6 (4 refs); flush bound 0..4 -> 0..6 (0). *)
(* unit-d            (          s1, the inflate totals lift): Zr_inflate_ok_rg.v md5                                  over Zr_inflate_top_rgM, proving Zr_infl_rgM.inflate_stmtGR_PM (no total bounds), by                       with                       NEW file. *)
(* unit-d            (M0 inflate / the streaming bridge): inflate on a stream at every flush 0..4, window 15, in REGION
   form (Zr_infl_rg.inflate_stmtGR_P): inflate_okGR_P from Zr_inflate_top_rg.top_stmtR, the assembly of
   Zr_inflate_ok_fl.inflate_okGR_fl with the input at P and the room at Q. NEW file. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.Stdio ubsan_halts.Spec.Prog ubsan_halts.Spec.ZTarget ubsan_halts.Spec.Target ubsan_halts.Spec.ZApi
  ubsan_halts.Spec.ZHarness ubsan_halts.Spec.ZInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Malloc.MallocBlocks
  ubsan_halts.Malloc.Malloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMalloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Drv_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.F_fwrite.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Z_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Z_infl_defs2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Zg_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Z_infl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Zg_infl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zg_zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Zg_infl_arms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Zg_infl_arms_have.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5W.U.Z_itab.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Zg_updwin_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Zg_updwin_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Z_infl_leave.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Z_infl_leave2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_infl_top_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Z_inflate_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Z_inflate_mem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Zg_inflate_mem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5W.U.Zr_infl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5W.U.Zr_infl_fl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5W.U.Zr_infl_rg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5W.U.Zr_infl_rgM.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5W.U.Zr_inflate_top_rgM.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5W.U.Zn_infl_harms.   (* [N6] the
  gzip header's nine arms *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.InflateState ubsan_halts.Z.InflateArms ubsan_halts.Z.Inflate ubsan_halts.Z.HarnessSmall
  ubsan_halts.Z.RefInflateSafeD ubsan_halts.Z.RefInflateSafeTY. From
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZG.RefInflateEqS. From
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflate_runA
  ubsan_halts.Z.RefUpdWin1 ubsan_halts.Z.RefInflateRel. From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib
    Require Import ubsan_halts.ZG.RefInflateEqB
  ubsan_halts.ZG.InflateFrameIn. From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
    ubsan_halts.Z.ZApiInst. From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
    ubsan_halts.ZG.ZTaintI.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
#[local] Transparent the_zapi.

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Section OK.
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis HFRAME : RHEAP_frame_stmt.
  Hypothesis HBR : RHEAP_block_range_stmt.
  Hypothesis HND : RHEAP_blocks_nodup_stmt.
  Hypothesis HBD : RHEAP_blocks_disjoint_stmt.
  Hypothesis INFFAST : inflate_fast_stmt.
  Hypothesis ADLER32 : adler32_stmt.
  Hypothesis UPDW_HAVE : updwin_have_stmt.
  Hypothesis UPDW_BLOCK : updwin_ret_block_stmt.
  Variable R : zreps.
  Hypothesis ER : zr_i R = zr_i_def.

  Theorem inflate_okGR_PM : inflate_stmtGR_PM R.
  Proof.
    unfold inflate_stmtGR_PM. intros fl. intros until canary.
    intros HFL ENV PUB ZR INC CARR CBYT INU UARR LUC RTI1 RTIB RTI2 RNO RTO1 RTO2 SEPCU SIF LOSP SP16 FRM0 -> ->.
    pose proof (arms_okg_of fl HFL inflate_table_proof INFFAST ADLER32) as ARMS.
    pose proof (harms_ok_all fl) as HARMS.   (* [N6] *)
    rewrite ER in ZR. destruct ZR as (s_a & L0 & w' & sp' & ES & EL & HW & HR & HI & HA & HP).
    destruct (iblocks_inv _ _ _ _ _ _ _ _ _ _ EL) as (-> & -> & EAs & EAw).   (* [N4] window sizes in the block lists *)
    (* [N4] PATIq's window bits (8..15, or the header window 0), top_stmtR's HWBR; [N6] PATIq0 (its window-0 disjunct
       at every wrap 5..7, [N4b]) or a gzip header's PATIqh (8..15) *)
    assert (HWBR : 8 <= is_wbits s_a <= 15 \/ (is_flags s_a = -1 /\ is_window_blk s_a = None /\ is_wsize s_a = 0
                      /\ ((is_mode s_a = HEAD /\ is_wbits s_a = 0) \/ (is_mode s_a = BAD /\ (is_wbits s_a = 0 \/ 16 <= is_wbits s_a <= 23))))).
    { destruct HP as ([(_ & [RW|RW] & _)|(_ & RW & _)] & _);   (* [U] PATIq carries bk_ok *)   (* [N4b] *) [left; exact RW| right; exact (proj2 RW)| left; exact RW]. }   (* [N7] *)
    assert (HWBW : w <> None -> 8 <= is_wbits s_a <= 15).   (* [N4] a window: 8..15 *)
    { intros NE. destruct HWBR as [RW|(_ & NW & _)]; [exact RW| exfalso; apply NE; apply HW; exact NW]. }
    rewrite EL in ENV. rewrite EAs in *.
    apply (IREPq_relay m L0 s_a _ P Q) in HR. rewrite ES, EAs in HR. destruct HR as [HZQ HIST].
    unfold the_zapi in *. cbn [i_total_in i_total_out zinst] in *.
    pose proof (ZIface.zlength_nonneg inp) as LN.
    eapply (top_stmtR MALLOC HFRAME HBR HND HBD ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m s LB S P Q inp old is
              w Aw sp_ As p1 p2 lo B errv canary s_a (il_Aw L0) (ZIface.zlength inp) aout fl);
      try eassumption; try reflexivity; try lia.
  Qed.
End OK.
End WithCeiling0.
