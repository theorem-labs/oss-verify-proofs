(** * W5G.P.ZGS_slowW — the two deflate_slow family statements that change at wrap 2 (            ,           ; D6 at
      every geometry)

    mmap-port's W5R.P.ZGS_slow (rtws1, md5                                 ) freezes the family's statements.  Two of
    them change at wrap 2: [slow_fillg_stmtG] loses [ds_wrap X <> 2] (gzio's wrap-2 patch 430 on Zg_slow_fill), and
    [deflate_slow_specG_stmt] is restated over W5G's [fill_window_stmtgG] / [deflate_slow_stmtgG]
    (W5G.P.Z_defl_ifaceGw).  Every other statement, and the units that prove them, stay W5R.P.ZGS_slow's.  A W5G file
    Requires this module right after W5R.P.ZGS_slow, so these two names shadow W5R's.  NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Lib.Tac asan_agrees.Lib.Image asan_agrees.Lib.ZBridge asan_agrees.Lib.Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Z_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.P.Z_slow_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.P.Z_slow_frame.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Z_slow_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5G.P.Zg_slow_frame.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5G.P.Zg_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Z_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Z_slow_kitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Z_slow_modelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5G.P.Zg_slow_frameG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Z_trees_ifaceG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Z_defl_ifaceG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5G.P.Z_defl_ifaceGw.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.ZGS_slow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Z.ZIface asan_agrees.Z.DeflateState asan_agrees.Z.Trees asan_agrees.Z.DeflateLz asan_agrees.Z.DeflateBlk asan_agrees.Z.DeflateOverlay asan_agrees.Z.SendModel
  asan_agrees.Z.FillWinModel asan_agrees.Z.RefFlushBlk13 asan_agrees.Z.RefDeflFast1 asan_agrees.Z.RefDeflFastM asan_agrees.Z.RefDeflFast6 asan_agrees.Z.RefDeflSlow2 asan_agrees.Z.RefDeflSlow3 asan_agrees.Z.RefDeflSlow5 asan_agrees.Z.RefDeflSlow6
  asan_agrees.Z.RefDeflSafeW asan_agrees.Z.LmatchModel plain_halts.Z.ZCorollaries.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_agrees.ZL2W.RtImage.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(** Zg_slow_fill's [slow_fillg] at wrap 2 (its section hypothesis: fill_window's G contract at wrap 2). *)
Definition slow_fillg_stmtG : Prop :=
  forall (L : dlay) (WS HS LB flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem),
  slow_ctxG L WS HS LB inp rest0 lo r me -> fill_window_stmtgG ->
  forall (Q : machine_state -> Prop) (X : deflate_state)
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x25 x28 x29 x30 x31 : word) (m : mem),
  SINVG L WS HS LB flush rest0 lo r me X m ->
  strip_ok WS HS X flush -> 0 <= flush <= 5 ->
  cs_avail_in (ds_strm X) < 2^31 -> din_tie inp X ->
  (forall X1, st_fill X flush = (X1, Some (LRet need_more)) -> SKretG L WS HS LB flush rest0 lo r F fc me Q 0 X1) ->
  (forall X1, st_fill X flush = (X1, Some LBreak) -> SKG L WS HS LB flush rest0 lo r F fc me Q Z_SLOW_TAIL X1) ->
  (forall X1, st_fill X flush = (X1, None) -> 3 <= ds_lookahead X1 -> KHG L WS HS LB flush rest0 lo r F fc me Q X1) ->
  (forall X1, st_fill X flush = (X1, None) -> ds_lookahead X1 < 3 -> KDG L WS HS LB flush rest0 lo r F fc me Q (prev_st X1)) ->
  evt psegs Q (MS (slowR L r x1 x5 x6 x7 (wz flush) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x25 x28 x29 x30 x31) F (wz Z_SLOW_HEAD) fc None m (seg_rom psegs)).

(** Zg_slow's [deflate_slow_specg] at wrap 2: the family's contract. *)
Definition deflate_slow_specG_stmt : Prop :=
  fill_window_stmtgG -> tr_flush_block_stmtG -> tr_flush_bits_stmtG -> deflate_slow_stmtgG.
