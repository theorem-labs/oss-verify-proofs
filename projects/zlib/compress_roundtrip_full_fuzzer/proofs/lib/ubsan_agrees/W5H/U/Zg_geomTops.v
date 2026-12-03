(** * W5H.U.Zg_geomTops — deflate_slow and deflate_fast at every deflateInit2 geometry AND wrap 2, CLOSED over the
      U G layer, on the UBSan round-trip image (                  ; the U twin of plain                  ).

    Plain closes [deflate_slow_stmtgG] / [deflate_fast_stmtgG] (W5G/P/Z_defl_ifaceGw) from        's geometry units,
    fill_window over adler32, _tr_flush_block under build_tree, and _tr_flush_bits.  The U twin is the same assembly:
    [W5H.U.Zg_slowG.deflate_slow_specgG] / [W5H.U.Zg_fastG.deflate_fast_specgG] take [fill_window_stmtgG]
    ([W5H.U.Zg_fwG.fill_window_specgG] over the U [adler32_g]), the UBSan sites' [tr_flush_block_stmtEG]
    ([Z_tr_fb11G.tr_flush_block_of_entryG] of [tr_flush_block_specUG] under [Z_tr_bt19G.build_tree_specG]) and
    [tr_flush_bits_stmtG] ([Z_tr_bitsG.tr_flush_bits_specG]).  The two closures are written with [eapply], so they
    do not depend on whether the section lemma [tr_flush_block_specUG] takes its build_tree hypothesis (a DEV STUB
    does not; its proof will).  Print Assumptions on them lists the open units until they are proved.  NEW. *)

From Stdlib Require Import ZArith.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_adler32.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_trees_ifaceG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_trees_ifaceGE.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_ifaceG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5H.U.Z_defl_ifaceGw.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_bt_ifaceG.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_bitsG.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_bt19G.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_fb11G.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5H.U.Zg_fwG.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5H.U.Zg_slowG.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5H.U.Zg_fastG.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5H.U.Zg_stoG.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_storedG.

Lemma tr_flush_block_closedEG : tr_flush_block_stmtEG.
Proof.
  eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_fb11G.tr_flush_block_of_entryG.
  first [ exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_fb11G.tr_flush_block_specUG
                   OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_bt19G.build_tree_specG)
        | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_fb11G.tr_flush_block_specUG ].
Qed.

Lemma fill_window_closedgG : fill_window_stmtgG.
Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5H.U.Zg_fwG.fill_window_specgG adler32_g). Qed.

(** The two machine walks at every geometry and wrap 2, closed over the U callee contracts. *)
Lemma deflate_slow_closedG : deflate_slow_stmtgG.
Proof.
  exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5H.U.Zg_slowG.deflate_slow_specgG fill_window_closedgG
           tr_flush_block_closedEG OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_bitsG.tr_flush_bits_specG).
Qed.

Lemma deflate_fast_closedG : deflate_fast_stmtgG.
Proof.
  exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5H.U.Zg_fastG.deflate_fast_specgG fill_window_closedgG
           tr_flush_block_closedEG OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_bitsG.tr_flush_bits_specG).
Qed.

(** deflate_stored at every geometry and wrap 2 (plain closes it in its own file; the U twin closes it here too). *)
Lemma deflate_stored_closedG : deflate_stored_stmtG.
Proof.
  exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5H.U.Zg_stoG.deflate_stored_specG
           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_storedG.tr_stored_block_specG
           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_bitsG.tr_flush_bits_specG adler32_g).
Qed.
