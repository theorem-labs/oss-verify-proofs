(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*              (       , RT-both carry share): W5B/GzIA/IB_Reset.v from live:BOBGzIB/IB_Reset.v, source md5                                  *)
(* B14 combined 1.4 edition (            ,           , DEV;                   ; the (B) ruling, as ASan 1.4's IA_Reset
   (          s8a)): not ported: ir_w (gzio's inflateReset walk over the 1.3.1 code; no citer at 1.4; the 1.3.1 text
   keeps it).  Its round-trip 1.4 form is GzIA/IB_ResetR's ir_wR.  Every other name is kept; IB_IRESET is already the
   1.4 entry,        . *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(** * GzIB.IB_Reset: inflateReset(strm) on gzio_fuzzer's both image, as inflateReset2(strm, 31) tail-calls it (B5,
    lps-gzio-model           )

    inflateReset (       ) on the both image, inflateResetKeep inlined (GzIA.IA_Reset's walk on the ASan image, with
    one difference: total_in / total_out / msg are zeroed by three shadow-checked stores, not by __asan_memset, so
    there is one walk, entry to return).  The state checks twice, wsize / whave / wnext = 0, total = 0, total_out,
    total_in, msg = 0, adler = wrap & 1 = 0 (wrap 6), then mode HEAD, last 0, havedict 0, flags -1, dmax 32768, head
    NULL, hold 0, bits 0, next = distcode = lencode = codes, sane 1, back -1; Z_OK.  UBSan adds the stream's and the
    state's alignment checks and a NULL check of the state. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBLib.ZZExN.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep Asan.P.Z_dinit_kit Asan.P.Z_dinit_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.Deflate
  ubsan_halts.Z.RefDeflateInitLib ubsan_halts.Z.FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_clx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_libiface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.L_libA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview Asan.A.ZG_drep
  Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_adler32.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZG_dinit_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_dresetA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.GzIA.IB_Kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.GzIA.IB_Init.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Local Notation bosegs := RtImageB.rtb_psegs.
(* GzBO.BOImage dropped: bosegs is RtImageB.rtb_psegs below *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz | ib_solve_load_shz | solve_load_shlit ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.simpl_sizes ::=
  simpl_sizes_goal.
Local Notation wz := (Z_to_bv 64).

Definition IB_IRESET : Z := (symaddr Symbols.AsanUbsan.s_inflateReset).

(** inflateReset's 16-byte frame: its first 8 bytes unused, then ra *)
Definition ir_saved (j : list byte) (ra : word) : list cell := [CB 8 j; C8 ra].

(** the stream with its last 24 bytes cut at adler (data_type, adler, reserved); and after inflateReset (total_in /
    total_out / msg / adler zero: GzI.GiEnd's [gi_privG] cells) *)
Definition ir_strm3 (ni ai ti no ao to : Z) (p1 p2 : list byte) (A : Z) (jdt jad jrs : list byte) : list cell :=
  zs_pub ni ai ti no ao to p1 p2 ++ [C8 (wz 0); C8 (wz A); C8 (wz ZA_ZCALLOC); C8 (wz ZA_ZCFREE); C8 (wz 0); CB 8 jdt; CB 8 jad; CB 8 jrs].
Definition ir_strm4 (ni ai no ao : Z) (p1 p2 : list byte) (A : Z) (jdt jrs : list byte) : list cell :=
  zs_pub ni ai 0 no ao 0 p1 p2 ++ [C8 (wz 0); C8 (wz A); C8 (wz ZA_ZCALLOC); C8 (wz ZA_ZCFREE); C8 (wz 0); CB 8 jdt; C8 (wz 0); CB 8 jrs].

(** GzIA.IA_Reset's arithmetic lemmas and branch tactics (the mode check's [lw] / [addw]) *)
Lemma ir_sx32_wz : forall v, - 2^31 <= v < 2^31 -> sx32 (wz v) = wz v.
Proof.
  intros v Hv. unfold sx32. apply bv_eq. rewrite !Z_to_bv_unsigned. f_equal.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul Z.div].
  change (2 ^ 31) with 2147483648 in Hv. change (4294967296 / 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.

Lemma ir_swrap32_sub : forall x k c, c = 18446744073709551616 - k -> 0 <= k < 2^31 -> - 2^31 <= x - k < 2^31 -> bv_swrap 32 (x + c) = x - k.
Proof.
  intros x k c -> Hk H. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul Z.div].
  change (2 ^ 31) with 2147483648 in H, Hk. change (4294967296 / 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.

Local Ltac ir_br_norm := unfold bv_eqb, bv_ltu, bv_lts, bv_leu; rewrite ?unsigned_lit by lia.
Local Ltac ir_br_false := lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => replace c with false; [cbv iota| symmetry; ir_br_norm; solve_cond_rec] end.
(** the mode check, [lw] of mode HEAD (16180) through the [bgeu 32] / [bltu 31]: falls through *)
Local Ltac ir_mode_head := zstep; try (rewrite (ir_sx32_wz 16180) by lia).
Local Ltac ir_mode_sub := try (rewrite (ir_swrap32_sub 16180 16180 _ eq_refl) by lia).

