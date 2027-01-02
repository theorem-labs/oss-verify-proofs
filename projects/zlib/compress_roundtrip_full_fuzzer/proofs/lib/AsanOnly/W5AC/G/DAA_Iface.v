(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-12. Share the stream return and frame rules. *)
(* W5AR geo mover (mmap-port           ): W5A/GzDAA/DAA_Iface.v md5                                  *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* w5a-carry (            ): GzDAA/DAA_Iface.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta 4d99903bbafc7f9c5886aef7972d3cf0 *)
(** * GzDAA.DAA_Iface: the statements of deflate_huff and deflate_rle on gzio's ASan image (gzio P2a)

    The twins of tier 1's [A.Zg_defl_iface2A.deflate_fast_cpsG]: the same entry, budget, post and premises, with
    [DAA_Model.huff_safe] / [rle_safe] for [fast_safe].  Both functions call what deflate_fast calls
    (fill_window, _tr_flush_block, _tr_flush_bits, __asan_memcpy) from smaller frames (288 and 272 against
    deflate_fast's 320), so they take deflate_fast's stack bound and runtime budget.  They hold at any wrap:
    read_buf's crc32 arm (the wrap-2 P1 patch) took [ds_wrap d <> 2] off fill_window's statement. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Contracts.Stream.ReturnFrame.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  ubsan_halts.Lib.Arr Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_defl_iface Core.P.Z_defl_path
  Core.P.Zg_defl_path Core.P.Zg_defl_path2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk ubsan_halts.Z.Deflate
  ubsan_halts.Z.DeflateSafe ubsan_halts.Z.Trees ubsan_halts.Z.SendModel ubsan_halts.Z.FillWinModel
  ubsan_halts.Z.RefDeflFastM ubsan_halts.Z.RefDeflFast6 ubsan_halts.Z.RefDeflSafeS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_defl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_defl_iface2A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepGs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZG_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZG_dioG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.Zr_dinit_ifaceAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZAr_envL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZAr_envG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fwmodelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_slowframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fastframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_HfModelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_RlModelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.GzDAA.DAA_Model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation asegs := RtImageA.rta_psegs.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Definition ZA_DEFLATE_HUFF : Z := (symaddr Symbols.Asan.s_deflate_huff).
Definition ZA_DEFLATE_RLE : Z := (symaddr Symbols.Asan.s_deflate_rle).

Definition ZA_HR_STACK : Z := 1536 + RT_STACK.
(* tier 1's W credit (Zg_defl_ifaceA), with each strategy's forced flag *)
Definition ZA_HUFF_COSTG (d : deflate_state) (flush : Z) : Z := za_wpre d (huff_forced d flush).
Definition ZA_RLE_COSTG (d : deflate_state) (flush : Z) : Z := za_wpre d (rle_forced d flush).

Section Stmts.
Context {ALLOC : allocator}.
Variable RT : rt_sig.

Definition deflate_huff_cpsA : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem) (L : dlay) (wsG hsG lbG : Z) (d : deflate_state) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z),
  vmgrow_stable PMc -> mat_stable PMc -> a0 = wz (dl_As L) -> a1 = wz flush -> tp = wz TP_A ->
  DREPAGs haG asegs m L d wsG hsG lbG -> din asegs m L inp -> din_tie inp d -> dout asegs m L rest0 (ds_strm d) ->
  denvAG RT Σ m L wsG hsG lbG (bv_unsigned sp) lo -> lo + ZA_HR_STACK <= bv_unsigned sp -> ZA_HUFF_COSTG d flush <= rt_credit RT Σ ->
  dlay_belowAG L wsG hsG lbG lo (bv_unsigned sp) -> dio_sepAG haG L wsG hsG lbG (zlength inp) (Z.of_nat (length rest0))
    lo (bv_unsigned sp) ->
  (inp = [] \/ in_chunk (rt_live RT Σ) (dl_NI L) (zlength inp) \/ in_stk RT Σ (bv_unsigned sp) (dl_NI L) (zlength inp)) -> (rest0 = [] \/ in_chunk (rt_live RT Σ) (dl_NO L) (Z.of_nat (length rest0))) ->
  huff_safe d flush -> 0 <= flush <= 5 ->
  ds_w_size d = wsG -> ds_hash_size d = hsG -> ds_lit_bufsize d = lbG -> ds_sym_end d = (lbG - 1) * 3 ->
  0 <= ds_sym_next d -> 0 <= ds_match_available d ->
  0 <= cs_avail_in (ds_strm d) < 2^31 -> 0 <= cs_avail_out (ds_strm d) < 2^31 ->
  (length (cs_out_rev (ds_strm (fst (deflate_huff d flush)))) <= length rest0)%nat ->
  - 2 <= ds_wrap d <= 2 ->  (* [14] wrap's range (          s6): the 1.4 FLUSH_BLOCK(s, 1) reads s->wrap *)
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ZA_DEFLATE_HUFF m)))
    (dpostA RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (slow_W L wsG hsG lbG rest0 lo (bv_unsigned sp))
            (Z.min (za_wpost d (fst (deflate_huff d flush)) (huff_forced d flush)) (ZA_HUFF_COSTG d flush)) m
            (fun v m' => v = ReturnFrame.status bs_code (deflate_huff d flush) /\
               ReturnFrame.block (fun next => DREPAGs haG asegs m' L next wsG hsG lbG)
                 (fun next => dout asegs m' L rest0 (ds_strm next)) None (deflate_huff d flush))).

Definition deflate_rle_cpsA : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem) (L : dlay) (wsG hsG lbG : Z) (d : deflate_state) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z),
  vmgrow_stable PMc -> mat_stable PMc -> a0 = wz (dl_As L) -> a1 = wz flush -> tp = wz TP_A ->
  DREPAGs haG asegs m L d wsG hsG lbG -> din asegs m L inp -> din_tie inp d -> dout asegs m L rest0 (ds_strm d) ->
  denvAG RT Σ m L wsG hsG lbG (bv_unsigned sp) lo -> lo + ZA_HR_STACK <= bv_unsigned sp -> ZA_RLE_COSTG d flush <= rt_credit RT Σ ->
  dlay_belowAG L wsG hsG lbG lo (bv_unsigned sp) -> dio_sepAG haG L wsG hsG lbG (zlength inp) (Z.of_nat (length rest0))
    lo (bv_unsigned sp) ->
  (inp = [] \/ in_chunk (rt_live RT Σ) (dl_NI L) (zlength inp) \/ in_stk RT Σ (bv_unsigned sp) (dl_NI L) (zlength inp)) -> (rest0 = [] \/ in_chunk (rt_live RT Σ) (dl_NO L) (Z.of_nat (length rest0))) ->
  rle_safe d flush -> 0 <= flush <= 5 ->
  ds_w_size d = wsG -> ds_hash_size d = hsG -> ds_lit_bufsize d = lbG -> ds_sym_end d = (lbG - 1) * 3 ->
  0 <= ds_sym_next d -> 0 <= ds_match_available d ->
  0 <= cs_avail_in (ds_strm d) < 2^31 -> 0 <= cs_avail_out (ds_strm d) < 2^31 ->
  (length (cs_out_rev (ds_strm (fst (deflate_rle d flush)))) <= length rest0)%nat ->
  - 2 <= ds_wrap d <= 2 ->  (* [14] wrap's range (          s6): the 1.4 FLUSH_BLOCK(s, 1) reads s->wrap *)
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ZA_DEFLATE_RLE m)))
    (dpostA RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (slow_W L wsG hsG lbG rest0 lo (bv_unsigned sp))
            (Z.min (za_wpost d (fst (deflate_rle d flush)) (rle_forced d flush)) (ZA_RLE_COSTG d flush)) m
            (fun v m' => v = ReturnFrame.status bs_code (deflate_rle d flush) /\
               ReturnFrame.block (fun next => DREPAGs haG asegs m' L next wsG hsG lbG)
                 (fun next => dout asegs m' L rest0 (ds_strm next)) None (deflate_rle d flush))).

End Stmts.
