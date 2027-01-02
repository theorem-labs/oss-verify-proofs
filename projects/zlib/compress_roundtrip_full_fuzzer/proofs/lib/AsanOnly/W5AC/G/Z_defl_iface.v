(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5AR geo mover (mmap-port           ): W5A/A/Z_defl_iface.v md5                                  *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* w5a-carry (            ): A/Z_defl_iface.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta 2ce4289817f0850121a5e91bf49ae536 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  ubsan_halts.Lib.Arr Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_defl_iface Core.P.Z_defl_path.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk ubsan_halts.Z.Deflate
  ubsan_halts.Z.DeflateSafe ubsan_halts.Z.FillWinModel ubsan_halts.Z.RefDeflFastM ubsan_halts.Z.RefDeflSlow6.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Notation din_tie := P.Z_defl_iface.din_tie.
Notation defl_path := P.Z_defl_path.defl_path.
Notation bs_code := P.Z_defl_iface.bs_code.

Definition ZA_FILL_WINDOW : Z := (symaddr Symbols.Asan.s_fill_window).
Definition ZA_FLUSH_PENDING : Z := (symaddr Symbols.Asan.s_flush_pending).
Definition ZA_DEFLATE_SLOW : Z := 0x92ebc.
Definition ZA_LONGEST_MATCH : Z := (symaddr Symbols.Asan.s_longest_match).
Definition ZA_DEFLATE : Z := (symaddr Symbols.Asan.s_deflate).

Definition ZA_FW_STACK : Z := 512 + RT_STACK.
Definition ZA_FP_STACK : Z := 128 + RT_STACK.
Definition ZA_LM_STACK : Z := 144.
Definition ZA_SLOW_STACK : Z := 1536 + RT_STACK.
Definition ZA_DEFL_STACK : Z := 2048 + RT_STACK.
Definition ZA_FW_COST : Z := 0.
Definition ZA_FP_COST : Z := 0.
Definition ZA_SLOW_COST : Z := 24.
Definition ZA_DEFL_COST : Z := 48.

Definition fw_W (L : dlay) (wsG hsG lbG : Z) (lo sp : Z) : list (Z * Z) :=
  [(lo, sp); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + DS_SIZE); (dl_Aw L, dl_Aw L + (2 * wsG));
   (dl_Ap L, dl_Ap L + (2 * wsG)); (dl_Ah L, dl_Ah L + (2 * hsG))].
Definition fp_W (L : dlay) (wsG hsG lbG : Z) (rest0 : list byte) (lo sp : Z) : list (Z * Z) :=
  [(lo, sp); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + DS_SIZE); (dl_Ab L, dl_Ab L + (4 * lbG)); (dl_NO L, dl_NO L + Z.of_nat (length rest0))].
Definition slow_W (L : dlay) (wsG hsG lbG : Z) (rest0 : list byte) (lo sp : Z) : list (Z * Z) :=
  [(lo, sp); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + DS_SIZE); (dl_Aw L, dl_Aw L + (2 * wsG));
   (dl_Ap L, dl_Ap L + (2 * wsG)); (dl_Ah L, dl_Ah L + (2 * hsG)); (dl_Ab L, dl_Ab L + (4 * lbG));
   (dl_NO L, dl_NO L + Z.of_nat (length rest0))].

Section Stmts.
Context {ALLOC : allocator}.
Variable RT : rt_sig.

Definition fill_window_cpsA : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem) (L : dlay) (wsG hsG lbG : Z) (d : deflate_state) (inp : list Z) (nout lo : Z),
  vmgrow_stable PMc -> mat_stable PMc -> a0 = wz (dl_As L) -> tp = wz TP_A ->
  DREPAGs haG asegs m L d wsG hsG lbG -> din asegs m L inp -> din_tie inp d ->
  denvAG RT Σ m L wsG hsG lbG (bv_unsigned sp) lo -> lo + ZA_FW_STACK <= bv_unsigned sp -> ZA_FW_COST <= rt_credit RT Σ ->
  dlay_belowAG L wsG hsG lbG lo (bv_unsigned sp) -> dio_sepAG haG L wsG hsG lbG (zlength inp) nout lo (bv_unsigned sp)
    -> (inp = [] \/ in_chunk (rt_live RT Σ) (dl_NI L) (zlength inp) \/ in_stk RT Σ (bv_unsigned sp) (dl_NI L) (zlength
    inp)) ->
  fw_wf wsG hsG d -> ds_insert d = 0 -> ds_wrap d <> 2 -> cs_avail_in (ds_strm d) <= 1 ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ZA_FILL_WINDOW m)))
    (dpostA RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (fw_W L wsG hsG lbG lo (bv_unsigned sp)) ZA_FW_COST m
            (fun _ m' => DREPAGs haG asegs m' L (fill_window d) wsG hsG lbG)).

Definition flush_pending_cpsA : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem) (L : dlay) (wsG hsG lbG : Z) (d : deflate_state) (rest0 : list byte) (nin lo : Z),
  vmgrow_stable PMc -> mat_stable PMc -> a0 = wz (dl_S L) -> tp = wz TP_A ->
  DREPAGs haG asegs m L d wsG hsG lbG -> dout asegs m L rest0 (ds_strm d) ->
  denvAG RT Σ m L wsG hsG lbG (bv_unsigned sp) lo -> lo + ZA_FP_STACK <= bv_unsigned sp -> ZA_FP_COST <= rt_credit RT Σ ->
  dlay_belowAG L wsG hsG lbG lo (bv_unsigned sp) -> dio_sepAG haG L wsG hsG lbG nin (Z.of_nat (length rest0)) lo
    (bv_unsigned sp) ->
  (rest0 = [] \/ in_chunk (rt_live RT Σ) (dl_NO L) (Z.of_nat (length rest0))) ->
  fp_ok d -> ds_lit_bufsize d * 4 = 4 * lbG -> 0 <= cs_avail_out (ds_strm d) < 2^31 ->
  (length (cs_out_rev (ds_strm (flush_pending d))) <= length rest0)%nat ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ZA_FLUSH_PENDING m)))
    (dpostA RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (fp_W L wsG hsG lbG rest0 lo (bv_unsigned sp)) ZA_FP_COST m
            (fun _ m' => DREPAGs haG asegs m' L (flush_pending d) wsG hsG lbG /\ dout asegs m' L rest0 (ds_strm
              (flush_pending d)))).

Definition deflate_slow_cpsA : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem) (L : dlay) (wsG hsG lbG : Z) (d : deflate_state) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z),
  vmgrow_stable PMc -> mat_stable PMc -> a0 = wz (dl_As L) -> a1 = wz flush -> tp = wz TP_A ->
  DREPAGs haG asegs m L d wsG hsG lbG -> din asegs m L inp -> din_tie inp d -> dout asegs m L rest0 (ds_strm d) ->
  denvAG RT Σ m L wsG hsG lbG (bv_unsigned sp) lo -> lo + ZA_SLOW_STACK <= bv_unsigned sp -> ZA_SLOW_COST <= rt_credit RT Σ ->
  dlay_belowAG L wsG hsG lbG lo (bv_unsigned sp) -> dio_sepAG haG L wsG hsG lbG (zlength inp) (Z.of_nat (length rest0))
    lo (bv_unsigned sp) ->
  (inp = [] \/ in_chunk (rt_live RT Σ) (dl_NI L) (zlength inp) \/ in_stk RT Σ (bv_unsigned sp) (dl_NI L) (zlength inp)) -> (rest0 = [] \/ in_chunk (rt_live RT Σ) (dl_NO L) (Z.of_nat (length rest0))) ->
  slow_safe d flush -> (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
  ds_w_size d = wsG -> ds_hash_size d = hsG -> ds_lit_bufsize d = lbG -> ds_sym_end d = (lbG - 1) * 3 -> ds_insert d = 0 -> ds_wrap d <> 2 ->
  cs_avail_in (ds_strm d) <= 1 -> 0 <= cs_avail_out (ds_strm d) < 2^31 ->
  (length (cs_out_rev (ds_strm (fst (deflate_slow d flush)))) <= length rest0)%nat ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ZA_DEFLATE_SLOW m)))
    (dpostA RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (slow_W L wsG hsG lbG rest0 lo (bv_unsigned sp)) ZA_SLOW_COST m
            (fun v m' => v = wz (bs_code (snd (deflate_slow d flush)))
                         /\ DREPAGs haG asegs m' L (fst (deflate_slow d flush)) wsG hsG lbG /\ dout asegs m' L rest0
                           (ds_strm (fst (deflate_slow d flush))))).

Definition deflate_in_cpsA : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem) (L : dlay) (wsG hsG lbG : Z) (d : deflate_state) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z),
  vmgrow_stable PMc -> mat_stable PMc -> a0 = wz (dl_S L) -> a1 = wz flush -> tp = wz TP_A ->
  DREPAGs haG asegs m L d wsG hsG lbG -> din asegs m L inp -> dout asegs m L rest0 (ds_strm d) ->
  denvAG RT Σ m L wsG hsG lbG (bv_unsigned sp) lo -> lo + ZA_DEFL_STACK <= bv_unsigned sp -> ZA_DEFL_COST <= rt_credit RT Σ ->
  dlay_belowAG L wsG hsG lbG lo (bv_unsigned sp) -> dio_sepAG haG L wsG hsG lbG (zlength inp) (Z.of_nat (length rest0))
    lo (bv_unsigned sp) ->
  (inp = [] \/ in_chunk (rt_live RT Σ) (dl_NI L) (zlength inp) \/ in_stk RT Σ (bv_unsigned sp) (dl_NI L) (zlength inp)) -> (rest0 = [] \/ in_chunk (rt_live RT Σ) (dl_NO L) (Z.of_nat (length rest0))) ->
  (flush = Z_NO_FLUSH \/ flush = Z_FINISH) -> ds_sym_end d = (lbG - 1) * 3 ->
  defl_path inp flush (deflate_core d flush) d ->
  (length (cs_out_rev (ds_strm (fst (deflate_core d flush)))) <= length rest0)%nat ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ZA_DEFLATE m)))
    (dpostA RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (slow_W L wsG hsG lbG rest0 lo (bv_unsigned sp)) ZA_DEFL_COST m
            (fun v m' => v = wz (snd (deflate_core d flush) mod 2^64)
                         /\ DREPAGs haG asegs m' L (fst (deflate_core d flush)) wsG hsG lbG /\ dout asegs m' L rest0
                           (ds_strm (fst (deflate_core d flush))))).

End Stmts.
