(* CLONE at zlib DEFAULT allocator words, haR -> haI in code only (pc-inflate                         ,                  (R)): from W5AR/G/Zg_defl_iface2A.v md5                                 ; global table               (6 hits); per-file table -. Comments below are the source's, unchanged. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* W5AR geo mover (mmap-port           ): W5A/A/Zg_defl_iface2A.v md5                                  *)
(* w5a-carry (            ): A/Zg_defl_iface2A.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta 07a4904f39cc4313ed45cc48a55e33a0 *)
(* [comment removed for export] *)

(* Modified by Theorem Labs, 2026-12. Share the stream return and frame rules. *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Contracts.Stream Require ReturnFrame.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac ImageA Arr RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.P.Z_kit plain_halts.P.Z_dview asan_agrees.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P Require Z_defl_iface Z_defl_path Zg_defl_path Zg_defl_path2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface DeflateState DeflateLz DeflateBlk Deflate DeflateSafe Trees SendModel FillWinModel RefDeflFastM RefDeflFast6 RefDeflSafeS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_env.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_defl_iface.
Require Export OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_ifaceA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_drepGs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_dioG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.Zr_dinit_ifaceAR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_envL.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_envG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_fwmodelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_slowframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_fastframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImageA.
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Notation defl_pathg2 := P.Zg_defl_path2.defl_pathg2.

Definition ZA_DEFLATE_FAST : Z := 0x91758.

Definition ZA_FAST_STACK : Z := 1536 + RT_STACK.

Definition ZA_FAST_COSTG (d : deflate_state) (flush : Z) : Z := za_wpre d (fast_forced d flush).

Section Stmts2.
Variable RT : rt_sig.

Definition deflate_fast_cpsG : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem) (L : dlay) (wsG hsG lbG : Z) (d : deflate_state) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z),
  vmgrow_stable PMc -> mat_stable PMc -> a0 = wz (dl_As L) -> a1 = wz flush -> tp = wz TP_A ->
  DREPAGs haI asegs m L d wsG hsG lbG -> din asegs m L inp -> din_tie inp d -> dout asegs m L rest0 (ds_strm d) ->
  denvAG RT Σ m L wsG hsG lbG (bv_unsigned sp) lo -> lo + ZA_FAST_STACK <= bv_unsigned sp -> ZA_FAST_COSTG d flush <= rt_credit RT Σ ->
  dlay_belowAG L wsG hsG lbG lo (bv_unsigned sp) -> dio_sepAG haI L wsG hsG lbG (zlength inp) (Z.of_nat (length rest0)) lo (bv_unsigned sp) ->
  (inp = [] \/ in_chunk (rt_live RT Σ) (dl_NI L) (zlength inp) \/ in_stk RT Σ (bv_unsigned sp) (dl_NI L) (zlength inp)) -> (rest0 = [] \/ in_chunk (rt_live RT Σ) (dl_NO L) (Z.of_nat (length rest0))) ->
  fast_safe d flush -> 0 <= flush <= 5 ->
  ds_w_size d = wsG -> ds_hash_size d = hsG -> ds_lit_bufsize d = lbG -> ds_sym_end d = (lbG - 1) * 3 ->
  0 <= ds_sym_next d -> 0 <= ds_match_available d ->
  0 <= cs_avail_in (ds_strm d) < 2^31 -> 0 <= cs_avail_out (ds_strm d) < 2^31 ->
  (length (cs_out_rev (ds_strm (fst (deflate_fast d flush)))) <= length rest0)%nat ->
  - 2 <= ds_wrap d <= 2 ->  (* [14] wrap's range (          s6): the 1.4 FLUSH_BLOCK(s, 1) reads s->wrap *)
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ZA_DEFLATE_FAST m)))
    (dpostA RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (slow_W L wsG hsG lbG rest0 lo (bv_unsigned sp))
            (Z.min (za_wpost d (fst (deflate_fast d flush)) (fast_forced d flush)) (ZA_FAST_COSTG d flush)) m
            (fun v m' => v = ReturnFrame.status bs_code (deflate_fast d flush) /\
               ReturnFrame.block (fun next => DREPAGs haI asegs m' L next wsG hsG lbG)
                 (fun next => dout asegs m' L rest0 (ds_strm next)) None (deflate_fast d flush))).

Definition deflate_in_cpsG2 : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem) (L : dlay) (wsG hsG lbG : Z) (d : deflate_state) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z),
  vmgrow_stable PMc -> mat_stable PMc -> a0 = wz (dl_S L) -> a1 = wz flush -> tp = wz TP_A ->
  DREPAGs haI asegs m L d wsG hsG lbG -> din asegs m L inp -> dout asegs m L rest0 (ds_strm d) ->
  denvAG RT Σ m L wsG hsG lbG (bv_unsigned sp) lo -> lo + ZA_DEFL_STACK <= bv_unsigned sp -> ZA_DEFL_COSTG d flush <= rt_credit RT Σ ->
  dlay_belowAG L wsG hsG lbG lo (bv_unsigned sp) -> dio_sepAG haI L wsG hsG lbG (zlength inp) (Z.of_nat (length rest0)) lo (bv_unsigned sp) ->
  (inp = [] \/ in_chunk (rt_live RT Σ) (dl_NI L) (zlength inp) \/ in_stk RT Σ (bv_unsigned sp) (dl_NI L) (zlength inp)) -> (rest0 = [] \/ in_chunk (rt_live RT Σ) (dl_NO L) (Z.of_nat (length rest0))) ->
  (flush = Z_NO_FLUSH \/ flush = Z_FINISH \/ flush = Z_BLOCK) -> ds_sym_end d = (lbG - 1) * 3 -> 0 <= ds_lookahead d ->
  0 <= ds_sym_next d -> 0 <= ds_match_available d ->
  defl_pathg2 inp flush (deflate_core d flush) d ->
  (* gzio (io_in): input pending means an input to read (next_in may be NULL only with avail_in = 0) *)
  (cs_avail_in (ds_strm d) <> 0 -> 0 < zlength inp) ->
  (length (cs_out_rev (ds_strm (fst (deflate_core d flush)))) <= length rest0)%nat ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ZA_DEFLATE m)))
    (dpostA RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (slow_W L wsG hsG lbG rest0 lo (bv_unsigned sp))
            (za_wpost d (fst (deflate_core d flush)) (defl_forced_core d flush)) m
            (fun v m' => v = wz (snd (deflate_core d flush) mod 2^64)
                         /\ DREPAGs haI asegs m' L (fst (deflate_core d flush)) wsG hsG lbG /\ dout asegs m' L rest0 (ds_strm (fst (deflate_core d flush))))).

End Stmts2.
