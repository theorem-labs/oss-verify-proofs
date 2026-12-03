(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA Arr RzCPS.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_defl_iface Z_defl_path.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Zg_defl_path Zg_defl_path2 Zg_defl_path3.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState DeflateLz DeflateBlk Deflate DeflateSafe Trees SendModel FillWinModel RefDeflFastM RefDeflFast6 RefDeflSafeS.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow ZG_dview.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout RT_iface D_defs Zlib_iface ZA_kit ZA_env Z_dimgA Z_trees_iface Z_defl_iface Zg_fast_fe.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_drep.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Export Zg_defl_ifaceA Zg_defl_iface2A.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Notation defl_pathg3 := OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B.Zg_defl_path3.defl_pathg3.

Section Stmts3.
Variable RT : rt_sig.

Definition deflate_in_cpsG3 : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (L : dlay) (d : deflate_state) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z),
  fdfs_only PMc -> mat_stable PMc -> a0 = wz (dl_S L) -> a1 = wz flush -> tp = wz TP_A ->
  DREP haI bsegs m L d -> din bsegs m L inp -> dout bsegs m L rest0 (ds_strm d) ->
  denvA RT Σ m L (bv_unsigned sp) lo -> lo + ZA_DEFL_STACK <= bv_unsigned sp -> ZA_DEFL_COSTG d <= rt_credit RT Σ ->
  dlay_below L lo (bv_unsigned sp) -> dio_sep haI L (zlength inp) (Z.of_nat (length rest0)) lo ->
  (inp = [] \/ in_chunk (rt_live RT Σ) (dl_NI L) (zlength inp)) -> (rest0 = [] \/ in_chunk (rt_live RT Σ) (dl_NO L) (Z.of_nat (length rest0))) ->
  (flush = Z_NO_FLUSH \/ flush = Z_FINISH \/ flush = Z_BLOCK \/ flush = Z_FULL_FLUSH) -> ds_sym_end d = 49149 -> 0 <= ds_lookahead d ->
  defl_pathg3 inp flush (deflate_core d flush) d ->
  (length (cs_out_rev (ds_strm (fst (deflate_core d flush)))) <= length rest0)%nat ->
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ZA_DEFLATE m)))
    (dpostA RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (slow_W L rest0 lo (bv_unsigned sp)) (ZA_DEFL_COSTG d) m
            (fun v m' => v = wz (snd (deflate_core d flush) mod 2^64)
                         /\ DREP haI bsegs m' L (fst (deflate_core d flush)) /\ dout bsegs m' L rest0 (ds_strm (fst (deflate_core d flush))))).

(* the widening is conservative: G3 gives G2 *)
Lemma in_cpsG2_of_G3 : deflate_in_cpsG3 -> deflate_in_cpsG2 RT.
Proof.
  intros H. unfold deflate_in_cpsG2. intros until lo. intros FDO MST A0 A1 TP DR DI DO ENV STK CR BEL IO INO ONO HFL SYE LA PATH ROOM.
  apply (H Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m L d flush inp rest0 lo
           FDO MST A0 A1 TP DR DI DO ENV STK CR BEL IO INO ONO); [| exact SYE| exact LA| | exact ROOM].
  - destruct HFL as [E|[E|E]]; [left| right; left| right; right; left]; exact E.
  - exact (OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B.Zg_defl_path3.path3_of_path2 inp flush _ d PATH).
Qed.

End Stmts3.
