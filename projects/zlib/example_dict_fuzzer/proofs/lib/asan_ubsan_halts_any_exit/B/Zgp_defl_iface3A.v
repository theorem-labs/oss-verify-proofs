(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
                                                  

(* Modified by Theorem Labs, 2026-12. Share the stream return and frame rules. *)
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.Contracts.Stream Require ReturnFrame.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA Arr RzCPS.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Zp_drep.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Zp_defl_iface Zgp_huff_model Zgp_rle_model.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Zgp_defl_path2 Zgp_defl_path3.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState DeflateLz DeflateBlk Deflate DeflateSafe Trees SendModel FillWinModel RefDeflFastM RefDeflFast6 RefDeflSafeS.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow ZG_dview.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout RT_iface D_defs Zlib_iface ZA_kit ZAp_env Zp_dimgA Zp_trees_iface Zp_defl_iface Zg_fast_fe Zgp_hr_fe.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZGp_drep.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Export Zgp_defl_iface2A.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_Zgp_defl_iface3A () := "C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface3arrC47Corelib4Init9Datatypes3fstC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B?Zgp_defl_ifaceA=ZA_DEFL_COSTGK47Corelib4Init5Logic2eq01I99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P7Zp_drep4dlay00I99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=deflate_state00I47Corelib7Numbers7BinNums1Z00".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Notation defl_pathg3 := OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B.Zgp_defl_path3.defl_pathg3.
Notation huff_safe := P.Zgp_huff_model.huff_safe.
Notation rle_safe := P.Zgp_rle_model.rle_safe.

Definition ZA_DEFLATE_HUFF : Z := 0x8de84.
Definition ZA_DEFLATE_RLE : Z := 0x8e7a4.

Definition ZA_HUFF_STACK : Z := 1536 + RT_STACK.
Definition ZA_RLE_STACK : Z := 1536 + RT_STACK.

Definition ZA_HUFF_COSTG (L : dlay) (d : deflate_state) : Z := za_slow_costg L (ds_lookahead d) (cs_avail_in (ds_strm d)).
Definition ZA_RLE_COSTG (L : dlay) (d : deflate_state) : Z := za_slow_costg L (ds_lookahead d) (cs_avail_in (ds_strm d)).

Lemma ZA_HUFF_COSTG_eq : forall L d, ZA_HUFF_COSTG L d = ZA_DEFL_COSTG L d.
Proof.
ltac2:(KReplay.run1 (kr_t_Zgp_defl_iface3A ()) [] "h01Lh11dp;2p10000p4p70p1001Gp4p710p8g001dj21Tg003Nj20Tg003hg005Cg006lf1f0'1'0W1W0o"). Qed.
Lemma ZA_RLE_COSTG_eq : forall L d, ZA_RLE_COSTG L d = ZA_DEFL_COSTG L d.
Proof.
ltac2:(KReplay.run1 (kr_t_Zgp_defl_iface3A ()) [] "h01Lh11dp;2g001dj21Tg003Nj20Tg003hg005Cg006lf1f0'1'0W1W0o"). Qed.

Section Stmts3.
Variable RT : rt_sig.

Definition deflate_bfn_cpsG (bf : deflate_state -> Z -> deflate_state * block_state) (SAFE : deflate_state -> Z -> Prop)
    (BSOK : nat -> deflate_state -> Z -> Prop) (FE : deflate_state -> Z -> Prop)
    (pc STK : Z) (COST : dlay -> deflate_state -> Z) : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (L : dlay) (d : deflate_state) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z),
  fdfs_only PMc -> mat_stable PMc -> a0 = wz (dl_As L) -> a1 = wz flush -> tp = wz TP_A ->
  DREP haI bsegs m L d -> din bsegs m L inp -> din_tie inp d -> dout bsegs m L rest0 (ds_strm d) ->
  denvA RT Σ m L (bv_unsigned sp) lo -> lo + STK <= bv_unsigned sp -> COST L d <= rt_credit RT Σ ->
  dlay_below L lo (bv_unsigned sp) -> dio_sep haI L (zlength inp) (Z.of_nat (length rest0)) lo ->
  (inp = [] \/ in_chunk (rt_live RT Σ) (dl_NI L) (zlength inp)) -> (rest0 = [] \/ in_chunk (rt_live RT Σ) (dl_NO L) (Z.of_nat (length rest0))) ->
  SAFE d flush -> BSOK (lz_fuel d) d flush -> FE d flush -> 0 <= flush <= 5 ->
  ds_w_size d = dl_ws L -> ds_hash_size d = dl_hs L -> ds_lit_bufsize d = dl_lb L -> ds_sym_end d = 3 * (dl_lb L - 1) -> ds_wrap d <> 2 ->
  cs_avail_in (ds_strm d) < 2^31 -> 0 <= cs_avail_out (ds_strm d) < 2^31 ->
  - 2 <= ds_wrap d <= 2 ->
  ds_wrap d <> 0 ->
  (length (cs_out_rev (ds_strm (fst (bf d flush)))) <= length rest0)%nat ->
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc pc m)))
    (dpostA RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (slow_W L rest0 lo (bv_unsigned sp)) (COST L d) m
            (fun v m' => v = ReturnFrame.status bs_code (bf d flush) /\
               ReturnFrame.block (fun next => DREP haI bsegs m' L next)
                 (fun next => dout bsegs m' L rest0 (ds_strm next)) None (bf d flush))).

Definition deflate_huff_cpsG : Prop := deflate_bfn_cpsG deflate_huff huff_safe hbs_ok huff_fe ZA_DEFLATE_HUFF ZA_HUFF_STACK ZA_HUFF_COSTG.
Definition deflate_rle_cpsG : Prop := deflate_bfn_cpsG deflate_rle rle_safe rbs_ok rle_fe ZA_DEFLATE_RLE ZA_RLE_STACK ZA_RLE_COSTG.

Definition deflate_in_cpsG3 : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (L : dlay) (d : deflate_state) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z),
  fdfs_only PMc -> mat_stable PMc -> a0 = wz (dl_S L) -> a1 = wz flush -> tp = wz TP_A ->
  DREP haI bsegs m L d -> din bsegs m L inp -> dout bsegs m L rest0 (ds_strm d) ->
  denvA RT Σ m L (bv_unsigned sp) lo -> lo + ZA_DEFL_STACK <= bv_unsigned sp -> ZA_DEFL_COSTG L d <= rt_credit RT Σ ->
  dlay_below L lo (bv_unsigned sp) -> dio_sep haI L (zlength inp) (Z.of_nat (length rest0)) lo ->
  (inp = [] \/ in_chunk (rt_live RT Σ) (dl_NI L) (zlength inp)) -> (rest0 = [] \/ in_chunk (rt_live RT Σ) (dl_NO L) (Z.of_nat (length rest0))) ->
  (flush = Z_NO_FLUSH \/ flush = Z_FINISH \/ flush = Z_BLOCK) -> ds_sym_end d = 3 * (dl_lb L - 1) -> 0 <= ds_lookahead d ->
  defl_pathg3 inp flush (deflate_core d flush) (dl_ws L) (dl_hs L) (dl_lb L) d ->
  (length (cs_out_rev (ds_strm (fst (deflate_core d flush)))) <= length rest0)%nat ->
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ZA_DEFLATE m)))
    (dpostA RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (slow_W L rest0 lo (bv_unsigned sp)) (ZA_DEFL_COSTG L d) m
            (fun v m' => v = wz (snd (deflate_core d flush) mod 2^64)
                         /\ DREP haI bsegs m' L (fst (deflate_core d flush)) /\ dout bsegs m' L rest0 (ds_strm (fst (deflate_core d flush))))).

End Stmts3.
