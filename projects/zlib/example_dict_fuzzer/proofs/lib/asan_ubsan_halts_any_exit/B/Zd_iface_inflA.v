(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
(* Modified by Theorem Labs, 2026-12. Use the common stream state and cursor contracts. *)
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.Contracts.Stream Require Private Dictionary.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Prelim ZApi ZHarness ZInst.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZProg ZIface InflateState Inflate HarnessSmall ZApiInst ZInflDict.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_cache_defs R_isPoisoned R_unwind_chain RT_iface D_defs D_kit Zlib_iface.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
#[local] Transparent the_zapi.

Definition e_inflateSetDictionary : Z := 0xa5b70.
Definition ZDA_ISD_RA_ADL0 : Z := 0xa5d1c.
Definition ZDA_ISD_RA_ADL1 : Z := 0xa5d30.
Definition ZDA_ISD_RA_UPDW : Z := 0xa5d74.
Definition ZDA_ISD_EPI : Z := 0xa53cc.

Definition ZA_ISETDICT_COST : Z := 0.

Section Stmts.
Variable RT : rt_sig.
Section Api.
Variable R : zrepsA.

Definition isd_wantsA (is : IS za) (dict : list Z) (w : option Z) : bool :=
  zi_setdict_asks is dict && match w with None => true | Some _ => false end.

Definition isd_chkA (is : IS za) : Prop := is_mode (iz_s is) = DICT -> 0 <= is_check (iz_s is) < 2 ^ 32.

Definition inflateSetDictionary_cpsA : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (S D As : Z) (w : option Z) (base : list (Z * Z)) (dict : list Z) (is : IS za)
         (ni ai ti no ao to : Z) (p1 p2 : list byte) (lo : Z),
  fdfs_only PMc -> mat_stable PMc ->
  a0 = wz S -> a1 = wz D -> a2 = wz (zlength dict) -> tp = wz TP_A ->
  rw_cells bsegs m S (zs_pub ni ai ti no ao to p1 p2) ->
  zr_iA R m S (i_chunks w As) is -> rt_live RT Σ = i_chunks w As ++ base ->
  strm_ok RT Σ m S -> za_env RT Σ m sp lo ->
  isd_chkA is ->
  bytes_at bsegs m D (to_bytes dict) -> Forall (fun c => 0 <= c < 256) dict -> zlength dict < 2^31 -> 0 < D -> in_chunk base D (zlength dict) ->
  let wants := isd_wantsA is dict w in
  Z.of_nat (length (rt_live RT Σ)) + 1 <= LIVE_MAX -> mcost (z_wsize za) + ZA_ISETDICT_COST <= rt_credit RT Σ ->
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_inflateSetDictionary m)))
    (fun cf => exists (Σ' : rts RT) (w' : option Z),
       let '(is', rc) := zi_setdict is dict true in
       ASTA RT Σ' PMc (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint rc) m' ms
         /\ rt_after RT Σ' (bv_unsigned sp) lo m m'
         /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (map (fun c => (fst c, fst c + snd c)) (i_chunks w As)) m m'
         /\ Dictionary.install (fun i a t o b z => rw_cells bsegs m' S (zs_pub i a t o b z p1 p2))
             (Private.shadow in_live (zr_iA R) (zr_iA_frame R) S (i_chunks w' As) is') m' ni ai ti no ao to) cf
       /\ (if wants then exists Aw, w' = Some Aw else w' = w)
       /\ rt_live RT Σ' = i_chunks w' As ++ base /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_credit RT Σ - (if wants then mcost (z_wsize za) else 0) - ZA_ISETDICT_COST <= rt_credit RT Σ').
End Api.
End Stmts.
