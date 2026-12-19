(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
(* Modified by Theorem Labs, 2026-12. Use the shared stream result. *)
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.Contracts.Stream Require Segment Private.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Prelim ZApi ZHarness ZInst.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep Z_irep Z_ikit Z_updwin_pure.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Z_infl_defs Z_updwin Zg_infl_iface Zg_zlib_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZProg ZIface InflateState InflateArms Inflate InflateFast InffastSafe RefUpdWin1.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_cache_defs R_isPoisoned R_unwind_chain RT_iface D_defs D_kit D_clx I_lift I_lkit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import ZA_kit ZA_ikit ZA_env ZA_ienv Z_dimgA Z_iimgA Z_updwA Z_updwA2 Z_infl_defsA Z_infl_c_kitA Zg_infl_defsA Zg_infl_ifaceA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section Stmts.
Variable RT : rt_sig.
Section Api.
Variable R : zrepsA.

Definition inflate_cpsGN : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (S C cl U size As : Z) (w : option Z) (base : list (Z * Z)) (comprc uc : list Z) (is : IS za)
         (ain no aout : Z) (p1 p2 : list byte) (lo : Z),
  fdfs_only PMc -> mat_stable PMc ->
  a0 = wz S -> a1 = wz Z_NO_FLUSH -> tp = wz TP_A ->
  rw_cells bsegs m S (zs_pub (C + i_total_in za is) ain (i_total_in za is) (U + no) aout (i_total_out za is) p1 p2) ->
  zr_iA R m S (i_chunks w As) is -> rt_live RT Σ = i_chunks w As ++ base ->
  strm_ok RT Σ m S -> za_env RT Σ m sp lo ->
  (exists ras, In (ZA_UPDW_RA :: bv_unsigned ra :: ras) SITE_TRACES /\ za_chain m sp s0 ras) ->
  bytes_at bsegs m C (to_bytes comprc) -> Forall (fun c => 0 <= c < 256) comprc -> zlength comprc = cl -> 0 < C -> in_chunk base C cl ->
  bytes_at bsegs m U (to_bytes uc) -> zlength uc = size -> 0 < U -> in_chunk base U size ->
  (U + size <= C \/ C + cl <= U) ->
  0 <= i_total_in za is -> 0 <= ain -> i_total_in za is + ain <= cl -> ain < 2^31 ->
  0 <= no -> 0 <= aout -> no + aout <= size -> aout < 2^31 ->
  0 <= i_total_out za is -> i_total_out za is + aout < 2^63 ->
  let wants := i_wantsGA comprc is ain aout w in
  Z.of_nat (length (rt_live RT Σ)) + 1 <= LIVE_MAX -> mcost (z_wsize za) + ZA_INFLATE_COSTG ain aout <= rt_credit RT Σ ->
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_inflate m)))
    (fun cf => exists (Σ' : rts RT) (w' : option Z) (p1' p2' : list byte) (ni' : Z),
       let '(is', ai', ao', bs, rc) := i_inflate za comprc is ain aout true in
       ASTA RT Σ' PMc (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint rc) m' ms
         /\ rt_after RT Σ' (bv_unsigned sp) lo m m'
         /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp)
              ([(S, S + ZS_SIZEOF); (U + no, U + no + aout)] ++ map (fun c => (fst c, fst c + snd c)) (i_chunks w As)) m m'
         /\ Segment.pull
              (fun i a t o b z => rw_cells bsegs m' S (zs_pub i a t o b z p1' p2'))
              (Private.shadow in_live (zr_iA R) (zr_iA_frame R) S (i_chunks w' As) is') m'
              C ni' ai' U no (zlength bs) ao' (i_total_in za is') (i_total_out za is') rc Z_OK
              (fun xs => bytes_at bsegs m' U (to_bytes xs)

                /\ ni' = (C + i_total_in za is) + (ain - ai')
                /\ i_total_out za is' = i_total_out za is + zlength bs
                /\ (i_total_in za is' = i_total_in za is \/ i_total_in za is' = i_total_in za is + (ain - ai')))
              zstore uc bs) cf
       /\ (if wants then exists Aw, w' = Some Aw else w' = w)
       /\ rt_live RT Σ' = i_chunks w' As ++ base /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_credit RT Σ - (if wants then mcost (z_wsize za) else 0) - ZA_INFLATE_COSTG ain aout <= rt_credit RT Σ').

End Api.
End Stmts.
