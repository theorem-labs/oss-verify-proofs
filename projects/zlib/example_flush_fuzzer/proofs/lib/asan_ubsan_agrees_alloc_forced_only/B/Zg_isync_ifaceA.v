(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim ZApi ZHarness ZInst.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState Inflate InflateSync ZApiInst ZSyncInst ZSyncRel.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout RT_iface D_defs D_kit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_irep.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit ZA_env ZA_ienv Z_zriAF.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(** flush B's inflateSync (riscv64-linux-gnu-nm on the symbolized 1.4 ASan + UBSan image: 0xa4830, size 0x8b0) *)
Definition e_inflateSync : Z := 0xa4830.

Section Stmts.
Variable RT : rt_sig.

Definition inflateSync_cpsF : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (S C cl As : Z) (w : option Z) (base : list (Z * Z)) (comprc : list Z) (is : istream)
         (ain no ao : Z) (p1 p2 : list byte) (lo : Z),
  fdfs_only PMc -> mat_stable PMc ->
  a0 = wz S -> tp = wz TP_A ->
  rw_cells bsegs m S (zs_pub (C + zs_total_in (iz_z is)) ain (zs_total_in (iz_z is)) no ao (zs_total_out (iz_z is)) p1 p2) ->
  zr_iAF m S (i_chunks w As) is -> rt_live RT Σ = i_chunks w As ++ base ->
  strm_ok RT Σ m S -> za_env RT Σ m sp lo ->
  bytes_at bsegs m C (to_bytes comprc) -> Forall (fun c => 0 <= c < 256) comprc -> zlength comprc = cl -> 0 < C -> in_chunk base C cl ->
  0 <= zs_total_in (iz_z is) -> 0 <= ain -> zs_total_in (iz_z is) + ain <= cl -> ain < 2^31 ->
  is_flags (iz_s is) = 0 -> is_mode (iz_s is) <> DICT -> is_mode (iz_s is) <> MEM -> is_bits (iz_s is) < 40 ->
  (length (rt_frames RT Σ) < FRAMES_MAX)%nat -> 1 <= rt_credit RT Σ ->
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_inflateSync m)))
    (fun cf => exists (Σ' : rts RT) (p1' p2' : list byte),
       let '(is', ai', rc) := zi_sync comprc is ain in
       ASTA RT Σ' PMc (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint rc) m' ms
         /\ rt_after RT Σ' (bv_unsigned sp) lo m m'
         /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp)
              ([(S, S + ZS_SIZEOF)] ++ map (fun c => (fst c, fst c + snd c)) (i_chunks w As)) m m'
         /\ rw_cells bsegs m' S (zs_pub (C + zs_total_in (iz_z is')) ai' (zs_total_in (iz_z is')) no ao (zs_total_out (iz_z is')) p1' p2')
         /\ (rc = Z_OK -> zr_iAF m' S (i_chunks w As) is')) cf
       /\ rt_live RT Σ' = rt_live RT Σ /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_credit RT Σ - 1 <= rt_credit RT Σ').
End Stmts.
