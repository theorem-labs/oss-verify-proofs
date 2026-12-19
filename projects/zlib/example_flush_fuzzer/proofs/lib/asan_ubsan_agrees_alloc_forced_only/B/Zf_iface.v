(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-12. Use the common stream state and cursor contracts. *)
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.Contracts.Stream Require Private Buffers Segment.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Frame Cells Step Arr Exec ImageA RzCPS.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Canon Stdio ZApi ZHarness ZInst ZApiC ZInstC ZApiF ZHarnessF.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require ZIface ZApiInst.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_unwind_chain RT_iface D_iface D_defs D_kit D_libiface L_libA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Export Zlib_iface.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).

(* flush's 1.4 ASan image *)
Definition e_test_flush : Z := 0x84c74.
Definition e_test_sync : Z := 0x85138.
Definition e_fuzz_flush : Z := 0x855c0.
Definition ZHF_DATA_A : Z := 0x5f9ce0.       (* static const uint8_t *data *)
Definition ZHF_DATALEN_A : Z := 0x5f9cc0.    (* static size_t dataLen *)
(* return sites of the calls test_flush / test_sync make (objdump of the 1.4 ASan symbol build) *)
Definition ZHF_TF_DINIT_RA : Z := 0x84de4.
Definition ZHF_TF_DEFL1_RA : Z := 0x84e34.
Definition ZHF_TF_DEFL2_RA : Z := 0x84e70.
Definition ZHF_TF_DEND_RA : Z := 0x84e80.
Definition ZHF_TS_IINIT_RA : Z := 0x852ac.
Definition ZHF_TS_INFL1_RA : Z := 0x852c4.
Definition ZHF_TS_ISYNC_RA : Z := 0x852d8.
Definition ZHF_TS_INFL2_RA : Z := 0x852e8.
Definition ZHF_TS_IEND_RA : Z := 0x85300.
(* return sites in LLVMFuzzerTestOneInput *)
Definition ZHF_FZ_TF_RA : Z := 0x85644.
Definition ZHF_FZ_TS_RA : Z := 0x85658.

(* credit costs (rt_credit units), as large's ZA_* / ZHL_* *)
Definition ZF_BLK_COST : Z := 134217728.
Definition ZF_DINIT_COST : Z := 5 * ZF_BLK_COST + 16.
Definition ZF_DEFL_COST (ain : Z) : Z := 3 * ((49152 + 3 * (65798 + ain)) / 49149) + 64.
Definition ZF_IINIT_COST : Z := ZF_BLK_COST + 16.
Definition ZF_INFLATE_COST (ain aout : Z) : Z := 2 * ain + aout + 64.
Definition ZF_ISYNC_COST (ain : Z) : Z := 2 * ain + 64.
Definition ZF_MAXN : Z := 100 + 2 * (2 * ZF_MAX).    (* a bound for comprLen; compressBound n <= 2 n for n >= 1 *)
Definition ZHF_TF_COST : Z := 1 + ZF_DINIT_COST + 2 * ZF_DEFL_COST ZF_MAXN + ZA_END_COST.
Definition ZHF_TS_COST : Z := 1 + ZF_IINIT_COST + 2 * ZF_BLK_COST + ZF_ISYNC_COST ZF_MAXN
                              + 2 * ZF_INFLATE_COST ZF_MAXN ZF_MAX + ZA_END_COST.
Definition ZHF_TEST_STACK : Z := 0x1000 + ZA_STACK.

Section DEndF.
Variable RT : rt_sig.
Variable R : zrepsA.
Definition deflateEnd_cpsF : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (S As Aw Ap Ah Ab : Z) (base : list (Z * Z)) (ds : DS the_zapi) (ni ai ti no ao to : Z) (p1 p2 : list byte) (lo : Z),
  fdfs_only PMc -> mat_stable PMc ->
  a0 = wz S -> tp = wz TP_A ->
  rw_cells bsegs m S (zs_pub ni ai ti no ao to p1 p2) ->
  zr_dA R m S (d_chunks As Aw Ap Ah Ab) ds -> rt_live RT Σ = d_chunks As Aw Ap Ah Ab ++ base ->
  strm_ok RT Σ m S -> za_env RT Σ m sp lo -> ZA_END_COST <= rt_credit RT Σ ->
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_deflateEnd m)))
    (fun c => exists (Σ' : rts RT),
       ASTA RT Σ' PMc (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint (d_end the_zapi ds)) m' ms
         /\ rt_after_f RT Σ' (bv_unsigned sp) lo m m'
         /\ rt_pres_fp base (rt_frames RT Σ) (bv_unsigned sp) [(S, S + ZS_SIZEOF)] m m'
         /\ Segment.close_output (rw_cells bsegs m' S) CB C8 to) c
       /\ rt_live RT Σ' = base /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_credit RT Σ - ZA_END_COST <= rt_credit RT Σ').
End DEndF.

#[local] Transparent the_zapiC.
Definition zf_dtin (ds : DSC the_zapiC) : Z := ZIface.zs_total_in (ZApiInst.dz_z ds).
Definition zf_dtout (ds : DSC the_zapiC) : Z := ZIface.zs_total_out (ZApiInst.dz_z ds).
Definition ZF_DEFLC_COST : Z := 256.
Section DeflF.
Variable RT : rt_sig.
Variable R : zrepsA.
Definition deflate_cpsF : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (S NI NO : Z) (ch : list (Z * Z)) (inp oldc : list Z) (ds : DSC the_zapiC) (ao flush : Z) (p1 p2 : list byte) (lo : Z),
  fdfs_only PMc -> mat_stable PMc ->
  a0 = wz S -> a1 = wz flush -> tp = wz TP_A -> (flush = Z_NO_FLUSH \/ flush = Z_FINISH \/ flush = Z_FULL_FLUSH) ->
  rw_cells bsegs m S (zs_pub NI (zlength inp) (zf_dtin ds) NO ao (zf_dtout ds) p1 p2) ->
  zr_dA R m S ch ds -> (forall c, In c ch -> In c (rt_live RT Σ)) ->
  strm_ok RT Σ m S -> za_env RT Σ m sp lo -> LIB_A m ->
  bytes_at bsegs m NI (to_bytes inp) -> Forall (fun c => 0 <= c < 256) inp -> 0 < NI -> in_chunk (rt_live RT Σ) NI (zlength inp) ->
  bytes_at bsegs m NO (to_bytes oldc) -> zlength oldc = ao -> 0 < NO -> in_chunk (rt_live RT Σ) NO ao ->
  (forall c, In c ch -> fst c + snd c <= NO \/ NO + ao <= fst c) -> (forall c, In c ch -> fst c + snd c <= NI \/ NI + zlength inp <= fst c) ->
  (NI + zlength inp <= NO \/ NO + ao <= NI) ->
  zlength inp <= ZC_MAX -> 0 <= ao < 2^31 ->
  0 <= zf_dtin ds -> zf_dtin ds + zlength inp < 2^63 -> 0 <= zf_dtout ds -> zf_dtout ds + ao < 2^63 ->
  ZF_DEFLC_COST <= rt_credit RT Σ ->
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_deflate m)))
    (fun c => exists (Σ' : rts RT) (p1' p2' : list byte),
       let '(ds', consumed, bs, rc) := dc_deflate the_zapiC inp ds ao flush in
       ASTA RT Σ' PMc (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint rc) m' ms
         /\ rt_after RT Σ' (bv_unsigned sp) lo m m'
         /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp)
              ([(S, S + ZS_SIZEOF); (NO, NO + zlength bs)] ++ map (fun c => (fst c, fst c + snd c)) ch) m m'
         /\ 0 <= consumed <= zlength inp /\ zlength bs <= ao /\ Forall (fun c => 0 <= c < 256) bs
         /\ zf_dtin ds' = zf_dtin ds + consumed /\ zf_dtout ds' = zf_dtout ds + zlength bs
         /\ Segment.push
          (fun i a t o b z => rw_cells bsegs m' S (zs_pub i a t o b z p1' p2'))
          (Private.shadow in_live (zr_dA R) (zr_dA_frame R) S ch ds') m'
          NI (zlength inp) NO ao consumed (zlength bs) (zf_dtin ds') (zf_dtout ds')
          (fun xs => bytes_at bsegs m' NO (to_bytes xs)) zstore oldc bs) c
       /\ za_same RT Σ Σ' ZF_DEFLC_COST).
End DeflF.

Section WithZa.
Variable za : zapiF.
Section ZhfIface.
Variable RT : rt_sig.
Variable OUT_rep : stdout_st -> mem -> Prop.
Variable ERR_rep : mem -> Prop.
Variable IO_FP : list (Z * Z).

Definition zhf_env (Σ : rts RT) (m : mem) (sp : word) (lo : Z) : Prop :=
  ART RT Σ m /\ mem_inv bsegs m /\ stk bsegs m lo (bv_unsigned sp)
  /\ rt_sp0 RT Σ - STACK_WIN <= lo /\ lo + ZHF_TEST_STACK <= bv_unsigned sp
  /\ bv_unsigned sp + 16 <= USTACK_TOP /\ bv_unsigned sp mod 16 = 0 /\ bv_unsigned sp <= rt_sp0 RT Σ
  /\ rt_frames RT Σ = [] /\ io_ssp m.

Definition zhf_stderr_ok : Prop := forall (Σ1 : rts RT) (m1 : mem), ART RT Σ1 m1 -> stderr_cells m1.

(* the statics test_flush reads: data / dataLen *)
Definition zhf_statics (m : mem) (D n : Z) : Prop :=
  rw_cells bsegs m ZHF_DATA_A [C8 (wz D)] /\ rw_cells bsegs m ZHF_DATALEN_A [C8 (wz n)].

(* int test_flush (unsigned char *compr, z_size_t *comprLen): the compr buffer C of cl bytes (calloc'd zeros),
   comprLen at P (a size_t cell), the data D of n bytes.  Output: test_flush_pure's stderr bytes on fd 2; after it,
   C holds the pure model's buffer and *P its comprLen. *)
Definition rtest_flush_cpsA : Prop :=
  forall (Σ : rts RT) F0 fs0 (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (C P D n cl : Z) (d : list Z) (lo : Z),
  fd_lookup F0 (Z_to_bv 64 2) = Some (FdChannel (Z_to_bv 64 2)) ->
  a0 = wz C -> a1 = wz P -> tp = wz TP_A ->
  ZF_MIN <= n <= ZF_MAX -> zlength d = n -> Forall (fun b => 0 <= b < 256) d -> cl = CLENF za n ->
  zhf_statics m D n -> bytes_at bsegs m D (to_bytes d) -> 0 < D -> in_chunk (rt_live RT Σ) D n ->
  bytes_at bsegs m C (to_bytes (zrepeat 0 cl)) -> 0 < C -> In (C, cl) (rt_live RT Σ) ->
  P = bv_unsigned sp + 8 -> rw_cells bsegs m P [C8 (wz cl)] -> zhf_stderr_ok ->
  (C + cl <= D \/ D + n <= C) -> (P + 8 <= C \/ C + cl <= P) ->
  ERR_rep m -> zhf_env Σ m sp lo -> LIB_A m ->
  Z.of_nat (length (rt_live RT Σ)) + 5 <= LIVE_MAX -> ZHF_TF_COST <= rt_credit RT Σ ->
  let '(msg, clen', buf) := test_flush_pure za d cl in
  cpsE bsegs (ASTA RT Σ (PMfd F0 fs0) (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_test_flush m)))
    (evw 2 msg)
    (fun c => exists (Σ' : rts RT) (leaked : list (Z * Z)) (v : word),
       ASTA RT Σ' (PMfd F0 fs0) (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v m' ms
            /\ rt_after_f RT Σ' (bv_unsigned sp) lo m m'
            /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) ([(C, C + cl); (P, P + 8)] ++ IO_FP) m m'
            /\ bytes_at bsegs m' C (to_bytes buf)
            /\ rw_cells bsegs m' P [C8 (wz clen')]
            /\ ERR_rep m' /\ (forall so, OUT_rep so m -> OUT_rep so m')) c
       /\ rt_live RT Σ' = leaked ++ rt_live RT Σ /\ Z.of_nat (length leaked) <= 5 /\ (forall p n, In (p, n) leaked -> 0 < n)
       /\ rt_frames RT Σ' = [] /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_credit RT Σ - ZHF_TF_COST <= rt_credit RT Σ').

(* int test_sync (unsigned char *compr, size_t comprLen, unsigned char *uncompr, size_t uncomprLen) *)
Definition rtest_sync_cpsA : Prop :=
  forall (Σ : rts RT) F0 fs0 (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (C U cl clen n : Z) (comp uc : list Z) (lo : Z),
  fd_lookup F0 (Z_to_bv 64 2) = Some (FdChannel (Z_to_bv 64 2)) ->
  a0 = wz C -> a1 = wz clen -> a2 = wz U -> a3 = wz n -> tp = wz TP_A ->
  ZF_MIN <= n <= ZF_MAX -> cl = CLENF za n -> 2 <= clen <= cl ->
  bytes_at bsegs m C (to_bytes comp) -> zlength comp = cl -> Forall (fun b => 0 <= b < 256) comp -> 0 < C -> In (C, cl) (rt_live RT Σ) ->
  bytes_at bsegs m U (to_bytes uc) -> zlength uc = n -> 0 < U -> In (U, n) (rt_live RT Σ) ->
  (U + n <= C \/ C + cl <= U) -> zhf_stderr_ok ->
  ERR_rep m -> zhf_env Σ m sp lo ->
  In [ZA_IINIT_RA; bv_unsigned ra] SITE_TRACES ->
  In [ZA_UPDW_RA; ZHF_TS_INFL1_RA; bv_unsigned ra] SITE_TRACES -> In [ZA_UPDW_RA; ZHF_TS_INFL2_RA; bv_unsigned ra] SITE_TRACES ->
  bv_unsigned s0 <= bv_unsigned sp ->
  Z.of_nat (length (rt_live RT Σ)) + 3 <= LIVE_MAX -> ZHF_TS_COST <= rt_credit RT Σ ->
  cpsE bsegs (ASTA RT Σ (PMfd F0 fs0) (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_test_sync m)))
    (evw 2 (test_sync_pure za comp clen n))
    (fun c => exists (Σ' : rts RT) (leaked : list (Z * Z)) (v : word),
       ASTA RT Σ' (PMfd F0 fs0) (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v m' ms
            /\ rt_after_f RT Σ' (bv_unsigned sp) lo m m'
            /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) ([(U, U + n)] ++ IO_FP) m m'
            /\ ERR_rep m' /\ (forall so, OUT_rep so m -> OUT_rep so m')) c
       /\ rt_live RT Σ' = leaked ++ rt_live RT Σ /\ Z.of_nat (length leaked) <= 2 /\ (forall p n, In (p, n) leaked -> 0 < n)
       /\ rt_frames RT Σ' = [] /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_credit RT Σ - ZHF_TS_COST <= rt_credit RT Σ').

End ZhfIface.
End WithZa.
