(* reloc-zl14c ae87199feb2ee4e68d10d41a1672ee19 *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

(* Modified by Theorem Labs, 2026-12. Use the common stream state and cursor contracts. *)
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.Contracts.Stream Require Private Buffers Segment Progress.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Frame Cells Step Arr Exec ImageA RzCPS.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Canon Stdio ZApi ZHarness ZInst ZApiL ZHarnessL ZInstL.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require ZIface ZApiInst.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.B Require Import Layout R_unwind_chain RT_iface D_defs D_kit D_libiface L_libA.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.B Require Export Zlib_iface.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Zl_iface () := "C46Stdlib5Lists4List2hdI47Corelib4Init5Logic2eq00C47Corelib4Init5Logic6eq_indC47Corelib4Init5Logic9False_indC56Stdlib6ZArith6BinInt1Z3addK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z2leI47Corelib4Init9Datatypes:comparison00K47Corelib4Init9Datatypes:comparison02K47Corelib4Init9Datatypes:comparison03I47Corelib4Init5Logic5False00I47Corelib4Init5Logic4True00K47Corelib4Init5Logic4True01c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8Zl_iface;ZHL_TD_COSTc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8Zl_iface;ZHL_TI_COSTK47Corelib7Numbers7BinNums8positive03c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8Zl_iface7ZLN_MAXC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B:D_libiface9FUZZ_COST".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).

Definition e_test_large_deflate : Z := 0x84d00.
Definition e_test_large_inflate : Z := 0x8524c.

Definition e_deflateParams : Z := 0x87a70.

Definition ZHL_FZ_TI_RA : Z := 0x85704.
Definition ZHL_TI_INFL_RA : Z := 0x853d4.

Definition AL_N_DEFLATEINIT : Z := 0x20fa0.
Definition AL_N_DEFLATE1 : Z := 0x20fc0.
Definition AL_GREEDY : Z := 0x20fe0.
Definition AL_N_DEFLATE2 : Z := 0x21020.
Definition AL_N_DEFLATE3 : Z := 0x21040.
Definition AL_FINISH : Z := 0x21060.
Definition AL_N_DEFLATEEND : Z := 0x210c0.
Definition AL_N_INFLATEINIT : Z := 0x210e0.
Definition AL_N_INFLATE : Z := 0x21100.
Definition AL_N_INFLATEEND : Z := 0x21120.
Definition AL_FMT_BAD : Z := 0x21140.

Definition ZHL_DATA_A : Z := 0x5f9e20.

Definition ZLA_BLK_COST : Z := 134217728.
Definition ZA_DINIT9_COST : Z := 5 * ZLA_BLK_COST + 16.
Definition ZA_DEFL_COSTL (ain : Z) : Z := 3 * ((49152 + 3 * (65798 + ain)) / 49149) + 64.
Definition ZA_IINIT_COSTL : Z := ZLA_BLK_COST + 16.
Definition ZA_INFLATE_COSTL (ain aout : Z) : Z := 2 * ain + aout + 64.

Definition ZLA_ICALLS : Z := 3000.

Definition ZLN_MAX : Z := NofL ZL_MAX.

Definition ZHL_TD_COST : Z := 1 + ZA_DINIT9_COST + 6 * ZA_DEFL_COSTL ZLN_MAX + ZA_END_COST.
Definition ZHL_TI_COST : Z := 1 + ZA_IINIT_COSTL + 2 * ZLA_BLK_COST + ZLA_ICALLS * ZA_INFLATE_COSTL ZLN_MAX ZLN_MAX + ZA_END_COST.

Definition ZHL_TEST_STACK : Z := 0x1000 + ZA_STACK.

Section WithZa.
Notation za := the_zapiL.

Definition dsl_tin (ds : DSL za) : Z := ZIface.zs_total_in (ZApiInst.dz_z ds).
Definition dsl_tout (ds : DSL za) : Z := ZIface.zs_total_out (ZApiInst.dz_z ds).

Definition d_chunksL (As Aw Ap Ah Ab : Z) : list (Z * Z) :=
  [(Ab, zl_dpend za); (Ah, zl_dhead za); (Ap, zl_dprev za); (Aw, zl_dwin za); (As, zl_dstate za)].

Definition i_chunksL (w : option Z) (As : Z) : list (Z * Z) :=
  match w with Some Aw => [(Aw, zl_wsize za)] | None => [] end ++ [(As, zl_isize za)].

Record zrepsAL : Type := mkZrepsAL {
  zr_dL : mem -> Z -> list (Z * Z) -> DSL za -> Prop;
  zr_iL : mem -> Z -> list (Z * Z) -> ISL za -> Prop;
  zr_dL_frame : forall m m' S ch ds, zr_dL m S ch ds ->
    agree_on (fun x => S + ZS_PUB <= x < S + ZS_SIZEOF \/ in_live ch x) m m' -> zr_dL m' S ch ds;
  zr_iL_frame : forall m m' S ch is, zr_iL m S ch is ->
    agree_on (fun x => S + ZS_PUB <= x < S + ZS_SIZEOF \/ in_live ch x) m m' -> zr_iL m' S ch is;
  zr_dL_stream : forall m S ch ds, zr_dL m S ch ds -> exists j : list byte, rw_cells bsegs m (S + ZS_PUB) [CB 64 j];
  zr_iL_stream : forall m S ch is, zr_iL m S ch is -> exists j : list byte, rw_cells bsegs m (S + ZS_PUB) [CB 64 j]
}.

Section Api.
Variable RT : rt_sig.
Variable R : zrepsAL.

Definition deflateInit9_cpsA : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (S ni ai ti no ao to : Z) (p1 p2 : list byte) (jmsg jstate : word) (jrest : list byte) (lo : Z),
  fdfs_only PMc -> mat_stable PMc ->
  a0 = wz S -> a1 = wz Z_BEST_COMPRESSION -> a2 = wz A_ZVERSION -> a3 = wz ZS_SIZEOF -> tp = wz TP_A ->
  rw_cells bsegs m S (zs_pub ni ai ti no ao to p1 p2 ++ [C8 jmsg; C8 jstate; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 jrest]) ->
  strm_ok RT Σ m S -> za_env RT Σ m sp lo -> LIB_A m ->
  Z.of_nat (length (rt_live RT Σ)) + 5 <= LIVE_MAX -> ZA_DINIT9_COST <= rt_credit RT Σ ->
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_deflateInit_ m)))
    (fun c => exists (Σ' : rts RT) (As Aw Ap Ah Ab : Z),
       ASTA RT Σ' PMc (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint Z_OK) m' ms
         /\ rt_after RT Σ' (bv_unsigned sp) lo m m'
         /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) [(S, S + ZS_SIZEOF)] m m'
         /\ Progress.start (fun i a t o b z => rw_cells bsegs m' S (zs_pub i a t o b z p1 p2))
             (Private.shadow in_live (zr_dL R) (zr_dL_frame R) S (d_chunksL As Aw Ap Ah Ab) (dl_init9 za)) m'
             ni ai (dsl_tin (dl_init9 za)) no ao (dsl_tout (dl_init9 za)) true) c
       /\ rt_live RT Σ' = d_chunksL As Aw Ap Ah Ab ++ rt_live RT Σ /\ rt_frames RT Σ' = rt_frames RT Σ
       /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_credit RT Σ - ZA_DINIT9_COST <= rt_credit RT Σ').

Definition deflate_cpsL : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (S NI NO : Z) (ch : list (Z * Z)) (inp oldc : list Z) (ds : DSL za) (ao flush : Z) (p1 p2 : list byte) (lo : Z),
  fdfs_only PMc -> mat_stable PMc ->
  a0 = wz S -> a1 = wz flush -> tp = wz TP_A -> (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
  rw_cells bsegs m S (zs_pub NI (zlength inp) (dsl_tin ds) NO ao (dsl_tout ds) p1 p2) ->
  zr_dL R m S ch ds -> (forall c, In c ch -> In c (rt_live RT Σ)) ->
  strm_ok RT Σ m S -> za_env RT Σ m sp lo -> LIB_A m ->
  bytes_at bsegs m NI (to_bytes inp) -> Forall (fun c => 0 <= c < 256) inp -> 0 < NI -> in_chunk (rt_live RT Σ) NI (zlength inp) ->
  bytes_at bsegs m NO (to_bytes oldc) -> zlength oldc = ao -> 0 < NO -> in_chunk (rt_live RT Σ) NO ao ->
  (forall c, In c ch -> fst c + snd c <= NO \/ NO + ao <= fst c) -> (forall c, In c ch -> fst c + snd c <= NI \/ NI + zlength inp <= fst c) ->
  (NI + zlength inp <= NO \/ NO + ao <= NI) ->
  zlength inp < 2^31 -> 0 <= ao < 2^31 ->
  0 <= dsl_tin ds -> dsl_tin ds + zlength inp < 2^63 -> 0 <= dsl_tout ds -> dsl_tout ds + ao < 2^63 ->
  ZA_DEFL_COSTL (zlength inp) <= rt_credit RT Σ ->
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_deflate m)))
    (fun c => exists (Σ' : rts RT) (p1' p2' : list byte),
       let '(ds', consumed, bs, rc) := dl_deflate za inp ds ao flush in
       ASTA RT Σ' PMc (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint rc) m' ms
         /\ rt_after RT Σ' (bv_unsigned sp) lo m m'
         /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp)
              ([(S, S + ZS_SIZEOF); (NO, NO + zlength bs)] ++ map (fun c => (fst c, fst c + snd c)) ch) m m'
         /\ 0 <= consumed <= zlength inp /\ zlength bs <= ao /\ Forall (fun c => 0 <= c < 256) bs
         /\ 0 <= dsl_tin ds' <= dsl_tin ds + zlength inp /\ 0 <= dsl_tout ds' <= dsl_tout ds + ao
         /\ Segment.push
          (fun i a t o b z => rw_cells bsegs m' S (zs_pub i a t o b z p1' p2'))
          (Private.shadow in_live (zr_dL R) (zr_dL_frame R) S ch ds') m'
          NI (zlength inp) NO ao consumed (zlength bs) (dsl_tin ds') (dsl_tout ds')
          (fun xs => bytes_at bsegs m' NO (to_bytes xs)) zstore oldc bs) c
       /\ za_same RT Σ Σ' (ZA_DEFL_COSTL (zlength inp))).

Definition deflateParams_cpsA : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (S NI NO : Z) (ch : list (Z * Z)) (inp oldc : list Z) (ds : DSL za) (ao level strategy : Z) (p1 p2 : list byte) (lo : Z),
  fdfs_only PMc -> mat_stable PMc ->
  a0 = wz S -> a1 = wz level -> a2 = wz strategy -> tp = wz TP_A ->
  ((level = Z_NO_COMPRESSION /\ strategy = Z_DEFAULT_STRATEGY) \/ (level = Z_BEST_COMPRESSION /\ strategy = Z_FILTERED)) ->
  rw_cells bsegs m S (zs_pub NI (zlength inp) (dsl_tin ds) NO ao (dsl_tout ds) p1 p2) ->
  zr_dL R m S ch ds -> (forall c, In c ch -> In c (rt_live RT Σ)) ->
  strm_ok RT Σ m S -> za_env RT Σ m sp lo -> LIB_A m ->
  bytes_at bsegs m NI (to_bytes inp) -> Forall (fun c => 0 <= c < 256) inp -> 0 < NI -> in_chunk (rt_live RT Σ) NI (zlength inp) ->
  bytes_at bsegs m NO (to_bytes oldc) -> zlength oldc = ao -> 0 < NO -> in_chunk (rt_live RT Σ) NO ao ->
  (forall c, In c ch -> fst c + snd c <= NO \/ NO + ao <= fst c) -> (forall c, In c ch -> fst c + snd c <= NI \/ NI + zlength inp <= fst c) ->
  (NI + zlength inp <= NO \/ NO + ao <= NI) ->
  zlength inp < 2^31 -> 0 <= ao < 2^31 ->
  0 <= dsl_tin ds -> dsl_tin ds + zlength inp < 2^63 -> 0 <= dsl_tout ds -> dsl_tout ds + ao < 2^63 ->
  ZA_DEFL_COSTL (zlength inp) <= rt_credit RT Σ ->
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_deflateParams m)))
    (fun c => exists (Σ' : rts RT) (p1' p2' : list byte),
       let '(ds', consumed, bs, rc) := dl_params za inp ds ao level strategy in
       ASTA RT Σ' PMc (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint rc) m' ms
         /\ rt_after RT Σ' (bv_unsigned sp) lo m m'
         /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp)
              ([(S, S + ZS_SIZEOF); (NO, NO + zlength bs)] ++ map (fun c => (fst c, fst c + snd c)) ch) m m'
         /\ 0 <= consumed <= zlength inp /\ zlength bs <= ao /\ Forall (fun c => 0 <= c < 256) bs
         /\ 0 <= dsl_tin ds' <= dsl_tin ds + zlength inp /\ 0 <= dsl_tout ds' <= dsl_tout ds + ao
         /\ Segment.push
          (fun i a t o b z => rw_cells bsegs m' S (zs_pub i a t o b z p1' p2'))
          (Private.shadow in_live (zr_dL R) (zr_dL_frame R) S ch ds') m'
          NI (zlength inp) NO ao consumed (zlength bs) (dsl_tin ds') (dsl_tout ds')
          (fun xs => bytes_at bsegs m' NO (to_bytes xs)) zstore oldc bs) c
       /\ za_same RT Σ Σ' (ZA_DEFL_COSTL (zlength inp))).

Definition deflateEnd_cpsL : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (S As Aw Ap Ah Ab : Z) (base : list (Z * Z)) (ds : DSL za) (ni ai ti no ao to : Z) (p1 p2 : list byte) (lo : Z),
  fdfs_only PMc -> mat_stable PMc ->
  a0 = wz S -> tp = wz TP_A ->
  rw_cells bsegs m S (zs_pub ni ai ti no ao to p1 p2) ->
  zr_dL R m S (d_chunksL As Aw Ap Ah Ab) ds -> rt_live RT Σ = d_chunksL As Aw Ap Ah Ab ++ base ->
  strm_ok RT Σ m S -> za_env RT Σ m sp lo -> ZA_END_COST <= rt_credit RT Σ ->
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_deflateEnd m)))
    (fun c => exists (Σ' : rts RT),
       ASTA RT Σ' PMc (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint (dl_end za ds)) m' ms
         /\ rt_after_f RT Σ' (bv_unsigned sp) lo m m'
         /\ rt_pres_fp base (rt_frames RT Σ) (bv_unsigned sp) [(S, S + ZS_SIZEOF)] m m'
         /\ Buffers.released (rw_cells bsegs m' S) CB) c
       /\ rt_live RT Σ' = base /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_credit RT Σ - ZA_END_COST <= rt_credit RT Σ').

Definition inflateInit_cpsL : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (S ni ai ti no ao to : Z) (p1 p2 : list byte) (jmsg jstate : word) (jrest : list byte) (lo : Z),
  fdfs_only PMc -> mat_stable PMc ->
  a0 = wz S -> a1 = wz A_ZVERSION -> a2 = wz ZS_SIZEOF -> tp = wz TP_A ->
  rw_cells bsegs m S (zs_pub ni ai ti no ao to p1 p2 ++ [C8 jmsg; C8 jstate; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 jrest]) ->
  strm_ok RT Σ m S -> za_env RT Σ m sp lo ->
  (exists ras, In (ZA_IINIT_RA :: ras) SITE_TRACES /\ za_chain m sp s0 ras) ->
  Z.of_nat (length (rt_live RT Σ)) + 1 <= LIVE_MAX -> ZA_IINIT_COSTL <= rt_credit RT Σ ->
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_inflateInit_ m)))
    (fun c => exists (Σ' : rts RT) (As : Z),
       ASTA RT Σ' PMc (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint Z_OK) m' ms
         /\ rt_after RT Σ' (bv_unsigned sp) lo m m'
         /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) [(S, S + ZS_SIZEOF)] m m'
         /\ Progress.start (fun i a t o b z => rw_cells bsegs m' S (zs_pub i a t o b z p1 p2))
             (Private.shadow in_live (zr_iL R) (zr_iL_frame R) S (i_chunksL None As) (il_init za)) m'
             ni ai (il_total_in za (il_init za)) no ao (il_total_out za (il_init za)) false) c
       /\ rt_live RT Σ' = i_chunksL None As ++ rt_live RT Σ /\ rt_frames RT Σ' = rt_frames RT Σ
       /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_credit RT Σ - ZA_IINIT_COSTL <= rt_credit RT Σ').

Definition i_wantsbAL (cl N : Z) (comprc : list Z) (is : ISL za) (w : option Z) : bool :=
  il_wants_window za (zdrop (il_total_in za is) comprc) is N && (match w with None => true | Some _ => false end).

Definition inflate_cpsL : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (S C cl U N As : Z) (w : option Z) (base : list (Z * Z)) (comprc uc : list Z) (is : ISL za)
         (p1 p2 : list byte) (lo : Z),
  fdfs_only PMc -> mat_stable PMc ->
  a0 = wz S -> a1 = wz Z_NO_FLUSH -> tp = wz TP_A ->
  rw_cells bsegs m S (zs_pub (C + il_total_in za is) (cl - il_total_in za is) (il_total_in za is) U N (il_total_out za is) p1 p2) ->
  zr_iL R m S (i_chunksL w As) is -> rt_live RT Σ = i_chunksL w As ++ base ->
  strm_ok RT Σ m S -> za_env RT Σ m sp lo ->
  (exists ras, In (ZA_UPDW_RA :: bv_unsigned ra :: ras) SITE_TRACES /\ za_chain m sp s0 ras) ->
  bytes_at bsegs m C (to_bytes comprc) -> Forall (fun c => 0 <= c < 256) comprc -> zlength comprc = cl -> 0 < C -> in_chunk base C cl ->
  bytes_at bsegs m U (to_bytes uc) -> zlength uc = N -> 0 < U -> in_chunk base U N ->
  (U + N <= C \/ C + cl <= U) ->
  0 <= il_total_in za is <= cl -> cl < 2^31 -> 0 <= N < 2^31 ->
  0 <= il_total_out za is -> il_total_out za is + N < 2^63 ->
  let wants := i_wantsbAL cl N comprc is w in
  Z.of_nat (length (rt_live RT Σ)) + 1 <= LIVE_MAX -> mcost (zl_wsize za) + ZA_INFLATE_COSTL (cl - il_total_in za is) N <= rt_credit RT Σ ->
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_inflate m)))
    (fun cf => exists (Σ' : rts RT) (w' : option Z) (p1' p2' : list byte) (ni' ai' : Z),
       let '(is', consumed, bs, rc) := il_inflate za (zdrop (il_total_in za is) comprc) is N true in
       ASTA RT Σ' PMc (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint rc) m' ms
         /\ rt_after RT Σ' (bv_unsigned sp) lo m m'
         /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp)
              ([(S, S + ZS_SIZEOF); (U, U + N)] ++ map (fun c => (fst c, fst c + snd c)) (i_chunksL w As)) m m'
         /\ zlength bs <= N
         /\ Progress.inflate
          (fun i a t o b z => rw_cells bsegs m' S (zs_pub i a t o b z p1' p2'))
          (Private.shadow in_live (zr_iL R) (zr_iL_frame R) S (i_chunksL w' As) is') m'
          C cl U N ni' ai' (il_total_in za is') (il_total_out za is)
          (il_total_out za is') (il_total_in za is') (il_total_out za is')
          (zlength bs) rc Z_OK Z_STREAM_END
          (fun xs => bytes_at bsegs m' U (to_bytes xs)) zstore uc bs) cf
       /\ (if wants then exists Aw, w' = Some Aw else w' = w)
       /\ rt_live RT Σ' = i_chunksL w' As ++ base /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_credit RT Σ - (if wants then mcost (zl_wsize za) else 0) - ZA_INFLATE_COSTL (cl - il_total_in za is) N <= rt_credit RT Σ').

Definition inflateEnd_cpsL : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (S As : Z) (w : option Z) (base : list (Z * Z)) (is : ISL za) (ni ai ti no ao to : Z) (p1 p2 : list byte) (lo : Z),
  fdfs_only PMc -> mat_stable PMc ->
  a0 = wz S -> tp = wz TP_A ->
  rw_cells bsegs m S (zs_pub ni ai ti no ao to p1 p2) ->
  zr_iL R m S (i_chunksL w As) is -> rt_live RT Σ = i_chunksL w As ++ base ->
  strm_ok RT Σ m S -> za_env RT Σ m sp lo -> ZA_END_COST <= rt_credit RT Σ ->
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_inflateEnd m)))
    (fun c => exists (Σ' : rts RT),
       ASTA RT Σ' PMc (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint (il_end za is)) m' ms
         /\ rt_after_f RT Σ' (bv_unsigned sp) lo m m'
         /\ rt_pres_fp base (rt_frames RT Σ) (bv_unsigned sp) [(S, S + ZS_SIZEOF)] m m'
         /\ Segment.close_input (rw_cells bsegs m' S) CB (zs_pub ni ai ti no ao to p1 p2)) c
       /\ rt_live RT Σ' = base /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_credit RT Σ - ZA_END_COST <= rt_credit RT Σ').

Definition zlib_okAL : Prop :=
  deflateInit9_cpsA /\ deflate_cpsL /\ deflateParams_cpsA /\ deflateEnd_cpsL
  /\ inflateInit_cpsL /\ inflate_cpsL /\ inflateEnd_cpsL.
End Api.

Section ZhlIface.
Variable RT : rt_sig.
Variable OUT_rep : stdout_st -> mem -> Prop.
Variable ERR_rep : mem -> Prop.
Variable IO_FP : list (Z * Z).

Definition zhl_env (Σ : rts RT) (m : mem) (sp : word) (lo : Z) : Prop :=
  ART RT Σ m /\ mem_inv bsegs m /\ stk bsegs m lo (bv_unsigned sp)
  /\ rt_sp0 RT Σ - STACK_WIN <= lo /\ lo + ZHL_TEST_STACK <= bv_unsigned sp
  /\ bv_unsigned sp + 16 <= USTACK_TOP /\ bv_unsigned sp mod 16 = 0 /\ bv_unsigned sp <= rt_sp0 RT Σ
  /\ rt_frames RT Σ = [] /\ io_ssp m.

Definition rtest_large_deflate_cpsA : Prop :=
  forall (Σ : rts RT) F0 fs0 (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (C U N size dv : Z) (lo : Z),
  fd_lookup F0 (Z_to_bv 64 2) = Some (FdChannel (Z_to_bv 64 2)) ->
  a0 = wz C -> a1 = wz N -> a2 = wz U -> a3 = wz N -> tp = wz TP_A ->
  1 <= size <= ZL_MAX -> N = NofL size ->
  bytes_at bsegs m C (to_bytes (zrepeat 0 N)) -> 0 < C -> In (C, N) (rt_live RT Σ) ->
  bytes_at bsegs m U (to_bytes (zrepeat 0 N)) -> 0 < U -> In (U, N) (rt_live RT Σ) ->
  (U + N <= C \/ C + N <= U) ->
  zhl_diffA m dv -> 0 <= dv < 2^32 ->
  ERR_rep m -> zhl_env Σ m sp lo -> LIB_A m ->
  Z.of_nat (length (rt_live RT Σ)) + 5 <= LIVE_MAX -> ZHL_TD_COST <= rt_credit RT Σ ->
  let '(r, ended) := test_large_deflate_pure za N in let '(r2, od) := r in let '(comprc, de) := r2 in
  cpsE bsegs (ASTA RT Σ (PMfd F0 fs0) (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_test_large_deflate m)))
    (evw 2 (dexitL_msg de))
    (fun c => exists (Σ' : rts RT) (leaked : list (Z * Z)) (v : word),
       ASTA RT Σ' (PMfd F0 fs0) (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v m' ms
            /\ rt_after_f RT Σ' (bv_unsigned sp) lo m m'
            /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) ([(C, C + N); (ZHL_DIFF_A, ZHL_DIFF_A + 4)] ++ IO_FP) m m'
            /\ bytes_at bsegs m' C (to_bytes comprc)
            /\ zhl_diffA m' (match od with Some d => d | None => dv end) /\ 0 <= match od with Some d => d | None => dv end < 2^32
            /\ ERR_rep m' /\ (forall so, OUT_rep so m -> OUT_rep so m')) c
       /\ rt_live RT Σ' = leaked ++ rt_live RT Σ /\ Z.of_nat (length leaked) <= 5 /\ (forall p n, In (p, n) leaked -> 0 < n)
       /\ rt_frames RT Σ' = [] /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_credit RT Σ - ZHL_TD_COST <= rt_credit RT Σ').

Definition rtest_large_inflate_cpsA : Prop :=
  forall (Σ : rts RT) F0 fs0 (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (C U N size dv : Z) (comprc uc : list Z) (lo : Z),
  fd_lookup F0 (Z_to_bv 64 2) = Some (FdChannel (Z_to_bv 64 2)) ->
  a0 = wz C -> a1 = wz N -> a2 = wz U -> a3 = wz N -> tp = wz TP_A ->
  1 <= size <= ZL_MAX -> N = NofL size ->
  bytes_at bsegs m C (to_bytes comprc) -> zlength comprc = N -> 0 < C -> In (C, N) (rt_live RT Σ) ->
  bytes_at bsegs m U (to_bytes uc) -> zlength uc = N -> 0 < U -> In (U, N) (rt_live RT Σ) ->
  (U + N <= C \/ C + N <= U) ->
  zhl_diffA m dv -> 0 <= dv < 2^32 ->
  ERR_rep m -> zhl_env Σ m sp lo ->
  In [ZA_IINIT_RA; bv_unsigned ra] SITE_TRACES -> In [ZA_UPDW_RA; ZHL_TI_INFL_RA; bv_unsigned ra] SITE_TRACES -> bv_unsigned s0 <= bv_unsigned sp ->
  Z.of_nat (length (rt_live RT Σ)) + 3 <= LIVE_MAX -> ZHL_TI_COST <= rt_credit RT Σ ->
  cpsE bsegs (ASTA RT Σ (PMfd F0 fs0) (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_test_large_inflate m)))
    (evw 2 (test_large_inflate_msg za N comprc dv))
    (fun c => exists (Σ' : rts RT) (leaked : list (Z * Z)) (v : word),
       ASTA RT Σ' (PMfd F0 fs0) (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v m' ms
            /\ rt_after_f RT Σ' (bv_unsigned sp) lo m m'
            /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) ([(U, U + N)] ++ IO_FP) m m'
            /\ ERR_rep m' /\ (forall so, OUT_rep so m -> OUT_rep so m')) c
       /\ rt_live RT Σ' = leaked ++ rt_live RT Σ /\ Z.of_nat (length leaked) <= 2 /\ (forall p n, In (p, n) leaked -> 0 < n)
       /\ rt_frames RT Σ' = [] /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_credit RT Σ - ZHL_TI_COST <= rt_credit RT Σ').

End ZhlIface.
End WithZa.

Lemma zhl_costs_fit : ZHL_TD_COST + ZHL_TI_COST + 2 * (128 * ZLN_MAX + 134217728) + 16 <= FUZZ_COST.
Proof.
ltac2:(KReplay.run1 (kr_t_Zl_iface ()) [] "p'0h01Hh11eh21xi001cp;3p;6p;2p;1p-1p10000p4p710p8g000Gj39Tg000aj68Tg001=j26Tg001\j22Tg0029j10Tg002^j13Tg003<j24Tg003Yj27Tf0R0#0#0p=5%00#0#0#0p=1g0045R1g004[R2g005AR339P1P2P1p-0P0g005gR2g006DP2n011000003000000X11g006`P3P0E8P21620b0W2g007<g008b'2g00:H#0R2#3%02#5R2#0#5R0#3g00:m'4%10#1#1#1#1#3'2'4'2%32'2g00<O'7do"). Qed.
