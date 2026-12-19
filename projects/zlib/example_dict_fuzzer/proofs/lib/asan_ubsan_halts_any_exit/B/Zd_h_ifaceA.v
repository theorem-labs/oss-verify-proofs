(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
(* Modified by Theorem Labs, 2026-12. Use the common stream state and cursor contracts. *)
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.Contracts.Stream Require Private Buffers Segment Dictionary.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Frame Cells Step Arr Exec ImageA RzCPS.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Prelim Canon Stdio ZApi ZHarness ZInst ZApiD ZHarnessD ZInstD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState InflateState ZApiInst ZApiInstD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_unwind_chain RT_iface D_defs D_kit D_libiface L_libA Zlib_iface Zg_zlib_ifaceNA Zd_iface_inflA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
#[local] Transparent the_zapi the_zapiD.
Notation zd := the_zapiD.

Definition e_test_dict_deflate : Z := 0x84e94.
Definition e_test_dict_inflate : Z := 0x85460.
Definition e_deflateInit2_ : Z := 0x85a5c.
Definition e_deflateSetDictionary : Z := 0x86c00.
Definition e_deflateBound : Z := 0x8c694.

Definition ZDH_DATA : Z := 0x5faac0.
Definition ZDH_DICTLEN : Z := 0x5faae0.
Definition ZDH_DATALEN : Z := 0x5fab00.
Definition ZDH_DICTID : Z := 0x5fab20.

Definition ZDH_RET_TD : Z := 0x859c0.
Definition ZDH_RET_TI : Z := 0x859cc.
Definition ZDH_TI_INFL_RA : Z := 0x85618.

Definition ZDH_TEST_STACK : Z := 0x1000 + ZA_STACK.
Definition ZDH_TD_COST : Z := 2^33.
Definition ZDH_TI_COST : Z := 2^30.

Definition ZDA_DINIT2_COST : Z := 2^30.
Definition ZDA_SETDICT_COST : Z := 64.
Definition ZDA_BOUND_COST : Z := 0.
Definition ZDA_DEFLATE_COST : Z := 4096.

Section Stmts.
Variable RT : rt_sig.
Variable OUT_rep : stdout_st -> mem -> Prop.
Variable ERR_rep : mem -> Prop.
Variable IO_FP : list (Z * Z).

Definition zd_staticsA (m : mem) (D : Z) (d : list Z) (dictId : Z) : Prop :=
  rw_cells bsegs m ZDH_DATA [C8 (wz D)]
  /\ rw_cells bsegs m ZDH_DICTLEN [C4 (wz (zlength (dictD (norm8 d)))); C4 (wz 0)]
  /\ rw_cells bsegs m ZDH_DATALEN [C8 (wz (zlength d))]
  /\ rw_cells bsegs m ZDH_DICTID [C8 (wz dictId)].

Definition LXW_DICTID : Z * Z := (ZDH_DICTID, ZDH_DICTID + 8).

Definition zdh_env (Σ : rts RT) (m : mem) (sp : word) (lo : Z) : Prop :=
  ART RT Σ m /\ mem_inv bsegs m /\ stk bsegs m lo (bv_unsigned sp)
  /\ rt_sp0 RT Σ - STACK_WIN <= lo /\ lo + ZDH_TEST_STACK <= bv_unsigned sp
  /\ bv_unsigned sp + 16 <= USTACK_TOP /\ bv_unsigned sp mod 16 = 0 /\ bv_unsigned sp <= rt_sp0 RT Σ
  /\ rt_frames RT Σ = [] /\ io_ssp m.

Definition d_chunksD (p As Aw Ap Ah Ab : Z) : list (Z * Z) :=
  [(Ab, zd_dpend p); (Ah, zd_dhead p); (Ap, zd_dprev p); (Aw, zd_dwin p); (As, zd_dstate)].

Definition dsd_tin (ds : DSD zd) : Z := zs_total_in (dz_z ds).
Definition dsd_tout (ds : DSD zd) : Z := zs_total_out (dz_z ds).
Definition dsd_adler (ds : DSD zd) : Z := zs_adler (dz_z ds).
Definition isd_adler (x : ISD zd) : Z := zs_adler (iz_z x).

Section Api.
Variable R : zrepsA.

Definition deflateInit2_cpsD (p : Z) : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (S ni ai ti no ao to : Z) (p1 p2 : list byte) (jmsg jstate : word) (jrest : list byte) (lo : Z),
  0 <= p < 256 ->
  fdfs_only PMc -> mat_stable PMc ->
  a0 = wz S -> a1 = wint (dlevel_arg p) -> a2 = wint 8 -> a3 = wint (dwbits_arg p) -> a4 = wint (dmem p) -> a5 = wint (dstrat p) ->
  a6 = wz A_ZVERSION -> a7 = wz ZS_SIZEOF -> tp = wz TP_A ->
  rw_cells bsegs m S (zs_pub ni ai ti no ao to p1 p2 ++ [C8 jmsg; C8 jstate; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 jrest]) ->
  strm_ok RT Σ m S -> za_env RT Σ m sp lo -> LIB_A m ->
  Z.of_nat (length (rt_live RT Σ)) + 5 <= LIVE_MAX -> ZDA_DINIT2_COST <= rt_credit RT Σ ->
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_deflateInit2_ m)))
    (fun c => exists (Σ' : rts RT) (As Aw Ap Ah Ab : Z),
       ASTA RT Σ' PMc (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint Z_OK) m' ms
         /\ rt_after RT Σ' (bv_unsigned sp) lo m m'
         /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) [(S, S + ZS_SIZEOF)] m m'
         /\ Dictionary.initialize (fun i a t o b z => rw_cells bsegs m' S (zs_pub i a t o b z p1 p2))
             (Private.shadow in_live (zr_dA R) (zr_dA_frame R) S (d_chunksD p As Aw Ap Ah Ab) (dd_init zd p)) m'
             ni ai no ao (dsd_tin (dd_init zd p)) (dsd_tout (dd_init zd p))) c
       /\ rt_live RT Σ' = d_chunksD p As Aw Ap Ah Ab ++ rt_live RT Σ /\ rt_frames RT Σ' = rt_frames RT Σ
       /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_credit RT Σ - ZDA_DINIT2_COST <= rt_credit RT Σ').

Definition deflateSetDictionary_cpsD : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (S DD : Z) (ch : list (Z * Z)) (dict : list Z) (ds : DSD zd) (ni ai no ao : Z) (p1 p2 : list byte) (lo : Z),
  fdfs_only PMc -> mat_stable PMc ->
  a0 = wz S -> a1 = wz DD -> a2 = wz (zlength dict) -> tp = wz TP_A ->
  rw_cells bsegs m S (zs_pub ni ai (dsd_tin ds) no ao (dsd_tout ds) p1 p2) ->
  zr_dA R m S ch ds -> (forall c, In c ch -> In c (rt_live RT Σ)) ->
  ds_wrap (dz_s ds) = 1 ->
  strm_ok RT Σ m S -> za_env RT Σ m sp lo -> LIB_A m ->
  bytes_at bsegs m DD (to_bytes dict) -> Forall (fun c => 0 <= c < 256) dict -> zlength dict < 256 -> 0 < DD ->
  in_chunk (rt_live RT Σ) DD (zlength dict) ->
  (forall c, In c ch -> fst c + snd c <= DD \/ DD + zlength dict <= fst c) ->
  0 <= dsd_tin ds -> dsd_tin ds + zlength dict < 2^63 ->
  ZDA_SETDICT_COST <= rt_credit RT Σ ->
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_deflateSetDictionary m)))
    (fun c => exists (Σ' : rts RT) (p1' p2' : list byte),
       let '(ds1, rc1) := dd_setdict zd ds dict in
       ASTA RT Σ' PMc (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint rc1) m' ms
         /\ rt_after RT Σ' (bv_unsigned sp) lo m m'
         /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) ([(S, S + ZS_SIZEOF)] ++ map (fun c => (fst c, fst c + snd c)) ch) m m'
         /\ Dictionary.install (fun i a t o b z => rw_cells bsegs m' S (zs_pub i a t o b z p1' p2'))
             (Private.shadow in_live (zr_dA R) (zr_dA_frame R) S ch ds1) m'
             ni ai (dsd_tin ds1) no ao (dsd_tout ds1)) c
       /\ za_same RT Σ Σ' ZDA_SETDICT_COST).

Definition deflateBound_cpsD : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (S : Z) (ch : list (Z * Z)) (ds : DSD zd) (n : Z) (lo : Z),
  fdfs_only PMc -> mat_stable PMc ->
  a0 = wz S -> a1 = wz n -> tp = wz TP_A -> 0 <= n < 2^32 ->
  zr_dA R m S ch ds -> (forall c, In c ch -> In c (rt_live RT Σ)) ->
  strm_ok RT Σ m S -> za_env RT Σ m sp lo ->
  ZDA_BOUND_COST <= rt_credit RT Σ ->
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_deflateBound m)))
    (fun c => exists (Σ' : rts RT),
       ASTA RT Σ' PMc (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz (dd_bound zd ds n)) m' ms
         /\ rt_after RT Σ' (bv_unsigned sp) lo m m'
         /\ rt_pres (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) m m') c
       /\ za_same RT Σ Σ' ZDA_BOUND_COST).

Definition deflate_cpsD : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (S NI NO : Z) (ch : list (Z * Z)) (inp oldc : list Z) (ds : DSD zd) (ao flush : Z) (p1 p2 : list byte) (lo : Z),
  fdfs_only PMc -> mat_stable PMc ->
  a0 = wz S -> a1 = wz flush -> tp = wz TP_A -> (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
  rw_cells bsegs m S (zs_pub NI (zlength inp) (dsd_tin ds) NO ao (dsd_tout ds) p1 p2) ->
  zr_dA R m S ch ds -> (forall c, In c ch -> In c (rt_live RT Σ)) ->
  strm_ok RT Σ m S -> za_env RT Σ m sp lo -> LIB_A m ->
  bytes_at bsegs m NI (to_bytes inp) -> Forall (fun c => 0 <= c < 256) inp -> 0 < NI -> in_chunk (rt_live RT Σ) NI (zlength inp) ->
  bytes_at bsegs m NO (to_bytes oldc) -> zlength oldc = ao -> 0 < NO -> in_chunk (rt_live RT Σ) NO ao ->
  zlength inp < 2^31 -> zlength inp <= ZD_MAX -> 0 <= ao < 2^31 ->
  0 <= dsd_tin ds -> dsd_tin ds + zlength inp < 2^63 -> 0 <= dsd_tout ds -> dsd_tout ds + ao < 2^63 ->
  (forall c, In c ch -> fst c + snd c <= NO \/ NO + ao <= fst c) -> (forall c, In c ch -> fst c + snd c <= NI \/ NI + zlength inp <= fst c) ->
  (NI + zlength inp <= NO \/ NO + ao <= NI) ->

  (let '(_, consumed, bs, _) := dd_deflate zd inp ds ao flush in 0 <= consumed <= zlength inp /\ zlength bs <= ao) ->
  ZDA_DEFLATE_COST <= rt_credit RT Σ ->
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_deflate m)))
    (fun c => exists (Σ' : rts RT) (p1' p2' : list byte),
       let '(ds', consumed, bs, rc) := dd_deflate zd inp ds ao flush in
       ASTA RT Σ' PMc (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint rc) m' ms
         /\ rt_after RT Σ' (bv_unsigned sp) lo m m'
         /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp)
              ([(S, S + ZS_SIZEOF); (NO, NO + zlength bs)] ++ map (fun c => (fst c, fst c + snd c)) ch) m m'
         /\ Segment.push
          (fun i a t o b z => rw_cells bsegs m' S (zs_pub i a t o b z p1' p2'))
          (Private.shadow in_live (zr_dA R) (zr_dA_frame R) S ch ds') m'
          NI (zlength inp) NO ao consumed (zlength bs) (dsd_tin ds') (dsd_tout ds')
          (fun xs => bytes_at bsegs m' NO (to_bytes xs)) zstore oldc bs) c
       /\ za_same RT Σ Σ' ZDA_DEFLATE_COST).

Definition deflateEnd_cpsD : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (S p As Aw Ap Ah Ab : Z) (base : list (Z * Z)) (ds : DSD zd) (ni ai ti no ao to : Z) (p1 p2 : list byte) (lo : Z),
  fdfs_only PMc -> mat_stable PMc ->
  a0 = wz S -> tp = wz TP_A ->
  rw_cells bsegs m S (zs_pub ni ai ti no ao to p1 p2) ->
  zr_dA R m S (d_chunksD p As Aw Ap Ah Ab) ds -> rt_live RT Σ = d_chunksD p As Aw Ap Ah Ab ++ base ->
  strm_ok RT Σ m S -> za_env RT Σ m sp lo -> ZA_END_COST <= rt_credit RT Σ ->
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_deflateEnd m)))
    (fun c => exists (Σ' : rts RT),
       ASTA RT Σ' PMc (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint (dd_end zd ds)) m' ms
         /\ rt_after_f RT Σ' (bv_unsigned sp) lo m m'
         /\ rt_pres_fp base (rt_frames RT Σ) (bv_unsigned sp) [(S, S + ZS_SIZEOF)] m m'
         /\ Buffers.released (rw_cells bsegs m' S) CB) c
       /\ rt_live RT Σ' = base /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_credit RT Σ - ZA_END_COST <= rt_credit RT Σ').

Definition zr_dA_priv : Prop :=
  forall m S ch ds, zr_dA R m S ch ds ->
    (exists (c0 c1 c2 c3 c4 : word) (dt : word) (p3 : list byte) (resv : word),
       rw_cells bsegs m (S + ZS_PUB) [C8 c0; C8 c1; C8 c2; C8 c3; C8 c4; C4 dt; CB 4 p3; C8 (wz (dsd_adler ds)); C8 resv])
    /\ 0 <= dsd_adler ds < 2^64.

Definition zr_iA_priv : Prop :=
  forall m S ch is, zr_iA R m S ch is ->
    exists (c0 c1 c2 c3 c4 : word) (dt : word) (p3 : list byte) (resv : word),
       rw_cells bsegs m (S + ZS_PUB) [C8 c0; C8 c1; C8 c2; C8 c3; C8 c4; C4 dt; CB 4 p3; C8 (wz (isd_adler is)); C8 resv].

Definition d_chunksD_ok : Prop :=
  forall p, 0 <= p < 256 -> 0 < zd_dpend p < 2^18 /\ 0 < zd_dhead p < 2^18 /\ 0 < zd_dprev p < 2^18 /\ 0 < zd_dwin p < 2^18 /\ 0 < zd_dstate < 2^18.

Definition zlib_okDA : Prop :=
  (forall p, 0 <= p < 256 -> deflateInit2_cpsD p) /\ deflateSetDictionary_cpsD /\ deflateBound_cpsD /\ deflate_cpsD /\ deflateEnd_cpsD
  /\ zr_dA_priv /\ zr_iA_priv /\ d_chunksD_ok
  /\ inflateInit_cpsA RT R /\ inflate_cpsGN RT R /\ inflateSetDictionary_cpsA RT R /\ inflateEnd_cpsA RT R.

Definition tdd_msgA (r : tdres) : list Z := match r with TDdone msg _ _ _ => msg | TDstuck => [] end.

Definition rtest_dict_deflate_cpsA : Prop :=
  forall (Σ : rts RT) F0 fs0 (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (PC D jd : Z) (d : list Z) (jc jl : word) (lo : Z),
  fd_lookup F0 (Z_to_bv 64 2) = Some (FdChannel (Z_to_bv 64 2)) ->
  a0 = wz PC -> a1 = wz (PC + 8) -> tp = wz TP_A ->
  ra = wz ZDH_RET_TD ->
  rw_cells bsegs m PC [C8 jc; C8 jl] -> bv_unsigned sp <= PC -> PC + 16 <= USTACK_TOP -> PC mod 8 = 0 ->
  zd_staticsA m D d jd -> bytes_at bsegs m D (to_bytes d) -> Forall (fun c => 0 <= c < 256) d ->
  1 <= zlength d <= ZD_MAX -> 0 < D -> in_chunk (rt_live RT Σ) D (zlength d) ->
  ERR_rep m -> zdh_env Σ m sp lo -> LIB_A m ->
  (bv_unsigned s0 <= bv_unsigned sp \/ bv_unsigned s0 mod 8 <> 0 \/ 2^63 <= bv_unsigned s0) ->
  (forall q k, In (q, k) (rt_live RT Σ) -> 0 < k) ->
  Z.of_nat (length (rt_live RT Σ)) + 6 <= LIVE_MAX -> ZDH_TD_COST <= rt_credit RT Σ ->
  cpsE bsegs (ASTA RT Σ (PMfd F0 fs0) (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                                     t3 t4 t5 t6 F fc e_test_dict_deflate m)))
    (evw 2 (tdd_msgA (tdd_pure zd (norm8 d))))
    (fun c => exists (Σ' : rts RT) (leaked : list (Z * Z)) (msg comprc : list Z) (C cl dictId : Z) (v : word),
       tdd_pure zd (norm8 d) = TDdone msg comprc cl dictId
       /\ ASTA RT Σ' (PMfd F0 fs0) (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v m' ms
            /\ rt_after_f RT Σ' (bv_unsigned sp) lo m m'
            /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) ([(PC, PC + 16); LXW_DICTID] ++ IO_FP) m m'
            /\ rw_cells bsegs m' PC [C8 (wz C); C8 (wz cl)]
            /\ bytes_at bsegs m' C (to_bytes comprc) /\ zlength comprc = cl /\ 100 <= cl <= 100 + 2 * ZDB_MAX
            /\ zd_staticsA m' D d dictId /\ 0 <= dictId < 2^64
            /\ LIB_A m' /\ ERR_rep m' /\ (forall so, OUT_rep so m -> OUT_rep so m')) c
       /\ rt_live RT Σ' = (C, cl) :: leaked ++ rt_live RT Σ /\ (length leaked <= 5)%nat /\ (forall q k, In (q, k) leaked -> 0 < k)
       /\ 0 < C /\ rt_frames RT Σ' = [] /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_credit RT Σ - ZDH_TD_COST <= rt_credit RT Σ').

Definition rtest_dict_inflate_cpsA : Prop :=
  forall (Σ : rts RT) F0 fs0 (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (C cl D : Z) (d comprc : list Z) (dictId : Z) (lo : Z),
  fd_lookup F0 (Z_to_bv 64 2) = Some (FdChannel (Z_to_bv 64 2)) ->
  a0 = wz C -> a1 = wz cl -> tp = wz TP_A ->
  ra = wz ZDH_RET_TI ->
  zd_staticsA m D d dictId -> bytes_at bsegs m D (to_bytes d) -> Forall (fun c => 0 <= c < 256) d ->
  1 <= zlength d <= ZD_MAX -> 0 < D -> in_chunk (rt_live RT Σ) D (zlength d) -> 0 <= dictId < 2^64 ->
  bytes_at bsegs m C (to_bytes comprc) -> zlength comprc = cl -> 100 <= cl <= 100 + 2 * ZDB_MAX -> 0 < C -> In (C, cl) (rt_live RT Σ) ->
  (D + zlength d <= C \/ C + cl <= D) ->
  ERR_rep m -> zdh_env Σ m sp lo -> LIB_A m ->
  (bv_unsigned s0 <= bv_unsigned sp \/ bv_unsigned s0 mod 8 <> 0 \/ 2^63 <= bv_unsigned s0) ->
  (forall q k, In (q, k) (rt_live RT Σ) -> 0 < k) ->
  Z.of_nat (length (rt_live RT Σ)) + 4 <= LIVE_MAX -> ZDH_TI_COST <= rt_credit RT Σ ->
  cpsE bsegs (ASTA RT Σ (PMfd F0 fs0) (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                                     t3 t4 t5 t6 F fc e_test_dict_inflate m)))
    (evw 2 (tdi_stderr zd (norm8 d) comprc dictId))
    (fun c => exists (Σ' : rts RT) (leaked : list (Z * Z)) (v : word),
       ASTA RT Σ' (PMfd F0 fs0) (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v m' ms
            /\ rt_after_f RT Σ' (bv_unsigned sp) lo m m'
            /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) IO_FP m m'
            /\ LIB_A m' /\ ERR_rep m' /\ (forall so, OUT_rep so m -> OUT_rep so m')) c
       /\ rt_live RT Σ' = leaked ++ rt_live RT Σ /\ (length leaked <= 3)%nat /\ (forall q k, In (q, k) leaked -> 0 < k)
       /\ rt_frames RT Σ' = [] /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_credit RT Σ - ZDH_TI_COST <= rt_credit RT Σ').

End Api.
End Stmts.
