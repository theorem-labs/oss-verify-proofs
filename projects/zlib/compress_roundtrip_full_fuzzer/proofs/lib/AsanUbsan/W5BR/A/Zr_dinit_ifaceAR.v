(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5BR B twin (mmap-port           ,                               ):                           md5                                 ; image RtImageB, entry         *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(** * W5BR.A.Zr_dinit_ifaceAR — deflateInit2_'s contract on the RT-both round-trip image at every setting the round
      trip drives (mmap-port,           ; the ASan carry's deflate gap classes 1 + 2, road (B); FROZEN statement for
      the walks)

    gzio's W5A/A/Zg_dinit_ifaceGA.deflateInit_cpsG (deflateInit_: zlib, windowBits 15, memLevel 8, strategy 0) with
    deflateInit2_'s full argument list (level [lva], method 8, windowBits [wba], memLevel [ml], strategy [st], the
    version and the stream size), at the entry [ZA_DEFLATEINIT2_] =         (B; A:        ):
    - the accepted settings: [arm_ok wba] (raw -15..-9, zlib 8..15, gzip 25..31; W5AR/P/ZAr_dinit_model),
      1 <= ml <= 9, -1 <= lva <= 9, 0 <= st <= 4;
    - the state's geometry: window bits [arm_wbits wba], hash bits ml + 7, lit_bufsize 2^(ml + 6); the five
      allocations' credit [ZA_DINITAR_COST];
    - the post: the state block and the four buffers at their sizes (W5AR/A/ZG_drepG's [DREPqAG]), the model state
      [dinitAR_of G wrap wb ml level st], and the stream's adler / data_type as deflateResetKeep leaves them
      ([zsAR]: adler 0 at gzip (crc32), 1 otherwise (adler32)).
    r2 (      ): the stream's allocator words are the ROUND TRIP HARNESS's (rt_zalloc         / rt_zfree        ,
    ZL2W/RtImageA's rta_zalloc_entry / rta_zfree_entry), as g-residue's ASan DINIT contract (RtM2ZDefsA's
    zinit_cellsA: RZA_ZALLOC / RZA_ZFREE) has them, not zlib's zcalloc / zcfree that gzio's deflateInit_ walk uses:
    deflateInit2_ keeps a nonzero zalloc, so every ZALLOC goes through rt_zalloc to malloc (          's
    UA_rt_alloc).  [haR] is gzio's [haI] with those two words (the W5P -> W5R step at the ASan image).
    [deflateInit_cpsG] is NOT an instance (its stream has the zcalloc defaults).
    r3 (      ): the caller's sp is at or below the runtime's stack ceiling ([bv_unsigned sp <= rt_ceil RT Σ]):
    W5A/A/ZA_env's [denvA] (de_sp0), which deflateReset's contract reads, and RT_iface's interceptor contracts ask
    it, while [za_env] gave only [sp <= rt_sp0].
    r4 (      , v8 over c13 b21): that premise is GONE. c13's [za_env] (Zlib_iface         ) now ends with
    [bv_unsigned sp <= rt_ceil RT Σ] (TL ruling 4; its producer Zc_h_compress2          is proved,             
          ), so the ceiling comes from [za_env].  NEW. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Frame ubsan_halts.Lib.Cells ubsan_halts.Lib.Step
  ubsan_halts.Lib.Arr ubsan_halts.Lib.Exec Asan.Lib.ImageA Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep Asan.P.Zg_dinit_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_libiface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.L_libA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RetF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.P.ZAr_dinit_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
Local Notation asegs := RtImageB.rtb_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition ZA_DEFLATEINIT2_ : Z := 0x882c0.

(** The round trip harness's allocator words (RtImageB: rt_zalloc / rt_zfree at         /        ). *)
Definition RZA_ZALLOC_AR : Z := RtImageB.rtb_zalloc_entry.
Definition RZA_ZFREE_AR : Z := RtImageB.rtb_zfree_entry.

(** gzio's ASan image facts with the harness's allocator words. *)
Definition haR : dimg := mkDimg ZA_SEGTOP RZA_ZALLOC_AR RZA_ZFREE_AR ZA_SL_DESC ZA_SD_DESC ZA_SBL_DESC ZA_ERRMSG_PTRS.

(** deflateInit2_'s level: Z_DEFAULT_COMPRESSION (-1) is 6. *)
Definition eff_levelAR (lva : Z) : Z := if lva =? -1 then 6 else lva.

(** The state's sizes at window bits [wb] and memory level [ml]. *)
Definition wsAR (wb : Z) : Z := Z.shiftl 1 wb.
Definition hsAR (ml : Z) : Z := Z.shiftl 1 (ml + 7).
Definition lbAR (ml : Z) : Z := Z.shiftl 1 (ml + 6).

(** The five allocations: the state, window (2 * w_size), prev (w_size u16), head (hash_size u16), pending (4 * lit). *)
Definition ZA_DINITAR_COST (wb ml : Z) : Z :=
  mcost 5968 + mcost (2 * wsAR wb) + mcost (2 * wsAR wb) + mcost (2 * hsAR ml) + mcost (4 * lbAR ml) + 16.

(** The stream after deflateResetKeep: adler = crc32(0) = 0 at gzip, adler32(0) = 1 otherwise; data_type Z_UNKNOWN. *)
Definition zsAR (wrap : Z) : zstrm := if wrap =? 2 then mkZS 0 0 0 2 MSG_NULL else zsG.

(** The settings deflateInit2_ accepts (and the round trip drives). *)
Definition dset_okAR (lva wba ml st : Z) : Prop :=
  arm_ok wba /\ 1 <= ml <= 9 /\ -1 <= lva <= 9 /\ 0 <= st <= 4.

Section ApiAR.
Variable RT : rt_sig.

Definition deflateInit2_cpsAR (lva wba ml st V : Z) : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F (fc : fcsr0) (m : mem) (S ni ai ti no ao to : Z) (p1 p2 : list byte) (jmsg jstate : word) (jrest : list byte) (lo : Z),
  fdfs_only PMc -> mat_stable PMc ->
  dset_okAR lva wba ml st ->
  a0 = wz S -> a1 = wint lva -> a2 = wint 8 -> a3 = wint wba -> a4 = wint ml -> a5 = wint st -> a6 = wz V ->
  a7 = wz ZS_SIZEOF -> tp = wz TP_A ->
  rw_cells asegs m S (zs_pub ni ai ti no ao to p1 p2 ++ [C8 jmsg; C8 jstate; C8 (wz RZA_ZALLOC_AR); C8 (wz RZA_ZFREE_AR);
                                                          C8 (wz 0); CB 24 jrest]) ->
  strm_ok RT Σ m S -> za_env RT Σ m sp lo -> LIB_A m ->
  ro_cells asegs m V [C1 (Z_to_bv 8 49)] -> acc asegs m V 1 ->
  Z.of_nat (length (rt_live RT Σ)) + 5 <= LIVE_MAX -> ZA_DINITAR_COST (arm_wbits wba) ml <= rt_credit RT Σ ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc ZA_DEFLATEINIT2_ m)))
    (fun c => exists (Σ' : rts RT) (As Aw Ap Ah Ab : Z) (G : N -> Z -> Z),
       let L := Z_drep.mkDL S As Aw Ap Ah Ab 0 0 in
       let wb := arm_wbits wba in
       ASTA RT Σ' PMc (fun ms => exists m', ret_stF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint Z_OK) m' ms
         /\ rt_after RT Σ' (bv_unsigned sp) lo m m'
         /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) [(S, S + ZS_SIZEOF)] m m'
         /\ rw_cells asegs m' S (zs_pub ni ai 0 no ao 0 p1 p2)
         /\ DREPqAG haR asegs m' L (dinitAR_of G (arm_wrap wba) wb ml (eff_levelAR lva) st) (zsAR (arm_wrap wba))
         /\ dszAG (dinitAR_of G (arm_wrap wba) wb ml (eff_levelAR lva) st) (wsAR wb) (hsAR ml) (lbAR ml)) c
       /\ rt_live RT Σ' = dchunksAG L (wsAR wb) (hsAR ml) (lbAR ml) ++ rt_live RT Σ
       /\ rt_frames RT Σ' = rt_frames RT Σ
       /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_credit RT Σ - ZA_DINITAR_COST wb ml <= rt_credit RT Σ').

End ApiAR.
