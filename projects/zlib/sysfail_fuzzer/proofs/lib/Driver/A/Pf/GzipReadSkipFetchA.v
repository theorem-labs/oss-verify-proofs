(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzRdOpsNrLeafPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation evtF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzipReadFrameA.

Lemma gz_read_skip_fetch_noeof_walkA :
  forall (s3 s5 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (RNG : footprint) (SP lo : Z)
         (j' : list byte) (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    grd_st_preA p m RNG SP lo (grd_spill1A j' p ++ grd_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    rw_cells psegsAS m p [C4 (Z_to_bv 64 0)] -> rw_cells psegsAS m (p + 88) [C4 (Z_to_bv 64 0)] ->
    evtF psegsAS RNG
      (fun ms' => ms' = grd_ms1A AddrAS.f_gz_fetch p s3 s5 (Z_to_bv 64 (AddrAS.f_gz_read + 436)) gp tp t0 t1 t2
                          (Z_to_bv 64 p) (Z_to_bv 64 0) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP)
      (grd_ms1A (AddrAS.f_gz_read + 260) p s3 s5 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
                F fc m SP).
Proof.
  intros s3 s5 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p RNG SP lo
         j' ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11'
         ((AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & (FPB & FPS)) CV CE.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  unfold grd_spill1A, grd_savedA in FR. cbn [app] in FR.
  gr_fr p SP AL SZ RV FPS SPL.
  

  shz_rd0 SZ SV.
  zstep. zstep. if_false.
  zstep. rewrite (zx32_smallL 0) by lia.
  zstep. if_true.
  shz_rd SZ 11.
  zstep. zstep. if_false.
  zstep. zstep. rewrite (sx32_small 0) by lia.
  zstep. if_true.
  zstep. zstep.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold grd_ms1A, grd_ms0A, shadow_of. reflexivity.
Qed.

Lemma gz_read_skip_fetch_pend_walkA :
  forall (s3 s5 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p ef ain : Z) (RNG : footprint) (SP lo : Z)
         (j' : list byte) (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    grd_st_preA p m RNG SP lo (grd_spill1A j' p ++ grd_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    rw_cells psegsAS m p [C4 (Z_to_bv 64 0)] -> rw_cells psegsAS m (p + 88) [C4 (Z_to_bv 64 ef)] ->
    rw_cells psegsAS m (p + 144) [C4 (Z_to_bv 64 ain)] ->
    - 2 ^ 31 <= ef < 2 ^ 31 -> ef <> 0 -> 0 < ain < 2 ^ 31 ->
    evtF psegsAS RNG
      (fun ms' => exists a1' : word,
         ms' = grd_ms1A AddrAS.f_gz_fetch p s3 s5 (Z_to_bv 64 (AddrAS.f_gz_read + 436)) gp tp t0 t1 t2
                        (Z_to_bv 64 p) a1' a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP)
      (grd_ms1A (AddrAS.f_gz_read + 260) p s3 s5 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
                F fc m SP).
Proof.
  intros s3 s5 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p ef ain RNG SP lo
         j' ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11'
         ((AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & (FPB & FPS)) CV CE CA ER EN AR.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  unfold grd_spill1A, grd_savedA in FR. cbn [app] in FR.
  gr_fr p SP AL SZ RV FPS SPL.
  shz_rd0 SZ SV.
  zstep. zstep. if_false.
  zstep. rewrite (zx32_smallL 0) by lia.
  zstep. if_true.
  shz_rd SZ 11.
  zstep. zstep. if_false.
  zstep. zstep. rewrite (sx32_small ef) by lia.
  

  destruct (Z_lt_le_dec ef 0) as [ENG | EPS].
  1: rewrite <- (z2bv_wrapL ef).
  1: assert (EW : 0 <= ef + 2 ^ 64 < 2 ^ 64) by lia.
  all: zstep.
  all: brF_f BE.
  all: shz_rd SZ 18.
  all: zstep.
  all: zstep.
  all: if_false.
  all: zstep.
  all: zstep.
  all: rewrite (sx32_small ain) by lia.
  all: zstep.
  all: brF_f BA.
  all: zstep.
  all: zstep.
  all: unfold id in ESV.
  all: subst SV.
  all: apply evtF_done.
  all: unfold grd_ms1A, grd_ms0A, shadow_of.
  all: eexists.
  all: reflexivity.
Qed.

Lemma gz_read_skip_fetch_ret_ok_walkA :
  forall (s3 s5 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p sk : Z) (RNG : footprint) (SP : Z),
    gz_blkA m p -> nrl_fpA RNG 272 SP -> gz_fpA RNG p ->
    rw_cells psegsAS m (p + 112) [C8 (Z_to_bv 64 sk)] -> 0 < sk < 2 ^ 63 ->
    evtF psegsAS RNG
      (fun ms' => ms' = grd_ms1A (AddrAS.f_gz_read + 260) p s3 s5 ra gp tp t0 t1 t2
                          (Z_to_bv 64 sk) (Z_to_bv 64 (-1)) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP)
      (grd_ms1A (AddrAS.f_gz_read + 436) p s3 s5 ra gp tp t0 t1 t2 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
                t3 t4 t5 t6 F fc m SP).
Proof.
  intros s3 s5 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p sk RNG SP
         (AL & SZ & RV) (RIMG & RSTK) (FPB & FPS) CK KR.
  gr_sv p AL SZ RV FPS.
   
  zstep. zstep. if_true.
  shz_rd SZ 14.
  zstep. zstep. if_false.
  zstep. zstep.
  zstep. brF_f B1. clear B1.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold grd_ms1A, grd_ms0A, shadow_of. reflexivity.
Qed.

Lemma gz_read_skip_fetch_ret_have_walkA :
  forall (s3 s5 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p hv sk : Z) (RNG : footprint) (SP : Z),
    gz_blkA m p -> nrl_fpA RNG 272 SP -> gz_fpA RNG p ->
    rw_cells psegsAS m p [C4 (Z_to_bv 64 hv)] -> rw_cells psegsAS m (p + 112) [C8 (Z_to_bv 64 sk)] ->
    0 < hv < 2 ^ 31 -> 0 < sk < 2 ^ 63 ->
    evtF psegsAS RNG
      (fun ms' => ms' = grd_ms1A (AddrAS.f_gz_read + 260) p s3 s5 ra gp tp t0 t1 t2
                          (Z_to_bv 64 sk) (Z_to_bv 64 (-1)) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP)
      (grd_ms1A (AddrAS.f_gz_read + 436) p s3 s5 ra gp tp t0 t1 t2 (Z_to_bv 64 (-1)) a1 a2 a3 a4 a5 a6 a7
                t3 t4 t5 t6 F fc m SP).
Proof.
  intros s3 s5 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p hv sk RNG SP
         (AL & SZ & RV) (RIMG & RSTK) (FPB & FPS) CV CK HR KR.
  gr_sv p AL SZ RV FPS.
   
  zstep. zstep. if_false.
  shz_rd0 SZ SV.
  zstep. zstep. if_false.
  zstep. rewrite (sx32_small hv) by lia.
  zstep. brF_f B0. clear B0.
  shz_rd SZ 14.
  zstep. zstep. if_false.
  zstep. zstep.
  zstep. brF_f B1. clear B1.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold grd_ms1A, grd_ms0A, shadow_of. reflexivity.
Qed.

Lemma gz_read_skip_fetch_ret_none_walkA :
  forall (s3 s5 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (RNG : footprint) (SP : Z),
    gz_blkA m p -> nrl_fpA RNG 272 SP -> gz_fpA RNG p ->
    rw_cells psegsAS m p [C4 (Z_to_bv 64 0)] ->
    evtF psegsAS RNG
      (fun ms' => ms' = grd_ms0A (AddrAS.f_gz_read + 1928) p (Z_to_bv 64 (shadow_of p + 18))
                          (Z_to_bv 64 (shadow_of p)) s3 (Z_to_bv 64 (shadow_of p + 14)) s5
                          (Z_to_bv 64 (shadow_of p + 1)) (Z_to_bv 64 0) (Z_to_bv 64 (shadow_of p + 11))
                          (Z_to_bv 64 (shadow_of p + 2)) ra gp tp t0 t1 t2 (Z_to_bv 64 0) (Z_to_bv 64 (-1)) a2 a3
                          a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP)
      (grd_ms1A (AddrAS.f_gz_read + 436) p s3 s5 ra gp tp t0 t1 t2 (Z_to_bv 64 (-1)) a1 a2 a3 a4 a5 a6 a7
                t3 t4 t5 t6 F fc m SP).
Proof.
  intros s3 s5 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p RNG SP
         (AL & SZ & RV) (RIMG & RSTK) (FPB & FPS) CV.
  gr_sv p AL SZ RV FPS.
  zstep. zstep. if_false.
  shz_rd0 SZ SV.
  zstep. zstep. if_false.
  zstep. rewrite (sx32_small 0) by lia.
  zstep. if_true.
  zstep. zstep.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold grd_ms0A, shadow_of. reflexivity.
Qed.
