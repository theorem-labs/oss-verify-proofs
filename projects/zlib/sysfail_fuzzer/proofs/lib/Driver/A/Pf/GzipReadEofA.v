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

Lemma gz_read_loop_nohave_noeof_walkA :
  forall (s2 s3 s4 s8 s9 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p len : Z) (RNG : footprint) (SP lo : Z)
         (j0 j8 j56 : list byte) (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    grd_st_preA p m RNG SP lo
      (grd_spill2A j0 j8 j56 p ++ grd_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    rw_cells psegsAS m p [C4 (Z_to_bv 64 0)] -> rw_cells psegsAS m (p + 88) [C4 (Z_to_bv 64 0)] ->
    0 < len < 2 ^ 31 ->
    evtF psegsAS RNG
      (fun ms' => ms' = grd_ms2A (AddrAS.f_gz_read + 1108) p (Z_to_bv 64 len) s3 s4 (Z_to_bv 64 len) s8
                          (Z_to_bv 64 0) ra gp tp t0 t1 t2 (Z_to_bv 64 0) a1 (Z_to_bv 64 (p + 144)) a3 a4 a5 a6 a7
                          t3 t4 t5 t6 F fc m SP)
      (grd_ms2A (AddrAS.f_gz_read + 848) p s2 s3 s4 (Z_to_bv 64 len) s8 s9 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4
                a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s2 s3 s4 s8 s9 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p len RNG SP lo
         j0 j8 j56 ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11'
         ((AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & (FPB & FPS)) CV CE LR.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  unfold grd_spill2A, grd_savedA, shadow_of in FR. cbn [app] in FR.
  unfold grd_ms2A.
  gr_fr p SP AL SZ RV FPS SPL.
  

  shz_rd0 SZ SV.
  zstep.
  zstep. brF_t BL. clear BL.
  zstep. zstep.
  zstep. if_false.
  zstep. rewrite (sx32_small 0) by lia.
  zstep. if_true.
  zstep.
  shz_rd SZ 11.
  zstep. zstep. if_false.
  zstep. zstep. rewrite (sx32_small 0) by lia.
  zstep. if_true.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold grd_ms2A, grd_ms0A, shadow_of. reflexivity.
Qed.

Lemma gz_read_loop_nohave_pend_walkA :
  forall (s2 s3 s4 s8 s9 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p len ef ain : Z) (RNG : footprint) (SP lo : Z)
         (j0 j8 j56 : list byte) (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    grd_st_preA p m RNG SP lo
      (grd_spill2A j0 j8 j56 p ++ grd_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    rw_cells psegsAS m p [C4 (Z_to_bv 64 0)] -> rw_cells psegsAS m (p + 88) [C4 (Z_to_bv 64 ef)] ->
    rw_cells psegsAS m (p + 144) [C4 (Z_to_bv 64 ain)] ->
    0 < len < 2 ^ 31 -> - 2 ^ 31 <= ef < 2 ^ 31 -> ef <> 0 -> 0 < ain < 2 ^ 31 ->
    evtF psegsAS RNG
      (fun ms' => ms' = grd_ms2A (AddrAS.f_gz_read + 1108) p (Z_to_bv 64 len) s3 s4 (Z_to_bv 64 len) s8
                          (Z_to_bv 64 0) ra gp tp t0 t1 t2 (Z_to_bv 64 ain) a1 (Z_to_bv 64 (p + 144)) a3 a4 a5 a6
                          a7 t3 t4 t5 t6 F fc m SP)
      (grd_ms2A (AddrAS.f_gz_read + 848) p s2 s3 s4 (Z_to_bv 64 len) s8 s9 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4
                a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s2 s3 s4 s8 s9 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p len ef ain RNG SP lo
         j0 j8 j56 ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11'
         ((AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & (FPB & FPS)) CV CE CA LR ER EN AR.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  unfold grd_spill2A, grd_savedA, shadow_of in FR. cbn [app] in FR.
  unfold grd_ms2A.
  gr_fr p SP AL SZ RV FPS SPL.
  shz_rd0 SZ SV.
  zstep.
  zstep. brF_t BL. clear BL.
  zstep. zstep.
  zstep. if_false.
  zstep. rewrite (sx32_small 0) by lia.
  zstep. if_true.
  zstep.
  shz_rd SZ 11.
  zstep. zstep. if_false.
  zstep. zstep. rewrite (sx32_small ef) by lia.
   
  destruct (Z_lt_le_dec ef 0) as [ENG | EPS].
  1: rewrite <- (z2bv_wrapL ef).
  1: assert (EW : 0 <= ef + 2 ^ 64 < 2 ^ 64) by lia.
  all: zstep.
  all: brF_f BE.
  all: zstep.
  all: zstep.
  all: vsh p 144 SV ESV.
  all: shz_rd SZ 18.
  all: zstep.
  all: zstep.
  all: if_false.
  all: zstep.
  all: rewrite (sx32_small ain) by lia.
  all: zstep.
  all: brF_f BA.
  all: unfold id in ESV.
  all: subst SV.
  all: apply evtF_done.
  all: unfold grd_ms2A, grd_ms0A, shadow_of.
  all: reflexivity.
Qed.

Lemma gz_read_loop_nohave_end_walkA :
  forall (s2 s3 s4 s8 s9 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p len ef : Z) (RNG : footprint) (SP lo : Z)
         (j0 j8 j56 : list byte) (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    grd_st_preA p m RNG SP lo
      (grd_spill2A j0 j8 j56 p ++ grd_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    rw_cells psegsAS m p [C4 (Z_to_bv 64 0)] -> rw_cells psegsAS m (p + 88) [C4 (Z_to_bv 64 ef)] ->
    rw_cells psegsAS m (p + 144) [C4 (Z_to_bv 64 0)] ->
    0 < len < 2 ^ 31 -> - 2 ^ 31 <= ef < 2 ^ 31 -> ef <> 0 ->
    evtF psegsAS RNG
      (fun ms' => ms' = grd_ms2A (AddrAS.f_gz_read + 1800) p (Z_to_bv 64 len) s3 s4 (Z_to_bv 64 len) s8
                          (Z_to_bv 64 0) ra gp tp t0 t1 t2 (Z_to_bv 64 0) a1 (Z_to_bv 64 (p + 144)) a3 a4 a5 a6 a7
                          t3 t4 t5 t6 F fc m SP)
      (grd_ms2A (AddrAS.f_gz_read + 848) p s2 s3 s4 (Z_to_bv 64 len) s8 s9 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4
                a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s2 s3 s4 s8 s9 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p len ef RNG SP lo
         j0 j8 j56 ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11'
         ((AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & (FPB & FPS)) CV CE CA LR ER EN.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  unfold grd_spill2A, grd_savedA, shadow_of in FR. cbn [app] in FR.
  unfold grd_ms2A.
  gr_fr p SP AL SZ RV FPS SPL.
  shz_rd0 SZ SV.
  zstep.
  zstep. brF_t BL. clear BL.
  zstep. zstep.
  zstep. if_false.
  zstep. rewrite (sx32_small 0) by lia.
  zstep. if_true.
  zstep.
  shz_rd SZ 11.
  zstep. zstep. if_false.
  zstep. zstep. rewrite (sx32_small ef) by lia.
  destruct (Z_lt_le_dec ef 0) as [ENG | EPS].
  1: rewrite <- (z2bv_wrapL ef).
  1: assert (EW : 0 <= ef + 2 ^ 64 < 2 ^ 64) by lia.
  all: zstep.
  all: brF_f BE.
  all: zstep.
  all: zstep.
  all: vsh p 144 SV ESV.
  all: shz_rd SZ 18.
  all: zstep.
  all: zstep.
  all: if_false.
  all: zstep.
  all: rewrite (sx32_small 0) by lia.
  all: zstep.
  all: if_true.
  all: unfold id in ESV.
  all: subst SV.
  all: apply evtF_done.
  all: unfold grd_ms2A, grd_ms0A, shadow_of.
  all: reflexivity.
Qed.

Lemma gz_read_end_err_walkA :
  forall (s2 s3 s4 s5 s8 s9 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (RNG : footprint) (SP lo : Z)
         (j0 j8 j56 : list byte) (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    grd_st_preA p m RNG SP lo
      (grd_spill2A j0 j8 j56 p ++ grd_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    rw_cells psegsAS m (p + 72) [C4 (Z_to_bv 64 2)] -> rw_cells psegsAS m (p + 120) [C4 (Z_to_bv 64 0)] ->
    evtF psegsAS RNG
      (fun ms' => ms' = grd_ms2A AddrAS.f_gz_error p s2 s3 s4 s5 s8 s9 (Z_to_bv 64 (AddrAS.f_gz_read + 1876))
                          gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 (-5)) (Z_to_bv 64 AddrAS.d_gzread____str__3)
                          a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP)
      (grd_ms2A (AddrAS.f_gz_read + 1800) p s2 s3 s4 s5 s8 s9 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
                t3 t4 t5 t6 F fc m SP).
Proof.
  intros s2 s3 s4 s5 s8 s9 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p RNG SP lo
         j0 j8 j56 ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11'
         ((AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & (FPB & FPS)) CH CR.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  unfold grd_spill2A, grd_savedA, shadow_of in FR. cbn [app] in FR.
  unfold grd_ms2A.
  gr_fr p SP AL SZ RV FPS SPL.
  

  zstep.
  shz_rd SZ 9.
  zstep. zstep. if_false.
  zstep. zstep. rewrite (sx32_small 2) by lia.
  zstep. zstep.
  zstep. if_false.
  zstep. zstep. vsh p 120 SV ESV. shz_rd SZ 15.
  zstep. zstep. if_false.
  zstep. rewrite (sx32_small 0) by lia.
  zstep. if_false.
  zstep. zstep. zstep. zstep. zstep.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold grd_ms2A, grd_ms0A, shadow_of. reflexivity.
Qed.

Lemma gz_read_end_plain_how_walkA :
  forall (s2 s3 s4 s5 s8 s9 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p hw : Z) (RNG : footprint) (SP lo : Z)
         (j0 j8 j56 : list byte) (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    grd_st_preA p m RNG SP lo
      (grd_spill2A j0 j8 j56 p ++ grd_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    rw_cells psegsAS m (p + 72) [C4 (Z_to_bv 64 hw)] -> - 2 ^ 31 <= hw < 2 ^ 31 -> hw <> 2 ->
    evtF psegsAS RNG
      (fun ms' => exists a0' a1' a2' : word,
         ms' = grd_ms2A (AddrAS.f_gz_read + 1876) p s2 s3 s4 s5 s8 s9 ra gp tp t0 t1 t2 a0' a1' a2' a3 a4 a5
                        a6 a7 t3 t4 t5 t6 F fc m SP)
      (grd_ms2A (AddrAS.f_gz_read + 1800) p s2 s3 s4 s5 s8 s9 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
                t3 t4 t5 t6 F fc m SP).
Proof.
  intros s2 s3 s4 s5 s8 s9 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p hw RNG SP lo
         j0 j8 j56 ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11'
         ((AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & (FPB & FPS)) CH HR HN.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  unfold grd_spill2A, grd_savedA, shadow_of in FR. cbn [app] in FR.
  unfold grd_ms2A.
  gr_fr p SP AL SZ RV FPS SPL.
  zstep.
  shz_rd SZ 9.
  zstep. zstep. if_false.
  zstep. zstep. rewrite (sx32_small hw) by lia.
  destruct (Z_lt_le_dec hw 0) as [HNG | HPS].
  1: rewrite <- (z2bv_wrapL hw).
  1: assert (HW : 0 <= hw + 2 ^ 64 < 2 ^ 64) by lia.
  all: zstep.
  all: zstep.
  all: zstep.
  all: brF_t BH.
  all: unfold id in ESV.
  all: subst SV.
  all: apply evtF_done.
  all: unfold grd_ms2A, grd_ms0A, shadow_of.
  all: do 3 eexists.
  all: reflexivity.
Qed.

Lemma gz_read_end_plain_err_walkA :
  forall (s2 s3 s4 s5 s8 s9 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p er : Z) (RNG : footprint) (SP lo : Z)
         (j0 j8 j56 : list byte) (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    grd_st_preA p m RNG SP lo
      (grd_spill2A j0 j8 j56 p ++ grd_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    rw_cells psegsAS m (p + 72) [C4 (Z_to_bv 64 2)] -> rw_cells psegsAS m (p + 120) [C4 (Z_to_bv 64 er)] ->
    - 2 ^ 31 <= er < 2 ^ 31 -> er <> 0 ->
    evtF psegsAS RNG
      (fun ms' => exists a0' a1' a2' : word,
         ms' = grd_ms2A (AddrAS.f_gz_read + 1876) p s2 s3 s4 s5 s8 s9 ra gp tp t0 t1 t2 a0' a1' a2' a3 a4 a5
                        a6 a7 t3 t4 t5 t6 F fc m SP)
      (grd_ms2A (AddrAS.f_gz_read + 1800) p s2 s3 s4 s5 s8 s9 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
                t3 t4 t5 t6 F fc m SP).
Proof.
  intros s2 s3 s4 s5 s8 s9 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p er RNG SP lo
         j0 j8 j56 ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11'
         ((AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & (FPB & FPS)) CH CR RR RN.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  unfold grd_spill2A, grd_savedA, shadow_of in FR. cbn [app] in FR.
  unfold grd_ms2A.
  gr_fr p SP AL SZ RV FPS SPL.
  zstep.
  shz_rd SZ 9.
  zstep. zstep. if_false.
  zstep. zstep. rewrite (sx32_small 2) by lia.
  zstep. zstep.
  zstep. if_false.
  zstep. zstep. vsh p 120 SV ESV. shz_rd SZ 15.
  zstep. zstep. if_false.
  zstep. rewrite (sx32_small er) by lia.
  destruct (Z_lt_le_dec er 0) as [RNG0 | RPS].
  1: rewrite <- (z2bv_wrapL er).
  1: assert (RW : 0 <= er + 2 ^ 64 < 2 ^ 64) by lia.
  all: zstep.
  all: brF_t BR.
  all: unfold id in ESV.
  all: subst SV.
  all: apply evtF_done.
  all: unfold grd_ms2A, grd_ms0A, shadow_of.
  all: do 3 eexists.
  all: reflexivity.
Qed.

Lemma gz_read_tail_noeof_walkA :
  forall (s2 s3 s4 s5 s8 s9 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (RNG : footprint) (SP lo : Z)
         (j0 j8 j56 : list byte) (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    grd_st_preA p m RNG SP lo
      (grd_spill2A j0 j8 j56 p ++ grd_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    rw_cells psegsAS m (p + 88) [C4 (Z_to_bv 64 0)] ->
    evtF psegsAS RNG
      (fun ms' => ms' = grd_ms2A (AddrAS.f_gz_read + 1928) p s2 s3 s4 s5 s8 s9 ra gp tp t0 t1 t2 (Z_to_bv 64 0)
                          a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP)
      (grd_ms2A (AddrAS.f_gz_read + 1876) p s2 s3 s4 s5 s8 s9 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
                t3 t4 t5 t6 F fc m SP).
Proof.
  intros s2 s3 s4 s5 s8 s9 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p RNG SP lo
         j0 j8 j56 ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11'
         ((AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & (FPB & FPS)) CE.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  unfold grd_spill2A, grd_savedA, shadow_of in FR. cbn [app] in FR.
  unfold grd_ms2A.
  gr_fr p SP AL SZ RV FPS SPL.
   
  zstep.
  shz_rd SZ 11.
  zstep. zstep. if_false.
  zstep. zstep. rewrite (sx32_small 0) by lia.
  zstep. if_true.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold grd_ms2A, grd_ms0A, shadow_of. reflexivity.
Qed.

Lemma gz_read_tail_eof_walkA :
  forall (s2 s3 s4 s5 s8 s9 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p ef pa : Z) (RNG : footprint) (SP lo : Z)
         (j0 j8 j56 : list byte) (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    grd_st_preA p m RNG SP lo
      (grd_spill2A j0 j8 j56 p ++ grd_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    rw_cells psegsAS m (p + 88) [C4 (Z_to_bv 64 ef)] -> rw_cells psegsAS m (p + 92) [C4 (Z_to_bv 64 pa)] ->
    - 2 ^ 31 <= ef < 2 ^ 31 -> ef <> 0 ->
    evtF psegsAS RNG
      (fun ms' => exists (m' : mem),
         ms' = grd_ms2A (AddrAS.f_gz_read + 1928) p s2 s3 s4 s5 s8 s9 ra gp tp t0 t1 t2 (Z_to_bv 64 (p + 92))
                        (Z_to_bv 64 1) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m' SP
         /\ rw_cells psegsAS m' (p + 92) [C4 (Z_to_bv 64 1)]
         /\ munch [(p + 92, p + 96)] m m'
         /\ grd_st_postA m m' SP lo
              (grd_spill2A j0 j8 j56 p ++ grd_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra'))
      (grd_ms2A (AddrAS.f_gz_read + 1876) p s2 s3 s4 s5 s8 s9 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
                t3 t4 t5 t6 F fc m SP).
Proof.
  intros s2 s3 s4 s5 s8 s9 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p ef pa RNG SP lo
         j0 j8 j56 ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11'
         ((AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & (FPB & FPS)) CE CP ER EN.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  pose proof (munch_refl [(p + 92, p + 96)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  unfold grd_spill2A, grd_savedA, shadow_of in FR. cbn [app] in FR.
  unfold grd_ms2A.
  gr_fr p SP AL SZ RV FPS SPL.
  zstep.
  shz_rd SZ 11.
  zstep. zstep. if_false.
  zstep. zstep. rewrite (sx32_small ef) by lia.
   
  destruct (Z_lt_le_dec ef 0) as [ENG | EPS].
  1: rewrite <- (z2bv_wrapL ef).
  1: assert (EW : 0 <= ef + 2 ^ 64 < 2 ^ 64) by lia.
  all: zstep.
  all: brF_f BE.
  all: zstep.
  all: zstep.
  all: zstep.
  all: vsh p 92 SV ESV.
  all: zstep.
  all: zstep.
  all: if_false.
  all: zstep.
  all: zstep.
  all: unfold id in ESV.
  all: subst SV.
  all: apply evtF_done.
  all: unfold grd_ms2A, grd_ms0A, grd_st_postA, grd_spill2A, grd_savedA, shadow_of.
  all: eexists.
  all: split; [reflexivity|].
  all: split; [exact CP|].
  all: split; [exact MU|].
  all: split; [exact FR|].
  all: split; [exact MI|].
  all: split; [exact ST| exact WM].
Qed.
