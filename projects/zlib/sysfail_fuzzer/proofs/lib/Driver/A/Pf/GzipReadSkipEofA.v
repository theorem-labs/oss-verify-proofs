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

Lemma gz_read_skip_eof_err_walkA :
  forall (s3 s5 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (RNG : footprint) (SP lo : Z)
         (j' : list byte) (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    grd_st_preA p m RNG SP lo (grd_spill1A j' p ++ grd_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    rw_cells psegsAS m (p + 72) [C4 (Z_to_bv 64 2)] -> rw_cells psegsAS m (p + 120) [C4 (Z_to_bv 64 0)] ->
    evtF psegsAS RNG
      (fun ms' => ms' = grd_ms1A AddrAS.f_gz_error p s3 s5 (Z_to_bv 64 (AddrAS.f_gz_read + 628)) gp tp t0 t1 t2
                          (Z_to_bv 64 p) (Z_to_bv 64 (-5)) (Z_to_bv 64 AddrAS.d_gzread____str__3) a3 a4 a5 a6 a7
                          t3 t4 t5 t6 F fc m SP)
      (grd_ms1A (AddrAS.f_gz_read + 548) p s3 s5 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
                F fc m SP).
Proof.
  intros s3 s5 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p RNG SP lo
         j' ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11'
         ((AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & (FPB & FPS)) CH CR.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  unfold grd_spill1A, grd_savedA in FR. cbn [app] in FR.
  gr_fr p SP AL SZ RV FPS SPL.
  

  zstep. zstep. zstep. vsh p 72 SV ESV. shz_rd SZ 9.
  zstep. zstep. if_false.
  zstep. rewrite (sx32_small 2) by lia.
  zstep. zstep. if_false.
  zstep. zstep. zstep. vsh p 120 SV ESV. shz_rd SZ 15.
  zstep. zstep. if_false.
  zstep. rewrite (sx32_small 0) by lia.
  zstep. if_false.
  zstep. zstep. zstep. zstep. zstep.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold grd_ms1A, grd_ms0A, shadow_of. reflexivity.
Qed.

Lemma gz_read_skip_eof_plain_how_walkA :
  forall (s3 s5 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p hw : Z) (RNG : footprint) (SP lo : Z)
         (j' : list byte) (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    grd_st_preA p m RNG SP lo (grd_spill1A j' p ++ grd_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    rw_cells psegsAS m (p + 72) [C4 (Z_to_bv 64 hw)] -> - 2 ^ 31 <= hw < 2 ^ 31 -> hw <> 2 ->
    evtF psegsAS RNG
      (fun ms' => exists a0' a1' a2' : word,
         ms' = grd_ms1A (AddrAS.f_gz_read + 628) p s3 s5 ra gp tp t0 t1 t2 a0' a1' a2' a3 a4 a5 a6 a7
                        t3 t4 t5 t6 F fc m SP)
      (grd_ms1A (AddrAS.f_gz_read + 548) p s3 s5 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
                F fc m SP).
Proof.
  intros s3 s5 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p hw RNG SP lo
         j' ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11'
         ((AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & (FPB & FPS)) CH HR HN.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  unfold grd_spill1A, grd_savedA in FR. cbn [app] in FR.
  gr_fr p SP AL SZ RV FPS SPL.
  zstep. zstep. zstep. vsh p 72 SV ESV. shz_rd SZ 9.
  zstep. zstep. if_false.
  zstep. rewrite (sx32_small hw) by lia.
  destruct (Z_lt_le_dec hw 0) as [HNG | HPS].
  1: rewrite <- (z2bv_wrapL hw).
  1: assert (HW : 0 <= hw + 2 ^ 64 < 2 ^ 64) by lia.
  all: zstep.
  all: zstep.
  all: brF_t BH.
  all: unfold id in ESV.
  all: subst SV.
  all: apply evtF_done.
  all: unfold grd_ms1A, grd_ms0A, shadow_of.
  all: do 3 eexists.
  all: reflexivity.
Qed.

Lemma gz_read_skip_eof_plain_err_walkA :
  forall (s3 s5 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p er : Z) (RNG : footprint) (SP lo : Z)
         (j' : list byte) (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    grd_st_preA p m RNG SP lo (grd_spill1A j' p ++ grd_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    rw_cells psegsAS m (p + 72) [C4 (Z_to_bv 64 2)] -> rw_cells psegsAS m (p + 120) [C4 (Z_to_bv 64 er)] ->
    - 2 ^ 31 <= er < 2 ^ 31 -> er <> 0 ->
    evtF psegsAS RNG
      (fun ms' => exists a0' a1' a2' : word,
         ms' = grd_ms1A (AddrAS.f_gz_read + 628) p s3 s5 ra gp tp t0 t1 t2 a0' a1' a2' a3 a4 a5 a6 a7
                        t3 t4 t5 t6 F fc m SP)
      (grd_ms1A (AddrAS.f_gz_read + 548) p s3 s5 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
                F fc m SP).
Proof.
  intros s3 s5 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p er RNG SP lo
         j' ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11'
         ((AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & (FPB & FPS)) CH CR RR RN.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  unfold grd_spill1A, grd_savedA in FR. cbn [app] in FR.
  gr_fr p SP AL SZ RV FPS SPL.
  zstep. zstep. zstep. vsh p 72 SV ESV. shz_rd SZ 9.
  zstep. zstep. if_false.
  zstep. rewrite (sx32_small 2) by lia.
  zstep. zstep. if_false.
  zstep. zstep. zstep. vsh p 120 SV ESV. shz_rd SZ 15.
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
  all: unfold grd_ms1A, grd_ms0A, shadow_of.
  all: do 3 eexists.
  all: reflexivity.
Qed.

Lemma gz_read_skip_eof_end_walkA :
  forall (s3 s5 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (sk : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p pa : Z) (RNG : footprint) (SP lo : Z)
         (j' : list byte) (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    grd_st_preA p m RNG SP lo (grd_spill1A j' p ++ grd_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    rw_cells psegsAS m (p + 112) [C8 sk] -> rw_cells psegsAS m (p + 92) [C4 (Z_to_bv 64 pa)] ->
    evtF psegsAS RNG
      (fun ms' => exists (m' : mem),
         ms' = grd_ms1A (AddrAS.f_gz_read + 668) p s3 s5 ra gp tp t0 t1 t2 (Z_to_bv 64 (p + 92))
                        (Z_to_bv 64 1) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m' SP
         /\ rw_cells psegsAS m' (p + 112) [C8 (Z_to_bv 64 0)] /\ rw_cells psegsAS m' (p + 92) [C4 (Z_to_bv 64 1)]
         /\ munch [(p + 112, p + 120); (p + 92, p + 96)] m m'
         /\ grd_st_postA m m' SP lo
              (grd_spill1A j' p ++ grd_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra'))
      (grd_ms1A (AddrAS.f_gz_read + 628) p s3 s5 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
                F fc m SP).
Proof.
  intros s3 s5 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 sk F fc m p pa RNG SP lo
         j' ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11'
         ((AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & (FPB & FPS)) CK CP.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  pose proof (munch_refl [(p + 112, p + 120); (p + 92, p + 96)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  unfold grd_spill1A, grd_savedA in FR. cbn [app] in FR.
  gr_fr p SP AL SZ RV FPS SPL.
   
  shz_rd SZ 14.
  zstep. zstep. if_false.
  zstep.
  zstep. zstep. zstep. vsh p 92 SV ESV. shz_rd SZ 11.
  zstep. zstep. if_false.
  zstep.
  zstep.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold grd_ms1A, grd_ms0A, grd_st_postA, grd_spill1A, grd_savedA, shadow_of.
  eexists. split; [reflexivity|].
  split; [exact CK|]. split; [exact CP|].
  split; [exact MU|]. split; [exact FR|]. split; [exact MI|]. split; [exact ST| exact WM].
Qed.
