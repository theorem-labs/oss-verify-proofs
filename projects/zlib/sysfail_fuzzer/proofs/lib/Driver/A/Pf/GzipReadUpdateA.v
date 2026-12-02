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

Lemma gz_read_update_more_walkA :
  forall (s2 s4 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p n len buf got ps : Z) (RNG : footprint) (SP lo : Z)
         (j0 j8 j56 : list byte) (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    grd_upd_preA p n len ps m RNG SP lo
      (grd_spill2A j0 j8 j56 p ++ grd_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    n < len ->
    evtF psegsAS RNG
      (fun ms' => exists (r9' a1' a2' : word) (m' : mem),
         ms' = grd_ms2A (AddrAS.f_gz_read + 848) p s2 (Z_to_bv 64 (buf + n)) s4 (Z_to_bv 64 (len - n))
                        (Z_to_bv 64 (got + n)) r9' ra gp tp t0 t1 t2 (Z_to_bv 64 0) a1' a2' a3 a4 a5 a6 a7
                        t3 t4 t5 t6 F fc m' SP
         /\ grd_upd_postA p n ps m m' SP lo
              (grd_spill2A j0 j8 j56 p ++ grd_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra'))
      (grd_ms2A (AddrAS.f_gz_read + 1000) p s2 (Z_to_bv 64 buf) s4 (Z_to_bv 64 len) (Z_to_bv 64 got)
                (Z_to_bv 64 n) ra gp tp t0 t1 t2 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s2 s4 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p n len buf got ps RNG SP lo
         j0 j8 j56 ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11'
         (((AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & (FPB & FPS)) & CP & N0 & NR) NL.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  pose proof (munch_refl [(p + 16, p + 24)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  unfold grd_spill2A, grd_savedA, shadow_of in FR. cbn [app] in FR.
  unfold grd_ms2A.
  gr_fr p SP AL SZ RV FPS SPL.
   
  zstep. zstep. vsh p 16 SV ESV. shz_rd SZ 2.
  zstep. zstep. if_false.
  zstep. zstep. zstep. zx32_id.
  zstep. zstep. zstep. zstep.
  zstep.
   
  zstep. brF_f BL. clear BL.
  zstep. if_true.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold grd_ms2A, grd_ms0A, grd_upd_postA, grd_st_postA, grd_spill2A, grd_savedA, shadow_of.
  do 4 eexists. split; [reflexivity|].
  split; [exact CP|].
  split; [exact MU|]. split; [exact FR|]. split; [exact MI|]. split; [exact ST| exact WM].
Qed.

Lemma gz_read_update_done_walkA :
  forall (s2 s4 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p n len buf got ps : Z) (RNG : footprint) (SP lo : Z)
         (j0 j8 j56 : list byte) (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    grd_upd_preA p n len ps m RNG SP lo
      (grd_spill2A j0 j8 j56 p ++ grd_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    n = len ->
    evtF psegsAS RNG
      (fun ms' => exists (r9' a1' a2' : word) (m' : mem),
         ms' = grd_ms2A (AddrAS.f_gz_read + 1928) p s2 (Z_to_bv 64 (buf + n)) s4 (Z_to_bv 64 (len - n))
                        (Z_to_bv 64 (got + n)) r9' ra gp tp t0 t1 t2 a0 a1' a2' a3 a4 a5 a6 a7
                        t3 t4 t5 t6 F fc m' SP
         /\ grd_upd_postA p n ps m m' SP lo
              (grd_spill2A j0 j8 j56 p ++ grd_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra'))
      (grd_ms2A (AddrAS.f_gz_read + 1000) p s2 (Z_to_bv 64 buf) s4 (Z_to_bv 64 len) (Z_to_bv 64 got)
                (Z_to_bv 64 n) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s2 s4 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p n len buf got ps RNG SP lo
         j0 j8 j56 ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11'
         (((AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & (FPB & FPS)) & CP & N0 & NR) NL.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  pose proof (munch_refl [(p + 16, p + 24)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  unfold grd_spill2A, grd_savedA, shadow_of in FR. cbn [app] in FR.
  unfold grd_ms2A.
  gr_fr p SP AL SZ RV FPS SPL.
  zstep. zstep. vsh p 16 SV ESV. shz_rd SZ 2.
  zstep. zstep. if_false.
  zstep. zstep. zstep. zx32_id.
  zstep. zstep. zstep. zstep.
  zstep.
   
  zstep. brF_t BL. clear BL.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold grd_ms2A, grd_ms0A, grd_upd_postA, grd_st_postA, grd_spill2A, grd_savedA, shadow_of.
  do 4 eexists. split; [reflexivity|].
  split; [exact CP|].
  split; [exact MU|]. split; [exact FR|]. split; [exact MI|]. split; [exact ST| exact WM].
Qed.

Lemma gz_read_update_stop_walkA :
  forall (s2 s4 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p n len buf got ps : Z) (RNG : footprint) (SP lo : Z)
         (j0 j8 j56 : list byte) (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    grd_upd_preA p n len ps m RNG SP lo
      (grd_spill2A j0 j8 j56 p ++ grd_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    n < len ->
    evtF psegsAS RNG
      (fun ms' => exists (r9' a1' a2' : word) (m' : mem),
         ms' = grd_ms2A (AddrAS.f_gz_read + 1876) p s2 (Z_to_bv 64 (buf + n)) s4 (Z_to_bv 64 (len - n))
                        (Z_to_bv 64 (got + n)) r9' ra gp tp t0 t1 t2 (Z_to_bv 64 (-1)) a1' a2' a3 a4 a5 a6 a7
                        t3 t4 t5 t6 F fc m' SP
         /\ grd_upd_postA p n ps m m' SP lo
              (grd_spill2A j0 j8 j56 p ++ grd_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra'))
      (grd_ms2A (AddrAS.f_gz_read + 1000) p s2 (Z_to_bv 64 buf) s4 (Z_to_bv 64 len) (Z_to_bv 64 got)
                (Z_to_bv 64 n) ra gp tp t0 t1 t2 (Z_to_bv 64 (-1)) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s2 s4 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p n len buf got ps RNG SP lo
         j0 j8 j56 ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11'
         (((AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & (FPB & FPS)) & CP & N0 & NR) NL.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  pose proof (munch_refl [(p + 16, p + 24)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  unfold grd_spill2A, grd_savedA, shadow_of in FR. cbn [app] in FR.
  unfold grd_ms2A.
  gr_fr p SP AL SZ RV FPS SPL.
  zstep. zstep. vsh p 16 SV ESV. shz_rd SZ 2.
  zstep. zstep. if_false.
  zstep. zstep. zstep. zx32_id.
  zstep. zstep. zstep. zstep.
  zstep.
   
  zstep. brF_f BL. clear BL.
  zstep. if_false.
  zstep.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold grd_ms2A, grd_ms0A, grd_upd_postA, grd_st_postA, grd_spill2A, grd_savedA, shadow_of.
  do 4 eexists. split; [reflexivity|].
  split; [exact CP|].
  split; [exact MU|]. split; [exact FR|]. split; [exact MI|]. split; [exact ST| exact WM].
Qed.
