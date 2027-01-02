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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzipReadFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation evtF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzipReadFileEntryA GzipReadFileLoopA.

Lemma gz_read_read_eof_auxA :
  forall (s2 s3 s4 s5 s8 s9 ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 o : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p E r : Z) (RNG : footprint) (SP lo : Z)
         (j0 : list byte) (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    r = 0 ->
    grd_st_preA p m RNG SP lo
      (grd_spill3A j0 p E ++ grd_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    rw_cells psegsAS m (p + 88) [C4 o] ->
    evtF psegsAS RNG
      (fun ms' => exists m' : mem,
         ms' = grd_ms2A (AddrAS.f_gz_read + 1000) p s2 s3 s4 s5 s8 s9 ra gp tp t0 t1 t2 (Z_to_bv 64 0)
                        (Z_to_bv 64 (p + 88)) (Z_to_bv 64 1) a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m' SP
         /\ rw_cells psegsAS m' (p + 88) [C4 (Z_to_bv 64 1)]
         /\ munch [(p + 88, p + 92)] m m'
         /\ grd_st_postA m m' SP lo
              (grd_spill3A j0 p E ++ grd_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra'))
      (grd_ms2A (AddrAS.f_gz_read + 1308) p s2 s3 s4 s5 s8 s9 ra gp tp t0 t1 t2 (Z_to_bv 64 r) a1 a2 a3 a4
                a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s2 s3 s4 s5 s8 s9 ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 o F fc m p E r RNG SP lo
         j0 ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' R0
         ((AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & (FPB & FPS)) CF.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  pose proof (munch_refl [(p + 88, p + 92)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  unfold grd_spill3A, grd_savedA, shadow_of in FR. cbn [app] in FR.
  unfold grd_ms2A.
  gr_fr p SP AL SZ RV FPS SPL.
   
  zstep. replace (r + 0) with r by lia. rewrite (swrap32_smallL r) by lia.
  zstep. decide_lts true.
  zstep.
  zstep. decide_lts false.
  

  zstep.
  shz_rd SZ 11.
  zstep. zstep. if_false.
  zstep. zstep. zstep.
  zstep.
  zstep.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold grd_ms2A, grd_ms0A, grd_st_postA, grd_spill3A, grd_savedA, shadow_of.
  eexists. split; [reflexivity|].
  split; [exact CF|].
  split; [exact MU|]. split; [exact FR|]. split; [exact MI|]. split; [exact ST| exact WM].
Qed.

Lemma gz_read_read_eof_walkA :
  forall (s2 s3 s4 s5 s8 s9 ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 o : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p E : Z) (RNG : footprint) (SP lo : Z)
         (j0 : list byte) (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    grd_st_preA p m RNG SP lo
      (grd_spill3A j0 p E ++ grd_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    rw_cells psegsAS m (p + 88) [C4 o] ->
    evtF psegsAS RNG
      (fun ms' => exists m' : mem,
         ms' = grd_ms2A (AddrAS.f_gz_read + 1000) p s2 s3 s4 s5 s8 s9 ra gp tp t0 t1 t2 (Z_to_bv 64 0)
                        (Z_to_bv 64 (p + 88)) (Z_to_bv 64 1) a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m' SP
         /\ rw_cells psegsAS m' (p + 88) [C4 (Z_to_bv 64 1)]
         /\ munch [(p + 88, p + 92)] m m'
         /\ grd_st_postA m m' SP lo
              (grd_spill3A j0 p E ++ grd_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra'))
      (grd_ms2A (AddrAS.f_gz_read + 1308) p s2 s3 s4 s5 s8 s9 ra gp tp t0 t1 t2 (Z_to_bv 64 0) a1 a2 a3 a4
                a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s2 s3 s4 s5 s8 s9 ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 o F fc m p E RNG SP lo
         j0 ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' PRE CF.
  exact (gz_read_read_eof_auxA s2 s3 s4 s5 s8 s9 ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 o F fc m p E 0
           RNG SP lo j0 ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' eq_refl PRE CF).
Qed.
