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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzipReadFileErrorWalkA.

Lemma gz_read_err_again_walkA :
  forall (s2 s3 s4 s5 s8 ra gp tp t0 t1 t2 a0 a1 a3 a4 a5 a6 a7 t3 t4 t5 t6 o : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p E got : Z) (RNG : footprint) (SP lo : Z)
         (j0 : list byte) (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    grd_err_preA p E 11 m RNG SP lo
      (grd_spill3A j0 p E ++ grd_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    rw_cells psegsAS m (p + 76) [C4 o] -> 0 < got < 2 ^ 31 ->
    evtF psegsAS RNG
      (fun ms' => exists m' : mem,
         ms' = grd_ms2A (AddrAS.f_gz_read + 1000) p s2 s3 s4 s5 s8 (Z_to_bv 64 got) ra gp tp t0 t1 t2
                        (Z_to_bv 64 0) (Z_to_bv 64 1) (Z_to_bv 64 E) (Z_to_bv 64 (shadow_of E)) a4 a5 a6 a7
                        t3 t4 t5 t6 F fc m' SP
         /\ rw_cells psegsAS m' (p + 76) [C4 (Z_to_bv 64 1)]
         /\ munch [(p + 76, p + 80)] m m'
         /\ grd_st_postA m m' SP lo
              (grd_spill3A j0 p E ++ grd_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra'))
      (grd_ms2A (AddrAS.f_gz_read + 1480) p s2 s3 s4 s5 s8 (Z_to_bv 64 got) ra gp tp t0 t1 t2 a0 a1
                (Z_to_bv 64 E) a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s2 s3 s4 s5 s8 ra gp tp t0 t1 t2 a0 a1 a3 a4 a5 a6 a7 t3 t4 t5 t6 o F fc m p E got RNG SP lo
         j0 ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11'
         (EV & CE & (SE & E4 & RE & EFR & EBL & FPE & FPSE)
          & ((AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & (FPB & FPS))) CG GR.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  pose proof (munch_refl [(p + 76, p + 80)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  unfold grd_spill3A, grd_savedA, shadow_of in FR. cbn [app] in FR.
  unfold grd_ms2A.
  ge_facts p E SP SE E4 RE FPSE.
  gr_fr p SP AL SZ RV FPS SPL.
  ge_rd E SE RDE.
   
  zstep.
  zstep.
  destruct RO as [R0 | (R1 & R2)].
  2: assert (R3 : E mod 8 + 3 < r0) by (Z.div_mod_to_equations; lia).
  2: assert (R4 : 0 <= E mod 8 < 8) by (apply Z.mod_pos_bound; lia).
  1: ge_chk0 R0.
  2: ge_chk1 E r0 BR.
   
  all: zstep.
  all: rewrite (sx32_small 11) by lia.
  all: zstep.
  all: zstep.
  all: brF_f BN.
   
  all: zstep.
  all: shz_rd SZ 9.
  all: zstep.
  all: zstep.
  all: if_false.
  all: zstep.
  all: zstep.
  all: zstep.
   
  all: zstep.
  all: brF_f BZ.
  all: zstep.
  all: zstep.
  all: unfold id in ESV; subst SV.
  all: apply evtF_done; unfold grd_ms2A, grd_ms0A, grd_st_postA, grd_spill3A, grd_savedA, shadow_of.
  all: eexists.
  all: split; [reflexivity|].
  all: split; [exact CG|]; split; [exact MU|]; split; [exact FR|]; split; [exact MI|]; split; [exact ST| exact WM].
Qed.

Lemma gz_read_err_again0_walkA :
  forall (s2 s3 s4 s5 s8 ra gp tp t0 t1 t2 a0 a1 a3 a4 a5 a6 a7 t3 t4 t5 t6 o : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p E : Z) (RNG : footprint) (SP lo : Z)
         (j0 : list byte) (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    grd_err_preA p E 11 m RNG SP lo
      (grd_spill3A j0 p E ++ grd_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    rw_cells psegsAS m (p + 76) [C4 o] ->
    evtF psegsAS RNG
      (fun ms' => exists (a1' : word) (m' : mem),
         ms' = grd_ms2A AddrAS.f___interceptor_trampoline_strerror p s2 s3 s4 s5 s8 (Z_to_bv 64 0)
                        (Z_to_bv 64 (AddrAS.f_gz_read + 1556)) gp tp t0 t1 t2 (Z_to_bv 64 11) a1'
                        (Z_to_bv 64 E) (Z_to_bv 64 (shadow_of E)) a4 a5 a6 a7 t3 t4 t5 t6 F fc m' SP
         /\ rw_cells psegsAS m' (p + 76) [C4 (Z_to_bv 64 1)]
         /\ munch [(p + 76, p + 80)] m m'
         /\ grd_st_postA m m' SP lo
              (grd_spill3A j0 p E ++ grd_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra'))
      (grd_ms2A (AddrAS.f_gz_read + 1480) p s2 s3 s4 s5 s8 (Z_to_bv 64 0) ra gp tp t0 t1 t2 a0 a1
                (Z_to_bv 64 E) a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s2 s3 s4 s5 s8 ra gp tp t0 t1 t2 a0 a1 a3 a4 a5 a6 a7 t3 t4 t5 t6 o F fc m p E RNG SP lo
         j0 ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11'
         (EV & CE & (SE & E4 & RE & EFR & EBL & FPE & FPSE)
          & ((AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & (FPB & FPS))) CG.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  pose proof (munch_refl [(p + 76, p + 80)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  unfold grd_spill3A, grd_savedA, shadow_of in FR. cbn [app] in FR.
  unfold grd_ms2A.
  ge_facts p E SP SE E4 RE FPSE.
  gr_fr p SP AL SZ RV FPS SPL.
  ge_rd E SE RDE.
   
  zstep.
  zstep.
  destruct RO as [R0 | (R1 & R2)].
  2: assert (R3 : E mod 8 + 3 < r0) by (Z.div_mod_to_equations; lia).
  2: assert (R4 : 0 <= E mod 8 < 8) by (apply Z.mod_pos_bound; lia).
  1: ge_chk0 R0.
  2: ge_chk1 E r0 BR.
   
  all: zstep.
  all: rewrite (sx32_small 11) by lia.
  all: zstep.
  all: zstep.
  all: brF_f BN.
   
  all: zstep.
  all: shz_rd SZ 9.
  all: zstep.
  all: zstep.
  all: if_false.
  all: zstep.
  all: zstep.
  all: zstep.
   
  all: zstep.
  all: if_true.
   
  all: ge_rd E SE RDE2.
  all: zstep.
  1: ge_chk0 R0.
  2: ge_chk1 E r0 BR2.
   
  all: zstep.
  all: rewrite (sx32_small 11) by lia.
  all: zstep.
  all: unfold id in ESV; subst SV.
  all: apply evtF_done; unfold grd_ms2A, grd_ms0A, grd_st_postA, grd_spill3A, grd_savedA, shadow_of.
  all: do 2 eexists.
  all: split; [reflexivity|].
  all: split; [exact CG|]; split; [exact MU|]; split; [exact FR|]; split; [exact MI|]; split; [exact ST| exact WM].
Qed.
