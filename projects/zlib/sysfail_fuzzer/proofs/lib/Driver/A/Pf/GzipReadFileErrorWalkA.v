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

Lemma gz_read_strerr_ret_walkA :
  forall (s2 s3 s4 s5 s8 s9 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (RNG : footprint) (SP : Z),
    nrl_fpA RNG 272 SP ->
    evtF psegsAS RNG
      (fun ms' => ms' = grd_ms2A AddrAS.f_gz_error p s2 s3 s4 s5 s8 s9 (Z_to_bv 64 (AddrAS.f_gz_read + 1572))
                          gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 (-1)) a0 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP)
      (grd_ms2A (AddrAS.f_gz_read + 1556) p s2 s3 s4 s5 s8 s9 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
                t3 t4 t5 t6 F fc m SP).
Proof.
  intros s2 s3 s4 s5 s8 s9 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p RNG SP (RIMG & RSTK).
  unfold grd_ms2A, grd_ms0A.
   
  zstep. zstep. zstep. zstep.
  apply evtF_done. reflexivity.
Qed.

Lemma gz_read_load_gzerr_ret_walkA :
  forall (s2 s3 s4 s5 s8 s9 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (RNG : footprint) (SP : Z),
    nrl_fpA RNG 272 SP ->
    evtF psegsAS RNG
      (fun ms' => ms' = grd_ms2A (AddrAS.f_gz_read + 1000) p s2 s3 s4 s5 s8 s9 ra gp tp t0 t1 t2
                          (Z_to_bv 64 (-1)) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP)
      (grd_ms2A (AddrAS.f_gz_read + 1572) p s2 s3 s4 s5 s8 s9 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
                t3 t4 t5 t6 F fc m SP).
Proof.
  intros s2 s3 s4 s5 s8 s9 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p RNG SP (RIMG & RSTK).
  unfold grd_ms2A, grd_ms0A.
  zstep. zstep.
  apply evtF_done. reflexivity.
Qed.

Lemma gz_read_read_fail_walkA :
  forall (s2 s3 s4 s5 s8 s9 ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p E r : Z) (RNG : footprint) (SP lo : Z)
         (j0 : list byte) (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    grd_midA m RNG SP lo
      (grd_spill3A j0 p E ++ grd_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    - 2 ^ 31 <= r < 0 ->
    evtF psegsAS RNG
      (fun ms' => ms' = grd_ms2A (AddrAS.f_gz_read + 1480) p s2 s3 s4 s5 s8 s9 ra gp tp t0 t1 t2
                          (Z_to_bv 64 r) (Z_to_bv 64 r) (Z_to_bv 64 E) a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP)
      (grd_ms2A (AddrAS.f_gz_read + 1308) p s2 s3 s4 s5 s8 s9 ra gp tp t0 t1 t2 (Z_to_bv 64 r) a1 a2 a3 a4
                a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s2 s3 s4 s5 s8 s9 ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p E r RNG SP lo
         j0 ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' (FR & ST & MI & GEO & FP) RN.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  unfold HIGHMEM_LO in SPL.
  unfold grd_spill3A, grd_savedA in FR. cbn [app] in FR.
  unfold grd_ms2A, grd_ms0A.
  

  rewrite <- (z2bv_wrapL r).
  zstep.
  match goal with
  | |- context [bv_swrap 32 ?e] =>
      replace (bv_swrap 32 e) with r
        by (unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus; change (2 ^ Z.of_N 32) with 4294967296;
            change (Z.div 4294967296 2) with 2147483648; Z.div_mod_to_equations; lia)
  end.
  zstep. decide_lts true.
  zstep.
  zstep. decide_lts true.
  rewrite (z2bv_wrapL r).
  apply evtF_done. reflexivity.
Qed.

 

Definition grd_err_preA (p E ev : Z) (m : mem) (RNG : footprint) (SP lo : Z) (fr : list cell) : Prop :=
  0 <= ev < 2 ^ 31 /\ rw_cells psegsAS m E [C4 (Z_to_bv 64 ev)] /\ grd_errnoA p E m RNG SP
  /\ grd_st_preA p m RNG SP lo fr.




Ltac ge_chk0 R0 := rewrite R0; zstep; if_false.

Ltac ge_chk1 E r BR :=
  rewrite (sxb_smallL r) by lia; zstep; brF_t BR; zstep; zstep;
  replace (Z.land E 7) with (E mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity);
  zstep;
  lazymatch goal with
  | |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      replace c with true by (symmetry; apply lts_ltL; lia); cbv iota
  end.

Lemma gz_read_err_other_walkA :
  forall (s2 s3 s4 s5 s8 s9 ra gp tp t0 t1 t2 a0 a1 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p E ev : Z) (RNG : footprint) (SP lo : Z)
         (j0 : list byte) (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    grd_err_preA p E ev m RNG SP lo
      (grd_spill3A j0 p E ++ grd_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    ev <> 11 ->
    evtF psegsAS RNG
      (fun ms' => exists a1' : word,
         ms' = grd_ms2A AddrAS.f___interceptor_trampoline_strerror p s2 s3 s4 s5 s8 s9
                        (Z_to_bv 64 (AddrAS.f_gz_read + 1556)) gp tp t0 t1 t2 (Z_to_bv 64 ev) a1'
                        (Z_to_bv 64 E) (Z_to_bv 64 (shadow_of E)) a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP)
      (grd_ms2A (AddrAS.f_gz_read + 1480) p s2 s3 s4 s5 s8 s9 ra gp tp t0 t1 t2 a0 a1 (Z_to_bv 64 E) a3 a4
                a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s2 s3 s4 s5 s8 s9 ra gp tp t0 t1 t2 a0 a1 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p E ev RNG SP lo
         j0 ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11'
         (EV & CE & (SE & E4 & RE & EFR & EBL & FPE & FPSE)
          & ((AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & (FPB & FPS))) EN.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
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
  all: rewrite (sx32_small ev) by lia.
  all: zstep.
  all: zstep.
  all: brF_t BN.
   
  all: zstep.
  1: ge_chk0 R0.
  2: ge_chk1 E r0 BR2.
   
  all: zstep.
  all: rewrite (sx32_small ev) by lia.
  all: zstep.
  all: unfold id in ESV; subst SV.
  all: apply evtF_done; unfold grd_ms2A, grd_ms0A, shadow_of; eexists; reflexivity.
Qed.
