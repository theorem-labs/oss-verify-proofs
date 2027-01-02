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

Lemma gz_read_skip_part_walkA :
  forall (s3 s5 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p hv sk nx ps : Z) (RNG : footprint) (SP lo : Z)
         (j' : list byte) (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    grd_st_preA p m RNG SP lo (grd_spill1A j' p ++ grd_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    rw_cells psegsAS m p [C4 (Z_to_bv 64 hv)] -> rw_cells psegsAS m (p + 112) [C8 (Z_to_bv 64 sk)] ->
    rw_cells psegsAS m (p + 8) [C8 (Z_to_bv 64 nx)] -> rw_cells psegsAS m (p + 16) [C8 (Z_to_bv 64 ps)] ->
    0 < hv < 2 ^ 31 -> hv < sk < 2 ^ 63 ->
    evtF psegsAS RNG
      (fun ms' => exists (a0' a1' a2' a3' a4' : word) (m' : mem),
         ms' = grd_ms1A (AddrAS.f_gz_read + 260) p s3 s5 ra gp tp t0 t1 t2 a0' a1' a2' a3' a4' a5 a6 a7
                        t3 t4 t5 t6 F fc m' SP
         /\ rw_cells psegsAS m' p [C4 (Z_to_bv 64 0)] /\ rw_cells psegsAS m' (p + 8) [C8 (Z_to_bv 64 (nx + hv))]
         /\ rw_cells psegsAS m' (p + 16) [C8 (Z_to_bv 64 (ps + hv))]
         /\ rw_cells psegsAS m' (p + 112) [C8 (Z_to_bv 64 (sk - hv))]
         /\ munch [(p, p + 4); (p + 8, p + 16); (p + 16, p + 24); (p + 112, p + 120)] m m'
         /\ grd_st_postA m m' SP lo
              (grd_spill1A j' p ++ grd_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra'))
      (grd_ms1A (AddrAS.f_gz_read + 260) p s3 s5 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
                F fc m SP).
Proof.
  intros s3 s5 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p hv sk nx ps RNG SP lo
         j' ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11'
         ((AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & (FPB & FPS)) CV CK CX CP HR KR.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  pose proof (munch_refl [(p, p + 4); (p + 8, p + 16); (p + 16, p + 24); (p + 112, p + 120)] m) as MU.
  pose proof (wmono_refl psegsAS m) as WM.
  unfold grd_spill1A, grd_savedA in FR. cbn [app] in FR.
  gr_fr p SP AL SZ RV FPS SPL.
   
  shz_rd0 SZ SV.
  zstep. zstep. if_false.
  zstep. rewrite (zx32_smallL hv) by lia.
  zstep. brF_f B1. clear B1.
  shz_rd SZ 14.
  zstep. zstep. if_false.
  zstep.
   
  zstep.
  zstep. lts_f.
  zstep.
   
  zstep. zstep. if_false.
  zstep. rewrite (swrap32_smallL (hv - hv)) by lia.
  zstep.
   
  shz_rd SZ 1.
  zstep. zstep. if_false.
  zstep. zstep.
  zstep. zstep. zx32_id.
  zstep.
  zstep.
   
  shz_rd SZ 2.
  zstep. zstep. if_false.
  zstep. zstep.
  zstep.
   
  shz_rd SZ 14.
  zstep. zstep. if_false.
  zstep.
  zstep.
  zstep.
  zstep. brF_f B2. clear B2.
  replace (hv - hv) with 0 in CV by lia.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold grd_ms1A, grd_ms0A, grd_st_postA, grd_spill1A, grd_savedA, shadow_of.
  do 6 eexists. split; [reflexivity|].
  split; [exact CV|]. split; [exact CX|]. split; [exact CP|]. split; [exact CK|].
  split; [exact MU|]. split; [exact FR|]. split; [exact MI|]. split; [exact ST| exact WM].
Qed.

Lemma gz_read_skip_done_lt_walkA :
  forall (s3 s5 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p hv sk nx ps : Z) (RNG : footprint) (SP lo : Z)
         (j' : list byte) (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    grd_st_preA p m RNG SP lo (grd_spill1A j' p ++ grd_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    rw_cells psegsAS m p [C4 (Z_to_bv 64 hv)] -> rw_cells psegsAS m (p + 112) [C8 (Z_to_bv 64 sk)] ->
    rw_cells psegsAS m (p + 8) [C8 (Z_to_bv 64 nx)] -> rw_cells psegsAS m (p + 16) [C8 (Z_to_bv 64 ps)] ->
    0 < sk -> sk < hv < 2 ^ 31 ->
    evtF psegsAS RNG
      (fun ms' => exists (a0' a1' a2' a3' a4' : word) (m' : mem),
         ms' = grd_ms1A (AddrAS.f_gz_read + 668) p s3 s5 ra gp tp t0 t1 t2 a0' a1' a2' a3' a4' a5 a6 a7
                        t3 t4 t5 t6 F fc m' SP
         /\ rw_cells psegsAS m' p [C4 (Z_to_bv 64 (hv - sk))] /\ rw_cells psegsAS m' (p + 8) [C8 (Z_to_bv 64 (nx + sk))]
         /\ rw_cells psegsAS m' (p + 16) [C8 (Z_to_bv 64 (ps + sk))]
         /\ rw_cells psegsAS m' (p + 112) [C8 (Z_to_bv 64 0)]
         /\ munch [(p, p + 4); (p + 8, p + 16); (p + 16, p + 24); (p + 112, p + 120)] m m'
         /\ grd_st_postA m m' SP lo
              (grd_spill1A j' p ++ grd_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra'))
      (grd_ms1A (AddrAS.f_gz_read + 260) p s3 s5 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
                F fc m SP).
Proof.
  intros s3 s5 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p hv sk nx ps RNG SP lo
         j' ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11'
         ((AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & (FPB & FPS)) CV CK CX CP KR HR.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  pose proof (munch_refl [(p, p + 4); (p + 8, p + 16); (p + 16, p + 24); (p + 112, p + 120)] m) as MU.
  pose proof (wmono_refl psegsAS m) as WM.
  unfold grd_spill1A, grd_savedA in FR. cbn [app] in FR.
  gr_fr p SP AL SZ RV FPS SPL.
  shz_rd0 SZ SV.
  zstep. zstep. if_false.
  zstep. rewrite (zx32_smallL hv) by lia.
  zstep. brF_f B1. clear B1.
  shz_rd SZ 14.
  zstep. zstep. if_false.
  zstep.
   
  zstep.
  zstep. lts_t.
  zstep. zstep. if_false.
  zstep. rewrite (swrap32_smallL (hv - sk)) by lia.
  zstep.
  shz_rd SZ 1.
  zstep. zstep. if_false.
  zstep. zstep.
  zstep. zstep. zx32_id.
  zstep.
  zstep.
  shz_rd SZ 2.
  zstep. zstep. if_false.
  zstep. zstep.
  zstep.
  shz_rd SZ 14.
  zstep. zstep. if_false.
  zstep.
  zstep.
  zstep.
  zstep. brF_t BZ. clear BZ.
  match type of CK with context [C8 (Z_to_bv 64 ?e)] => replace e with 0 in CK by lia end.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold grd_ms1A, grd_ms0A, grd_st_postA, grd_spill1A, grd_savedA, shadow_of.
  do 6 eexists. split; [reflexivity|].
  split; [exact CV|]. split; [exact CX|]. split; [exact CP|]. split; [exact CK|].
  split; [exact MU|]. split; [exact FR|]. split; [exact MI|]. split; [exact ST| exact WM].
Qed.

Lemma gz_read_skip_done_eq_walkA :
  forall (s3 s5 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p sk nx ps : Z) (RNG : footprint) (SP lo : Z)
         (j' : list byte) (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    grd_st_preA p m RNG SP lo (grd_spill1A j' p ++ grd_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    rw_cells psegsAS m p [C4 (Z_to_bv 64 sk)] -> rw_cells psegsAS m (p + 112) [C8 (Z_to_bv 64 sk)] ->
    rw_cells psegsAS m (p + 8) [C8 (Z_to_bv 64 nx)] -> rw_cells psegsAS m (p + 16) [C8 (Z_to_bv 64 ps)] ->
    0 < sk < 2 ^ 31 ->
    evtF psegsAS RNG
      (fun ms' => exists (a0' a1' a2' a3' a4' : word) (m' : mem),
         ms' = grd_ms1A (AddrAS.f_gz_read + 668) p s3 s5 ra gp tp t0 t1 t2 a0' a1' a2' a3' a4' a5 a6 a7
                        t3 t4 t5 t6 F fc m' SP
         /\ rw_cells psegsAS m' p [C4 (Z_to_bv 64 0)] /\ rw_cells psegsAS m' (p + 8) [C8 (Z_to_bv 64 (nx + sk))]
         /\ rw_cells psegsAS m' (p + 16) [C8 (Z_to_bv 64 (ps + sk))]
         /\ rw_cells psegsAS m' (p + 112) [C8 (Z_to_bv 64 0)]
         /\ munch [(p, p + 4); (p + 8, p + 16); (p + 16, p + 24); (p + 112, p + 120)] m m'
         /\ grd_st_postA m m' SP lo
              (grd_spill1A j' p ++ grd_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra'))
      (grd_ms1A (AddrAS.f_gz_read + 260) p s3 s5 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
                F fc m SP).
Proof.
  intros s3 s5 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p sk nx ps RNG SP lo
         j' ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11'
         ((AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & (FPB & FPS)) CV CK CX CP KR.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  pose proof (munch_refl [(p, p + 4); (p + 8, p + 16); (p + 16, p + 24); (p + 112, p + 120)] m) as MU.
  pose proof (wmono_refl psegsAS m) as WM.
  unfold grd_spill1A, grd_savedA in FR. cbn [app] in FR.
  gr_fr p SP AL SZ RV FPS SPL.
  shz_rd0 SZ SV.
  zstep. zstep. if_false.
  zstep. rewrite (zx32_smallL sk) by lia.
  zstep. brF_f B1. clear B1.
  shz_rd SZ 14.
  zstep. zstep. if_false.
  zstep.
   
  zstep.
  zstep. lts_f.
  zstep.
  zstep. zstep. if_false.
  zstep. rewrite (swrap32_smallL (sk - sk)) by lia.
  zstep.
  shz_rd SZ 1.
  zstep. zstep. if_false.
  zstep. zstep.
  zstep. zstep. zx32_id.
  zstep.
  zstep.
  shz_rd SZ 2.
  zstep. zstep. if_false.
  zstep. zstep.
  zstep.
  shz_rd SZ 14.
  zstep. zstep. if_false.
  zstep.
  zstep.
  zstep.
  zstep. brF_t BZ. clear BZ.
  match type of CK with context [C8 (Z_to_bv 64 ?e)] => replace e with 0 in CK by lia end.
  match type of CV with context [C4 (Z_to_bv 64 ?e)] => replace e with 0 in CV by lia end.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold grd_ms1A, grd_ms0A, grd_st_postA, grd_spill1A, grd_savedA, shadow_of.
  do 6 eexists. split; [reflexivity|].
  split; [exact CV|]. split; [exact CX|]. split; [exact CP|]. split; [exact CK|].
  split; [exact MU|]. split; [exact FR|]. split; [exact MI|]. split; [exact ST| exact WM].
Qed.

Lemma gz_read_skip_end_walkA :
  forall (s3 s5 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p ef : Z) (RNG : footprint) (SP lo : Z)
         (j' : list byte) (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    grd_st_preA p m RNG SP lo (grd_spill1A j' p ++ grd_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    rw_cells psegsAS m p [C4 (Z_to_bv 64 0)] -> rw_cells psegsAS m (p + 88) [C4 (Z_to_bv 64 ef)] ->
    rw_cells psegsAS m (p + 144) [C4 (Z_to_bv 64 0)] ->
    - 2 ^ 31 <= ef < 2 ^ 31 -> ef <> 0 ->
    evtF psegsAS RNG
      (fun ms' => ms' = grd_ms1A (AddrAS.f_gz_read + 548) p s3 s5 ra gp tp t0 t1 t2
                          (Z_to_bv 64 0) (Z_to_bv 64 0) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP)
      (grd_ms1A (AddrAS.f_gz_read + 260) p s3 s5 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
                F fc m SP).
Proof.
  intros s3 s5 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p ef RNG SP lo
         j' ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11'
         ((AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & (FPB & FPS)) CV CE CA ER EN.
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
  all: rewrite (sx32_small 0) by lia.
  all: zstep.
  all: if_true.
  all: unfold id in ESV.
  all: subst SV.
  all: apply evtF_done.
  all: unfold grd_ms1A, grd_ms0A, shadow_of.
  all: reflexivity.
Qed.
