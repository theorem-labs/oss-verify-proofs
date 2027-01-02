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

Lemma gz_read_main_setup_walkA :
  forall (s1 s2 s3 s4 s5 s6 s8 s9 s11 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (RNG : footprint) (SP lo : Z)
         (j j136 : list byte) (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    grd_st_preA p m RNG SP lo (grd_spill0A j j136 p ++ grd_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    evtF psegsAS RNG
      (fun ms' => exists (a0' a1' a2' a3' a4' a5' : word) (j0 j8 j56 : list byte) (m' : mem),
         ms' = grd_ms2A (AddrAS.f_gz_read + 848) p s2 s3 s4 s5 (Z_to_bv 64 0) s9 ra gp tp t0 t1 t2
                        a0' a1' a2' a3' a4' a5' a6 a7 t3 t4 t5 t6 F fc m' SP
         /\ munch [(SP - 272, SP)] m m'
         /\ grd_st_postA m m' SP lo
              (grd_spill2A j0 j8 j56 p ++ grd_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra'))
      (grd_ms0A (AddrAS.f_gz_read + 668) p s1 s2 s3 s4 s5 s6 s8 s9 s11 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5
                a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s1 s2 s3 s4 s5 s6 s8 s9 s11 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p RNG SP lo
         j j136 ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11'
         ((AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & (FPB & FPS)).
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  pose proof (munch_refl [(SP - 272, SP)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  unfold grd_spill0A, grd_savedA in FR. cbn [app] in FR.
  apply (rw_cells_split_CB psegsAS _ _ [] 112 _ _ [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR;
    [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  gr_fr p SP AL SZ RV FPS SPL.
   
  zstep.
  zstep. zstep.
  zstep.
  zstep. zstep.
  zstep. zstep.
  zstep. zstep. zstep.
  zstep.
  zstep. replace (Z.shiftr p 3 + SHB) with SV by (unfold id in ESV; lia).
   
  zstep. zstep.
  zstep.
  zstep. zstep.
  zstep. rewrite (land7_offL p 88 AL). change (88 mod 8) with 0.
  zstep. zstep.
  zstep. rewrite (land7_offL p 72 AL). change (72 mod 8) with 0.
  zstep.
  zstep. vsh p 88 SV ESV.
  zstep.
  zstep. zstep.
  zstep. vsh p 72 SV ESV.
  zstep.
  zstep. zstep.
  zstep.
  zstep.
  zstep. rewrite (land7_offL p 40 AL). change (40 mod 8) with 0.
  zstep.
  zstep.
  zstep. rewrite (land7_offL p 76 AL). change (76 mod 8) with 4.
  zstep. vsh p 40 SV ESV.
  zstep.
  zstep. zstep.
  zstep. vsh p 76 SV ESV.
  zstep.
  zstep. zstep.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold grd_ms2A, grd_ms0A, grd_st_postA, grd_spill2A, grd_savedA, shadow_of.
  do 10 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact FR|]. split; [exact MI|]. split; [exact ST| exact WM].
Qed.

Lemma gz_read_loop_copy_part_walkA :
  forall (s2 s3 s4 s8 s9 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p len hv nx : Z) (RNG : footprint) (SP lo : Z)
         (j0 j8 j56 : list byte) (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    grd_st_preA p m RNG SP lo
      (grd_spill2A j0 j8 j56 p ++ grd_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    rw_cells psegsAS m p [C4 (Z_to_bv 64 hv)] -> rw_cells psegsAS m (p + 8) [C8 (Z_to_bv 64 nx)] ->
    0 < hv -> hv < len < 2 ^ 31 ->
    evtF psegsAS RNG
      (fun ms' => ms' = grd_ms2A AddrAS.f___asan_memcpy p (Z_to_bv 64 len) s3 (Z_to_bv 64 hv) (Z_to_bv 64 len) s8
                          (Z_to_bv 64 hv) (Z_to_bv 64 (AddrAS.f_gz_read + 936)) gp tp t0 t1 t2 s3
                          (Z_to_bv 64 nx) (Z_to_bv 64 hv) a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP)
      (grd_ms2A (AddrAS.f_gz_read + 848) p s2 s3 s4 (Z_to_bv 64 len) s8 s9 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4
                a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s2 s3 s4 s8 s9 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p len hv nx RNG SP lo
         j0 j8 j56 ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11'
         ((AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & (FPB & FPS)) CV CX HP LR.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  unfold grd_spill2A, grd_savedA, shadow_of in FR. cbn [app] in FR.
  unfold grd_ms2A.
  gr_fr p SP AL SZ RV FPS SPL.
   
  shz_rd0 SZ SV.
  zstep.
  zstep. brF_t BL. clear BL.
  zstep. zstep.
  zstep. if_false.
  zstep. rewrite (sx32_small hv) by lia.
  zstep. brF_f BH. clear BH.
  

  zstep. rewrite (swrap32_smallL (len + 0)) by lia. replace (len + 0) with len by lia.
  zstep. brF_t BN. clear BN.
  zstep. zstep. zstep. vsh p 8 SV ESV. shz_rd SZ 1.
  zstep. zstep. if_false.
  zstep.
  zstep. zstep. zx32_id.
  zstep. zstep. zstep.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold grd_ms2A, grd_ms0A, shadow_of. reflexivity.
Qed.

Lemma gz_read_loop_copy_full_walkA :
  forall (s2 s3 s4 s8 s9 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p len hv nx : Z) (RNG : footprint) (SP lo : Z)
         (j0 j8 j56 : list byte) (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    grd_st_preA p m RNG SP lo
      (grd_spill2A j0 j8 j56 p ++ grd_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    rw_cells psegsAS m p [C4 (Z_to_bv 64 hv)] -> rw_cells psegsAS m (p + 8) [C8 (Z_to_bv 64 nx)] ->
    0 < len -> len <= hv < 2 ^ 31 ->
    evtF psegsAS RNG
      (fun ms' => ms' = grd_ms2A AddrAS.f___asan_memcpy p (Z_to_bv 64 len) s3 (Z_to_bv 64 len) (Z_to_bv 64 len) s8
                          (Z_to_bv 64 len) (Z_to_bv 64 (AddrAS.f_gz_read + 936)) gp tp t0 t1 t2 s3
                          (Z_to_bv 64 nx) (Z_to_bv 64 len) a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP)
      (grd_ms2A (AddrAS.f_gz_read + 848) p s2 s3 s4 (Z_to_bv 64 len) s8 s9 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4
                a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s2 s3 s4 s8 s9 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p len hv nx RNG SP lo
         j0 j8 j56 ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11'
         ((AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & (FPB & FPS)) CV CX LP HR.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  unfold grd_spill2A, grd_savedA, shadow_of in FR. cbn [app] in FR.
  unfold grd_ms2A.
  gr_fr p SP AL SZ RV FPS SPL.
  shz_rd0 SZ SV.
  zstep.
  zstep. brF_t BL. clear BL.
  zstep. zstep.
  zstep. if_false.
  zstep. rewrite (sx32_small hv) by lia.
  zstep. brF_f BH. clear BH.
   
  zstep. rewrite (swrap32_smallL (len + 0)) by lia. replace (len + 0) with len by lia.
  zstep. brF_f BN. clear BN.
  zstep.
  zstep. zstep. zstep. vsh p 8 SV ESV. shz_rd SZ 1.
  zstep. zstep. if_false.
  zstep.
  zstep. zstep. zx32_id.
  zstep. zstep. zstep.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold grd_ms2A, grd_ms0A, shadow_of. reflexivity.
Qed.

Lemma gz_read_copy_ret_ok_walkA :
  forall (s2 s3 s5 s8 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p n hv nx : Z) (RNG : footprint) (SP lo : Z)
         (j0 j8 j56 : list byte) (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    grd_st_preA p m RNG SP lo
      (grd_spill2A j0 j8 j56 p ++ grd_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    rw_cells psegsAS m (p + 8) [C8 (Z_to_bv 64 nx)] -> rw_cells psegsAS m p [C4 (Z_to_bv 64 hv)] ->
    rw_cells psegsAS m (p + 120) [C4 (Z_to_bv 64 0)] -> 0 <= n -> n <= hv < 2 ^ 31 ->
    evtF psegsAS RNG
      (fun ms' => exists (a1' a2' : word) (m' : mem),
         ms' = grd_ms2A (AddrAS.f_gz_read + 1000) p s2 s3 (Z_to_bv 64 n) s5 s8 (Z_to_bv 64 n) ra gp tp t0 t1 t2
                        (Z_to_bv 64 0) a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m' SP
         /\ rw_cells psegsAS m' (p + 8) [C8 (Z_to_bv 64 (nx + n))] /\ rw_cells psegsAS m' p [C4 (Z_to_bv 64 (hv - n))]
         /\ munch [(p + 8, p + 16); (p, p + 4)] m m'
         /\ grd_st_postA m m' SP lo
              (grd_spill2A j0 j8 j56 p ++ grd_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra'))
      (grd_ms2A (AddrAS.f_gz_read + 936) p s2 s3 (Z_to_bv 64 n) s5 s8 (Z_to_bv 64 n) ra gp tp t0 t1 t2 a0
                a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s2 s3 s5 s8 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p n hv nx RNG SP lo
         j0 j8 j56 ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11'
         ((AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & (FPB & FPS)) CX CV CR N0 HR.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  pose proof (munch_refl [(p + 8, p + 16); (p, p + 4)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  unfold grd_spill2A, grd_savedA, shadow_of in FR. cbn [app] in FR.
  unfold grd_ms2A.
  gr_fr p SP AL SZ RV FPS SPL.
   
  zstep. zstep.
  zstep.
   
  shz_rd0 SZ SV.
  zstep. zstep. if_false.
  zstep. rewrite (sx32_small hv) by lia.
  zstep. rewrite (swrap32_smallL (hv - n)) by lia.
  zstep.
   
  zstep. zstep. zstep. vsh p 120 SV ESV. shz_rd SZ 15.
  zstep. zstep. if_false.
  zstep. rewrite (sx32_small 0) by lia.
  zstep. zstep.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold grd_ms2A, grd_ms0A, grd_st_postA, grd_spill2A, grd_savedA, shadow_of.
  do 3 eexists. split; [reflexivity|].
  split; [exact CX|]. split; [exact CV|].
  split; [exact MU|]. split; [exact FR|]. split; [exact MI|]. split; [exact ST| exact WM].
Qed.

Lemma gz_read_copy_ret_err_walkA :
  forall (s2 s3 s5 s8 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p n hv nx e : Z) (RNG : footprint) (SP lo : Z)
         (j0 j8 j56 : list byte) (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    grd_st_preA p m RNG SP lo
      (grd_spill2A j0 j8 j56 p ++ grd_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    rw_cells psegsAS m (p + 8) [C8 (Z_to_bv 64 nx)] -> rw_cells psegsAS m p [C4 (Z_to_bv 64 hv)] ->
    rw_cells psegsAS m (p + 120) [C4 (Z_to_bv 64 e)] -> - 2 ^ 31 <= e < 2 ^ 31 -> e <> 0 ->
    0 <= n -> n <= hv < 2 ^ 31 ->
    evtF psegsAS RNG
      (fun ms' => exists (a1' a2' : word) (m' : mem),
         ms' = grd_ms2A (AddrAS.f_gz_read + 1000) p s2 s3 (Z_to_bv 64 n) s5 s8 (Z_to_bv 64 n) ra gp tp t0 t1 t2
                        (Z_to_bv 64 (-1)) a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m' SP
         /\ rw_cells psegsAS m' (p + 8) [C8 (Z_to_bv 64 (nx + n))] /\ rw_cells psegsAS m' p [C4 (Z_to_bv 64 (hv - n))]
         /\ munch [(p + 8, p + 16); (p, p + 4)] m m'
         /\ grd_st_postA m m' SP lo
              (grd_spill2A j0 j8 j56 p ++ grd_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra'))
      (grd_ms2A (AddrAS.f_gz_read + 936) p s2 s3 (Z_to_bv 64 n) s5 s8 (Z_to_bv 64 n) ra gp tp t0 t1 t2 a0
                a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s2 s3 s5 s8 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p n hv nx e RNG SP lo
         j0 j8 j56 ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11'
         ((AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & (FPB & FPS)) CX CV CR ER EN N0 HR.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  pose proof (munch_refl [(p + 8, p + 16); (p, p + 4)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  unfold grd_spill2A, grd_savedA, shadow_of in FR. cbn [app] in FR.
  unfold grd_ms2A.
  gr_fr p SP AL SZ RV FPS SPL.
   
  zstep. zstep.
  zstep.
   
  shz_rd0 SZ SV.
  zstep. zstep. if_false.
  zstep. rewrite (sx32_small hv) by lia.
  zstep. rewrite (swrap32_smallL (hv - n)) by lia.
  zstep.
  

  zstep. zstep. zstep. vsh p 120 SV ESV. shz_rd SZ 15.
  zstep. zstep. if_false.
  zstep. rewrite (sx32_small e) by lia.
  destruct (Z_lt_le_dec e 0) as [ENG | EPS].
  1: rewrite <- (z2bv_wrapL e).
  1: assert (EW : 0 <= e + 2 ^ 64 < 2 ^ 64) by lia.
  all: zstep.
  all: zstep.
  all: match goal with
       | |- context [Z.b2z (?x <? 1)] => replace (x <? 1) with false by (symmetry; apply Z.ltb_ge; lia)
       end.
  all: cbn [Z.b2z].
  all: unfold id in ESV.
  all: subst SV.
  all: apply evtF_done.
  all: unfold grd_ms2A, grd_ms0A, grd_st_postA, grd_spill2A, grd_savedA, shadow_of.
  all: do 3 eexists.
  all: (split; [reflexivity|]).
  all: (split; [exact CX|]).
  all: (split; [exact CV|]).
  all: (split; [exact MU|]).
  all: (split; [exact FR|]).
  all: (split; [exact MI|]).
  all: (split; [exact ST| exact WM]).
Qed.
