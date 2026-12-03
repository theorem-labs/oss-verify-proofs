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

Lemma gz_read_mode_fetch_look_walkA :
  forall (s2 s3 s4 s5 s8 s9 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (RNG : footprint) (SP lo : Z)
         (j0 j8 j56 : list byte) (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    grd_st_preA p m RNG SP lo
      (grd_spill2A j0 j8 j56 p ++ grd_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    rw_cells psegsAS m (p + 72) [C4 (Z_to_bv 64 0)] ->
    evtF psegsAS RNG
      (fun ms' => ms' = grd_ms2A AddrAS.f_gz_fetch p s2 s3 s4 s5 s8 s9 (Z_to_bv 64 (AddrAS.f_gz_read + 1176))
                          gp tp t0 t1 t2 (Z_to_bv 64 p) a1 (Z_to_bv 64 0) a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP)
      (grd_ms2A (AddrAS.f_gz_read + 1108) p s2 s3 s4 s5 s8 s9 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
                t3 t4 t5 t6 F fc m SP).
Proof.
  intros s2 s3 s4 s5 s8 s9 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p RNG SP lo
         j0 j8 j56 ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11'
         ((AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & (FPB & FPS)) CH.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  unfold grd_spill2A, grd_savedA, shadow_of in FR. cbn [app] in FR.
  unfold grd_ms2A.
  gr_fr p SP AL SZ RV FPS SPL.
  

  zstep.
  shz_rd SZ 9.
  zstep. zstep. if_false.
  zstep. zstep. rewrite (sx32_small 0) by lia.
  zstep.
  zstep. if_true.
  zstep. zstep.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold grd_ms2A, grd_ms0A, shadow_of. reflexivity.
Qed.

Lemma gz_read_fetch_ret_ok_walkA :
  forall (s2 s3 s4 s8 s9 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p len : Z) (RNG : footprint) (SP : Z),
    nrl_fpA RNG 272 SP -> 0 < len < 2 ^ 31 ->
    evtF psegsAS RNG
      (fun ms' => ms' = grd_ms2A (AddrAS.f_gz_read + 848) p s2 s3 s4 (Z_to_bv 64 len) s8 s9 ra gp tp t0 t1 t2
                          (Z_to_bv 64 0) (Z_to_bv 64 (-1)) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP)
      (grd_ms2A (AddrAS.f_gz_read + 1176) p s2 s3 s4 (Z_to_bv 64 len) s8 s9 ra gp tp t0 t1 t2 (Z_to_bv 64 0)
                a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s2 s3 s4 s8 s9 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p len RNG SP
         (RIMG & RSTK) LR.
  unfold grd_ms2A, grd_ms0A.
   
  zstep. zstep. if_false.
  zstep. zstep.
  zstep. brF_f BL. clear BL.
  zstep. if_true.
  apply evtF_done. reflexivity.
Qed.

Lemma gz_read_fetch_ret_have_walkA :
  forall (s2 s3 s4 s8 s9 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p len hv : Z) (RNG : footprint) (SP : Z),
    gz_blkA m p -> nrl_fpA RNG 272 SP -> gz_fpA RNG p ->
    rw_cells psegsAS m p [C4 (Z_to_bv 64 hv)] -> 0 < hv < 2 ^ 31 -> 0 < len < 2 ^ 31 ->
    evtF psegsAS RNG
      (fun ms' => exists a0' : word,
         ms' = grd_ms2A (AddrAS.f_gz_read + 848) p s2 s3 s4 (Z_to_bv 64 len) s8 s9 ra gp tp t0 t1 t2
                        a0' (Z_to_bv 64 (-1)) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP)
      (grd_ms2A (AddrAS.f_gz_read + 1176) p s2 s3 s4 (Z_to_bv 64 len) s8 s9 ra gp tp t0 t1 t2
                (Z_to_bv 64 (-1)) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s2 s3 s4 s8 s9 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p len hv RNG SP
         (AL & SZ & RV) (RIMG & RSTK) (FPB & FPS) CV HR LR.
  unfold grd_ms2A.
  gr_sv p AL SZ RV FPS.
   
  zstep. zstep. if_true.
  shz_rd0 SZ SV.
  zstep. zstep. if_false.
  zstep. rewrite (sx32_small hv) by lia.
  zstep. zstep. zstep.
  match goal with
  | |- context [Z.b2z ?c] => replace c with true by (symmetry; apply Z.ltb_lt; lia)
  end.
  cbn [Z.b2z].
  zstep. brF_f BL. clear BL.
  zstep. if_true.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold grd_ms2A, grd_ms0A, shadow_of. eexists. reflexivity.
Qed.

Lemma gz_read_fetch_ret_none_walkA :
  forall (s2 s3 s4 s8 s9 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p len : Z) (RNG : footprint) (SP : Z),
    gz_blkA m p -> nrl_fpA RNG 272 SP -> gz_fpA RNG p ->
    rw_cells psegsAS m p [C4 (Z_to_bv 64 0)] -> 0 < len < 2 ^ 31 ->
    evtF psegsAS RNG
      (fun ms' => exists a0' : word,
         ms' = grd_ms2A (AddrAS.f_gz_read + 1876) p s2 s3 s4 (Z_to_bv 64 len) s8 s9 ra gp tp t0 t1 t2
                        a0' (Z_to_bv 64 (-1)) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP)
      (grd_ms2A (AddrAS.f_gz_read + 1176) p s2 s3 s4 (Z_to_bv 64 len) s8 s9 ra gp tp t0 t1 t2
                (Z_to_bv 64 (-1)) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s2 s3 s4 s8 s9 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p len RNG SP
         (AL & SZ & RV) (RIMG & RSTK) (FPB & FPS) CV LR.
  unfold grd_ms2A.
  gr_sv p AL SZ RV FPS.
  zstep. zstep. if_true.
  shz_rd0 SZ SV.
  zstep. zstep. if_false.
  zstep. rewrite (sx32_small 0) by lia.
  zstep. zstep. zstep.
  zstep. brF_f BL. clear BL.
  zstep. if_false.
  zstep.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold grd_ms2A, grd_ms0A, shadow_of. eexists. reflexivity.
Qed.

Lemma gz_read_direct_load_walkA :
  forall (s2 s3 s4 s5 s8 s9 ra gp tp t0 t1 t2 a0 a1 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (RNG : footprint) (SP : Z),
    nrl_fpA RNG 272 SP ->
    evtF psegsAS RNG
      (fun ms' => ms' = grd_ms2A (AddrAS.f_gz_read + 1200) p s2 s3 s4 s5 s8 s9 ra gp tp t0 t1 t2 a0
                          (Z_to_bv 64 1) (Z_to_bv 64 1) a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP)
      (grd_ms2A (AddrAS.f_gz_read + 1192) p s2 s3 s4 s5 s8 s9 ra gp tp t0 t1 t2 a0 a1 (Z_to_bv 64 1) a3 a4
                a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s2 s3 s4 s5 s8 s9 ra gp tp t0 t1 t2 a0 a1 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p RNG SP (RIMG & RSTK).
  unfold grd_ms2A, grd_ms0A.
  zstep.
  zstep. brF_f BH. clear BH.
  apply evtF_done. reflexivity.
Qed.

Lemma gz_read_direct_decomp_walkA :
  forall (s3 s4 s5 s8 s9 ra gp tp t0 t1 t2 a1 a3 a4 a5 a6 a7 t3 t4 t5 t6 o1 o2 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p n hw : Z) (RNG : footprint) (SP lo : Z)
         (j0 j8 j56 : list byte) (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    grd_st_preA p m RNG SP lo
      (grd_spill2A j0 j8 j56 p ++ grd_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    rw_cells psegsAS m (p + 168) [C4 o1] -> rw_cells psegsAS m (p + 160) [C8 o2] ->
    - 2 ^ 31 <= hw < 2 ^ 31 -> hw <> 1 -> 0 < n < 2 ^ 31 ->
    evtF psegsAS RNG
      (fun ms' => exists (a1' a2' : word) (m' : mem),
         ms' = grd_ms2A AddrAS.f_gz_decomp p (Z_to_bv 64 n) s3 s4 s5 s8 s9
                        (Z_to_bv 64 (AddrAS.f_gz_read + 1420)) gp tp t0 t1 t2 (Z_to_bv 64 p) a1' a2' a3 a4 a5
                        a6 a7 t3 t4 t5 t6 F fc m' SP
         /\ rw_cells psegsAS m' (p + 168) [C4 (Z_to_bv 64 n)] /\ rw_cells psegsAS m' (p + 160) [C8 s3]
         /\ munch [(p + 168, p + 172); (p + 160, p + 168)] m m'
         /\ grd_st_postA m m' SP lo
              (grd_spill2A j0 j8 j56 p ++ grd_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra'))
      (grd_ms2A (AddrAS.f_gz_read + 1192) p (Z_to_bv 64 n) s3 s4 s5 s8 s9 ra gp tp t0 t1 t2
                (Z_to_bv 64 (p + 168)) a1 (Z_to_bv 64 hw) a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s3 s4 s5 s8 s9 ra gp tp t0 t1 t2 a1 a3 a4 a5 a6 a7 t3 t4 t5 t6 o1 o2 F fc m p n hw RNG SP lo
         j0 j8 j56 ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11'
         ((AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & (FPB & FPS)) CA CN HR HN NR.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  pose proof (munch_refl [(p + 168, p + 172); (p + 160, p + 168)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  unfold grd_spill2A, grd_savedA, shadow_of in FR. cbn [app] in FR.
  unfold grd_ms2A.
  gr_fr p SP AL SZ RV FPS SPL.
   
  destruct (Z_lt_le_dec hw 0) as [HNG | HPS].
  1: rewrite <- (z2bv_wrapL hw).
  1: assert (HW : 0 <= hw + 2 ^ 64 < 2 ^ 64) by lia.
  all: zstep.
  all: zstep.
  all: brF_t BH.
  all: clear BH.
   
  all: zstep.
  all: zstep.
  all: vsh p 168 SV ESV.
  all: shz_rd SZ 21.
  all: zstep.
  all: zstep.
  all: if_false.
  all: zstep.
   
  all: zstep.
  all: zstep.
  all: zstep.
  all: vsh p 160 SV ESV.
  all: shz_rd SZ 20.
  all: zstep.
  all: zstep.
  all: if_false.
  all: zstep.
   
  all: zstep.
  all: zstep.
  all: unfold id in ESV.
  all: subst SV.
  all: apply evtF_done.
  all: unfold grd_ms2A, grd_ms0A, grd_st_postA, grd_spill2A, grd_savedA, shadow_of.
  all: do 3 eexists.
  all: (split; [reflexivity|]).
  all: (split; [exact CA|]).
  all: (split; [exact CN|]).
  all: (split; [exact MU|]).
  all: (split; [exact FR|]).
  all: (split; [exact MI|]).
  all: (split; [exact ST| exact WM]).
Qed.

Lemma gz_read_decomp_ret_walkA :
  forall (s2 s3 s4 s5 s8 s9 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p hv : Z) (RNG : footprint) (SP lo : Z)
         (j0 j8 j56 : list byte) (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    grd_st_preA p m RNG SP lo
      (grd_spill2A j0 j8 j56 p ++ grd_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    rw_cells psegsAS m p [C4 (Z_to_bv 64 hv)] -> 0 <= hv < 2 ^ 31 ->
    evtF psegsAS RNG
      (fun ms' => exists (a1' : word) (m' : mem),
         ms' = grd_ms2A (AddrAS.f_gz_read + 1000) p s2 s3 s4 s5 s8 (Z_to_bv 64 hv) ra gp tp t0 t1 t2 a0 a1' a2
                        a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m' SP
         /\ rw_cells psegsAS m' p [C4 (Z_to_bv 64 0)]
         /\ munch [(p, p + 4)] m m'
         /\ grd_st_postA m m' SP lo
              (grd_spill2A j0 j8 j56 p ++ grd_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra'))
      (grd_ms2A (AddrAS.f_gz_read + 1420) p s2 s3 s4 s5 s8 s9 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
                t3 t4 t5 t6 F fc m SP).
Proof.
  intros s2 s3 s4 s5 s8 s9 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p hv RNG SP lo
         j0 j8 j56 ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11'
         ((AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & (FPB & FPS)) CV HR.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  pose proof (munch_refl [(p, p + 4)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  unfold grd_spill2A, grd_savedA, shadow_of in FR. cbn [app] in FR.
  unfold grd_ms2A.
  gr_fr p SP AL SZ RV FPS SPL.
   
  shz_rd0 SZ SV.
  zstep. zstep. if_false.
  zstep. rewrite (sx32_small hv) by lia.
  zstep.
  zstep.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold grd_ms2A, grd_ms0A, grd_st_postA, grd_spill2A, grd_savedA, shadow_of.
  do 2 eexists. split; [reflexivity|].
  split; [exact CV|].
  split; [exact MU|]. split; [exact FR|]. split; [exact MI|]. split; [exact ST| exact WM].
Qed.

Lemma gz_read_mode_direct_walkA :
  forall (s3 s4 s5 s8 s9 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p n hw sz : Z) (RNG : footprint) (SP lo : Z)
         (j0 j8 j56 : list byte) (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    grd_st_preA p m RNG SP lo
      (grd_spill2A j0 j8 j56 p ++ grd_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    rw_cells psegsAS m (p + 72) [C4 (Z_to_bv 64 hw)] -> - 2 ^ 31 <= hw < 2 ^ 31 -> hw <> 0 ->
    rw_cells psegsAS m (p + 40) [C4 (Z_to_bv 64 sz)] -> 0 <= sz < 2 ^ 31 -> 0 < n < 2 ^ 31 -> 2 * sz <= n ->
    evtF psegsAS RNG
      (fun ms' => ms' = grd_ms2A (AddrAS.f_gz_read + 1192) p (Z_to_bv 64 n) s3 (Z_to_bv 64 n) s5 s8 s9 ra gp tp
                          t0 t1 t2 (Z_to_bv 64 (p + 168)) (Z_to_bv 64 (2 * sz)) (Z_to_bv 64 hw) a3 a4 a5 a6 a7
                          t3 t4 t5 t6 F fc m SP)
      (grd_ms2A (AddrAS.f_gz_read + 1108) p (Z_to_bv 64 n) s3 s4 s5 s8 s9 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5
                a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s3 s4 s5 s8 s9 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p n hw sz RNG SP lo
         j0 j8 j56 ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11'
         ((AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & (FPB & FPS)) CH HR HN CS SR NR LE.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  unfold grd_spill2A, grd_savedA, shadow_of in FR. cbn [app] in FR.
  unfold grd_ms2A.
  gr_fr p SP AL SZ RV FPS SPL.
   
  zstep.
  shz_rd SZ 9. shz_rd SZ 5.
  zstep. zstep. if_false.
  zstep. zstep. rewrite (sx32_small hw) by lia.
  zstep.
  assert (ED : Z_to_bv 64 (bv_swrap 32 (Z.shiftl sz 1)) = Z_to_bv 64 (2 * sz))
    by (rewrite Z.shiftl_mul_pow2 by lia; change (2 ^ 1) with 2; rewrite (swrap32_smallL (sz * 2)) by lia;
        f_equal; lia).
   
  destruct (Z_lt_le_dec hw 0) as [HNG | HPS].
  1: rewrite <- (z2bv_wrapL hw).
  1: assert (HW : 0 <= hw + 2 ^ 64 < 2 ^ 64) by lia.
  all: zstep.
  all: brF_f BH.
  all: clear BH.
   
  all: zstep.
  all: zstep.
  all: zstep.
  all: if_false.
  all: zstep.
  all: zstep.
  all: rewrite (sx32_small sz) by lia.
  all: zstep.
  all: rewrite (swrap32_smallL (n + 0)) by lia.
  all: replace (n + 0) with n by lia.
  all: zstep.
  all: rewrite ED.
  all: zstep.
  all: brF_t BG.
  all: clear BG.
  1: rewrite (z2bv_wrapL hw).
  all: unfold id in ESV.
  all: subst SV.
  all: apply evtF_done.
  all: unfold grd_ms2A, grd_ms0A, shadow_of.
  all: reflexivity.
Qed.

Lemma gz_read_mode_fetch_small_walkA :
  forall (s3 s4 s5 s8 s9 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p n hw sz : Z) (RNG : footprint) (SP lo : Z)
         (j0 j8 j56 : list byte) (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    grd_st_preA p m RNG SP lo
      (grd_spill2A j0 j8 j56 p ++ grd_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    rw_cells psegsAS m (p + 72) [C4 (Z_to_bv 64 hw)] -> - 2 ^ 31 <= hw < 2 ^ 31 -> hw <> 0 ->
    rw_cells psegsAS m (p + 40) [C4 (Z_to_bv 64 sz)] -> 0 <= sz < 2 ^ 31 -> 0 < n < 2 ^ 31 -> n < 2 * sz ->
    evtF psegsAS RNG
      (fun ms' => exists a1' : word,
         ms' = grd_ms2A AddrAS.f_gz_fetch p (Z_to_bv 64 n) s3 (Z_to_bv 64 n) s5 s8 s9
                        (Z_to_bv 64 (AddrAS.f_gz_read + 1176)) gp tp t0 t1 t2 (Z_to_bv 64 p) a1'
                        (Z_to_bv 64 hw) a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP)
      (grd_ms2A (AddrAS.f_gz_read + 1108) p (Z_to_bv 64 n) s3 s4 s5 s8 s9 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5
                a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s3 s4 s5 s8 s9 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p n hw sz RNG SP lo
         j0 j8 j56 ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11'
         ((AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & (FPB & FPS)) CH HR HN CS SR NR LT.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  unfold grd_spill2A, grd_savedA, shadow_of in FR. cbn [app] in FR.
  unfold grd_ms2A.
  gr_fr p SP AL SZ RV FPS SPL.
  destruct (dbl_gtL sz n SR NR LT) as (d & ED & DR).
   
  zstep.
  shz_rd SZ 9. shz_rd SZ 5.
  zstep. zstep. if_false.
  zstep. zstep. rewrite (sx32_small hw) by lia.
  zstep.
   
  destruct (Z_lt_le_dec hw 0) as [HNG | HPS].
  1: rewrite <- (z2bv_wrapL hw).
  1: assert (HW : 0 <= hw + 2 ^ 64 < 2 ^ 64) by lia.
  all: zstep.
  all: brF_f BH.
  all: clear BH.
  

  all: zstep.
  all: zstep.
  all: zstep.
  all: if_false.
  all: zstep.
  all: zstep.
  all: rewrite (sx32_small sz) by lia.
  all: zstep.
  all: rewrite (swrap32_smallL (n + 0)) by lia.
  all: replace (n + 0) with n by lia.
  all: zstep.
  all: rewrite ED.
  all: zstep.
  all: brF_f BG.
  all: clear BG.
  all: zstep.
  all: zstep.
  1: rewrite (z2bv_wrapL hw).
  all: unfold id in ESV.
  all: subst SV.
  all: apply evtF_done.
  all: unfold grd_ms2A, grd_ms0A, shadow_of.
  all: eexists.
  all: reflexivity.
Qed.
