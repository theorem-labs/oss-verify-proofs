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

Lemma gz_read_exit_walkA :
  forall (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (SP lo : Z) (RNG : footprint) (j : list byte)
         (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    grd_midA m RNG SP lo (CB 168 j :: grd_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    evtF psegsAS RNG
      (fun ms' =>
         ms' = MS (mkR ra' (Z_to_bv 64 SP) gp tp t0 t1 t2 s0' s1' s8 a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5' s6' s7' s8' s9'
                       s10' s11' t3 t4 t5 t6)
                  F (ret_pc ra') fc None m (seg_rom psegsAS)
         /\ stk psegsAS m lo SP)
      (MS (mkR ra (Z_to_bv 64 (SP + -272)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAS.f_gz_read + 1928)) fc None m (seg_rom psegsAS)).
Proof.
  intros ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m SP lo RNG j ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' (FR & ST & MI & GEO & FP).
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  unfold HIGHMEM_LO in SPL. unfold grd_savedA in FR.
  zstep.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  zstep. release_frame FR ST SP. zstep.
  apply evtF_done. split; [reflexivity | exact ST].
Qed.

Lemma gz_read_entry_zero_walkA :
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (RNG : footprint) (lo : Z),
    grd_fr_preA sp m RNG lo ->
    evtF psegsAS RNG
      (fun ms' => exists (j : list byte) (m' : mem),
         ms' = MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -272)) gp tp t0 t1 t2 s0 s1 a0 a1 (Z_to_bv 64 0) a3 a4 a5 a6
                       a7 s2 s3 s4 s5 s6 s7 (Z_to_bv 64 0) s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrAS.f_gz_read + 1928)) fc None m' (seg_rom psegsAS)
         /\ munch [(bv_unsigned sp - 272, bv_unsigned sp)] m m'
         /\ grd_st_postA m m' (bv_unsigned sp) lo (CB 168 j :: grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 (Z_to_bv 64 0) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAS.f_gz_read) fc None m (seg_rom psegsAS)).
Proof.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m RNG lo (MI & ST & GEO & FP).
  pose proof (word_rangeL sp _ eq_refl) as SPR. pose proof (word_of_unsignedL sp _ eq_refl) as SPE.
  remember (bv_unsigned sp) as spz eqn:Espz. subst sp.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  pose proof (munch_refl [(spz - 272, spz)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  unfold HIGHMEM_LO in SPL.
   
  zstep. carve_frame 272%nat ST.
  apply (rw_cells_split_CB psegsAS _ _ [] 272 _ [] [168; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR;
    [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  zstep. if_true.
  zstep. zstep.
  apply evtF_done. unfold grd_st_postA, grd_savedA.
  do 2 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact FR|]. split; [exact MI|]. split; [exact ST| exact WM].
Qed.

Lemma gz_read_entry_main_walkA :
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p len : Z) (RNG : footprint) (lo : Z),
    grd_entry_preA a0 sp p 0 m RNG lo -> 0 < len < 2 ^ 64 ->
    evtF psegsAS RNG
      (fun ms' => exists (a1' : word) (j j136 : list byte) (m' : mem),
         ms' = grd_ms0A (AddrAS.f_gz_read + 668) p s1 s2 a1 (Z_to_bv 64 (shadow_of p + 14)) (Z_to_bv 64 len)
                        s6 (Z_to_bv 64 (p + 112)) s9 s11 ra gp tp t0 t1 t2 (Z_to_bv 64 0) a1' (Z_to_bv 64 len) a3 a4
                        a5 a6 a7 t3 t4 t5 t6 F fc m' (bv_unsigned sp)
         /\ munch [(bv_unsigned sp - 272, bv_unsigned sp)] m m'
         /\ grd_st_postA m m' (bv_unsigned sp) lo
              (grd_spill0A j j136 p ++ grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 (Z_to_bv 64 len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAS.f_gz_read) fc None m (seg_rom psegsAS)).
Proof.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m p len RNG lo
         (Ha & SKR & CK & (AL & SZ & RV) & MI & ST & GEO & FP & APART & (GOT & SHV) & (FPB & FPS)) LR.
  pose proof (word_rangeL a0 p Ha) as PR. pose proof (word_of_unsignedL a0 p Ha) as A0. subst a0.
  pose proof (word_rangeL sp _ eq_refl) as SPR. pose proof (word_of_unsignedL sp _ eq_refl) as SPE.
  remember (bv_unsigned sp) as spz eqn:Espz. subst sp.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  unfold A_SHGOT, A_SHVAR in GOT, SHV.
  pose proof (munch_refl [(spz - 272, spz)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  pose proof (nshz_248 p ltac:(lia) AL) as N31.
  unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
  rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
  assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
  assert (P24 : 0 <= p /\ p + 248 <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RV; lia).
  assert (SV1 : Z.shiftr p 3 + SHB + 31 <= spz - 272)
    by (unfold amem_rng, SHB, HIGHMEM_LO in *; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).
  assert (SV0 : 0 <= Z.shiftr p 3 + SHB)
    by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB)
    by (unfold amem_rng, SHB, HIGHMEM_LO in *; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).
  set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
  unfold HIGHMEM_LO in SPL.
   
  zstep. carve_frame 272%nat ST.
  apply (rw_cells_split_CB psegsAS _ _ [] 272 _ []
           [112; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR;
    [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  zstep. brF_f BL. clear BL.
   
  zstep.
  zstep. zstep. zstep.
  zstep. zstep. zstep. vsh p 112 SV ESV. shz_rd SZ 14.
  zstep. zstep. if_false.
  zstep. zstep.
  zstep.
   
  zstep. zstep.
  zstep. zstep.
  zstep. zstep.
  zstep. zstep.
  zstep.
  zstep. zstep.
  zstep. rewrite (land7_al8L p ltac:(lia) AL).
  zstep.
  zstep. if_true.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold grd_ms0A, grd_st_postA, grd_spill0A, grd_savedA, shadow_of.
  do 4 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact FR|]. split; [exact MI|]. split; [exact ST| exact WM].
Qed.

Lemma gz_read_entry_skip_walkA :
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p len sk : Z) (RNG : footprint) (lo : Z),
    grd_entry_preA a0 sp p sk m RNG lo -> 0 < len < 2 ^ 64 -> 0 < sk ->
    evtF psegsAS RNG
      (fun ms' => exists (a0' a1' a2' : word) (j : list byte) (m' : mem),
         ms' = grd_ms1A (AddrAS.f_gz_read + 260) p a1 (Z_to_bv 64 len) ra gp tp t0 t1 t2 a0' a1' a2' a3 a4
                        a5 a6 a7 t3 t4 t5 t6 F fc m' (bv_unsigned sp)
         /\ munch [(bv_unsigned sp - 272, bv_unsigned sp)] m m'
         /\ grd_st_postA m m' (bv_unsigned sp) lo
              (grd_spill1A j p ++ grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 (Z_to_bv 64 len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAS.f_gz_read) fc None m (seg_rom psegsAS)).
Proof.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m p len sk RNG lo
         (Ha & SKR & CK & (AL & SZ & RV) & MI & ST & GEO & FP & APART & (GOT & SHV) & (FPB & FPS)) LR SKP.
  pose proof (word_rangeL a0 p Ha) as PR. pose proof (word_of_unsignedL a0 p Ha) as A0. subst a0.
  pose proof (word_rangeL sp _ eq_refl) as SPR. pose proof (word_of_unsignedL sp _ eq_refl) as SPE.
  remember (bv_unsigned sp) as spz eqn:Espz. subst sp.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  unfold A_SHGOT, A_SHVAR in GOT, SHV.
  pose proof (munch_refl [(spz - 272, spz)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  pose proof (nshz_248 p ltac:(lia) AL) as N31.
  unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
  rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
  assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
  assert (P24 : 0 <= p /\ p + 248 <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RV; lia).
  assert (SV1 : Z.shiftr p 3 + SHB + 31 <= spz - 272)
    by (unfold amem_rng, SHB, HIGHMEM_LO in *; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).
  assert (SV0 : 0 <= Z.shiftr p 3 + SHB)
    by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB)
    by (unfold amem_rng, SHB, HIGHMEM_LO in *; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).
  set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
  unfold HIGHMEM_LO in SPL.
  zstep. carve_frame 272%nat ST.
  apply (rw_cells_split_CB psegsAS _ _ [] 272 _ []
           [96; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR;
    [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  zstep. brF_f BL. clear BL.
  zstep.
  zstep. zstep. zstep.
  zstep. zstep. zstep. vsh p 112 SV ESV. shz_rd SZ 14.
  zstep. zstep. if_false.
  zstep. zstep.
  zstep.
  zstep. zstep.
  zstep. zstep.
  zstep. zstep.
  zstep. zstep.
  zstep.
  zstep. zstep.
  zstep. rewrite (land7_al8L p ltac:(lia) AL).
  zstep.
  zstep. brF_f BK. clear BK.
   
  zstep.
  zstep. replace (Z.shiftr p 3 + SHB) with SV by (unfold id in ESV; lia).
  zstep. zstep.
  zstep.
  zstep. zstep.
  zstep. rewrite (land7_offL p 88 AL). change (88 mod 8) with 0.
  zstep. zstep.
  zstep. rewrite (land7_offL p 144 AL). change (144 mod 8) with 0.
  zstep. zstep. zstep.
  zstep. vsh p 88 SV ESV.
  zstep.
  zstep.
  zstep. vsh p 144 SV ESV.
  zstep.
  zstep.
  zstep. vsh p 8 SV ESV.
  zstep. vsh p 16 SV ESV.
  zstep.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold grd_ms1A, grd_ms0A, grd_st_postA, grd_spill1A, grd_savedA, shadow_of.
  do 5 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact FR|]. split; [exact MI|]. split; [exact ST| exact WM].
Qed.
