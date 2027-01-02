(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzRdOpsNrLeafPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation evtF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF.

Local Lemma word_of_unsignedL : forall (a : word) p, bv_unsigned a = p -> a = Z_to_bv 64 p.
Proof. intros a p H. rewrite <- H. symmetry. apply Z_to_bv_bv_unsigned. Qed.

Local Lemma word_rangeL : forall (a : word) p, bv_unsigned a = p -> 0 <= p < 2 ^ 64.
Proof. intros a p H. rewrite <- H. pose proof (bv_unsigned_in_range _ a) as R. unfold bv_modulus in R. exact R. Qed.

Local Lemma shr3_offL : forall x k r, x mod 8 = 0 -> 0 <= x -> 0 <= k -> 0 <= r < 8 ->
  Z.shiftr (x + (8 * k + r)) 3 = Z.shiftr x 3 + k.
Proof.
  intros x k r Hm Hx Hk Hr. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

Local Lemma zeros_nthL : forall (n : nat) i, (i < n)%nat -> nth_error (repeat (Z_to_bv 8 0) n) i = Some (Z_to_bv 8 0).
Proof. intros n i H. apply nth_error_repeat. exact H. Qed.

 
Local Lemma land7_offL : forall p c, p mod 8 = 0 -> Z.land (p + c) 7 = c mod 8.
Proof.
  intros p c H. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. change (2 ^ 3) with 8.
  Z.div_mod_to_equations. lia.
Qed.

 
Local Lemma land7_al8L : forall a, 0 <= a -> a mod 8 = 0 -> Z.land a 7 = 0.
Proof.
  intros a H0 H. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. change (2 ^ 3) with 8. exact H.
Qed.

 
Local Ltac vsh x c SV ESV :=
  let k := eval vm_compute in (c / 8) in
  let r := eval vm_compute in (c mod 8) in
  replace (Z.shiftr (x + c) 3) with (Z.shiftr x 3 + k) by (rewrite <- (shr3_offL x k r) by lia; reflexivity);
  replace (Z.shiftr x 3 + k + SHB) with (SV + k) by (unfold id in ESV; lia).

 
Local Ltac shz_rd H k :=
  lazymatch type of H with u8ro ?segs ?m ?B (repeat (Z_to_bv 8 0) ?n) =>
    let RD := fresh "RD" in
    pose proof (u8ro_read segs m B (repeat (Z_to_bv 8 0) n) k (Z_to_bv 8 0) (wa (B + k)) H
                  (zeros_nthL n (Z.to_nat k) ltac:(lia)) ltac:(lia) eq_refl) as RD
  end.

 
Definition gdc_savedAU (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].



Definition gdc_spillAU (j0 : list byte) (p : Z) : list cell :=
  [CB 8 j0; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 7); C8 (Z_to_bv 64 3); C8 (Z_to_bv 64 3); C8 (Z_to_bv 64 (p + 68));
   C8 (Z_to_bv 64 (shadow_of p + 8))].



Definition gdc_at_msAU (pc p had : Z) (s3 s7 : word) (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (SP : Z) : machine_state :=
  MS (mkR ra (Z_to_bv 64 (SP + -160)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 (-2))
          a0 a1 a2 a3 a4 a5 a6 a7
          (Z_to_bv 64 (p + 168)) s3 (Z_to_bv 64 (p + 144)) (Z_to_bv 64 (p + 136)) (Z_to_bv 64 (shadow_of p + 18))
          s7 (Z_to_bv 64 (-3)) (Z_to_bv 64 SHB) (Z_to_bv 64 had) (Z_to_bv 64 (shadow_of p + 21)) t3 t4 t5 t6)
     F (Z_to_bv 64 pc) fc None m (seg_rom psegsAUS).



Definition gdc_entry_preAU (a0 sp : word) (p had : Z) (m : mem) (RNG : footprint) (lo : Z) : Prop :=
  bv_unsigned a0 = p /\ 0 <= had < 2 ^ 31
  /\ rw_cells psegsAUS m (p + 168) [C4 (Z_to_bv 64 had)]
  /\ gz_blkA m p /\ mem_inv psegsAUS m /\ stk psegsAUS m lo (bv_unsigned sp)
  /\ nrl_geoA 160 (bv_unsigned sp) lo /\ nrl_fpA RNG 160 (bv_unsigned sp)
  /\ (p + 248 <= bv_unsigned sp - 160 \/ bv_unsigned sp <= p)
  /\ shbase_ok psegsAUS m /\ gz_fpA RNG p.



Definition gdc_entry_postAU (p had : Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a3 a4 a5 a6 a7 t3
    t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z) : machine_state -> Prop :=
  fun ms' => exists (a0' a1' a2' : word) (j0 : list byte) (m' : mem),
    ms' = gdc_at_msAU (AddrAUS.f_gz_decomp + 192) p had s3 (Z_to_bv 64 0) ra gp tp t0 t1 t2 a0' a1' a2' a3 a4 a5
                     a6 a7 t3 t4 t5 t6 F fc m' (bv_unsigned sp)
    /\ rw_cells psegsAUS m' (bv_unsigned sp + -160)
         (gdc_spillAU j0 p ++ gdc_savedAU s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)
    /\ munch [(bv_unsigned sp - 160, bv_unsigned sp)] m m'
    /\ mem_inv psegsAUS m' /\ stk psegsAUS m' lo (bv_unsigned sp + -160) /\ wmono psegsAUS m m'.

 
Lemma gz_decomp_entry_walkAU :
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p had : Z) (RNG : footprint) (lo : Z),
    gdc_entry_preAU a0 sp p had m RNG lo ->
    evtF psegsAUS RNG
      (gdc_entry_postAU p had ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6
                       F fc m lo)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gz_decomp) fc None m (seg_rom psegsAUS)).
Proof.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m p had RNG lo
         (Ha & HAD & CO & (AL & SZ & RV) & MI & ST & GEO & FP & APART & (GOT & SHV) & (FPB & FPS)).
  pose proof (word_rangeL a0 p Ha) as PR. pose proof (word_of_unsignedL a0 p Ha) as A0. subst a0.
  pose proof (word_rangeL sp _ eq_refl) as SPR. pose proof (word_of_unsignedL sp _ eq_refl) as SPE.
  remember (bv_unsigned sp) as spz eqn:Espz. subst sp.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  unfold A_SHGOT, A_SHVAR in GOT, SHV.
  pose proof (munch_refl [(spz - 160, spz)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  pose proof (nshz_248 p ltac:(lia) AL) as N31.
  unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
  rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
  assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
  assert (P24 : 0 <= p /\ p + 248 <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RV; lia).
  assert (SV1 : Z.shiftr p 3 + SHB + 31 <= spz - 160)
    by (unfold amem_rng, SHB, HIGHMEM_LO in *; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).
  assert (SV0 : 0 <= Z.shiftr p 3 + SHB)
    by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB)
    by (unfold amem_rng, SHB, HIGHMEM_LO in *; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).
  set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
  unfold HIGHMEM_LO in SPL.
   
  zstep. carve_frame 160%nat ST.
  apply (rw_cells_split_CB psegsAUS _ _ [] 160 _ []
           [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR;
    [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
   
  zstep.
  zstep. rewrite (land7_al8L p ltac:(lia) AL).
  zstep. brF_f Bal. clear Bal.
  zstep.
  zstep. zstep. zstep.
   
  zstep. zstep. zstep. vsh p 168 SV ESV. shz_rd SZ 21.
  zstep. zstep. rewrite (land7_offL p 168 AL). change (168 mod 8) with 0.
  zstep. if_false.
   
  zstep. zstep. zstep. rewrite (sx32_small had) by lia.
  zstep. zstep.
  

  zstep. zstep. zstep.
  zstep. zstep. rewrite (land7_offL p 144 AL). change (144 mod 8) with 0.
  zstep. zstep. zstep. rewrite (land7_offL p 68 AL). change (68 mod 8) with 4.
  zstep. vsh p 144 SV ESV.
  zstep. zstep.
  zstep. vsh p 68 SV ESV.
  zstep. zstep. zstep. zstep.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold gdc_entry_postAU, gdc_at_msAU, gdc_spillAU, gdc_savedAU, shadow_of.
  do 5 eexists. rewrite <- Espz.
  split; [reflexivity|].
  split; [exact FR|]. split; [exact MU|]. split; [exact MI|]. split; [exact ST| exact WM].
Qed.



Definition gdc_rd_preAU (p ain : Z) (m : mem) (RNG : footprint) (SP : Z) : Prop :=
  0 <= ain < 2 ^ 31
  /\ rw_cells psegsAUS m (p + 144) [C4 (Z_to_bv 64 ain)] /\ gz_blkA m p
  /\ nrl_fpA RNG 160 SP /\ gz_fpA RNG p.

 
Local Ltac gd_sv p AL SZ RV FPS :=
  assert (P24 : 0 <= p /\ p + 248 <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RV; lia);
  pose proof (nshz_248 p ltac:(lia) AL) as N31;
  unfold shz0 in SZ; rewrite N31 in SZ; unfold shadow_of in SZ;
  rewrite N31 in FPS; unfold shadow_of in FPS; change (Z.of_nat 31) with 31 in FPS;
  assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity);
  assert (SV0 : 0 <= Z.shiftr p 3 + SHB)
    by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia);
  unfold gdc_at_msAU, shadow_of;
  set (SV := Z.shiftr p 3 + SHB) in *; assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity; clearbody SV.



Lemma gz_decomp_loop_inflate_walkAU :
  forall (s3 s7 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p had ain : Z) (RNG : footprint) (SP : Z),
    gdc_rd_preAU p ain m RNG SP -> ain <> 0 ->
    evtF psegsAUS RNG
      (fun ms' => ms' = gdc_at_msAU AddrAUS.f_inflate p had s3 s7 (Z_to_bv 64 (AddrAUS.f_gz_decomp + 252))
                          gp tp t0 t1 t2 (Z_to_bv 64 (p + 136)) (Z_to_bv 64 0) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP)
      (gdc_at_msAU (AddrAUS.f_gz_decomp + 192) p had s3 s7 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
                  F fc m SP).
Proof.
  intros s3 s7 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p had ain RNG SP
         (AIN & CA & (AL & SZ & RV) & (RIMG & RSTK) & (FPB & FPS)) AN.
  gd_sv p AL SZ RV FPS.
   
  shz_rd SZ 18.
  zstep. zstep. if_false.
  zstep. rewrite (sx32_small ain) by lia.
  zstep. brF_t BA. clear BA.
  zstep. zstep. zstep.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold gdc_at_msAU, shadow_of. reflexivity.
Qed.



Lemma gz_decomp_loop_avail_walkAU :
  forall (s3 s7 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p had : Z) (RNG : footprint) (SP : Z),
    gdc_rd_preAU p 0 m RNG SP ->
    evtF psegsAUS RNG
      (fun ms' => ms' = gdc_at_msAU AddrAUS.f_gz_avail p had s3 s7 (Z_to_bv 64 (AddrAUS.f_gz_decomp + 216))
                          gp tp t0 t1 t2 (Z_to_bv 64 p) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP)
      (gdc_at_msAU (AddrAUS.f_gz_decomp + 192) p had s3 s7 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
                  F fc m SP).
Proof.
  intros s3 s7 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p had RNG SP
         (AIN & CA & (AL & SZ & RV) & (RIMG & RSTK) & (FPB & FPS)).
  gd_sv p AL SZ RV FPS.
   
  shz_rd SZ 18.
  zstep. zstep. if_false.
  zstep. rewrite (sx32_small 0) by lia.
  zstep. if_false.
  zstep. zstep.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold gdc_at_msAU, shadow_of. reflexivity.
Qed.

 
Lemma gz_decomp_avail_ok_walkAU :
  forall (s3 s7 ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p had ain : Z) (RNG : footprint) (SP : Z),
    gdc_rd_preAU p ain m RNG SP -> ain <> 0 ->
    evtF psegsAUS RNG
      (fun ms' => ms' = gdc_at_msAU AddrAUS.f_inflate p had s3 s7 (Z_to_bv 64 (AddrAUS.f_gz_decomp + 252))
                          gp tp t0 t1 t2 (Z_to_bv 64 (p + 136)) (Z_to_bv 64 0) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP)
      (gdc_at_msAU (AddrAUS.f_gz_decomp + 216) p had s3 s7 ra gp tp t0 t1 t2 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6
                  a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s3 s7 ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p had ain RNG SP
         (AIN & CA & (AL & SZ & RV) & (RIMG & RSTK) & (FPB & FPS)) AN.
  gd_sv p AL SZ RV FPS.
   
  zstep. zstep. if_false.
  shz_rd SZ 18.
  zstep. zstep. if_false.
  zstep. rewrite (sx32_small ain) by lia.
  zstep. brF_f BA. clear BA.
  zstep. zstep. zstep.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold gdc_at_msAU, shadow_of. reflexivity.
Qed.



Lemma gz_decomp_avail_fail_walkAU :
  forall (s3 s7 ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p had ain err : Z) (RNG : footprint) (SP : Z),
    gdc_rd_preAU p ain m RNG SP -> - 2 ^ 31 <= err < 2 ^ 31 ->
    rw_cells psegsAUS m (p + 120) [C4 (Z_to_bv 64 err)] ->
    evtF psegsAUS RNG
      (fun ms' => exists a0' a1' : word,
         ms' = gdc_at_msAU (AddrAUS.f_gz_decomp + 668) p had (Z_to_bv 64 err) s7 ra gp tp t0 t1 t2 a0' a1' a2 a3
                          a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP)
      (gdc_at_msAU (AddrAUS.f_gz_decomp + 216) p had s3 s7 ra gp tp t0 t1 t2 (Z_to_bv 64 (-1)) a1 a2 a3 a4 a5
                  a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s3 s7 ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p had ain err RNG SP
         (AIN & CA & (AL & SZ & RV) & (RIMG & RSTK) & (FPB & FPS)) ER CE.
  gd_sv p AL SZ RV FPS.
   
  zstep. zstep. if_true.
  zstep. zstep. zstep. vsh p 120 SV ESV. shz_rd SZ 15.
  zstep. zstep. if_false.
  zstep. rewrite (sx32_small err) by lia.
  shz_rd SZ 21.
  zstep. zstep. if_false.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold gdc_at_msAU, shadow_of. do 2 eexists. reflexivity.
Qed.



Lemma gz_decomp_avail_empty_err_walkAU :
  forall (s3 s7 ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p had : Z) (RNG : footprint) (SP : Z),
    gdc_rd_preAU p 0 m RNG SP -> rw_cells psegsAUS m (p + 76) [C4 (Z_to_bv 64 0)] ->
    evtF psegsAUS RNG
      (fun ms' => ms' = gdc_at_msAU AddrAUS.f_gz_error p had s3 s7 (Z_to_bv 64 (AddrAUS.f_gz_decomp + 984))
                          gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 (-5)) (Z_to_bv 64 AddrAUS.d_gzread____str__3)
                          a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP)
      (gdc_at_msAU (AddrAUS.f_gz_decomp + 216) p had s3 s7 ra gp tp t0 t1 t2 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6
                  a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s3 s7 ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p had RNG SP
         (AIN & CA & (AL & SZ & RV) & (RIMG & RSTK) & (FPB & FPS)) CG.
  gd_sv p AL SZ RV FPS.
   
  zstep. zstep. if_false.
  shz_rd SZ 18.
  zstep. zstep. if_false.
  zstep. rewrite (sx32_small 0) by lia.
  zstep. if_true.
   
  zstep. zstep. zstep. vsh p 76 SV ESV. shz_rd SZ 9.
  zstep. zstep. if_false.
  zstep. rewrite (sx32_small 0) by lia.
  zstep. if_true.
  zstep. zstep. zstep. zstep. zstep.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold gdc_at_msAU, shadow_of. reflexivity.
Qed.



Lemma gz_decomp_avail_empty_again_walkAU :
  forall (s3 s7 ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p had ag : Z) (RNG : footprint) (SP : Z),
    gdc_rd_preAU p 0 m RNG SP -> rw_cells psegsAUS m (p + 76) [C4 (Z_to_bv 64 ag)] -> 0 < ag < 2 ^ 31 ->
    evtF psegsAUS RNG
      (fun ms' => exists a0' a1' : word,
         ms' = gdc_at_msAU (AddrAUS.f_gz_decomp + 668) p had s7 s7 ra gp tp t0 t1 t2 a0' a1' a2 a3 a4 a5 a6 a7
                          t3 t4 t5 t6 F fc m SP)
      (gdc_at_msAU (AddrAUS.f_gz_decomp + 216) p had s3 s7 ra gp tp t0 t1 t2 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6
                  a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s3 s7 ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p had ag RNG SP
         (AIN & CA & (AL & SZ & RV) & (RIMG & RSTK) & (FPB & FPS)) CG AG.
  gd_sv p AL SZ RV FPS.
  zstep. zstep. if_false.
  shz_rd SZ 18.
  zstep. zstep. if_false.
  zstep. rewrite (sx32_small 0) by lia.
  zstep. if_true.
   
  zstep. zstep. zstep. vsh p 76 SV ESV. shz_rd SZ 9.
  zstep. zstep. if_false.
  zstep. rewrite (sx32_small ag) by lia.
  zstep. brF_f BG. clear BG.
  zstep. shz_rd SZ 21.
  zstep. zstep. if_true.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold gdc_at_msAU, shadow_of. do 2 eexists. reflexivity.
Qed.



Lemma gz_decomp_infl_noout_walkAU :
  forall (s3 s7 ra gp tp t0 t1 t2 r a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p had ao : Z) (RNG : footprint) (SP : Z),
    rw_cells psegsAUS m (p + 168) [C4 (Z_to_bv 64 ao)] -> gz_blkA m p -> nrl_fpA RNG 160 SP -> gz_fpA RNG p ->
    0 <= had -> had <= ao -> ao < 2 ^ 31 ->
    evtF psegsAUS RNG
      (fun ms' => exists a1' : word,
         ms' = gdc_at_msAU (AddrAUS.f_gz_decomp + 292) p had s3 r ra gp tp t0 t1 t2 (Z_to_bv 64 ao) a1' a2 a3 a4 a5
                          a6 a7 t3 t4 t5 t6 F fc m SP)
      (gdc_at_msAU (AddrAUS.f_gz_decomp + 252) p had s3 s7 ra gp tp t0 t1 t2 r a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
                  F fc m SP).
Proof.
  intros s3 s7 ra gp tp t0 t1 t2 r a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p had ao RNG SP
         CO (AL & SZ & RV) (RIMG & RSTK) (FPB & FPS) H0 HA AO.
  gd_sv p AL SZ RV FPS.
   
  shz_rd SZ 21.
  zstep. zstep. zstep. if_false.
  zstep. rewrite (sx32_small ao) by lia.
  zstep. brF_t BO. clear BO.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold gdc_at_msAU, shadow_of. eexists. reflexivity.
Qed.



Definition gdc_midAU (m : mem) (RNG : footprint) (SP lo : Z) (fr : list cell) : Prop :=
  rw_cells psegsAUS m (SP + -160) fr /\ stk psegsAUS m lo (SP + -160) /\ mem_inv psegsAUS m
  /\ nrl_geoA 160 SP lo /\ nrl_fpA RNG 160 SP.



Definition gdc_out_preAU (p had ao hw : Z) (m : mem) (RNG : footprint) (SP lo : Z) (fr : list cell) : Prop :=
  0 <= ao /\ ao < had /\ had < 2 ^ 31
  /\ rw_cells psegsAUS m (p + 168) [C4 (Z_to_bv 64 ao)] /\ rw_cells psegsAUS m (p + 68) [C4 (Z_to_bv 64 hw)]
  /\ gz_blkA m p /\ gdc_midAU m RNG SP lo fr
  /\ (p + 248 <= SP - 160 \/ SP <= p) /\ gz_fpA RNG p.

 
Definition gdc_out_postAU (p : Z) (ms1 : word -> mem -> machine_state) (fr : list cell) (m : mem) (SP lo : Z)
    : machine_state -> Prop :=
  fun ms' => exists (a1' : word) (m' : mem),
    ms' = ms1 a1' m'
    /\ rw_cells psegsAUS m' (SP + -160) fr /\ rw_cells psegsAUS m' (p + 68) [C4 (Z_to_bv 64 0)]
    /\ munch [(p + 68, p + 72)] m m'
    /\ mem_inv psegsAUS m' /\ stk psegsAUS m' lo (SP + -160) /\ wmono psegsAUS m m'.



Lemma gz_decomp_infl_out_walkAU :
  forall (s3 s7 ra gp tp t0 t1 t2 r a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p had ao hw : Z) (RNG : footprint) (SP lo : Z)
         (j0 : list byte) (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    gdc_out_preAU p had ao hw m RNG SP lo
      (gdc_spillAU j0 p ++ gdc_savedAU s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    evtF psegsAUS RNG
      (gdc_out_postAU p
         (fun a1' m' => gdc_at_msAU (AddrAUS.f_gz_decomp + 292) p had s3 r ra gp tp t0 t1 t2 (Z_to_bv 64 ao) a1'
                                   a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m' SP)
         (gdc_spillAU j0 p ++ gdc_savedAU s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') m SP lo)
      (gdc_at_msAU (AddrAUS.f_gz_decomp + 252) p had s3 s7 ra gp tp t0 t1 t2 r a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
                  F fc m SP).
Proof.
  intros s3 s7 ra gp tp t0 t1 t2 r a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p had ao hw RNG SP lo j0
         ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11'
         (A0 & AH & HH & CO & CH & (AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & (FPB & FPS)).
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  pose proof (munch_refl [(p + 68, p + 72)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  assert (SV1 : Z.shiftr p 3 + SHB + 31 <= SP - 160)
    by (unfold amem_rng, SHB, HIGHMEM_LO in *; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).
  assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB)
    by (unfold amem_rng, SHB, HIGHMEM_LO in *; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).
  unfold gdc_spillAU, gdc_savedAU, shadow_of in FR. cbn [app] in FR.
  unfold HIGHMEM_LO in SPL.
  gd_sv p AL SZ RV FPS.
   
  shz_rd SZ 21.
  zstep. zstep. zstep. if_false.
  zstep. rewrite (sx32_small ao) by lia.
  zstep. brF_f BO. clear BO.
  

  zstep. shz_rd SZ 8.
  zstep. zstep. if_false.
  zstep.
  zstep.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold gdc_out_postAU, gdc_at_msAU, gdc_spillAU, gdc_savedAU, shadow_of.
  do 2 eexists. split; [reflexivity|].
  split; [exact FR|]. split; [exact CH|]. split; [exact MU|]. split; [exact MI|]. split; [exact ST| exact WM].
Qed.



Lemma gz_decomp_res_stream_walkAU :
  forall (s3 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p had rv : Z) (RNG : footprint) (SP : Z),
    nrl_fpA RNG 160 SP -> rv = 2 \/ rv = -2 ->
    evtF psegsAUS RNG
      (fun ms' => ms' = gdc_at_msAU AddrAUS.f_gz_error p had s3 (Z_to_bv 64 rv)
                          (Z_to_bv 64 (AddrAUS.f_gz_decomp + 412)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 (-2))
                          (Z_to_bv 64 AddrAUS.d_gzread____str__4) a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP)
      (gdc_at_msAU (AddrAUS.f_gz_decomp + 292) p had s3 (Z_to_bv 64 rv) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
                  t3 t4 t5 t6 F fc m SP).
Proof.
  intros s3 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p had rv RNG SP (RIMG & RSTK) RV.
  unfold gdc_at_msAU.
  destruct RV as [E | E]; subst rv.
  -  
    zstep. if_true.
    zstep. if_false.
    zstep. zstep. if_true.
    zstep. zstep. zstep. zstep. zstep.
    apply evtF_done. reflexivity.
  -  
    zstep. if_true.
    zstep. if_true.
    zstep. zstep. zstep. zstep. zstep.
    apply evtF_done. reflexivity.
Qed.



Lemma gz_decomp_res_mem_walkAU :
  forall (s3 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p had : Z) (RNG : footprint) (SP : Z),
    nrl_fpA RNG 160 SP ->
    evtF psegsAUS RNG
      (fun ms' => ms' = gdc_at_msAU AddrAUS.f_gz_error p had (Z_to_bv 64 (-4)) (Z_to_bv 64 (-4))
                          (Z_to_bv 64 (AddrAUS.f_gz_decomp + 560)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 (-4))
                          (Z_to_bv 64 AddrAUS.d_gzread____str__5) a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP)
      (gdc_at_msAU (AddrAUS.f_gz_decomp + 292) p had s3 (Z_to_bv 64 (-4)) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
                  t3 t4 t5 t6 F fc m SP).
Proof.
  intros s3 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p had RNG SP (RIMG & RSTK).
  unfold gdc_at_msAU.
   
  zstep. if_false.
  zstep. zstep. if_true.
  zstep. zstep. zstep. zstep. zstep. zstep.
  apply evtF_done. reflexivity.
Qed.

 
Lemma gz_decomp_res_data_walkAU :
  forall (s3 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p had : Z) (RNG : footprint) (SP : Z),
    nrl_fpA RNG 160 SP ->
    evtF psegsAUS RNG
      (fun ms' => exists a1' : word,
         ms' = gdc_at_msAU (AddrAUS.f_gz_decomp + 428) p had s3 (Z_to_bv 64 (-3)) ra gp tp t0 t1 t2 a0 a1' a2 a3 a4
                          a5 a6 a7 t3 t4 t5 t6 F fc m SP)
      (gdc_at_msAU (AddrAUS.f_gz_decomp + 292) p had s3 (Z_to_bv 64 (-3)) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
                  t3 t4 t5 t6 F fc m SP).
Proof.
  intros s3 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p had RNG SP (RIMG & RSTK).
  unfold gdc_at_msAU.
   
  zstep. if_false.
  zstep. zstep. if_false.
  zstep. if_false.
  zstep.
  apply evtF_done. eexists. reflexivity.
Qed.



Lemma gz_decomp_gzerr_ret_res_walkAU :
  forall (off : Z) (s3 s7 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p had : Z) (RNG : footprint) (SP : Z),
    off = 412 \/ off = 984 ->
    gz_blkA m p -> nrl_fpA RNG 160 SP -> gz_fpA RNG p ->
    evtF psegsAUS RNG
      (fun ms' => exists a0' : word,
         ms' = gdc_at_msAU (AddrAUS.f_gz_decomp + 668) p had s7 s7 ra gp tp t0 t1 t2 a0' a1 a2 a3 a4 a5 a6 a7
                          t3 t4 t5 t6 F fc m SP)
      (gdc_at_msAU (AddrAUS.f_gz_decomp + off) p had s3 s7 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
                  F fc m SP).
Proof.
  intros off s3 s7 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p had RNG SP
         OFF (AL & SZ & RV) (RIMG & RSTK) (FPB & FPS).
  gd_sv p AL SZ RV FPS.
  shz_rd SZ 21.
  destruct OFF as [E | E]; subst off.
  -  
    zstep. zstep. zstep. if_true.
    unfold id in ESV. subst SV.
    apply evtF_done. unfold gdc_at_msAU, shadow_of. eexists. reflexivity.
  - zstep. zstep. zstep. if_true.
    unfold id in ESV. subst SV.
    apply evtF_done. unfold gdc_at_msAU, shadow_of. eexists. reflexivity.
Qed.



Lemma gz_decomp_gzerr_ret_keep_walkAU :
  forall (off : Z) (s3 s7 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p had : Z) (RNG : footprint) (SP : Z),
    off = 560 \/ off = 624 ->
    gz_blkA m p -> nrl_fpA RNG 160 SP -> gz_fpA RNG p ->
    evtF psegsAUS RNG
      (fun ms' => exists a0' : word,
         ms' = gdc_at_msAU (AddrAUS.f_gz_decomp + 668) p had s3 s7 ra gp tp t0 t1 t2 a0' a1 a2 a3 a4 a5 a6 a7
                          t3 t4 t5 t6 F fc m SP)
      (gdc_at_msAU (AddrAUS.f_gz_decomp + off) p had s3 s7 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
                  F fc m SP).
Proof.
  intros off s3 s7 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p had RNG SP
         OFF (AL & SZ & RV) (RIMG & RSTK) (FPB & FPS).
  gd_sv p AL SZ RV FPS.
  shz_rd SZ 21.
  destruct OFF as [E | E]; subst off.
  -  
    zstep. zstep. if_true.
    unfold id in ESV. subst SV.
    apply evtF_done. unfold gdc_at_msAU, shadow_of. eexists. reflexivity.
  - zstep. zstep. if_true.
    unfold id in ESV. subst SV.
    apply evtF_done. unfold gdc_at_msAU, shadow_of. eexists. reflexivity.
Qed.



Lemma gz_decomp_res_full_walkAU :
  forall (s3 ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p had rv : Z) (RNG : footprint) (SP : Z),
    rv = 0 \/ rv = 1 \/ rv = -5 ->
    gz_blkA m p -> nrl_fpA RNG 160 SP -> gz_fpA RNG p ->
    evtF psegsAUS RNG
      (fun ms' => exists a0' a1' : word,
         ms' = gdc_at_msAU (AddrAUS.f_gz_decomp + 668) p had (Z_to_bv 64 rv) (Z_to_bv 64 rv) ra gp tp t0 t1 t2 a0'
                          a1' a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP)
      (gdc_at_msAU (AddrAUS.f_gz_decomp + 292) p had s3 (Z_to_bv 64 rv) ra gp tp t0 t1 t2 (Z_to_bv 64 0) a1 a2 a3
                  a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s3 ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p had rv RNG SP
         RVC (AL & SZ & RV) (RIMG & RSTK) (FPB & FPS).
  gd_sv p AL SZ RV FPS.
  shz_rd SZ 21.
  destruct RVC as [E | [E | E]]; subst rv.
  -  
    zstep. if_true.
    zstep. if_false.
    zstep. zstep. if_false.
    zstep. if_true.
    zstep. zstep. zstep. if_true.
    unfold id in ESV. subst SV.
    apply evtF_done. unfold gdc_at_msAU, shadow_of. do 2 eexists. reflexivity.
  - zstep. if_true.
    zstep. if_false.
    zstep. zstep. if_false.
    zstep. if_true.
    zstep. zstep. zstep. if_true.
    unfold id in ESV. subst SV.
    apply evtF_done. unfold gdc_at_msAU, shadow_of. do 2 eexists. reflexivity.
  -  
    zstep. if_false.
    zstep. zstep. if_false.
    zstep. if_true.
    zstep. if_true.
    zstep. zstep. zstep. if_true.
    unfold id in ESV. subst SV.
    apply evtF_done. unfold gdc_at_msAU, shadow_of. do 2 eexists. reflexivity.
Qed.



Lemma gz_decomp_res_more_walkAU :
  forall (s3 ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p had rv ao : Z) (RNG : footprint) (SP : Z),
    rv = 0 \/ rv = -5 -> 0 < ao < 2 ^ 31 -> nrl_fpA RNG 160 SP ->
    evtF psegsAUS RNG
      (fun ms' => exists a1' : word,
         ms' = gdc_at_msAU (AddrAUS.f_gz_decomp + 192) p had (Z_to_bv 64 1) (Z_to_bv 64 rv) ra gp tp t0 t1 t2
                          (Z_to_bv 64 ao) a1' a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP)
      (gdc_at_msAU (AddrAUS.f_gz_decomp + 292) p had s3 (Z_to_bv 64 rv) ra gp tp t0 t1 t2 (Z_to_bv 64 ao) a1 a2 a3
                  a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s3 ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p had rv ao RNG SP RVC AO (RIMG & RSTK).
  unfold gdc_at_msAU.
  destruct RVC as [E | E]; subst rv.
  -  
    zstep. if_true.
    zstep. if_false.
    zstep. zstep. if_false.
    zstep. brF_f BZ. clear BZ.
    zstep. zstep. if_true.
    apply evtF_done. eexists. reflexivity.
  - zstep. if_false.
    zstep. zstep. if_false.
    zstep. if_true.
    zstep. brF_f BZ. clear BZ.
    zstep. zstep. if_true.
    apply evtF_done. eexists. reflexivity.
Qed.



Lemma gz_decomp_res_end_walkAU :
  forall (s3 ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p had ao : Z) (RNG : footprint) (SP : Z),
    0 < ao < 2 ^ 31 -> gz_blkA m p -> nrl_fpA RNG 160 SP -> gz_fpA RNG p ->
    evtF psegsAUS RNG
      (fun ms' => exists a0' a1' : word,
         ms' = gdc_at_msAU (AddrAUS.f_gz_decomp + 668) p had (Z_to_bv 64 1) (Z_to_bv 64 1) ra gp tp t0 t1 t2 a0'
                          a1' a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP)
      (gdc_at_msAU (AddrAUS.f_gz_decomp + 292) p had s3 (Z_to_bv 64 1) ra gp tp t0 t1 t2 (Z_to_bv 64 ao) a1 a2 a3
                  a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s3 ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p had ao RNG SP
         AO (AL & SZ & RV) (RIMG & RSTK) (FPB & FPS).
  gd_sv p AL SZ RV FPS.
  shz_rd SZ 21.
   
  zstep. if_true.
  zstep. if_false.
  zstep. zstep. if_false.
  zstep. brF_f BZ. clear BZ.
  zstep. zstep. if_false.
  zstep.
  zstep. zstep. if_false.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold gdc_at_msAU, shadow_of. do 2 eexists. reflexivity.
Qed.

 
Lemma gz_decomp_exit_walkAU :
  forall (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (SP lo : Z) (RNG : footprint) (j : list byte)
         (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    gdc_midAU m RNG SP lo (CB 56 j :: gdc_savedAU s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    evtF psegsAUS RNG
      (fun ms' =>
         ms' = MS (mkR ra' (Z_to_bv 64 SP) gp tp t0 t1 t2 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5' s6' s7' s8' s9'
                       s10' s11' t3 t4 t5 t6)
                  F (ret_pc ra') fc None m (seg_rom psegsAUS)
         /\ stk psegsAUS m lo SP)
      (MS (mkR ra (Z_to_bv 64 (SP + -160)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gz_decomp + 848)) fc None m (seg_rom psegsAUS)).
Proof.
  intros ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m SP lo RNG j ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' (FR & ST & MI & GEO & FP).
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  unfold HIGHMEM_LO in SPL. unfold gdc_savedAU in FR.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  zstep. release_frame FR ST SP. zstep.
  apply evtF_done. split; [reflexivity | exact ST].
Qed.



Definition gdc_data_preAU (p hw : Z) (m : mem) (RNG : footprint) (SP lo : Z) (fr : list cell) : Prop :=
  0 <= hw < 2 ^ 31
  /\ rw_cells psegsAUS m (p + 68) [C4 (Z_to_bv 64 hw)]
  /\ gz_blkA m p /\ gdc_midAU m RNG SP lo fr
  /\ (p + 248 <= SP - 160 \/ SP <= p) /\ gz_fpA RNG p.



Local Ltac gd_fr p SP AL SZ RV FPS FR SPL :=
  assert (SV1 : Z.shiftr p 3 + SHB + 31 <= SP - 160)
    by (unfold amem_rng, SHB, HIGHMEM_LO in *; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia);
  assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB)
    by (unfold amem_rng, SHB, HIGHMEM_LO in *; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia);
  unfold gdc_spillAU, gdc_savedAU, shadow_of in FR; cbn [app] in FR;
  unfold HIGHMEM_LO in SPL;
  gd_sv p AL SZ RV FPS.



Lemma gz_decomp_data_copy_walkAU :
  forall (s3 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p had ain ef st : Z) (RNG : footprint) (SP lo : Z)
         (j0 : list byte) (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    gdc_data_preAU p 1 m RNG SP lo (gdc_spillAU j0 p ++ gdc_savedAU s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    rw_cells psegsAUS m (p + 144) [C4 (Z_to_bv 64 ain)] -> rw_cells psegsAUS m (p + 88) [C4 (Z_to_bv 64 ef)] ->
    rw_cells psegsAUS m (p + 72) [C4 (Z_to_bv 64 st)] ->
    evtF psegsAUS RNG
      (fun ms' => exists (a0' a1' : word) (m' : mem),
         ms' = gdc_at_msAU (AddrAUS.f_gz_decomp + 668) p had (Z_to_bv 64 0) (Z_to_bv 64 (-3)) ra gp tp t0 t1 t2 a0'
                          a1' a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m' SP
         /\ rw_cells psegsAUS m' (SP + -160)
              (gdc_spillAU j0 p ++ gdc_savedAU s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra')
         /\ rw_cells psegsAUS m' (p + 144) [C4 (Z_to_bv 64 0)] /\ rw_cells psegsAUS m' (p + 88) [C4 (Z_to_bv 64 1)]
         /\ rw_cells psegsAUS m' (p + 72) [C4 (Z_to_bv 64 0)]
         /\ munch [(p + 144, p + 148); (p + 88, p + 92); (p + 72, p + 76)] m m'
         /\ mem_inv psegsAUS m' /\ stk psegsAUS m' lo (SP + -160) /\ wmono psegsAUS m m')
      (gdc_at_msAU (AddrAUS.f_gz_decomp + 428) p had s3 (Z_to_bv 64 (-3)) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
                  t3 t4 t5 t6 F fc m SP).
Proof.
  intros s3 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p had ain ef st RNG SP lo j0
         ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11'
         (HW & CH & (AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & (FPB & FPS)) CA CF CS.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  pose proof (munch_refl [(p + 144, p + 148); (p + 88, p + 92); (p + 72, p + 76)] m) as MU.
  pose proof (wmono_refl psegsAUS m) as WM.
  gd_fr p SP AL SZ RV FPS FR SPL.
   
  zstep. shz_rd SZ 8.
  zstep. zstep. if_false.
  zstep.
  zstep. rewrite (sx32_small 1) by lia.
  zstep. zstep. if_false.
   
  shz_rd SZ 18.
  zstep. zstep. if_false.
  zstep.
   
  zstep. zstep. zstep. vsh p 88 SV ESV. shz_rd SZ 11.
  zstep. zstep. if_false.
  zstep. zstep. zstep.
   
  zstep. zstep. vsh p 72 SV ESV. shz_rd SZ 9.
  zstep. zstep. if_false.
  zstep. zstep.
  shz_rd SZ 21.
  zstep. zstep. if_true.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold gdc_at_msAU, gdc_spillAU, gdc_savedAU, shadow_of.
  do 3 eexists. split; [reflexivity|].
  split; [exact FR|]. split; [exact CA|]. split; [exact CF|]. split; [exact CS|].
  split; [exact MU|]. split; [exact MI|]. split; [exact ST| exact WM].
Qed.



Lemma gz_decomp_data_msg_walkAU :
  forall (s3 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p had hw mp : Z) (RNG : footprint) (SP lo : Z)
         (j0 : list byte) (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    gdc_data_preAU p hw m RNG SP lo (gdc_spillAU j0 p ++ gdc_savedAU s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    hw <> 1 -> rw_cells psegsAUS m (p + 184) [C8 (Z_to_bv 64 mp)] -> 0 < mp < 2 ^ 64 ->
    evtF psegsAUS RNG
      (fun ms' => ms' = gdc_at_msAU AddrAUS.f_gz_error p had (Z_to_bv 64 (-3)) (Z_to_bv 64 (-3))
                          (Z_to_bv 64 (AddrAUS.f_gz_decomp + 624)) gp tp t0 t1 t2 (Z_to_bv 64 p)
                          (Z_to_bv 64 (-3)) (Z_to_bv 64 mp) a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP)
      (gdc_at_msAU (AddrAUS.f_gz_decomp + 428) p had s3 (Z_to_bv 64 (-3)) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
                  t3 t4 t5 t6 F fc m SP).
Proof.
  intros s3 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p had hw mp RNG SP lo j0
         ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11'
         (HW & CH & (AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & (FPB & FPS)) HN CM MP.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  gd_fr p SP AL SZ RV FPS FR SPL.
   
  zstep. shz_rd SZ 8.
  zstep. zstep. if_false.
  zstep.
  zstep. rewrite (sx32_small hw) by lia.
  zstep. zstep. brF_t BH. clear BH.
   
  zstep. zstep. zstep. vsh p 184 SV ESV. shz_rd SZ 23.
  zstep. zstep. if_false.
  zstep. zstep. brF_t BM. clear BM.
  zstep. zstep. zstep. zstep.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold gdc_at_msAU, shadow_of. reflexivity.
Qed.



Lemma gz_decomp_data_lit_walkAU :
  forall (s3 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p had hw : Z) (RNG : footprint) (SP lo : Z)
         (j0 : list byte) (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    gdc_data_preAU p hw m RNG SP lo (gdc_spillAU j0 p ++ gdc_savedAU s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    hw <> 1 -> rw_cells psegsAUS m (p + 184) [C8 (Z_to_bv 64 0)] ->
    evtF psegsAUS RNG
      (fun ms' => ms' = gdc_at_msAU AddrAUS.f_gz_error p had (Z_to_bv 64 (-3)) (Z_to_bv 64 (-3))
                          (Z_to_bv 64 (AddrAUS.f_gz_decomp + 624)) gp tp t0 t1 t2 (Z_to_bv 64 p)
                          (Z_to_bv 64 (-3)) (Z_to_bv 64 AddrAUS.d_gzread____str__6) a3 a4 a5 a6 a7 t3 t4 t5 t6
                          F fc m SP)
      (gdc_at_msAU (AddrAUS.f_gz_decomp + 428) p had s3 (Z_to_bv 64 (-3)) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
                  t3 t4 t5 t6 F fc m SP).
Proof.
  intros s3 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p had hw RNG SP lo j0
         ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11'
         (HW & CH & (AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & (FPB & FPS)) HN CM.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  gd_fr p SP AL SZ RV FPS FR SPL.
  zstep. shz_rd SZ 8.
  zstep. zstep. if_false.
  zstep.
  zstep. rewrite (sx32_small hw) by lia.
  zstep. zstep. brF_t BH. clear BH.
   
  zstep. zstep. zstep. vsh p 184 SV ESV. shz_rd SZ 23.
  zstep. zstep. if_false.
  zstep. zstep. if_false.
  zstep. zstep. zstep. zstep. zstep. zstep.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold gdc_at_msAU, shadow_of. reflexivity.
Qed.

 
Local Lemma swrap32_smallL : forall e, - 2 ^ 31 <= e < 2 ^ 31 -> bv_swrap 32 e = e.
Proof.
  intros e He. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.

 
Local Lemma lxor_ne_posL : forall a b, 0 <= a -> 0 <= b -> a <> b -> (Z.lxor a b <? 1) = false.
Proof.
  intros a b Ha Hb Hn. apply Z.ltb_ge.
  assert (H0 : 0 <= Z.lxor a b) by (apply (proj2 (Z.lxor_nonneg a b)); split; intros _; assumption).
  assert (H1 : Z.lxor a b <> 0) by (intro E; apply (proj1 (Z.lxor_eq_0_iff a b)) in E; contradiction).
  lia.
Qed.



Definition gdc_fin_preAU (p had ao hv no xn : Z) (m : mem) (RNG : footprint) (SP : Z) : Prop :=
  0 <= ao /\ ao <= had /\ had < 2 ^ 31
  /\ rw_cells psegsAUS m (p + 168) [C4 (Z_to_bv 64 ao)] /\ rw_cells psegsAUS m p [C4 (Z_to_bv 64 hv)]
  /\ rw_cells psegsAUS m (p + 160) [C8 (Z_to_bv 64 no)] /\ rw_cells psegsAUS m (p + 8) [C8 (Z_to_bv 64 xn)]
  /\ had - ao < no /\ no < 2 ^ 64
  /\ gz_blkA m p /\ mem_inv psegsAUS m /\ nrl_fpA RNG 160 SP /\ gz_fpA RNG p.



Definition gdc_fin_postAU (p had ao no : Z) (s3 s7 ra gp tp t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (SP : Z) : machine_state -> Prop :=
  fun ms' => exists (a0' a1' a3' : word) (m' : mem),
    ms' = gdc_at_msAU (AddrAUS.f_gz_decomp + 784) p had s3 s7 ra gp tp t0 t1 t2 a0' a1' (Z_to_bv 64 1) a3' a4 a5
                     a6 a7 t3 t4 t5 t6 F fc m' SP
    /\ rw_cells psegsAUS m' p [C4 (Z_to_bv 64 (had - ao))]
    /\ rw_cells psegsAUS m' (p + 8) [C8 (Z_to_bv 64 (no - (had - ao)))]
    /\ munch [(p, p + 4); (p + 8, p + 16)] m m'
    /\ mem_inv psegsAUS m' /\ wmono psegsAUS m m'.

 
Lemma gz_decomp_fin_have_walkAU :
  forall (s3 s7 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p had ao hv no xn : Z) (RNG : footprint) (SP : Z),
    gdc_fin_preAU p had ao hv no xn m RNG SP ->
    evtF psegsAUS RNG
      (gdc_fin_postAU p had ao no s3 s7 ra gp tp t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP)
      (gdc_at_msAU (AddrAUS.f_gz_decomp + 668) p had s3 s7 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
                  F fc m SP).
Proof.
  intros s3 s7 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p had ao hv no xn RNG SP
         (A0 & AH & HH & CO & CHV & CNO & CXN & GLT & NOH & (AL & SZ & RV) & MI & (RIMG & RSTK) & (FPB & FPS)).
  pose proof (munch_refl [(p, p + 4); (p + 8, p + 16)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB)
    by (unfold amem_rng, SHB, HIGHMEM_LO in *; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).
  gd_sv p AL SZ RV FPS.
  pose proof (u8ro_read psegsAUS m SV (repeat (Z_to_bv 8 0) 31) 0 (Z_to_bv 8 0) (wa SV) SZ
                (zeros_nthL 31 0%nat ltac:(lia)) ltac:(lia) ltac:(f_equal; lia)) as RD0.
   
  zstep. zstep. replace (Z.shiftr p 3 + SHB) with SV by (unfold id in ESV; lia).
  zstep. zstep. rewrite (sx32_small ao) by lia.
  zstep. if_false.
  zstep. rewrite (swrap32_smallL (had - ao)) by lia.
  zstep. zstep.
   
  zstep. zstep. vsh p 160 SV ESV. shz_rd SZ 20.
  zstep. zstep. if_false.
  zstep.
  zstep. zstep.
  match goal with
  | |- context [Z.land ?g ?k] =>
      replace (Z.land g k) with g
        by (change k with (Z.ones 32); rewrite Z.land_ones by lia; symmetry; apply Z.mod_small; lia)
  end.
   
  zstep. brF_f B1. clear B1.
  zstep. zstep. zstep. zstep.
  replace (0 <? no) with true by (symmetry; apply Z.ltb_lt; lia).
  rewrite (lxor_ne_posL no (had - ao)) by lia.
  change (Z.lxor (Z.b2z true) (Z.b2z false)) with 1.
  zstep. if_false.
   
  zstep. zstep. zstep. vsh p 8 SV ESV. shz_rd SZ 1.
  zstep. zstep. if_false.
  zstep. zstep. zstep.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold gdc_fin_postAU, gdc_at_msAU, shadow_of.
  do 4 eexists. split; [reflexivity|].
  split; [exact CHV|]. split; [exact CXN|]. split; [exact MU|]. split; [exact MI| exact WM].
Qed.

 
Lemma gz_decomp_fin_zero_walkAU :
  forall (s7 ra gp tp t0 t1 t2 a0 a1 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p had : Z) (RNG : footprint) (SP lo : Z) (j : list byte)
         (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    gdc_midAU m RNG SP lo (CB 56 j :: gdc_savedAU s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    evtF psegsAUS RNG
      (fun ms' =>
         ms' = MS (mkR ra' (Z_to_bv 64 SP) gp tp t0 t1 t2 s0' s1' (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 1) a3 a4 a5 a6 a7
                       s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' t3 t4 t5 t6)
                  F (ret_pc ra') fc None m (seg_rom psegsAUS)
         /\ stk psegsAUS m lo SP)
      (gdc_at_msAU (AddrAUS.f_gz_decomp + 784) p had (Z_to_bv 64 0) s7 ra gp tp t0 t1 t2 a0 a1 (Z_to_bv 64 1) a3
                  a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s7 ra gp tp t0 t1 t2 a0 a1 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p had RNG SP lo j
         ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' MID.
  pose proof MID as (FR & ST & MI & GEO & FP).
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  unfold HIGHMEM_LO in SPL.
  unfold gdc_at_msAU.
   
  zstep. if_true.
  zstep. zstep. zstep.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_mono.
  - eapply gz_decomp_exit_walkAU. exact MID.
  - intros ms' (EQ & ST'). split; [exact EQ | exact ST'].
Qed.

 
Local Lemma z2bv_wrapL : forall x, Z_to_bv 64 (x + 2 ^ 64) = Z_to_bv 64 x.
Proof.
  intros x. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2 ^ 64).
  rewrite <- Z.add_mod_idemp_r by lia. rewrite Z.mod_same by lia. rewrite Z.add_0_r. reflexivity.
Qed.



Lemma gz_decomp_fin_err_walkAU :
  forall (s7 ra gp tp t0 t1 t2 a0 a1 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p had v : Z) (RNG : footprint) (SP lo : Z) (j : list byte)
         (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    gdc_midAU m RNG SP lo (CB 56 j :: gdc_savedAU s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    v <> 0 -> v <> 1 -> - 2 ^ 31 <= v < 2 ^ 31 ->
    evtF psegsAUS RNG
      (fun ms' =>
         ms' = MS (mkR ra' (Z_to_bv 64 SP) gp tp t0 t1 t2 s0' s1' (Z_to_bv 64 (-1)) (Z_to_bv 64 (-1)) (Z_to_bv 64 1) a3 a4 a5 a6 a7
                       s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' t3 t4 t5 t6)
                  F (ret_pc ra') fc None m (seg_rom psegsAUS)
         /\ stk psegsAUS m lo SP)
      (gdc_at_msAU (AddrAUS.f_gz_decomp + 784) p had (Z_to_bv 64 v) s7 ra gp tp t0 t1 t2 a0 a1 (Z_to_bv 64 1) a3
                  a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s7 ra gp tp t0 t1 t2 a0 a1 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p had v RNG SP lo j
         ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' MID V0 V1 VR.
  pose proof MID as (FR & ST & MI & GEO & FP).
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  unfold HIGHMEM_LO in SPL.
  unfold gdc_at_msAU.
  destruct (Z_lt_le_dec v 0) as [NEG | POS].
  -  
    rewrite <- (z2bv_wrapL v). assert (VW : 0 <= v + 2 ^ 64 < 2 ^ 64) by lia.
    zstep. brF_t BN. clear BN.
    zstep. zstep. zstep.
    match goal with
    | |- context [Z.b2z (?e <? 1)] => replace (e <? 1) with false by (symmetry; apply Z.ltb_ge; lia)
    end.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_mono.
    + eapply gz_decomp_exit_walkAU. exact MID.
    + intros ms' (EQ & ST'). split; [exact EQ | exact ST'].
  - zstep. brF_t BN. clear BN.
    zstep. zstep. zstep.
    match goal with
    | |- context [Z.b2z (?e <? 1)] => replace (e <? 1) with false by (symmetry; apply Z.ltb_ge; lia)
    end.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_mono.
    + eapply gz_decomp_exit_walkAU. exact MID.
    + intros ms' (EQ & ST'). split; [exact EQ | exact ST'].
Qed.



Definition gdc_fin1_preAU (p hw st : Z) (m : mem) (RNG : footprint) (SP lo : Z) (fr : list cell) : Prop :=
  rw_cells psegsAUS m (p + 68) [C4 (Z_to_bv 64 hw)] /\ rw_cells psegsAUS m (p + 72) [C4 (Z_to_bv 64 st)]
  /\ gz_blkA m p /\ gdc_midAU m RNG SP lo fr
  /\ (p + 248 <= SP - 160 \/ SP <= p) /\ gz_fpA RNG p.



Lemma gz_decomp_fin_end_walkAU :
  forall (s7 ra gp tp t0 t1 t2 a0 a1 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p had hw st : Z) (RNG : footprint) (SP lo : Z) (j0 : list byte)
         (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    gdc_fin1_preAU p hw st m RNG SP lo
      (gdc_spillAU j0 p ++ gdc_savedAU s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    evtF psegsAUS RNG
      (fun ms' => exists m' : mem,
         ms' = MS (mkR ra' (Z_to_bv 64 SP) gp tp t0 t1 t2 s0' s1' (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 1) a3 a4 a5 a6 a7
                       s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' t3 t4 t5 t6)
                  F (ret_pc ra') fc None m' (seg_rom psegsAUS)
         /\ rw_cells psegsAUS m' (p + 68) [C4 (Z_to_bv 64 0)] /\ rw_cells psegsAUS m' (p + 72) [C4 (Z_to_bv 64 0)]
         /\ munch [(p + 68, p + 72); (p + 72, p + 76)] m m'
         /\ mem_inv psegsAUS m' /\ stk psegsAUS m' lo SP /\ wmono psegsAUS m m')
      (gdc_at_msAU (AddrAUS.f_gz_decomp + 784) p had (Z_to_bv 64 1) s7 ra gp tp t0 t1 t2 a0 a1 (Z_to_bv 64 1) a3
                  a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s7 ra gp tp t0 t1 t2 a0 a1 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p had hw st RNG SP lo j0
         ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11'
         (CH & CS & (AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & (FPB & FPS)).
  pose proof GEO as GEO0. pose proof FP as FP0.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  pose proof (munch_refl [(p + 68, p + 72); (p + 72, p + 76)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  gd_fr p SP AL SZ RV FPS FR SPL.
   
  zstep. if_false.
  zstep. shz_rd SZ 8.
  zstep. zstep. if_false.
  zstep.
   
  zstep. zstep. zstep. vsh p 72 SV ESV. shz_rd SZ 9.
  zstep. zstep. if_false.
  zstep. zstep. zstep. zstep.
   
  pose proof (rw_cells_merge psegsAUS _ (SP + -160) []
                [CB 8 j0; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 7); C8 (Z_to_bv 64 3); C8 (Z_to_bv 64 3);
                 C8 (Z_to_bv 64 (p + 68)); C8 (Z_to_bv 64 (SV + 8))]
                [C8 s11'; C8 s10'; C8 s9'; C8 s8'; C8 s7'; C8 s6'; C8 s5'; C8 s4'; C8 s3'; C8 s2'; C8 s1'; C8 s0';
                 C8 ra'] FR) as MG.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_mono.
  - eapply gz_decomp_exit_walkAU. split; [exact MG|]. split; [exact ST|]. split; [exact MI|]. split; [exact GEO0| exact FP0].
  - intros ms' (EQ & ST'). eexists. split; [exact EQ|].
    split; [exact CH|]. split; [exact CS|]. split; [exact MU|]. split; [exact MI|]. split; [exact ST'| exact WM].
Qed.



Local Lemma signed_litL : forall a, - 2 ^ 63 <= a < 2 ^ 63 -> bv_signed (Z_to_bv 64 a) = a.
Proof.
  intros a Ha. unfold bv_signed. rewrite Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. change (2 ^ Z.of_N 64) with (2 ^ 64).
  Z.div_mod_to_equations. lia.
Qed.

Local Lemma lts_litL : forall a b, - 2 ^ 63 <= a < 2 ^ 63 -> - 2 ^ 63 <= b < 2 ^ 63 ->
  bv_lts (Z_to_bv 64 a) (Z_to_bv 64 b) = (a <? b).
Proof. intros a b Ha Hb. unfold bv_lts. rewrite !signed_litL by lia. reflexivity. Qed.

Local Lemma lts_wrapL : forall a b, - 2 ^ 63 <= a < 2 ^ 63 -> - 2 ^ 63 <= b < 0 ->
  bv_lts (Z_to_bv 64 a) (Z_to_bv 64 (b + 2 ^ 64)) = (a <? b).
Proof. intros a b Ha Hb. rewrite z2bv_wrapL. apply lts_litL; lia. Qed.

 
Local Ltac decide_lts b :=
  lazymatch goal with
  | |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      replace c with b
        by (symmetry; rewrite ?lts_litL by lia; rewrite ?lts_wrapL by lia;
            repeat match goal with |- context [Z.ltb ?x ?y] => destruct (Z.ltb_spec x y) end;
            cbn [negb]; first [reflexivity | exfalso; lia]);
      cbv iota
  end.



Lemma gz_decomp_res_full_any_walkAU :
  forall (s3 ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p had rv : Z) (RNG : footprint) (SP : Z),
    - 2 ^ 31 <= rv < 2 ^ 31 -> rv <> 2 -> rv <> -2 -> rv <> -4 -> rv <> -3 ->
    gz_blkA m p -> nrl_fpA RNG 160 SP -> gz_fpA RNG p ->
    evtF psegsAUS RNG
      (fun ms' => exists a0' a1' : word,
         ms' = gdc_at_msAU (AddrAUS.f_gz_decomp + 668) p had (Z_to_bv 64 rv) (Z_to_bv 64 rv) ra gp tp t0 t1 t2 a0'
                          a1' a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP)
      (gdc_at_msAU (AddrAUS.f_gz_decomp + 292) p had s3 (Z_to_bv 64 rv) ra gp tp t0 t1 t2 (Z_to_bv 64 0) a1 a2 a3
                  a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s3 ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p had rv RNG SP
         RR N2 Nm2 Nm4 Nm3 (AL & SZ & RV) (RIMG & RSTK) (FPB & FPS).
  gd_sv p AL SZ RV FPS.
  shz_rd SZ 21.
  destruct (Z_lt_le_dec rv 0) as [NEG | POS]; [destruct (Z_lt_le_dec rv (-3)) as [LOW | HIGH] |].
  - 

    rewrite <- (z2bv_wrapL rv).
    zstep. decide_lts false.
    zstep. zstep. brF_f B1. clear B1.
    zstep. brF_t B2. clear B2.
    zstep. if_true.
    zstep. zstep. zstep. if_true.
    unfold id in ESV. subst SV.
    apply evtF_done. unfold gdc_at_msAU, shadow_of. do 2 eexists. reflexivity.
  -  
    assert (E : rv = -1) by lia. subst rv.
    zstep. if_true.
    zstep. if_false.
    zstep. zstep. if_false.
    zstep. if_true.
    zstep. zstep. zstep. if_true.
    unfold id in ESV. subst SV.
    apply evtF_done. unfold gdc_at_msAU, shadow_of. do 2 eexists. reflexivity.
  -  
    zstep. decide_lts true.
    zstep. brF_f B1. clear B1.
    zstep. zstep. brF_f B2. clear B2.
    zstep. if_true.
    zstep. zstep. zstep. if_true.
    unfold id in ESV. subst SV.
    apply evtF_done. unfold gdc_at_msAU, shadow_of. do 2 eexists. reflexivity.
Qed.



Lemma gz_decomp_res_more_any_walkAU :
  forall (s3 ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p had rv ao : Z) (RNG : footprint) (SP : Z),
    - 2 ^ 31 <= rv < 2 ^ 31 -> rv <> 2 -> rv <> -2 -> rv <> -4 -> rv <> -3 -> rv <> 1 ->
    0 < ao < 2 ^ 31 -> nrl_fpA RNG 160 SP ->
    evtF psegsAUS RNG
      (fun ms' => exists a1' : word,
         ms' = gdc_at_msAU (AddrAUS.f_gz_decomp + 192) p had (Z_to_bv 64 1) (Z_to_bv 64 rv) ra gp tp t0 t1 t2
                          (Z_to_bv 64 ao) a1' a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP)
      (gdc_at_msAU (AddrAUS.f_gz_decomp + 292) p had s3 (Z_to_bv 64 rv) ra gp tp t0 t1 t2 (Z_to_bv 64 ao) a1 a2 a3
                  a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s3 ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p had rv ao RNG SP
         RR N2 Nm2 Nm4 Nm3 N1 AO (RIMG & RSTK).
  unfold gdc_at_msAU.
  destruct (Z_lt_le_dec rv 0) as [NEG | POS]; [destruct (Z_lt_le_dec rv (-3)) as [LOW | HIGH] |].
  - 

    rewrite <- (z2bv_wrapL rv).
    zstep. decide_lts false.
    zstep. zstep. brF_f B1. clear B1.
    zstep. brF_t B2. clear B2.
    zstep. brF_f BZ. clear BZ.
    zstep. zstep. brF_t B3. clear B3.
    apply evtF_done. eexists. reflexivity.
  -  
    assert (E : rv = -1) by lia. subst rv.
    zstep. if_true.
    zstep. if_false.
    zstep. zstep. if_false.
    zstep. brF_f BZ. clear BZ.
    zstep. zstep. if_true.
    apply evtF_done. eexists. reflexivity.
  -  
    zstep. decide_lts true.
    zstep. brF_f B1. clear B1.
    zstep. zstep. brF_f B2. clear B2.
    zstep. brF_f BZ. clear BZ.
    zstep. zstep. brF_t B3. clear B3.
    apply evtF_done. eexists. reflexivity.
Qed.
