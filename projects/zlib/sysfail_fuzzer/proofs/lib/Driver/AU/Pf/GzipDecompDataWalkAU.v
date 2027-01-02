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

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzDecompWalkPfAU.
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

Definition gdc_data_preAU (p hw : Z) (m : mem) (RNG : footprint) (SP lo : Z) (fr : list cell) : Prop :=
  -2 ^ 31 <= hw < 2 ^ 31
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
  zstep. zstep. assert (other : Z.land hw (Z.ones 64) <> 1)
      by (rewrite Z.land_ones by lia; Z.div_mod_to_equations; lia).
    change (Z.land hw 18446744073709551615 <> 1) in other. brF_t BH. clear BH.
   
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
  zstep. zstep. assert (other : Z.land hw (Z.ones 64) <> 1)
      by (rewrite Z.land_ones by lia; Z.div_mod_to_equations; lia).
    change (Z.land hw 18446744073709551615 <> 1) in other. brF_t BH. clear BH.
   
  zstep. zstep. zstep. vsh p 184 SV ESV. shz_rd SZ 23.
  zstep. zstep. if_false.
  zstep. zstep. if_false.
  zstep. zstep. zstep. zstep. zstep. zstep.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold gdc_at_msAU, shadow_of. reflexivity.
Qed.
