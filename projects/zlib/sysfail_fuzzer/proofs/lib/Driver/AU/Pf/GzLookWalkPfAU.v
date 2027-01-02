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

 
Local Lemma zx32_smallL : forall e, 0 <= e < 2 ^ 32 -> zx32 (Z_to_bv 64 e) = Z_to_bv 64 e.
Proof.
  intros e He. unfold zx32. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2 ^ 64).
  rewrite (Z.mod_small e (2 ^ 64)) by lia. rewrite Z.mod_small by lia. reflexivity.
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



Definition glk_msAU (pc p : Z) (s2 s3 s4 s5 s7 s8 s9 s10 s11 : word)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (SP : Z) : machine_state :=
  MS (mkR ra (Z_to_bv 64 (SP + -112)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 (p + 136))
          a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 (Z_to_bv 64 SHB) s7 s8 s9 s10 s11 t3 t4 t5 t6)
     F (Z_to_bv 64 pc) fc None m (seg_rom psegsAUS).

 
Definition glk_msAUr (pc p : Z) (s2 s3 s4 s5 s8 s9 s10 s11 s7 : word)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (SP : Z) : machine_state :=
  glk_msAU pc p s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP.

 
Definition glk_savedAU (j : list byte) (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  [CB 8 j; C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].



Definition glk_midAU (m : mem) (RNG : footprint) (SP lo : Z) (fr : list cell) : Prop :=
  rw_cells psegsAUS m (SP + -112) fr /\ stk psegsAUS m lo (SP + -112) /\ mem_inv psegsAUS m
  /\ nrl_geoA 112 SP lo /\ nrl_fpA RNG 112 SP.



Definition glk_st_preAU (p : Z) (m : mem) (RNG : footprint) (SP lo : Z) (fr : list cell) : Prop :=
  gz_blkA m p /\ glk_midAU m RNG SP lo fr /\ (p + 248 <= SP - 112 \/ SP <= p) /\ gz_fpA RNG p.

 
Definition glk_st_postAU (m m' : mem) (SP lo : Z) (fr : list cell) : Prop :=
  rw_cells psegsAUS m' (SP + -112) fr /\ mem_inv psegsAUS m' /\ stk psegsAUS m' lo (SP + -112) /\ wmono psegsAUS m m'.



Definition glk_entry_preAU (a0 sp : word) (p sz : Z) (m : mem) (RNG : footprint) (lo : Z) : Prop :=
  bv_unsigned a0 = p /\ 0 <= sz < 2 ^ 31
  /\ rw_cells psegsAUS m (p + 40) [C4 (Z_to_bv 64 sz)]
  /\ gz_blkA m p /\ mem_inv psegsAUS m /\ stk psegsAUS m lo (bv_unsigned sp)
  /\ nrl_geoA 112 (bv_unsigned sp) lo /\ nrl_fpA RNG 112 (bv_unsigned sp)
  /\ (p + 248 <= bv_unsigned sp - 112 \/ bv_unsigned sp <= p)
  /\ shbase_ok psegsAUS m /\ gz_fpA RNG p.

 
Local Ltac gl_sv p AL SZ RV FPS :=
  assert (P24 : 0 <= p /\ p + 248 <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RV; lia);
  pose proof (nshz_248 p ltac:(lia) AL) as N31;
  unfold shz0 in SZ; rewrite N31 in SZ; unfold shadow_of in SZ;
  rewrite N31 in FPS; unfold shadow_of in FPS; change (Z.of_nat 31) with 31 in FPS;
  assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity);
  assert (SV0 : 0 <= Z.shiftr p 3 + SHB)
    by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia);
  try unfold glk_msAUr; unfold glk_msAU, shadow_of;
  set (SV := Z.shiftr p 3 + SHB) in *; assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity; clearbody SV.



Local Ltac gl_fr p SP AL SZ RV FPS FR SPL :=
  assert (SV1 : Z.shiftr p 3 + SHB + 31 <= SP - 112)
    by (unfold amem_rng, SHB, HIGHMEM_LO in *; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia);
  assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB)
    by (unfold amem_rng, SHB, HIGHMEM_LO in *; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia);
  unfold glk_savedAU in FR;
  unfold HIGHMEM_LO in SPL;
  gl_sv p AL SZ RV FPS.



Lemma gz_look_malloc1_ret_walkAU :
  forall (s2 s3 s4 s8 s9 s10 s7 ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (old : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p want i : Z) (RNG : footprint) (SP lo : Z)
         (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word) (j' : list byte),
    glk_st_preAU p m RNG SP lo (glk_savedAU j' s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    rw_cells psegsAUS m (p + 48) [C8 old] -> rw_cells psegsAUS m (p + 44) [C4 (Z_to_bv 64 want)] ->
    0 <= want < 2 ^ 31 ->
    evtF psegsAUS RNG
      (fun ms' => exists (a1' : word) (m' : mem),
         ms' = glk_msAUr AddrAUS.f_tramp_malloc p s2 (Z_to_bv 64 (p + 48)) s4 (Z_to_bv 64 (p + 44)) s8
                       (Z_to_bv 64 (shadow_of p + 6)) s10 (Z_to_bv 64 (shadow_of p + 5)) s7
                       (Z_to_bv 64 (AddrAUS.f_gz_look + 468)) gp tp t0 t1 t2 (Z_to_bv 64 (2 * want)) a1' a2 a3
                       a4 a5 a6 a7 t3 t4 t5 t6 F fc m' SP
         /\ rw_cells psegsAUS m' (p + 48) [C8 (Z_to_bv 64 i)]
         /\ munch [(p + 48, p + 56)] m m'
         /\ glk_st_postAU m m' SP lo (glk_savedAU j' s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra'))
      (glk_msAUr (AddrAUS.f_gz_look + 420) p s2 s3 s4 (Z_to_bv 64 (p + 44)) s8 s9 s10
               (Z_to_bv 64 (shadow_of p + 5)) s7 ra gp tp t0 t1 t2 (Z_to_bv 64 i) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
               F fc m SP).
Proof.
  intros s2 s3 s4 s8 s9 s10 s7 ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 old F fc m p want i RNG SP lo
         ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' j'
         ((AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & (FPB & FPS)) CI CW WR.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  pose proof (munch_refl [(p + 48, p + 56)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  gl_fr p SP AL SZ RV FPS FR SPL.
   
  zstep. zstep. zstep. vsh p 48 SV ESV. shz_rd SZ 6.
  zstep. zstep. if_false.
  zstep.
   
  shz_rd SZ 5.
  zstep. zstep. if_false.
  zstep. rewrite (sx32_small want) by lia.
  zstep. zstep.
  match goal with
  | |- context [Z.shiftr (Z.land (Z.shiftl want 33) ?k) 32] =>
      replace (Z.shiftr (Z.land (Z.shiftl want 33) k) 32) with (2 * want)
        by (change k with (Z.ones 64); rewrite Z.land_ones by lia; rewrite Z.shiftl_mul_pow2 by lia;
            rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 33) with 8589934592;
            change (2 ^ 64) with 18446744073709551616; change (2 ^ 32) with 4294967296;
            Z.div_mod_to_equations; lia)
  end.
  zstep.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold glk_msAU, glk_st_postAU, glk_savedAU, shadow_of.
  do 2 eexists. split; [reflexivity|].
  split; [exact CI|]. split; [exact MU|]. split; [exact FR|]. split; [exact MI|]. split; [exact ST| exact WM].
Qed.



Lemma gz_look_malloc2_ret_null_walkAU :
  forall (s2 s4 s10 s7 ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (old : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p i o : Z) (RNG : footprint) (SP lo : Z)
         (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word) (j' : list byte),
    glk_st_preAU p m RNG SP lo (glk_savedAU j' s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    rw_cells psegsAUS m (p + 56) [C8 old] -> rw_cells psegsAUS m (p + 48) [C8 (Z_to_bv 64 i)] ->
    0 <= i < 2 ^ 64 -> 0 <= o < 2 ^ 64 -> i = 0 \/ o = 0 ->
    evtF psegsAUS RNG
      (fun ms' => exists (m' : mem),
         ms' = glk_msAUr AddrAUS.f___interceptor_trampoline_free p s2 (Z_to_bv 64 (p + 48)) (Z_to_bv 64 (p + 56))
                       (Z_to_bv 64 (p + 44)) (Z_to_bv 64 (shadow_of p + 5)) (Z_to_bv 64 (shadow_of p + 6))
                       (Z_to_bv 64 (shadow_of p + 7)) (Z_to_bv 64 (shadow_of p + 5)) s7
                       (Z_to_bv 64 (AddrAUS.f_gz_look + 740)) gp tp t0 t1 t2 (Z_to_bv 64 o) (Z_to_bv 64 i)
                       a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m' SP
         /\ rw_cells psegsAUS m' (p + 56) [C8 (Z_to_bv 64 o)]
         /\ munch [(p + 56, p + 64)] m m'
         /\ glk_st_postAU m m' SP lo (glk_savedAU j' s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra'))
      (glk_msAUr (AddrAUS.f_gz_look + 468) p s2 (Z_to_bv 64 (p + 48)) s4 (Z_to_bv 64 (p + 44))
               (Z_to_bv 64 (shadow_of p + 5)) (Z_to_bv 64 (shadow_of p + 6)) s10 (Z_to_bv 64 (shadow_of p + 5)) s7
               ra gp tp t0 t1 t2 (Z_to_bv 64 o) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s2 s4 s10 s7 ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 old F fc m p i o RNG SP lo
         ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' j'
         ((AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & (FPB & FPS)) CO CI IR OR NUL.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  pose proof (munch_refl [(p + 56, p + 64)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  gl_fr p SP AL SZ RV FPS FR SPL.
   
  zstep. zstep. zstep. vsh p 56 SV ESV. shz_rd SZ 7.
  zstep. zstep. if_false.
  zstep.
   
  shz_rd SZ 6.
  zstep. zstep. if_false.
  zstep.
  destruct (Z.eq_dec i 0) as [I0 | IN].
  -  
    subst i.
    zstep. if_true.
    zstep.
    unfold id in ESV. subst SV.
    apply evtF_done. unfold glk_msAU, glk_st_postAU, glk_savedAU, shadow_of.
    eexists. split; [reflexivity|].
    split; [exact CO|]. split; [exact MU|]. split; [exact FR|]. split; [exact MI|]. split; [exact ST| exact WM].
  -  
    assert (O0 : o = 0) by lia. subst o.
    zstep. brF_f B1. clear B1.
    zstep. if_true.
    zstep.
    unfold id in ESV. subst SV.
    apply evtF_done. unfold glk_msAU, glk_st_postAU, glk_savedAU, shadow_of.
    eexists. split; [reflexivity|].
    split; [exact CO|]. split; [exact MU|]. split; [exact FR|]. split; [exact MI|]. split; [exact ST| exact WM].
Qed.

 
Local Lemma z2bv_wrapL : forall x, Z_to_bv 64 (x + 2 ^ 64) = Z_to_bv 64 x.
Proof.
  intros x. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2 ^ 64).
  rewrite <- Z.add_mod_idemp_r by lia. rewrite Z.mod_same by lia. rewrite Z.add_0_r. reflexivity.
Qed.

 
Lemma gz_look_init_ret_ok_walkAU :
  forall (s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (RNG : footprint) (SP : Z),
    nrl_fpA RNG 112 SP ->
    evtF psegsAUS RNG
      (fun ms' => ms' = glk_msAU (AddrAUS.f_gz_look + 112) p s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2
                          (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP)
      (glk_msAU (AddrAUS.f_gz_look + 676) p s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 (Z_to_bv 64 0) a1 a2
               a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p RNG SP
         (RIMG & RSTK).
  unfold glk_msAU.
  zstep. if_true.
  apply evtF_done. reflexivity.
Qed.



Definition glk_rd_preAU (p : Z) (m : mem) (RNG : footprint) (SP : Z) : Prop :=
  gz_blkA m p /\ nrl_fpA RNG 112 SP /\ gz_fpA RNG p.



Lemma gz_look_init_ret_fail_walkAU :
  forall (s2 s3 s4 s5 s8 s9 s10 s11 s7 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (ow : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p rc : Z) (RNG : footprint) (SP : Z),
    glk_rd_preAU p m RNG SP -> rw_cells psegsAUS m (p + 56) [C8 ow] -> rc <> 0 -> - 2 ^ 31 <= rc < 2 ^ 31 ->
    evtF psegsAUS RNG
      (fun ms' => ms' = glk_msAUr AddrAUS.f___interceptor_trampoline_free p s2 s3 (Z_to_bv 64 (p + 56)) s5 s8 s9
                          (Z_to_bv 64 (shadow_of p + 7)) s11 s7 (Z_to_bv 64 (AddrAUS.f_gz_look + 696))
                          gp tp t0 t1 t2 ow a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP)
      (glk_msAUr (AddrAUS.f_gz_look + 676) p s2 s3 (Z_to_bv 64 (p + 56)) s5 s8 s9 (Z_to_bv 64 (shadow_of p + 7))
               s11 s7 ra gp tp t0 t1 t2 (Z_to_bv 64 rc) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s2 s3 s4 s5 s8 s9 s10 s11 s7 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 ow F fc m p rc RNG SP
         ((AL & SZ & RV) & (RIMG & RSTK) & (FPB & FPS)) CO RN RR.
  gl_sv p AL SZ RV FPS.
  shz_rd SZ 7.
  destruct (Z_lt_le_dec rc 0) as [NEG | POS].
  -  
    rewrite <- (z2bv_wrapL rc). assert (VW : 0 <= rc + 2 ^ 64 < 2 ^ 64) by lia.
    zstep. brF_f BN. clear BN.
    zstep. zstep. if_false.
    zstep. zstep.
    unfold id in ESV. subst SV.
    apply evtF_done. unfold glk_msAU, shadow_of. reflexivity.
  - zstep. brF_f BN. clear BN.
    zstep. zstep. if_false.
    zstep. zstep.
    unfold id in ESV. subst SV.
    apply evtF_done. unfold glk_msAU, shadow_of. reflexivity.
Qed.



Lemma gz_look_free_out_ret_walkAU :
  forall (s2 s3 s4 s5 s8 s9 s10 s11 s7 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (iw : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (RNG : footprint) (SP : Z),
    glk_rd_preAU p m RNG SP -> rw_cells psegsAUS m (p + 48) [C8 iw] ->
    evtF psegsAUS RNG
      (fun ms' => ms' = glk_msAUr AddrAUS.f___interceptor_trampoline_free p s2 (Z_to_bv 64 (p + 48)) s4 s5 s8
                          (Z_to_bv 64 (shadow_of p + 6)) s10 s11 s7 (Z_to_bv 64 (AddrAUS.f_gz_look + 712))
                          gp tp t0 t1 t2 iw a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP)
      (glk_msAUr (AddrAUS.f_gz_look + 696) p s2 (Z_to_bv 64 (p + 48)) s4 s5 s8 (Z_to_bv 64 (shadow_of p + 6))
               s10 s11 s7 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s2 s3 s4 s5 s8 s9 s10 s11 s7 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 iw F fc m p RNG SP
         ((AL & SZ & RV) & (RIMG & RSTK) & (FPB & FPS)) CI.
  gl_sv p AL SZ RV FPS.
  shz_rd SZ 6.
  zstep. zstep. if_false.
  zstep. zstep.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold glk_msAU, shadow_of. reflexivity.
Qed.



Lemma gz_look_free_in_ret_walkAU :
  forall (s2 s3 s4 s5 s8 s9 s10 s11 s7 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p sz : Z) (RNG : footprint) (SP lo : Z)
         (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word) (j' : list byte),
    glk_st_preAU p m RNG SP lo (glk_savedAU j' s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    rw_cells psegsAUS m (p + 40) [C4 (Z_to_bv 64 sz)] ->
    evtF psegsAUS RNG
      (fun ms' => exists (m' : mem),
         ms' = glk_msAUr AddrAUS.f_gz_error p s2 s3 s4 s5 (Z_to_bv 64 (shadow_of p + 5)) s9 s10 s11 s7
                       (Z_to_bv 64 (AddrAUS.f_gz_look + 776)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 (-4))
                       (Z_to_bv 64 AddrAUS.d_gzread____str__5) a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m' SP
         /\ rw_cells psegsAUS m' (p + 40) [C4 (Z_to_bv 64 0)]
         /\ munch [(p + 40, p + 44)] m m'
         /\ glk_st_postAU m m' SP lo (glk_savedAU j' s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra'))
      (glk_msAUr (AddrAUS.f_gz_look + 712) p s2 s3 s4 s5 (Z_to_bv 64 (shadow_of p + 5)) s9 s10 s11 s7 ra gp tp
               t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s2 s3 s4 s5 s8 s9 s10 s11 s7 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p sz RNG SP lo
         ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' j'
         ((AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & (FPB & FPS)) CS.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  pose proof (munch_refl [(p + 40, p + 44)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  gl_fr p SP AL SZ RV FPS FR SPL.
   
  shz_rd SZ 5.
  zstep. zstep. if_false.
  zstep.
  zstep. zstep. zstep.
  zstep. zstep. zstep.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold glk_msAU, glk_st_postAU, glk_savedAU, shadow_of.
  eexists. split; [reflexivity|].
  split; [exact CS|]. split; [exact MU|]. split; [exact FR|]. split; [exact MI|]. split; [exact ST| exact WM].
Qed.



Lemma gz_look_free_null_ret_walkAU :
  forall (s2 s3 s4 s5 s8 s9 s10 s11 s7 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (iw : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (RNG : footprint) (SP : Z),
    glk_rd_preAU p m RNG SP -> rw_cells psegsAUS m (p + 48) [C8 iw] ->
    evtF psegsAUS RNG
      (fun ms' => ms' = glk_msAUr AddrAUS.f___interceptor_trampoline_free p s2 s3 s4 s5 s8
                          (Z_to_bv 64 (shadow_of p + 6)) s10 s11 s7 (Z_to_bv 64 (AddrAUS.f_gz_look + 756))
                          gp tp t0 t1 t2 iw a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP)
      (glk_msAUr (AddrAUS.f_gz_look + 740) p s2 s3 s4 s5 s8 (Z_to_bv 64 (shadow_of p + 6))
               s10 s11 s7 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s2 s3 s4 s5 s8 s9 s10 s11 s7 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 iw F fc m p RNG SP
         ((AL & SZ & RV) & (RIMG & RSTK) & (FPB & FPS)) CI.
  gl_sv p AL SZ RV FPS.
  shz_rd SZ 6.
  zstep. zstep. if_false.
  zstep. zstep.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold glk_msAU, shadow_of. reflexivity.
Qed.



Lemma gz_look_free_null2_ret_walkAU :
  forall (s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (RNG : footprint) (SP : Z),
    nrl_fpA RNG 112 SP ->
    evtF psegsAUS RNG
      (fun ms' => ms' = glk_msAU AddrAUS.f_gz_error p s2 s3 s4 s5 s7 s8 s9 s10 s11
                          (Z_to_bv 64 (AddrAUS.f_gz_look + 776)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 (-4))
                          (Z_to_bv 64 AddrAUS.d_gzread____str__5) a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP)
      (glk_msAU (AddrAUS.f_gz_look + 756) p s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5
               a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p RNG SP
         (RIMG & RSTK).
  unfold glk_msAU.
  zstep. zstep. zstep. zstep. zstep.
  apply evtF_done. reflexivity.
Qed.

 
Lemma gz_look_gzerr_ret_walkAU :
  forall (s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (RNG : footprint) (SP : Z),
    nrl_fpA RNG 112 SP ->
    evtF psegsAUS RNG
      (fun ms' => ms' = glk_msAU (AddrAUS.f_gz_look + 780) p s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2
                          (Z_to_bv 64 (-1)) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP)
      (glk_msAU (AddrAUS.f_gz_look + 776) p s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5
               a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p RNG SP
         (RIMG & RSTK).
  unfold glk_msAU.
  zstep.
  apply evtF_done. reflexivity.
Qed.



Lemma gz_look_main_avail_walkAU :
  forall (s2 s3 s4 s5 s8 s9 s10 s11 s7 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p d jk : Z) (RNG : footprint) (SP : Z),
    glk_rd_preAU p m RNG SP ->
    rw_cells psegsAUS m (p + 64) [C4 (Z_to_bv 64 d)] -> rw_cells psegsAUS m (p + 68) [C4 (Z_to_bv 64 jk)] ->
    - 2 ^ 31 <= d < 2 ^ 31 -> d <> -1 -> - 2 ^ 31 <= jk < 2 ^ 31 -> jk <> 0 ->
    evtF psegsAUS RNG
      (fun ms' => ms' = glk_msAUr AddrAUS.f_gz_avail p (Z_to_bv 64 (p + 64)) (Z_to_bv 64 (p + 68)) s4
                          (Z_to_bv 64 (shadow_of p + 8)) (Z_to_bv 64 (shadow_of p + 8)) s9 s10 s11 s7
                          (Z_to_bv 64 (AddrAUS.f_gz_look + 180)) gp tp t0 t1 t2 (Z_to_bv 64 p)
                          (Z_to_bv 64 (-1)) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP)
      (glk_msAUr (AddrAUS.f_gz_look + 112) p s2 s3 s4 s5 s8 s9 s10 s11 s7 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5
               a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s2 s3 s4 s5 s8 s9 s10 s11 s7 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p d jk RNG SP
         ((AL & SZ & RV) & (RIMG & RSTK) & (FPB & FPS)) CD CJ DR DN1 JR JN0.
  gl_sv p AL SZ RV FPS.
  

  zstep. zstep. zstep. vsh p 64 SV ESV. shz_rd SZ 8.
  zstep. zstep. if_false.
  zstep. rewrite (sx32_small d) by lia.
  destruct (Z_lt_le_dec d 0) as [DNG | DPS].
  1: rewrite <- (z2bv_wrapL d).
  1: assert (DW : 0 <= d + 2 ^ 64 < 2 ^ 64) by lia.
  all: zstep.
  all: zstep.
  all: zstep.
  all: brF_f BD.
  all: clear BD.
   
  all: zstep.
  all: zstep.
  all: vsh p 68 SV ESV.
  all: zstep.
  all: zstep.
  all: if_false.
  all: zstep.
  all: rewrite (sx32_small jk) by lia.
  all: destruct (Z_lt_le_dec jk 0) as [JNG | JPS].
  1, 3: rewrite <- (z2bv_wrapL jk).
  1-2: assert (JW : 0 <= jk + 2 ^ 64 < 2 ^ 64) by lia.
  all: zstep.
  all: brF_f BJ.
  all: zstep.
  all: zstep.
  all: unfold id in ESV.
  all: subst SV.
  all: apply evtF_done.
  all: unfold glk_msAU, shadow_of.
  all: reflexivity.
Qed.



Lemma gz_look_main_reset_junk_walkAU :
  forall (s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p jk : Z) (RNG : footprint) (SP : Z),
    glk_rd_preAU p m RNG SP ->
    rw_cells psegsAUS m (p + 64) [C4 (Z_to_bv 64 (-1))] -> rw_cells psegsAUS m (p + 68) [C4 (Z_to_bv 64 jk)] ->
    - 2 ^ 31 <= jk < 2 ^ 31 -> jk <> 0 ->
    evtF psegsAUS RNG
      (fun ms' => ms' = glk_msAU AddrAUS.f_inflateReset p (Z_to_bv 64 (p + 64)) (Z_to_bv 64 (p + 68)) s4
                          (Z_to_bv 64 (shadow_of p + 8)) (Z_to_bv 64 (shadow_of p + 8)) s8 s9 s10 s11
                          (Z_to_bv 64 (AddrAUS.f_gz_look + 324)) gp tp t0 t1 t2 (Z_to_bv 64 (p + 136))
                          (Z_to_bv 64 (-1)) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP)
      (glk_msAU (AddrAUS.f_gz_look + 112) p s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5
               a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p jk RNG SP
         ((AL & SZ & RV) & (RIMG & RSTK) & (FPB & FPS)) CD CJ JR JN0.
  gl_sv p AL SZ RV FPS.
   
  zstep. zstep. zstep. vsh p 64 SV ESV. shz_rd SZ 8.
  zstep. zstep. if_false.
  zstep. rewrite (sx32_small (-1)) by lia.
  zstep. zstep.
  zstep. if_true.
   
  zstep. zstep. vsh p 68 SV ESV.
  zstep. zstep. if_false.
  zstep. rewrite (sx32_small jk) by lia.
  destruct (Z_lt_le_dec jk 0) as [JNG | JPS].
  1: rewrite <- (z2bv_wrapL jk).
  1: assert (JW : 0 <= jk + 2 ^ 64 < 2 ^ 64) by lia.
  all: zstep.
  all: brF_t BJ.
  all: zstep.
  all: zstep.
  all: unfold id in ESV.
  all: subst SV.
  all: apply evtF_done.
  all: unfold glk_msAU, shadow_of.
  all: reflexivity.
Qed.



Lemma gz_look_main_reset_pend_walkAU :
  forall (s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p d ain : Z) (RNG : footprint) (SP : Z),
    glk_rd_preAU p m RNG SP ->
    rw_cells psegsAUS m (p + 64) [C4 (Z_to_bv 64 d)] -> rw_cells psegsAUS m (p + 68) [C4 (Z_to_bv 64 0)] ->
    rw_cells psegsAUS m (p + 144) [C4 (Z_to_bv 64 ain)] ->
    - 2 ^ 31 <= d < 2 ^ 31 -> 0 < ain < 2 ^ 31 ->
    evtF psegsAUS RNG
      (fun ms' => ms' = glk_msAU AddrAUS.f_inflateReset p (Z_to_bv 64 (p + 64)) (Z_to_bv 64 (p + 68))
                          (Z_to_bv 64 (p + 144)) (Z_to_bv 64 (shadow_of p + 8)) (Z_to_bv 64 (shadow_of p + 8))
                          (Z_to_bv 64 (shadow_of p + 18)) s9 s10 s11
                          (Z_to_bv 64 (AddrAUS.f_gz_look + 324)) gp tp t0 t1 t2 (Z_to_bv 64 (p + 136))
                          (Z_to_bv 64 (-1)) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP)
      (glk_msAU (AddrAUS.f_gz_look + 112) p s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5
               a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p d ain RNG SP
         ((AL & SZ & RV) & (RIMG & RSTK) & (FPB & FPS)) CD CJ CA DC AR.
  gl_sv p AL SZ RV FPS.
  zstep. zstep. zstep. vsh p 64 SV ESV. shz_rd SZ 8.
  zstep. zstep. if_false.
  zstep. rewrite (sx32_small d) by lia.
  destruct (Z.eq_dec d (-1)) as [E | DN1]; [subst d |].
  -  
    zstep. zstep.
    zstep. if_true.
    zstep. zstep. vsh p 68 SV ESV.
    zstep. zstep. if_false.
    zstep. rewrite (sx32_small 0) by lia.
    zstep. if_false.
    zstep. zstep. zstep. vsh p 144 SV ESV. shz_rd SZ 18.
    zstep. zstep. if_false.
    zstep. rewrite (sx32_small ain) by lia.
    zstep. brF_f BA. clear BA.
    zstep. zstep.
    unfold id in ESV. subst SV.
    apply evtF_done. unfold glk_msAU, shadow_of. reflexivity.
  - 

    destruct (Z_lt_le_dec d 0) as [DNG | DPS].
    1: rewrite <- (z2bv_wrapL d).
    1: assert (DW : 0 <= d + 2 ^ 64 < 2 ^ 64) by lia.
    all: zstep.
    all: zstep.
    all: zstep.
    all: brF_f BD.
    all: clear BD.
    all: zstep.
    all: zstep.
    all: vsh p 68 SV ESV.
    all: zstep.
    all: zstep.
    all: if_false.
    all: zstep.
    all: rewrite (sx32_small 0) by lia.
    all: zstep.
    all: if_true.
    all: zstep.
    all: zstep.
    all: vsh p 68 SV ESV.
    all: zstep.
    all: zstep.
    all: if_false.
    all: zstep.
    all: rewrite (sx32_small 0) by lia.
    all: zstep.
    all: if_false.
    all: zstep.
    all: zstep.
    all: zstep.
    all: vsh p 144 SV ESV.
    all: shz_rd SZ 18.
    all: zstep.
    all: zstep.
    all: if_false.
    all: zstep.
    all: rewrite (sx32_small ain) by lia.
    all: zstep.
    all: brF_f BA.
    all: clear BA.
    all: zstep.
    all: zstep.
    all: unfold id in ESV.
    all: subst SV.
    all: apply evtF_done.
    all: unfold glk_msAU, shadow_of.
    all: reflexivity.
Qed.



Lemma gz_look_main_avail2_walkAU :
  forall (s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p d : Z) (RNG : footprint) (SP : Z),
    glk_rd_preAU p m RNG SP ->
    rw_cells psegsAUS m (p + 64) [C4 (Z_to_bv 64 d)] -> rw_cells psegsAUS m (p + 68) [C4 (Z_to_bv 64 0)] ->
    rw_cells psegsAUS m (p + 144) [C4 (Z_to_bv 64 0)] ->
    - 2 ^ 31 <= d < 2 ^ 31 ->
    evtF psegsAUS RNG
      (fun ms' => ms' = glk_msAU AddrAUS.f_gz_avail p (Z_to_bv 64 (p + 64)) (Z_to_bv 64 (p + 68))
                          (Z_to_bv 64 (p + 144)) (Z_to_bv 64 (shadow_of p + 8)) (Z_to_bv 64 (shadow_of p + 8))
                          (Z_to_bv 64 (shadow_of p + 18)) s9 s10 s11
                          (Z_to_bv 64 (AddrAUS.f_gz_look + 848)) gp tp t0 t1 t2 (Z_to_bv 64 p)
                          (Z_to_bv 64 (-1)) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP)
      (glk_msAU (AddrAUS.f_gz_look + 112) p s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5
               a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p d RNG SP
         ((AL & SZ & RV) & (RIMG & RSTK) & (FPB & FPS)) CD CJ CA DC.
  gl_sv p AL SZ RV FPS.
  zstep. zstep. zstep. vsh p 64 SV ESV. shz_rd SZ 8.
  zstep. zstep. if_false.
  zstep. rewrite (sx32_small d) by lia.
  destruct (Z.eq_dec d (-1)) as [E | DN1]; [subst d |].
  - zstep. zstep.
    zstep. if_true.
    zstep. zstep. vsh p 68 SV ESV.
    zstep. zstep. if_false.
    zstep. rewrite (sx32_small 0) by lia.
    zstep. if_false.
    zstep. zstep. zstep. vsh p 144 SV ESV. shz_rd SZ 18.
    zstep. zstep. if_false.
    zstep. rewrite (sx32_small 0) by lia.
    zstep. if_true.
    zstep. zstep.
    unfold id in ESV. subst SV.
    apply evtF_done. unfold glk_msAU, shadow_of. reflexivity.
  - destruct (Z_lt_le_dec d 0) as [DNG | DPS].
    1: rewrite <- (z2bv_wrapL d).
    1: assert (DW : 0 <= d + 2 ^ 64 < 2 ^ 64) by lia.
    all: zstep.
    all: zstep.
    all: zstep.
    all: brF_f BD.
    all: clear BD.
    all: zstep.
    all: zstep.
    all: vsh p 68 SV ESV.
    all: zstep.
    all: zstep.
    all: if_false.
    all: zstep.
    all: rewrite (sx32_small 0) by lia.
    all: zstep.
    all: if_true.
    all: zstep.
    all: zstep.
    all: vsh p 68 SV ESV.
    all: zstep.
    all: zstep.
    all: if_false.
    all: zstep.
    all: rewrite (sx32_small 0) by lia.
    all: zstep.
    all: if_false.
    all: zstep.
    all: zstep.
    all: zstep.
    all: vsh p 144 SV ESV.
    all: shz_rd SZ 18.
    all: zstep.
    all: zstep.
    all: if_false.
    all: zstep.
    all: rewrite (sx32_small 0) by lia.
    all: zstep.
    all: if_true.
    all: zstep.
    all: zstep.
    all: unfold id in ESV.
    all: subst SV.
    all: apply evtF_done.
    all: unfold glk_msAU, shadow_of.
    all: reflexivity.
Qed.

 
Lemma gz_look_avail_ret_fail_walkAU :
  forall (off : Z) (s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (RNG : footprint) (SP : Z),
    off = 180 \/ off = 848 -> nrl_fpA RNG 112 SP ->
    evtF psegsAUS RNG
      (fun ms' => ms' = glk_msAU (AddrAUS.f_gz_look + 780) p s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2
                          (Z_to_bv 64 (-1)) (Z_to_bv 64 (-1)) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP)
      (glk_msAU (AddrAUS.f_gz_look + off) p s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 (Z_to_bv 64 (-1)) a1 a2 a3
               a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros off s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p RNG SP
         OFF (RIMG & RSTK).
  unfold glk_msAU.
  destruct OFF as [E | E]; subst off.
  - zstep. zstep. zstep. if_true.
    apply evtF_done. reflexivity.
  - zstep. zstep. zstep. if_true.
    apply evtF_done. reflexivity.
Qed.



Lemma gz_look_avail_ret_none_walkAU :
  forall (s2 s3 s4 s5 s8 s9 s10 s11 s7 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (RNG : footprint) (SP : Z),
    glk_rd_preAU p m RNG SP -> rw_cells psegsAUS m (p + 144) [C4 (Z_to_bv 64 0)] ->
    evtF psegsAUS RNG
      (fun ms' => ms' = glk_msAUr (AddrAUS.f_gz_look + 780) p s2 s3 (Z_to_bv 64 (p + 144)) s5 s8
                          (Z_to_bv 64 (shadow_of p + 18)) s10 s11 s7 ra gp tp t0 t1 t2
                          (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP)
      (glk_msAUr (AddrAUS.f_gz_look + 180) p s2 s3 s4 s5 s8 s9 s10 s11 s7 ra gp tp t0 t1 t2 (Z_to_bv 64 0) a1 a2
               a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s2 s3 s4 s5 s8 s9 s10 s11 s7 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p RNG SP
         ((AL & SZ & RV) & (RIMG & RSTK) & (FPB & FPS)) CA.
  gl_sv p AL SZ RV FPS.
   
  zstep. zstep. zstep. if_false.
  zstep. zstep. zstep. vsh p 144 SV ESV. shz_rd SZ 18.
  zstep. zstep. if_false.
  zstep. rewrite (zx32_smallL 0) by lia.
  zstep. if_true.
  zstep. zstep.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold glk_msAU, shadow_of. reflexivity.
Qed.



Lemma gz_look_avail_ret_short_walkAU :
  forall (s2 s3 s4 s5 s8 s9 s10 s11 s7 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p ain ag : Z) (RNG : footprint) (SP : Z),
    glk_rd_preAU p m RNG SP ->
    rw_cells psegsAUS m (p + 144) [C4 (Z_to_bv 64 ain)] -> rw_cells psegsAUS m (p + 76) [C4 (Z_to_bv 64 ag)] ->
    0 < ain <= 3 -> 0 < ag < 2 ^ 31 ->
    evtF psegsAUS RNG
      (fun ms' => ms' = glk_msAUr (AddrAUS.f_gz_look + 780) p s2 s3 (Z_to_bv 64 (p + 144)) s5 s8
                          (Z_to_bv 64 (shadow_of p + 18)) s10 s11 s7 ra gp tp t0 t1 t2
                          (Z_to_bv 64 0) (Z_to_bv 64 3) (Z_to_bv 64 ain) a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP)
      (glk_msAUr (AddrAUS.f_gz_look + 180) p s2 s3 s4 s5 s8 s9 s10 s11 s7 ra gp tp t0 t1 t2 (Z_to_bv 64 0) a1 a2
               a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s2 s3 s4 s5 s8 s9 s10 s11 s7 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p ain ag RNG SP
         ((AL & SZ & RV) & (RIMG & RSTK) & (FPB & FPS)) CA CG AR GR.
  gl_sv p AL SZ RV FPS.
  zstep. zstep. zstep. if_false.
  zstep. zstep. zstep. vsh p 144 SV ESV. shz_rd SZ 18.
  zstep. zstep. if_false.
  zstep. rewrite (zx32_smallL ain) by lia.
  zstep. brF_f BA. clear BA.
   
  zstep. zstep. zstep. vsh p 76 SV ESV. shz_rd SZ 9.
  zstep. zstep. if_false.
  zstep.
  zstep. brF_f B3. clear B3.
  zstep. rewrite (sx32_small ag) by lia.
  zstep. brF_f BG. clear BG.
  zstep. zstep.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold glk_msAU, shadow_of. reflexivity.
Qed.



Lemma gz_look_avail_ret_sniff_walkAU :
  forall (s2 s3 s4 s5 s8 s9 s10 s11 s7 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p ain ag : Z) (RNG : footprint) (SP : Z),
    glk_rd_preAU p m RNG SP ->
    rw_cells psegsAUS m (p + 144) [C4 (Z_to_bv 64 ain)] -> rw_cells psegsAUS m (p + 76) [C4 (Z_to_bv 64 ag)] ->
    3 < ain < 2 ^ 31 \/ (0 < ain <= 3 /\ ag = 0) ->
    evtF psegsAUS RNG
      (fun ms' => exists a0' : word,
         ms' = glk_msAUr (AddrAUS.f_gz_look + 880) p s2 s3 (Z_to_bv 64 (p + 144)) s5 s8
                       (Z_to_bv 64 (shadow_of p + 18)) s10 s11 s7 ra gp tp t0 t1 t2
                       a0' (Z_to_bv 64 3) (Z_to_bv 64 ain) a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP)
      (glk_msAUr (AddrAUS.f_gz_look + 180) p s2 s3 s4 s5 s8 s9 s10 s11 s7 ra gp tp t0 t1 t2 (Z_to_bv 64 0) a1 a2
               a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s2 s3 s4 s5 s8 s9 s10 s11 s7 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p ain ag RNG SP
         ((AL & SZ & RV) & (RIMG & RSTK) & (FPB & FPS)) CA CG CASE.
  gl_sv p AL SZ RV FPS.
  zstep. zstep. zstep. if_false.
  zstep. zstep. zstep. vsh p 144 SV ESV. shz_rd SZ 18.
  zstep. zstep. if_false.
  destruct CASE as [BIG | (SMALL & G0)]; [| subst ag].
  -  
    zstep. rewrite (zx32_smallL ain) by lia.
    zstep. brF_f BA. clear BA.
    zstep. zstep. zstep. vsh p 76 SV ESV. shz_rd SZ 9.
    zstep. zstep. if_false.
    zstep.
    zstep. brF_t B3. clear B3.
    unfold id in ESV. subst SV.
    apply evtF_done. unfold glk_msAU, shadow_of. eexists. reflexivity.
  -  
    zstep. rewrite (zx32_smallL ain) by lia.
    zstep. brF_f BA. clear BA.
    zstep. zstep. zstep. vsh p 76 SV ESV. shz_rd SZ 9.
    zstep. zstep. if_false.
    zstep.
    zstep. brF_f B3. clear B3.
    zstep. rewrite (sx32_small 0) by lia.
    zstep. if_true.
    unfold id in ESV. subst SV.
    apply evtF_done. unfold glk_msAU, shadow_of. eexists. reflexivity.
Qed.



Lemma gz_look_avail2_ret_reset_walkAU :
  forall (s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p ain : Z) (RNG : footprint) (SP : Z),
    glk_rd_preAU p m RNG SP -> rw_cells psegsAUS m (p + 144) [C4 (Z_to_bv 64 ain)] -> 0 < ain < 2 ^ 31 ->
    evtF psegsAUS RNG
      (fun ms' => ms' = glk_msAU AddrAUS.f_inflateReset p s2 s3 (Z_to_bv 64 (p + 144)) s5 s7
                          (Z_to_bv 64 (shadow_of p + 18)) s9 s10 s11
                          (Z_to_bv 64 (AddrAUS.f_gz_look + 324)) gp tp t0 t1 t2 (Z_to_bv 64 (p + 136))
                          (Z_to_bv 64 0) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP)
      (glk_msAU (AddrAUS.f_gz_look + 848) p s2 s3 (Z_to_bv 64 (p + 144)) s5 s7 (Z_to_bv 64 (shadow_of p + 18))
               s9 s10 s11 ra gp tp t0 t1 t2 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p ain RNG SP
         ((AL & SZ & RV) & (RIMG & RSTK) & (FPB & FPS)) CA AR.
  gl_sv p AL SZ RV FPS.
   
  zstep. zstep. zstep. if_false.
  shz_rd SZ 18.
  zstep. zstep. if_false.
  zstep. rewrite (sx32_small ain) by lia.
  zstep. brF_t BA. clear BA.
  zstep. zstep.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold glk_msAU, shadow_of. reflexivity.
Qed.



Lemma gz_look_avail2_ret_none_walkAU :
  forall (s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (RNG : footprint) (SP : Z),
    glk_rd_preAU p m RNG SP -> rw_cells psegsAUS m (p + 144) [C4 (Z_to_bv 64 0)] ->
    evtF psegsAUS RNG
      (fun ms' => ms' = glk_msAU (AddrAUS.f_gz_look + 780) p s2 s3 (Z_to_bv 64 (p + 144)) s5 s7
                          (Z_to_bv 64 (shadow_of p + 18)) s9 s10 s11 ra gp tp t0 t1 t2 (Z_to_bv 64 0) (Z_to_bv 64 0)
                          a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP)
      (glk_msAU (AddrAUS.f_gz_look + 848) p s2 s3 (Z_to_bv 64 (p + 144)) s5 s7 (Z_to_bv 64 (shadow_of p + 18))
               s9 s10 s11 ra gp tp t0 t1 t2 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p RNG SP
         ((AL & SZ & RV) & (RIMG & RSTK) & (FPB & FPS)) CA.
  gl_sv p AL SZ RV FPS.
  zstep. zstep. zstep. if_false.
  shz_rd SZ 18.
  zstep. zstep. if_false.
  zstep. rewrite (sx32_small 0) by lia.
  zstep. if_false.
  zstep.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold glk_msAU, shadow_of. reflexivity.
Qed.



Lemma gz_look_reset2_ret_walkAU :
  forall (s2 s3 s4 s5 s8 s9 s10 s11 s7 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p hw jk d : Z) (RNG : footprint) (SP lo : Z)
         (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word) (j' : list byte),
    glk_st_preAU p m RNG SP lo (glk_savedAU j' s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    rw_cells psegsAUS m (p + 72) [C4 (Z_to_bv 64 hw)] -> rw_cells psegsAUS m (p + 68) [C4 (Z_to_bv 64 jk)] ->
    rw_cells psegsAUS m (p + 64) [C4 (Z_to_bv 64 d)] ->
    evtF psegsAUS RNG
      (fun ms' => exists (m' : mem),
         ms' = glk_msAUr (AddrAUS.f_gz_look + 780) p (Z_to_bv 64 (p + 64)) (Z_to_bv 64 (p + 68)) s4
                       (Z_to_bv 64 (shadow_of p + 8)) (Z_to_bv 64 (shadow_of p + 8)) s9 s10 s11 s7 ra gp tp t0 t1 t2
                       (Z_to_bv 64 0) (Z_to_bv 64 2) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m' SP
         /\ rw_cells psegsAUS m' (p + 72) [C4 (Z_to_bv 64 2)] /\ rw_cells psegsAUS m' (p + 68) [C4 (Z_to_bv 64 0)]
         /\ rw_cells psegsAUS m' (p + 64) [C4 (Z_to_bv 64 0)]
         /\ munch [(p + 72, p + 76); (p + 68, p + 72); (p + 64, p + 68)] m m'
         /\ glk_st_postAU m m' SP lo (glk_savedAU j' s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra'))
      (glk_msAUr (AddrAUS.f_gz_look + 1068) p (Z_to_bv 64 (p + 64)) (Z_to_bv 64 (p + 68)) s4
               (Z_to_bv 64 (shadow_of p + 8)) (Z_to_bv 64 (shadow_of p + 8)) s9 s10 s11 s7 ra gp tp t0 t1 t2 a0 a1 a2
               a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s2 s3 s4 s5 s8 s9 s10 s11 s7 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p hw jk d RNG SP lo
         ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' j'
         ((AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & (FPB & FPS)) CH CJ CD.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  pose proof (munch_refl [(p + 72, p + 76); (p + 68, p + 72); (p + 64, p + 68)] m) as MU.
  pose proof (wmono_refl psegsAUS m) as WM.
  gl_fr p SP AL SZ RV FPS FR SPL.
   
  zstep. zstep. zstep. vsh p 72 SV ESV. shz_rd SZ 9.
  zstep. zstep. if_false.
  zstep.
  zstep.
   
  shz_rd SZ 8.
  zstep. zstep. if_false.
  zstep.
  shz_rd SZ 8.
  zstep. zstep. if_true.
  zstep.
  zstep.
  zstep.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold glk_msAU, glk_st_postAU, glk_savedAU, shadow_of.
  eexists. split; [reflexivity|].
  split; [exact CH|]. split; [exact CJ|]. split; [exact CD|].
  split; [exact MU|]. split; [exact FR|]. split; [exact MI|]. split; [exact ST| exact WM].
Qed.



Lemma gz_look_copy_ret_walkAU :
  forall (s2 s3 s4 s5 s8 s9 s10 s11 s7 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p ain hv hw : Z) (RNG : footprint) (SP lo : Z)
         (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word) (j' : list byte),
    glk_st_preAU p m RNG SP lo (glk_savedAU j' s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    rw_cells psegsAUS m (p + 144) [C4 (Z_to_bv 64 ain)] -> rw_cells psegsAUS m p [C4 (Z_to_bv 64 hv)] ->
    rw_cells psegsAUS m (p + 72) [C4 (Z_to_bv 64 hw)] -> 0 <= ain < 2 ^ 31 ->
    evtF psegsAUS RNG
      (fun ms' => exists (m' : mem),
         ms' = glk_msAUr (AddrAUS.f_gz_look + 780) p s2 s3 s4 s5 s8 (Z_to_bv 64 (shadow_of p + 18)) s10 s11 s7
                       ra gp tp t0 t1 t2 (Z_to_bv 64 0) (Z_to_bv 64 (p + 72)) (Z_to_bv 64 1) a3 a4 a5 a6 a7
                       t3 t4 t5 t6 F fc m' SP
         /\ rw_cells psegsAUS m' p [C4 (Z_to_bv 64 ain)] /\ rw_cells psegsAUS m' (p + 144) [C4 (Z_to_bv 64 0)]
         /\ rw_cells psegsAUS m' (p + 72) [C4 (Z_to_bv 64 1)]
         /\ munch [(p, p + 4); (p + 144, p + 148); (p + 72, p + 76)] m m'
         /\ glk_st_postAU m m' SP lo (glk_savedAU j' s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra'))
      (glk_msAUr (AddrAUS.f_gz_look + 1204) p s2 s3 s4 s5 s8 (Z_to_bv 64 (shadow_of p + 18)) s10 s11 s7 ra gp tp
               t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s2 s3 s4 s5 s8 s9 s10 s11 s7 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p ain hv hw RNG SP lo
         ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' j'
         ((AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & (FPB & FPS)) CA CV CH AR.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  pose proof (munch_refl [(p, p + 4); (p + 144, p + 148); (p + 72, p + 76)] m) as MU.
  pose proof (wmono_refl psegsAUS m) as WM.
  gl_fr p SP AL SZ RV FPS FR SPL.
  pose proof (u8ro_read psegsAUS m SV (repeat (Z_to_bv 8 0) 31) 0 (Z_to_bv 8 0) (wa SV) SZ
                (zeros_nthL 31 0%nat ltac:(lia)) ltac:(lia) ltac:(f_equal; lia)) as RD0.
   
  shz_rd SZ 18.
  zstep. zstep. if_false.
  zstep. zstep. replace (Z.shiftr p 3 + SHB) with SV by (unfold id in ESV; lia).
  zstep. zstep. rewrite (sx32_small ain) by lia.
  zstep. if_false.
   
  zstep.
  zstep.
   
  zstep. zstep. zstep. vsh p 72 SV ESV. shz_rd SZ 9.
  zstep. zstep. if_false.
  zstep. zstep.
  zstep.
  zstep.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold glk_msAU, glk_st_postAU, glk_savedAU, shadow_of.
  eexists. split; [reflexivity|].
  split; [exact CV|]. split; [exact CA|]. split; [exact CH|].
  split; [exact MU|]. split; [exact FR|]. split; [exact MI|]. split; [exact ST| exact WM].
Qed.

 
Local Lemma sxb_smallL : forall r, 0 <= r < 128 -> sxb (Z_to_bv 8 r) = Z_to_bv 64 r.
Proof.
  intros r Hr. unfold sxb. f_equal. unfold bv_signed. rewrite Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. change (2 ^ Z.of_N 8) with 256. change (Z.div 256 2) with 128.
  Z.div_mod_to_equations. lia.
Qed.

 
Local Lemma signed_smallL : forall a, 0 <= a < 2 ^ 63 -> bv_signed (Z_to_bv 64 a) = a.
Proof.
  intros a Ha. unfold bv_signed. rewrite Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. change (2 ^ Z.of_N 64) with (2 ^ 64).
  Z.div_mod_to_equations. lia.
Qed.

Local Lemma lts_ltL : forall a b, 0 <= a < 2 ^ 63 -> 0 <= b < 2 ^ 63 -> a < b ->
  bv_lts (Z_to_bv 64 a) (Z_to_bv 64 b) = true.
Proof. intros a b Ha Hb Hab. unfold bv_lts. rewrite !signed_smallL by lia. apply Z.ltb_lt. exact Hab. Qed.



Local Lemma shz_rdL : forall (m : mem) P len x,
  0 <= P -> 0 < len -> shz psegsAUS m P len -> P <= x < P + len ->
  exists k, ov_read_bytes psegsAUS m (wa (Z.shiftr x 3 + SHB)) 1 = Some [Z_to_bv 8 k] /\ addr_ok x k.
Proof.
  intros m P len x HP Hl (r & Hr & Hu) Hx.
  pose proof (nshz_pos P len HP Hl) as Hn.
  pose proof (shr3_mono P x HP ltac:(lia)) as M1.
  pose proof (shr3_mono x (P + len - 1) ltac:(lia) ltac:(lia)) as M2.
  set (i := Z.shiftr x 3 - Z.shiftr P 3).
  assert (EA : wa (Z.shiftr x 3 + SHB) = wa (shadow_of P + i)) by (unfold shadow_of; subst i; f_equal; lia).
  destruct (Nat.lt_ge_cases (Z.to_nat i) (Nat.pred (nshz P len))) as [Hlt | Hge].
  - exists 0. split; [| left; reflexivity].
    apply (u8ro_read psegsAUS m (shadow_of P) (shz_bytes P len r) i (Z_to_bv 8 0) _ Hu); [| subst i; lia | exact EA].
    unfold shz_bytes. rewrite nth_error_app1 by (rewrite repeat_length; exact Hlt). apply nth_error_repeat. exact Hlt.
  - exists r. split.
    + apply (u8ro_read psegsAUS m (shadow_of P) (shz_bytes P len r) i (Z_to_bv 8 r) _ Hu); [| subst i; lia | exact EA].
      unfold shz_bytes. rewrite nth_error_app2 by (rewrite repeat_length; exact Hge). rewrite repeat_length.
      replace (Z.to_nat i - Nat.pred (nshz P len))%nat with 0%nat by (unfold nshz in *; subst i; lia). reflexivity.
    + destruct Hr as [-> | (R1 & R2)]; [left; reflexivity | right; split; [exact R1 |]].
      assert (Hg : Z.shiftr x 3 = Z.shiftr (P + len - 1) 3) by (unfold nshz in *; subst i; lia).
      rewrite !Z.shiftr_div_pow2 in Hg by lia. change (2 ^ 3) with 8 in Hg. Z.div_mod_to_equations. lia.
Qed.



Definition glk_in_factsAU (m : mem) (RNG : footprint) (B : Z) (bs : list byte) : Prop :=
  u8arr psegsAUS m B bs /\ shz psegsAUS m B (Z.of_nat (length bs)) /\ amem_rng B (Z.of_nat (length bs))
  /\ rng RNG B (Z.of_nat (length bs))
  /\ (forall x, B <= x < B + Z.of_nat (length bs) -> rng RNG (Z.shiftr x 3 + SHB) 1).



Lemma gz_look_reset_ret_walkAU :
  forall (s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p hw jk jv d : Z) (RNG : footprint) (SP lo : Z)
         (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word) (j' : list byte),
    glk_st_preAU p m RNG SP lo (glk_savedAU j' s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    rw_cells psegsAUS m (p + 72) [C4 (Z_to_bv 64 hw)] -> rw_cells psegsAUS m (p + 68) [C4 (Z_to_bv 64 jk)] ->
    rw_cells psegsAUS m (p + 64) [C4 (Z_to_bv 64 d)] ->
    - 2 ^ 31 <= jk < 2 ^ 31 -> (jk = -1 /\ jv = 0) \/ (jk <> -1 /\ jv = 1) ->
    evtF psegsAUS RNG
      (fun ms' => exists (m' : mem),
         ms' = glk_msAU (AddrAUS.f_gz_look + 780) p (Z_to_bv 64 (p + 64)) (Z_to_bv 64 (p + 68)) s4
                       (Z_to_bv 64 (shadow_of p + 8)) (Z_to_bv 64 (shadow_of p + 8)) s8 s9 s10 s11 ra gp tp t0 t1 t2
                       (Z_to_bv 64 0) (Z_to_bv 64 2) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m' SP
         /\ rw_cells psegsAUS m' (p + 72) [C4 (Z_to_bv 64 2)] /\ rw_cells psegsAUS m' (p + 68) [C4 (Z_to_bv 64 jv)]
         /\ rw_cells psegsAUS m' (p + 64) [C4 (Z_to_bv 64 0)]
         /\ munch [(p + 72, p + 76); (p + 68, p + 72); (p + 64, p + 68)] m m'
         /\ glk_st_postAU m m' SP lo (glk_savedAU j' s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra'))
      (glk_msAU (AddrAUS.f_gz_look + 324) p (Z_to_bv 64 (p + 64)) (Z_to_bv 64 (p + 68)) s4
               (Z_to_bv 64 (shadow_of p + 8)) (Z_to_bv 64 (shadow_of p + 8)) s8 s9 s10 s11 ra gp tp t0 t1 t2 a0 a1 a2
               a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p hw jk jv d RNG SP lo
         ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' j'
         ((AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & (FPB & FPS)) CH CJ CD JRG CASE.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  pose proof (munch_refl [(p + 72, p + 76); (p + 68, p + 72); (p + 64, p + 68)] m) as MU.
  pose proof (wmono_refl psegsAUS m) as WM.
  gl_fr p SP AL SZ RV FPS FR SPL.
   
  zstep. zstep. zstep. vsh p 72 SV ESV. shz_rd SZ 9.
  zstep. zstep. if_false.
  zstep.
  zstep.
  shz_rd SZ 8.
  zstep. zstep. if_false.
  destruct CASE as [(E & V) | (JNE & V)]; subst jv; [subst jk |].
  -  
    zstep. rewrite (sx32_small (-1)) by lia.
    zstep.
    zstep.
    shz_rd SZ 8.
    zstep. zstep. if_false.
    zstep.
    zstep.
    zstep.
    unfold id in ESV. subst SV.
    apply evtF_done. unfold glk_msAU, glk_st_postAU, glk_savedAU, shadow_of.
    eexists. split; [reflexivity|].
    split; [exact CH|]. split; [exact CJ|]. split; [exact CD|].
    split; [exact MU|]. split; [exact FR|]. split; [exact MI|]. split; [exact ST| exact WM].
  -  
    zstep. rewrite (sx32_small jk) by lia.
    destruct (Z_lt_le_dec jk 0) as [JNG | JPS].
    1: rewrite <- (z2bv_wrapL jk).
    1: assert (JW : 0 <= jk + 2 ^ 64 < 2 ^ 64) by lia.
    all: zstep.
    all: match goal with
         | |- context [Z.b2z (?e <? ?k)] => replace (e <? k) with true by (symmetry; apply Z.ltb_lt; lia)
         end.
    all: cbn [Z.b2z].
    all: zstep.
    all: shz_rd SZ 8.
    all: zstep.
    all: zstep.
    all: if_false.
    all: zstep.
    all: zstep.
    all: zstep.
    all: unfold id in ESV.
    all: subst SV.
    all: apply evtF_done.
    all: unfold glk_msAU, glk_st_postAU, glk_savedAU, shadow_of.
    all: eexists.
    all: split; [reflexivity|].
    all: split; [exact CH|].
    all: split; [exact CJ|].
    all: split; [exact CD|].
    all: split; [exact MU|].
    all: split; [exact FR|].
    all: split; [exact MI|].
    all: split; [exact ST| exact WM].
Qed.


 
Local Lemma land7_al8L : forall a, 0 <= a -> a mod 8 = 0 -> Z.land a 7 = 0.
Proof.
  intros a H0 H. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. change (2 ^ 3) with 8. exact H.
Qed.

 
Lemma gz_look_exit_walkAU :
  forall (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (SP lo : Z) (RNG : footprint)
         (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word) (j' : list byte),
    glk_midAU m RNG SP lo (glk_savedAU j' s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    evtF psegsAUS RNG
      (fun ms' =>
         ms' = MS (mkR ra' (Z_to_bv 64 SP) gp tp t0 t1 t2 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5' s6' s7' s8' s9'
                       s10' s11' t3 t4 t5 t6)
                  F (ret_pc ra') fc None m (seg_rom psegsAUS)
         /\ stk psegsAUS m lo SP)
      (MS (mkR ra (Z_to_bv 64 (SP + -112)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gz_look + 780)) fc None m (seg_rom psegsAUS)).
Proof.
  intros ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m SP lo RNG ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' j' (FR & ST & MI & GEO & FP).
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  unfold HIGHMEM_LO in SPL. unfold glk_savedAU in FR.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  zstep. release_frame FR ST SP. zstep.
  apply evtF_done. split; [reflexivity | exact ST].
Qed.



Lemma gz_look_entry_have_walkAU :
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p sz : Z) (RNG : footprint) (lo : Z),
    glk_entry_preAU a0 sp p sz m RNG lo -> sz <> 0 ->
    evtF psegsAUS RNG
      (fun ms' => exists (a0' : word) (j : list byte) (m' : mem),
         ms' = glk_msAU (AddrAUS.f_gz_look + 112) p (Z_to_bv 64 (p + 40)) s3 s4 s5 (Z_to_bv 64 0)
                        (Z_to_bv 64 (shadow_of p + 5)) s9 s10 s11 ra gp tp t0 t1 t2 a0' a1 a2 a3 a4 a5 a6 a7
                        t3 t4 t5 t6 F fc m' (bv_unsigned sp)
         /\ munch [(bv_unsigned sp - 112, bv_unsigned sp)] m m'
         /\ glk_st_postAU m m' (bv_unsigned sp) lo (glk_savedAU j s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gz_look) fc None m (seg_rom psegsAUS)).
Proof.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m p sz RNG lo
         (Ha & SZR & CS & (AL & SZ & RV) & MI & ST & GEO & FP & APART & (GOT & SHV) & (FPB & FPS)) SN.
  pose proof (word_rangeL a0 p Ha) as PR. pose proof (word_of_unsignedL a0 p Ha) as A0. subst a0.
  pose proof (word_rangeL sp _ eq_refl) as SPR. pose proof (word_of_unsignedL sp _ eq_refl) as SPE.
  remember (bv_unsigned sp) as spz eqn:Espz. subst sp.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  unfold A_SHGOT, A_SHVAR in GOT, SHV.
  pose proof (munch_refl [(spz - 112, spz)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  pose proof (nshz_248 p ltac:(lia) AL) as N31.
  unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
  rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
  assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
  assert (P24 : 0 <= p /\ p + 248 <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RV; lia).
  assert (SV1 : Z.shiftr p 3 + SHB + 31 <= spz - 112)
    by (unfold amem_rng, SHB, HIGHMEM_LO in *; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).
  assert (SV0 : 0 <= Z.shiftr p 3 + SHB)
    by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB)
    by (unfold amem_rng, SHB, HIGHMEM_LO in *; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).
  set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
  unfold HIGHMEM_LO in SPL.
   
  zstep. carve_frame 112%nat ST.
  apply (rw_cells_split_CB psegsAUS _ _ [] 112 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR;
    [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
   
  zstep. rewrite (land7_al8L p ltac:(lia) AL).
  zstep. brF_f Bal. clear Bal.
  zstep.
  zstep. zstep. zstep.
   
  zstep. zstep. zstep. vsh p 40 SV ESV. shz_rd SZ 5.
  zstep. zstep. if_false.
  zstep. rewrite (sx32_small sz) by lia.
  zstep.
  zstep. brF_f BS. clear BS.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold glk_msAU, glk_st_postAU, glk_savedAU, shadow_of.
  do 3 eexists.
  split; [reflexivity|].
  split; [exact MU|]. split; [exact FR|]. split; [exact MI|]. split; [exact ST| exact WM].
Qed.



Lemma gz_look_entry_alloc_walkAU :
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p want : Z) (RNG : footprint) (lo : Z),
    glk_entry_preAU a0 sp p 0 m RNG lo ->
    rw_cells psegsAUS m (p + 44) [C4 (Z_to_bv 64 want)] -> 0 <= want < 2 ^ 31 ->
    evtF psegsAUS RNG
      (fun ms' => exists (j : list byte) (m' : mem),
         ms' = glk_msAU AddrAUS.f_tramp_malloc p (Z_to_bv 64 (p + 40)) s3 s4 (Z_to_bv 64 (p + 44)) (Z_to_bv 64 0)
                        (Z_to_bv 64 (shadow_of p + 5)) s9 s10 (Z_to_bv 64 (shadow_of p + 5))
                        (Z_to_bv 64 (AddrAUS.f_gz_look + 420)) gp tp t0 t1 t2 (Z_to_bv 64 want) a1 a2 a3 a4
                        a5 a6 a7 t3 t4 t5 t6 F fc m' (bv_unsigned sp)
         /\ munch [(bv_unsigned sp - 112, bv_unsigned sp)] m m'
         /\ glk_st_postAU m m' (bv_unsigned sp) lo (glk_savedAU j s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gz_look) fc None m (seg_rom psegsAUS)).
Proof.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m p want RNG lo
         (Ha & SZR & CS & (AL & SZ & RV) & MI & ST & GEO & FP & APART & (GOT & SHV) & (FPB & FPS)) CW WR.
  pose proof (word_rangeL a0 p Ha) as PR. pose proof (word_of_unsignedL a0 p Ha) as A0. subst a0.
  pose proof (word_rangeL sp _ eq_refl) as SPR. pose proof (word_of_unsignedL sp _ eq_refl) as SPE.
  remember (bv_unsigned sp) as spz eqn:Espz. subst sp.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  unfold A_SHGOT, A_SHVAR in GOT, SHV.
  pose proof (munch_refl [(spz - 112, spz)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  pose proof (nshz_248 p ltac:(lia) AL) as N31.
  unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
  rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
  assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
  assert (P24 : 0 <= p /\ p + 248 <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RV; lia).
  assert (SV1 : Z.shiftr p 3 + SHB + 31 <= spz - 112)
    by (unfold amem_rng, SHB, HIGHMEM_LO in *; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).
  assert (SV0 : 0 <= Z.shiftr p 3 + SHB)
    by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB)
    by (unfold amem_rng, SHB, HIGHMEM_LO in *; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).
  set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
  unfold HIGHMEM_LO in SPL.
  zstep. carve_frame 112%nat ST.
  apply (rw_cells_split_CB psegsAUS _ _ [] 112 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR;
    [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  zstep. rewrite (land7_al8L p ltac:(lia) AL).
  zstep. brF_f Bal. clear Bal.
  zstep.
  zstep. zstep. zstep.
  zstep. zstep. zstep. vsh p 40 SV ESV. shz_rd SZ 5.
  zstep. zstep. if_false.
  zstep. rewrite (sx32_small 0) by lia.
  zstep.
  zstep. if_true.
   
  zstep. zstep. zstep. vsh p 44 SV ESV.
  zstep. zstep. if_false.
  zstep. rewrite (zx32_smallL want) by lia.
  zstep.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold glk_msAU, glk_st_postAU, glk_savedAU, shadow_of.
  do 2 eexists.
  split; [reflexivity|].
  split; [exact MU|]. split; [exact FR|]. split; [exact MI|]. split; [exact ST| exact WM].
Qed.



Lemma gz_look_malloc2_ret_ok_walkAU :
  forall (s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (old ni z1 z2 z3 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p want i o sz ain : Z) (RNG : footprint) (SP lo : Z)
         (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word) (j' : list byte),
    glk_st_preAU p m RNG SP lo (glk_savedAU j' s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    rw_cells psegsAUS m (p + 56) [C8 old] -> rw_cells psegsAUS m (p + 48) [C8 (Z_to_bv 64 i)] ->
    rw_cells psegsAUS m (p + 44) [C4 (Z_to_bv 64 want)] -> rw_cells psegsAUS m (p + 40) [C4 (Z_to_bv 64 sz)] ->
    rw_cells psegsAUS m (p + 200) [C8 z1] -> rw_cells psegsAUS m (p + 208) [C8 z2] ->
    rw_cells psegsAUS m (p + 216) [C8 z3] ->
    rw_cells psegsAUS m (p + 144) [C4 (Z_to_bv 64 ain)] -> rw_cells psegsAUS m (p + 136) [C8 ni] ->
    0 <= want < 2 ^ 31 -> 0 < i < 2 ^ 64 -> 0 < o < 2 ^ 64 ->
    evtF psegsAUS RNG
      (fun ms' => exists (m' : mem),
         ms' = glk_msAU AddrAUS.f_inflateInit2_ p s2 (Z_to_bv 64 (p + 48)) (Z_to_bv 64 (p + 56))
                        (Z_to_bv 64 (p + 44)) s7 (Z_to_bv 64 (shadow_of p + 5)) (Z_to_bv 64 (shadow_of p + 6))
                        (Z_to_bv 64 (shadow_of p + 7)) (Z_to_bv 64 (shadow_of p + 5))
                        (Z_to_bv 64 (AddrAUS.f_gz_look + 676)) gp tp t0 t1 t2 (Z_to_bv 64 (p + 136))
                        (Z_to_bv 64 31) (Z_to_bv 64 AddrAUS.d_gzread____str__7) (Z_to_bv 64 112) a4 a5 a6 a7
                        t3 t4 t5 t6 F fc m' SP
         /\ rw_cells psegsAUS m' (p + 56) [C8 (Z_to_bv 64 o)] /\ rw_cells psegsAUS m' (p + 40) [C4 (Z_to_bv 64 want)]
         /\ rw_cells psegsAUS m' (p + 200) [C8 (Z_to_bv 64 0)] /\ rw_cells psegsAUS m' (p + 208) [C8 (Z_to_bv 64 0)]
         /\ rw_cells psegsAUS m' (p + 216) [C8 (Z_to_bv 64 0)]
         /\ rw_cells psegsAUS m' (p + 144) [C4 (Z_to_bv 64 0)] /\ rw_cells psegsAUS m' (p + 136) [C8 (Z_to_bv 64 0)]
         /\ munch [(p + 56, p + 64); (p + 40, p + 44); (p + 200, p + 208); (p + 208, p + 216); (p + 216, p + 224);
                   (p + 144, p + 148); (p + 136, p + 144)] m m'
         /\ glk_st_postAU m m' SP lo (glk_savedAU j' s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra'))
      (glk_msAU (AddrAUS.f_gz_look + 468) p s2 (Z_to_bv 64 (p + 48)) s4 (Z_to_bv 64 (p + 44)) s7
                (Z_to_bv 64 (shadow_of p + 5)) (Z_to_bv 64 (shadow_of p + 6)) s10 (Z_to_bv 64 (shadow_of p + 5))
                ra gp tp t0 t1 t2 (Z_to_bv 64 o) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 old ni z1 z2 z3
         F fc m p want i o sz ain RNG SP lo
         ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' j'
         ((AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & (FPB & FPS)) CO CI CW CS C1 C2 C3 CA CN WR IR OR.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  pose proof (munch_refl [(p + 56, p + 64); (p + 40, p + 44); (p + 200, p + 208); (p + 208, p + 216);
                          (p + 216, p + 224); (p + 144, p + 148); (p + 136, p + 144)] m) as MU.
  pose proof (wmono_refl psegsAUS m) as WM.
  gl_fr p SP AL SZ RV FPS FR SPL.
   
  zstep. zstep. zstep. vsh p 56 SV ESV. shz_rd SZ 7.
  zstep. zstep. if_false.
  zstep.
   
  shz_rd SZ 6.
  zstep. zstep. if_false.
  zstep.
  zstep. brF_f B1. clear B1.
  zstep. brF_f B2. clear B2.
   
  shz_rd SZ 5.
  zstep. zstep. if_false.
  zstep. zstep. rewrite (sx32_small want) by lia.
  zstep. if_false.
  zstep.
   
  zstep. zstep. zstep. vsh p 200 SV ESV. shz_rd SZ 25.
  zstep. zstep. if_false.
  zstep.
  zstep. zstep. zstep. vsh p 208 SV ESV. shz_rd SZ 26.
  zstep. zstep. if_false.
  zstep.
  zstep. zstep. zstep. vsh p 216 SV ESV. shz_rd SZ 27.
  zstep. zstep. if_false.
  zstep.
   
  zstep. zstep. zstep. vsh p 144 SV ESV. shz_rd SZ 18.
  zstep. zstep. if_false.
  zstep.
   
  zstep. zstep. vsh p 136 SV ESV. shz_rd SZ 17.
  zstep. zstep. if_false.
  zstep.
  zstep. zstep. zstep. zstep. zstep. zstep.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold glk_msAU, glk_st_postAU, glk_savedAU, shadow_of.
  eexists. split; [reflexivity|].
  split; [exact CO|]. split; [exact CS|]. split; [exact C1|]. split; [exact C2|]. split; [exact C3|].
  split; [exact CA|]. split; [exact CN|].
  split; [exact MU|]. split; [exact FR|]. split; [exact MI|]. split; [exact ST| exact WM].
Qed.



Lemma gz_look_sniff_few_walkAU :
  forall (s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p ain : Z) (RNG : footprint) (SP : Z),
    glk_rd_preAU p m RNG SP -> 0 <= ain < 4 ->
    evtF psegsAUS RNG
      (fun ms' => ms' = glk_msAU (AddrAUS.f_gz_look + 1136) p s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2
                          (Z_to_bv 64 4) a1 (Z_to_bv 64 ain) (Z_to_bv 64 (Z.shiftr p 3 + 17)) a4 a5 a6 a7
                          t3 t4 t5 t6 F fc m SP)
      (glk_msAU (AddrAUS.f_gz_look + 880) p s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 a0 a1
                (Z_to_bv 64 ain) a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p ain RNG SP
         ((AL & SZ & RV) & (RIMG & RSTK) & (FPB & FPS)) AR.
  gl_sv p AL SZ RV FPS.
  zstep. zstep.
  replace (Z.shiftr (p + 136) 3) with (Z.shiftr p 3 + 17) by (rewrite <- (shr3_offL p 17 0) by lia; reflexivity).
  zstep. brF_t BA. clear BA.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold glk_msAU, shadow_of. reflexivity.
Qed.



Lemma gz_look_sniff_head_walkAU :
  forall (s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p ain ni : Z) (RNG : footprint) (SP : Z),
    glk_rd_preAU p m RNG SP -> rw_cells psegsAUS m (p + 136) [C8 (Z_to_bv 64 ni)] -> 4 <= ain < 2 ^ 32 ->
    0 < ni < 2 ^ 64 ->
    evtF psegsAUS RNG
      (fun ms' => ms' = glk_msAU (AddrAUS.f_gz_look + 912) p s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2
                          (Z_to_bv 64 ni) a1 (Z_to_bv 64 ain) (Z_to_bv 64 (Z.shiftr p 3 + 17)) a4 a5 a6 a7
                          t3 t4 t5 t6 F fc m SP)
      (glk_msAU (AddrAUS.f_gz_look + 880) p s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 a0 a1
                (Z_to_bv 64 ain) a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p ain ni RNG SP
         ((AL & SZ & RV) & (RIMG & RSTK) & (FPB & FPS)) CN AR NR.
  gl_sv p AL SZ RV FPS.
  

  zstep. zstep.
  zstep. brF_f BA. clear BA.
  zstep. vsh p 136 SV ESV. shz_rd SZ 17.
  zstep. zstep. if_false.
  zstep.
  zstep. brF_f BN. clear BN.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold glk_msAU, shadow_of. reflexivity.
Qed.



Lemma gz_look_sniff_byte0_walkAU :
  forall (s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (b : byte)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p ni B : Z) (bs : list byte) (RNG : footprint) (SP : Z),
    nrl_fpA RNG 112 SP -> glk_in_factsAU m RNG B bs -> B <= ni < B + Z.of_nat (length bs) ->
    nth_error bs (Z.to_nat (ni - B)) = Some b ->
    evtF psegsAUS RNG
      (fun ms' => exists a1' : word,
         ms' = glk_msAU (AddrAUS.f_gz_look + (if Z.eq_dec (bv_unsigned b) 31 then 948 else 1136))
                        p s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 (Z_to_bv 64 ni) a1' a2 a3 (Z_to_bv 64 31)
                        a5 a6 a7 t3 t4 t5 t6 F fc m SP)
      (glk_msAU (AddrAUS.f_gz_look + 912) p s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 (Z_to_bv 64 ni) a1
                a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 b F fc m p ni B bs RNG SP
         (RIMG & RSTK) (ARR & SZB & RVB & FPBB & FPSB) HX NB.
  assert (B0 : 0 <= B /\ B + Z.of_nat (length bs) <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RVB; lia).
  destruct (shz_rdL m B (Z.of_nat (length bs)) ni ltac:(lia) ltac:(lia) SZB HX) as (k1 & RD1 & OK1).
  pose proof (FPSB ni HX) as FS1.
  pose proof (u8arr_read psegsAUS m B bs (ni - B) b (wa ni) ARR NB ltac:(lia) ltac:(f_equal; lia)) as RDB.
  pose proof (bv_unsigned_in_range _ b) as BR8. unfold bv_modulus in BR8. change (2 ^ Z.of_N 8) with 256 in BR8.
  unfold glk_msAU.
  zstep. zstep. zstep.
  destruct OK1 as [K0 | (K1 & K2)]; [subst k1; zstep; if_false |].
  2: rewrite (sxb_smallL k1) by lia.
  2: zstep.
  2: brF_t BR.
  2: zstep.
  2: replace (Z.land ni 7) with (ni mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  2: assert (R4 : 0 <= ni mod 8 < 8) by (apply Z.mod_pos_bound; lia).
  2: zstep.
  2: lazymatch goal with
     | |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
         replace c with true by (symmetry; apply lts_ltL; lia); cbv iota
     end.
   
  all: zstep.
  all: zstep.
  all: zstep.
  all: destruct (Z.eq_dec (bv_unsigned b) 31) as [E | NE].
  1, 3: rewrite E.
  1-2: if_false.
  1-2: zstep.
  1-2: zstep.
  1-2: brF_f BT.
  3-4: brF_t BB.
  all: apply evtF_done.
  all: eexists.
  all: reflexivity.
Qed.



Lemma gz_look_sniff_byte1_walkAU :
  forall (s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (b : byte)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p ni B : Z) (bs : list byte) (RNG : footprint) (SP : Z),
    nrl_fpA RNG 112 SP -> glk_in_factsAU m RNG B bs -> B <= ni /\ ni + 1 < B + Z.of_nat (length bs) ->
    nth_error bs (Z.to_nat (ni + 1 - B)) = Some b ->
    evtF psegsAUS RNG
      (fun ms' => exists a1' a5' : word,
         ms' = glk_msAU (AddrAUS.f_gz_look + (if Z.eq_dec (bv_unsigned b) 139 then 988 else 1136))
                        p s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 (Z_to_bv 64 ni) a1' a2 a3 (Z_to_bv 64 139)
                        a5' a6 a7 t3 t4 t5 t6 F fc m SP)
      (glk_msAU (AddrAUS.f_gz_look + 948) p s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 (Z_to_bv 64 ni) a1
                a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 b F fc m p ni B bs RNG SP
         (RIMG & RSTK) (ARR & SZB & RVB & FPBB & FPSB) (HX0 & HX1) NB.
  assert (HX : B <= ni + 1 < B + Z.of_nat (length bs)) by lia.
  assert (B0 : 0 <= B /\ B + Z.of_nat (length bs) <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RVB; lia).
  destruct (shz_rdL m B (Z.of_nat (length bs)) (ni + 1) ltac:(lia) ltac:(lia) SZB HX) as (k1 & RD1 & OK1).
  pose proof (FPSB (ni + 1) HX) as FS1.
  pose proof (u8arr_read psegsAUS m B bs (ni + 1 - B) b (wa (ni + 1)) ARR NB ltac:(lia) ltac:(f_equal; lia)) as RDB.
  pose proof (bv_unsigned_in_range _ b) as BR8. unfold bv_modulus in BR8. change (2 ^ Z.of_N 8) with 256 in BR8.
  unfold glk_msAU.
  zstep.
  zstep. zstep. zstep.
  destruct OK1 as [K0 | (K1 & K2)]; [subst k1; zstep; if_false |].
  2: rewrite (sxb_smallL k1) by lia.
  2: zstep.
  2: brF_t BR.
  2: zstep.
  2: replace (Z.land (ni + 1) 7) with ((ni + 1) mod 8)
       by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  2: assert (R4 : 0 <= (ni + 1) mod 8 < 8) by (apply Z.mod_pos_bound; lia).
  2: zstep.
  2: lazymatch goal with
     | |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
         replace c with true by (symmetry; apply lts_ltL; lia); cbv iota
     end.
  all: zstep.
  all: zstep.
  all: zstep.
  all: destruct (Z.eq_dec (bv_unsigned b) 139) as [E | NE].
  1, 3: rewrite E.
  1-2: if_false.
  1-2: zstep.
  1-2: zstep.
  1-2: brF_f BT.
  3-4: brF_t BB.
  all: apply evtF_done.
  all: do 2 eexists.
  all: reflexivity.
Qed.



Lemma gz_look_sniff_byte2_walkAU :
  forall (s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (b : byte)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p ni B : Z) (bs : list byte) (RNG : footprint) (SP : Z),
    nrl_fpA RNG 112 SP -> glk_in_factsAU m RNG B bs -> B <= ni /\ ni + 2 < B + Z.of_nat (length bs) ->
    nth_error bs (Z.to_nat (ni + 2 - B)) = Some b ->
    evtF psegsAUS RNG
      (fun ms' => exists a1' a5' : word,
         ms' = glk_msAU (AddrAUS.f_gz_look + (if Z.eq_dec (bv_unsigned b) 8 then 1028 else 1136))
                        p s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 (Z_to_bv 64 ni) a1' a2 a3 (Z_to_bv 64 8)
                        a5' a6 a7 t3 t4 t5 t6 F fc m SP)
      (glk_msAU (AddrAUS.f_gz_look + 988) p s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 (Z_to_bv 64 ni) a1
                a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 b F fc m p ni B bs RNG SP
         (RIMG & RSTK) (ARR & SZB & RVB & FPBB & FPSB) (HX0 & HX1) NB.
  assert (HX : B <= ni + 2 < B + Z.of_nat (length bs)) by lia.
  assert (B0 : 0 <= B /\ B + Z.of_nat (length bs) <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RVB; lia).
  destruct (shz_rdL m B (Z.of_nat (length bs)) (ni + 2) ltac:(lia) ltac:(lia) SZB HX) as (k1 & RD1 & OK1).
  pose proof (FPSB (ni + 2) HX) as FS1.
  pose proof (u8arr_read psegsAUS m B bs (ni + 2 - B) b (wa (ni + 2)) ARR NB ltac:(lia) ltac:(f_equal; lia)) as RDB.
  pose proof (bv_unsigned_in_range _ b) as BR8. unfold bv_modulus in BR8. change (2 ^ Z.of_N 8) with 256 in BR8.
  unfold glk_msAU.
  zstep.
  zstep. zstep. zstep.
  destruct OK1 as [K0 | (K1 & K2)]; [subst k1; zstep; if_false |].
  2: rewrite (sxb_smallL k1) by lia.
  2: zstep.
  2: brF_t BR.
  2: zstep.
  2: replace (Z.land (ni + 2) 7) with ((ni + 2) mod 8)
       by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  2: assert (R4 : 0 <= (ni + 2) mod 8 < 8) by (apply Z.mod_pos_bound; lia).
  2: zstep.
  2: lazymatch goal with
     | |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
         replace c with true by (symmetry; apply lts_ltL; lia); cbv iota
     end.
  all: zstep.
  all: zstep.
  all: zstep.
  all: destruct (Z.eq_dec (bv_unsigned b) 8) as [E | NE].
  1, 3: rewrite E.
  1-2: if_false.
  1-2: zstep.
  1-2: zstep.
  1-2: brF_f BT.
  3-4: brF_t BB.
  all: apply evtF_done.
  all: do 2 eexists.
  all: reflexivity.
Qed.



Lemma gz_look_sniff_byte3_yes_walkAU :
  forall (s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (b : byte)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p ni B : Z) (bs : list byte) (RNG : footprint) (SP : Z),
    nrl_fpA RNG 112 SP -> glk_in_factsAU m RNG B bs -> B <= ni /\ ni + 3 < B + Z.of_nat (length bs) ->
    nth_error bs (Z.to_nat (ni + 3 - B)) = Some b -> bv_unsigned b <= 31 ->
    evtF psegsAUS RNG
      (fun ms' => exists a4' : word,
         ms' = glk_msAU AddrAUS.f_inflateReset p s2 s3 s4 s5 s7 s8 s9 s10 s11
                        (Z_to_bv 64 (AddrAUS.f_gz_look + 1068)) gp tp t0 t1 t2 (Z_to_bv 64 (p + 136))
                        (Z_to_bv 64 31) a2 a3 a4' a5 a6 a7 t3 t4 t5 t6 F fc m SP)
      (glk_msAU (AddrAUS.f_gz_look + 1028) p s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 (Z_to_bv 64 ni) a1
                a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 b F fc m p ni B bs RNG SP
         (RIMG & RSTK) (ARR & SZB & RVB & FPBB & FPSB) (HX0 & HX1) NB BV.
  assert (HX : B <= ni + 3 < B + Z.of_nat (length bs)) by lia.
  assert (B0 : 0 <= B /\ B + Z.of_nat (length bs) <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RVB; lia).
  destruct (shz_rdL m B (Z.of_nat (length bs)) (ni + 3) ltac:(lia) ltac:(lia) SZB HX) as (k1 & RD1 & OK1).
  pose proof (FPSB (ni + 3) HX) as FS1.
  pose proof (u8arr_read psegsAUS m B bs (ni + 3 - B) b (wa (ni + 3)) ARR NB ltac:(lia) ltac:(f_equal; lia)) as RDB.
  pose proof (bv_unsigned_in_range _ b) as BR8. unfold bv_modulus in BR8. change (2 ^ Z.of_N 8) with 256 in BR8.
  unfold glk_msAU.
  zstep.
  zstep. zstep. zstep.
  destruct OK1 as [K0 | (K1 & K2)]; [subst k1; zstep; if_false |].
  2: rewrite (sxb_smallL k1) by lia.
  2: zstep.
  2: brF_t BR.
  2: zstep.
  2: replace (Z.land (ni + 3) 7) with ((ni + 3) mod 8)
       by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  2: assert (R4 : 0 <= (ni + 3) mod 8 < 8) by (apply Z.mod_pos_bound; lia).
  2: zstep.
  2: lazymatch goal with
     | |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
         replace c with true by (symmetry; apply lts_ltL; lia); cbv iota
     end.
  all: zstep.
  all: zstep.
  all: zstep.
  all: brF_f BB.
  all: zstep.
  all: zstep.
  all: apply evtF_done.
  all: eexists.
  all: reflexivity.
Qed.



Lemma gz_look_sniff_byte3_no_walkAU :
  forall (s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (b : byte)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p ni B : Z) (bs : list byte) (RNG : footprint) (SP : Z),
    nrl_fpA RNG 112 SP -> glk_in_factsAU m RNG B bs -> B <= ni /\ ni + 3 < B + Z.of_nat (length bs) ->
    nth_error bs (Z.to_nat (ni + 3 - B)) = Some b -> 31 < bv_unsigned b ->
    evtF psegsAUS RNG
      (fun ms' => exists a4' : word,
         ms' = glk_msAU (AddrAUS.f_gz_look + 1136) p s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2
                        (Z_to_bv 64 (bv_unsigned b)) (Z_to_bv 64 31) a2 a3 a4' a5 a6 a7 t3 t4 t5 t6 F fc m SP)
      (glk_msAU (AddrAUS.f_gz_look + 1028) p s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 (Z_to_bv 64 ni) a1
                a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 b F fc m p ni B bs RNG SP
         (RIMG & RSTK) (ARR & SZB & RVB & FPBB & FPSB) (HX0 & HX1) NB BV.
  assert (HX : B <= ni + 3 < B + Z.of_nat (length bs)) by lia.
  assert (B0 : 0 <= B /\ B + Z.of_nat (length bs) <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RVB; lia).
  destruct (shz_rdL m B (Z.of_nat (length bs)) (ni + 3) ltac:(lia) ltac:(lia) SZB HX) as (k1 & RD1 & OK1).
  pose proof (FPSB (ni + 3) HX) as FS1.
  pose proof (u8arr_read psegsAUS m B bs (ni + 3 - B) b (wa (ni + 3)) ARR NB ltac:(lia) ltac:(f_equal; lia)) as RDB.
  pose proof (bv_unsigned_in_range _ b) as BR8. unfold bv_modulus in BR8. change (2 ^ Z.of_N 8) with 256 in BR8.
  unfold glk_msAU.
  zstep.
  zstep. zstep. zstep.
  destruct OK1 as [K0 | (K1 & K2)]; [subst k1; zstep; if_false |].
  2: rewrite (sxb_smallL k1) by lia.
  2: zstep.
  2: brF_t BR.
  2: zstep.
  2: replace (Z.land (ni + 3) 7) with ((ni + 3) mod 8)
       by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  2: assert (R4 : 0 <= (ni + 3) mod 8 < 8) by (apply Z.mod_pos_bound; lia).
  2: zstep.
  2: lazymatch goal with
     | |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
         replace c with true by (symmetry; apply lts_ltL; lia); cbv iota
     end.
  all: zstep.
  all: zstep.
  all: zstep.
  all: brF_t BB.
  all: apply evtF_done.
  all: eexists.
  all: reflexivity.
Qed.



Lemma gz_look_copy_call_walkAU :
  forall (s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (ow niw old : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (RNG : footprint) (SP lo : Z)
         (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word) (j' : list byte),
    glk_st_preAU p m RNG SP lo (glk_savedAU j' s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    rw_cells psegsAUS m (p + 56) [C8 ow] -> rw_cells psegsAUS m (p + 8) [C8 old] ->
    rw_cells psegsAUS m (p + 136) [C8 niw] ->
    evtF psegsAUS RNG
      (fun ms' => exists (a4' : word) (m' : mem),
         ms' = glk_msAU AddrAUS.f___asan_memcpy p s2 s3 s4 s5 s7 s8 s9 s10 s11
                        (Z_to_bv 64 (AddrAUS.f_gz_look + 1204)) gp tp t0 t1 t2 ow niw a2
                        (Z_to_bv 64 (shadow_of p + 17)) a4' a5 a6 a7 t3 t4 t5 t6 F fc m' SP
         /\ rw_cells psegsAUS m' (p + 8) [C8 ow]
         /\ munch [(p + 8, p + 16)] m m'
         /\ glk_st_postAU m m' SP lo (glk_savedAU j' s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra'))
      (glk_msAU (AddrAUS.f_gz_look + 1136) p s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 a0 a1 a2
                (Z_to_bv 64 (Z.shiftr p 3 + 17)) a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s2 s3 s4 s5 s7 s8 s9 s10 s11 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 ow niw old F fc m p RNG SP lo
         ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' j'
         ((AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & (FPB & FPS)) CO CX CN.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  pose proof (munch_refl [(p + 8, p + 16)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  gl_fr p SP AL SZ RV FPS FR SPL.
   
  zstep. zstep. zstep. vsh p 56 SV ESV. shz_rd SZ 7.
  zstep. zstep. if_false.
  zstep. zstep. zstep. vsh p 8 SV ESV. shz_rd SZ 1.
  zstep. zstep. if_false.
   
  zstep.
  zstep.
   
  zstep. replace (Z.shiftr p 3 + 17 + SHB) with (SV + 17) by (unfold id in ESV; lia). shz_rd SZ 17.
  zstep. zstep. if_false.
  zstep. zstep.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold glk_msAU, glk_st_postAU, glk_savedAU, shadow_of.
  do 2 eexists. split; [reflexivity|].
  split; [exact CX|]. split; [exact MU|]. split; [exact FR|]. split; [exact MI|]. split; [exact ST| exact WM].
Qed.
