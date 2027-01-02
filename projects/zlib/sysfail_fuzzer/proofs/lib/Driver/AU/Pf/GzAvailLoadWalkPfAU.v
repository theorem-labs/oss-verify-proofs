(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocate GzAvailLoadWalkPfAU to the zlib scripted driver library. *)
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

 
Definition gav_savedAU (s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].



Definition gav_midAU (m : mem) (RNG : footprint) (SP lo : Z) (fr : list cell) : Prop :=
  rw_cells psegsAUS m (SP + -80) fr /\ stk psegsAUS m lo (SP + -80) /\ mem_inv psegsAUS m
  /\ nrl_geoA 80 SP lo /\ nrl_fpA RNG 80 SP.

 
Definition gav_ret_postAU (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (SP lo : Z) : machine_state -> Prop :=
  fun ms' =>
    ms' = MS (mkR ra (Z_to_bv 64 SP) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m (seg_rom psegsAUS)
    /\ stk psegsAUS m lo SP.

 
Lemma gz_avail_exit_walkAU :
  forall (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (SP lo : Z) (RNG : footprint) (j : list byte)
         (ra' s0' s1' s2' s3' s4' s5' s6' : word),
    gav_midAU m RNG SP lo (CB 16 j :: gav_savedAU s6' s5' s4' s3' s2' s1' s0' ra') ->
    evtF psegsAUS RNG
      (gav_ret_postAU ra' gp tp t0 t1 t2 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5' s6' s7 s8 s9 s10 s11
                      t3 t4 t5 t6 F fc m SP lo)
      (MS (mkR ra (Z_to_bv 64 (SP + -80)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gz_avail + 500)) fc None m (seg_rom psegsAUS)).
Proof.
  intros ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m SP lo RNG j ra' s0' s1' s2' s3' s4' s5' s6' (FR & ST & MI & GEO & FP).
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  unfold HIGHMEM_LO in SPL. unfold gav_savedAU in FR.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  zstep. release_frame FR ST SP. zstep.
  apply evtF_done. unfold gav_ret_postAU. split; [reflexivity | exact ST].
Qed.



Definition gav_load_preAU (a0 sp : word) (p err ain nin inp : Z) (m : mem) (RNG : footprint) (lo : Z) : Prop :=
  bv_unsigned a0 = p /\ (err = 0 \/ err = -5) /\ 0 <= ain < 2 ^ 31
  /\ rw_cells psegsAUS m (p + 120) [C4 (Z_to_bv 64 err)] /\ rw_cells psegsAUS m (p + 88) [C4 (Z_to_bv 64 0)]
  /\ rw_cells psegsAUS m (p + 144) [C4 (Z_to_bv 64 ain)] /\ rw_cells psegsAUS m (p + 136) [C8 (Z_to_bv 64 nin)]
  /\ rw_cells psegsAUS m (p + 48) [C8 (Z_to_bv 64 inp)]
  /\ gz_blkA m p /\ mem_inv psegsAUS m /\ stk psegsAUS m lo (bv_unsigned sp)
  /\ nrl_geoA 80 (bv_unsigned sp) lo /\ nrl_fpA RNG 80 (bv_unsigned sp)
  /\ (p + 248 <= bv_unsigned sp - 80 \/ bv_unsigned sp <= p)
  /\ shbase_ok psegsAUS m /\ gz_fpA RNG p.



Definition gav_at_msAU (pc p : Z) (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state :=
  MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 (p + 144)) (Z_to_bv 64 (p + 48)) (Z_to_bv 64 p) a1 a2 a3 a4 a5 a6 a7
          (Z_to_bv 64 (p + 136)) (Z_to_bv 64 SHB) (Z_to_bv 64 (Z.shiftr p 3 + 17)) (Z_to_bv 64 (shadow_of p + 18))
          s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
     F (Z_to_bv 64 pc) fc None m (seg_rom psegsAUS).



Definition gav_join_postAU (p : Z) (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z) : machine_state -> Prop :=
  fun ms' => exists (a1' a2' a3' a4' a5' a6' a7' : word) (j : list byte) (m' : mem),
    ms' = gav_at_msAU (AddrAUS.f_gz_avail + 344) p ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2
            a1' a2' a3' a4' a5' a6' a7' s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m'
    /\ rw_cells psegsAUS m' (bv_unsigned sp + -80) (CB 16 j :: gav_savedAU s6 s5 s4 s3 s2 s1 s0 ra)
    /\ munch [(bv_unsigned sp - 80, bv_unsigned sp)] m m'
    /\ mem_inv psegsAUS m' /\ stk psegsAUS m' lo (bv_unsigned sp + -80) /\ wmono psegsAUS m m'.

 
Local Ltac gl_start PRE :=
  destruct PRE as (Ha & ERR & AIN & CE & CF & CA & CN & CI & (AL & SZ & RV) & MI & ST & GEO & FP & APART
                   & (GOT & SHV) & (FPB & FPS));
  match type of Ha with bv_unsigned ?a0 = ?p =>
    pose proof (word_rangeL a0 p Ha) as PR; pose proof (word_of_unsignedL a0 p Ha) as A0; subst a0 end;
  match type of ST with stk _ _ _ (bv_unsigned ?sp) =>
    pose proof (word_rangeL sp _ eq_refl) as SPR; pose proof (word_of_unsignedL sp _ eq_refl) as SPE;
    remember (bv_unsigned sp) as spz eqn:Espz; subst sp end;
  destruct GEO as (LO & SP16 & SPH & SPL & IL); destruct FP as (RIMG & RSTK);
  unfold A_SHGOT, A_SHVAR in GOT, SHV;
  match type of AL with ?p mod 8 = 0 =>
    match type of ST with stk _ ?m _ ?z =>
    pose proof (munch_refl [(z - 80, z)] m) as MU; pose proof (wmono_refl psegsAUS m) as WM;
    pose proof (nshz_248 p ltac:(lia) AL) as N31;
    unfold shz0 in SZ; rewrite N31 in SZ; unfold shadow_of in SZ;
    rewrite N31 in FPS; unfold shadow_of in FPS; change (Z.of_nat 31) with 31 in FPS;
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity);
    assert (P24 : 0 <= p /\ p + 248 <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RV; lia);
    assert (SV1 : Z.shiftr p 3 + SHB + 31 <= z - 80)
      by (unfold amem_rng, SHB, HIGHMEM_LO in *; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
          Z.div_mod_to_equations; lia);
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB)
      by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia);
    assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB)
      by (unfold amem_rng, SHB, HIGHMEM_LO in *; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
          Z.div_mod_to_equations; lia);
    set (SV := Z.shiftr p 3 + SHB) in *; assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity; clearbody SV
    end
  end;
  unfold HIGHMEM_LO in SPL.



Local Ltac gl_frame1 ST FR :=
  zstep; carve_frame 80%nat ST;
  apply (rw_cells_split_CB psegsAUS _ _ [] 80 _ [] [16; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity];
  cbn [mk_CB_cells app] in FR.
Local Ltac gl_frame2 p AL :=
  zstep; rewrite (land7_al8L p ltac:(lia) AL); zstep; (let B := fresh "B" in brF_f B; clear B).
Local Ltac gl_frame3 p SV ESV SZ :=
  zstep; zstep; zstep; zstep; zstep; zstep; vsh p 120 SV ESV; shz_rd SZ 15.
Local Ltac gl_frame4 :=
  zstep; zstep; if_false;
  zstep.



Local Ltac gl_eof p SV ESV SZ :=
  zstep; zstep; zstep; vsh p 88 SV ESV; shz_rd SZ 11;
  zstep; zstep; if_false;
  zstep; rewrite (sx32_small 0) by lia; zstep; (let B := fresh "B" in brF_t B; clear B);
  zstep; zstep; zstep; vsh p 144 SV ESV; shz_rd SZ 18;
  zstep; zstep; if_false;
  zstep.

 
Local Ltac gl_join SV ESV Espz FR MU MI ST WM :=
  unfold id in ESV; subst SV;
  apply evtF_done; unfold gav_join_postAU, gav_at_msAU, shadow_of;
  do 9 eexists; rewrite <- Espz;
  split; [reflexivity|];
  split; [exact FR|]; split; [exact MU|]; split; [exact MI|]; split; [exact ST| exact WM].

 
Lemma gz_avail_load_head0_walkAU :
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p err nin inp : Z) (RNG : footprint) (lo : Z),
    gav_load_preAU a0 sp p err 0 nin inp m RNG lo ->
    evtF psegsAUS RNG
      (gav_join_postAU p ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gz_avail) fc None m (seg_rom psegsAUS)).
Proof.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m p err nin inp RNG lo PRE.
  gl_start PRE.
  gl_frame1 ST FR.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  gl_frame2 p AL.
  gl_frame3 p SV ESV SZ.
  gl_frame4.
  destruct ERR as [E | E]; subst err.
  -  
    rewrite (sx32_small 0) by lia. zstep. brF_t B1. clear B1.
    gl_eof p SV ESV SZ.
     
    rewrite (sx32_small 0) by lia. zstep. zstep. zstep. zstep. brF_t B4. clear B4.
    replace (Z.shiftr (p + 136) 3) with (Z.shiftr p 3 + 17) by (rewrite <- (shr3_offL p 17 0) by lia; reflexivity).
    gl_join SV ESV Espz FR MU MI ST WM.
  -  
    rewrite (sx32_small (-5)) by lia. zstep. brF_f B1. clear B1. zstep. zstep. brF_f B2. clear B2.
    gl_eof p SV ESV SZ.
    rewrite (sx32_small 0) by lia. zstep. zstep. zstep. zstep. brF_t B4. clear B4.
    replace (Z.shiftr (p + 136) 3) with (Z.shiftr p 3 + 17) by (rewrite <- (shr3_offL p 17 0) by lia; reflexivity).
    gl_join SV ESV Espz FR MU MI ST WM.
Qed.

 
Lemma gz_avail_load_headq_walkAU :
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p err ain inp : Z) (RNG : footprint) (lo : Z),
    gav_load_preAU a0 sp p err ain inp inp m RNG lo -> ain <> 0 -> 0 <= inp < 2 ^ 64 ->
    evtF psegsAUS RNG
      (gav_join_postAU p ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gz_avail) fc None m (seg_rom psegsAUS)).
Proof.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m p err ain inp RNG lo PRE AN INR.
  gl_start PRE.
  gl_frame1 ST FR.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  gl_frame2 p AL.
  gl_frame3 p SV ESV SZ.
  gl_frame4.
  destruct ERR as [E | E]; subst err.
  - rewrite (sx32_small 0) by lia. zstep. brF_t B1. clear B1.
    gl_eof p SV ESV SZ.
     
    rewrite (sx32_small ain) by lia. zstep. zstep. zstep. zstep. brF_f B4. clear B4.
     
    zstep. zstep. vsh p 48 SV ESV. shz_rd SZ 6.
    zstep. zstep. if_false.
    zstep. vsh p 136 SV ESV. shz_rd SZ 17.
    zstep. zstep. if_false.
    zstep. zstep. zstep. brF_t B5. clear B5.
    replace (Z.shiftr (p + 136) 3) with (Z.shiftr p 3 + 17) by (rewrite <- (shr3_offL p 17 0) by lia; reflexivity).
    gl_join SV ESV Espz FR MU MI ST WM.
  - rewrite (sx32_small (-5)) by lia. zstep. brF_f B1. clear B1. zstep. zstep. brF_f B2. clear B2.
    gl_eof p SV ESV SZ.
    rewrite (sx32_small ain) by lia. zstep. zstep. zstep. zstep. brF_f B4. clear B4.
    zstep. zstep. vsh p 48 SV ESV. shz_rd SZ 6.
    zstep. zstep. if_false.
    zstep. vsh p 136 SV ESV. shz_rd SZ 17.
    zstep. zstep. if_false.
    zstep. zstep. zstep. brF_t B5. clear B5.
    replace (Z.shiftr (p + 136) 3) with (Z.shiftr p 3 + 17) by (rewrite <- (shr3_offL p 17 0) by lia; reflexivity).
    gl_join SV ESV Espz FR MU MI ST WM.
Qed.

 
Local Lemma zx32_smallL : forall e, 0 <= e < 2 ^ 32 -> zx32 (Z_to_bv 64 e) = Z_to_bv 64 e.
Proof.
  intros e He. unfold zx32. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2 ^ 64).
  rewrite (Z.mod_small e (2 ^ 64)) by lia. rewrite Z.mod_small by lia. reflexivity.
Qed.

 
Local Lemma swrap32_smallL : forall e, - 2 ^ 31 <= e < 2 ^ 31 -> bv_swrap 32 e = e.
Proof.
  intros e He. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.

 
Lemma gz_avail_load_fail_walkAU :
  forall (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (SP lo : Z) (RNG : footprint) (j : list byte)
         (ra' s0' s1' s2' s3' s4' s5' s6' : word),
    gav_midAU m RNG SP lo (CB 16 j :: gav_savedAU s6' s5' s4' s3' s2' s1' s0' ra') ->
    evtF psegsAUS RNG
      (gav_ret_postAU ra' gp tp t0 t1 t2 s0' s1' (Z_to_bv 64 (-1)) (Z_to_bv 64 (-1)) a2 a3 a4 a5 a6 a7 s2' s3' s4' s5'
                      s6' s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m SP lo)
      (MS (mkR ra (Z_to_bv 64 (SP + -80)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (-1)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
               s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gz_avail + 436)) fc None m (seg_rom psegsAUS)).
Proof.
  intros ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m SP lo RNG j ra' s0' s1' s2' s3' s4' s5' s6' MID.
  pose proof MID as (FR & ST & MI & GEO & FP).
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  unfold HIGHMEM_LO in SPL.
   
  zstep. zstep. zstep. try if_true.
  eapply gz_avail_exit_walkAU. exact MID.
Qed.



Definition gav_done_preAU (p ain nin inp got : Z) (m : mem) (RNG : footprint) (SP lo : Z) (j : list byte)
    (sv : list cell) : Prop :=
  0 <= ain /\ 0 <= got /\ ain + got < 2 ^ 31
  /\ rw_cells psegsAUS m (p + 144) [C4 (Z_to_bv 64 ain)] /\ rw_cells psegsAUS m (p + 136) [C8 (Z_to_bv 64 nin)]
  /\ rw_cells psegsAUS m (p + 48) [C8 (Z_to_bv 64 inp)]
  /\ gz_blkA m p /\ gav_midAU m RNG SP lo (CB 12 j :: C4 (Z_to_bv 64 got) :: sv)
  /\ (p + 248 <= SP - 80 \/ SP <= p) /\ gz_fpA RNG p.



Definition gav_done_postAU (p ain inp got : Z)
    (ra gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (SP lo : Z) : machine_state -> Prop :=
  fun ms' => exists (a1' : word) (m' : mem),
    ms' = MS (mkR ra (Z_to_bv 64 SP) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1' a2 a3 a4 a5 a6 a7
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegsAUS)
    /\ rw_cells psegsAUS m' (p + 144) [C4 (Z_to_bv 64 (ain + got))]
    /\ rw_cells psegsAUS m' (p + 136) [C8 (Z_to_bv 64 inp)]
    /\ munch [(p + 144, p + 148); (p + 136, p + 144)] m m'
    /\ mem_inv psegsAUS m' /\ stk psegsAUS m' lo SP /\ wmono psegsAUS m m'.

 
Lemma gz_avail_load_done_walkAU :
  forall (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p ain nin inp got : Z) (RNG : footprint) (SP lo : Z)
         (j : list byte) (ra' s0' s1' s2' s3' s4' s5' s6' : word),
    gav_done_preAU p ain nin inp got m RNG SP lo j (gav_savedAU s6' s5' s4' s3' s2' s1' s0' ra') ->
    evtF psegsAUS RNG
      (gav_done_postAU p ain inp got ra' gp tp t0 t1 t2 s0' s1' a2 a3 a4 a5 a6 a7 s2' s3' s4' s5' s6' s7 s8 s9 s10 s11
                       t3 t4 t5 t6 F fc m SP lo)
      (MS (mkR ra (Z_to_bv 64 (SP + -80)) gp tp t0 t1 t2 (Z_to_bv 64 (p + 144)) (Z_to_bv 64 (p + 48)) (Z_to_bv 64 0)
               a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (p + 136)) (Z_to_bv 64 SHB) (Z_to_bv 64 (Z.shiftr p 3 + 17))
               (Z_to_bv 64 (shadow_of p + 18)) (Z_to_bv 64 (shadow_of p + 6)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gz_avail + 436)) fc None m (seg_rom psegsAUS)).
Proof.
  intros ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m p ain nin inp got RNG SP lo j
         ra' s0' s1' s2' s3' s4' s5' s6'
         (AIN & G0 & AG & CA & CN & CI & (AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & (FPB & FPS)).
  pose proof GEO as GEO0. pose proof FP as FP0.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  pose proof (munch_refl [(p + 144, p + 148); (p + 136, p + 144)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  assert (P24 : 0 <= p /\ p + 248 <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RV; lia).
  pose proof (nshz_248 p ltac:(lia) AL) as N31.
  unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
  rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
  assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
  assert (SV1 : Z.shiftr p 3 + SHB + 31 <= SP - 80)
    by (unfold amem_rng, SHB, HIGHMEM_LO in *; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).
  assert (SV0 : 0 <= Z.shiftr p 3 + SHB)
    by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB)
    by (unfold amem_rng, SHB, HIGHMEM_LO in *; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).
  unfold gav_savedAU in FR.
  unfold shadow_of.
  set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
  unfold HIGHMEM_LO in SPL.
   
  zstep. zstep. zstep. try if_false.
   
  shz_rd SZ 18. zstep.
  zstep. rewrite (sx32_small got) by lia.
  zstep. if_false.
  zstep. rewrite (sx32_small ain) by lia.
  zstep. zstep.
   
  shz_rd SZ 6. zstep. zstep. if_false.
  zstep. replace (Z.shiftr p 3 + 17 + SHB) with (SV + 17) by (unfold id in ESV; lia). shz_rd SZ 17.
  zstep. zstep. if_false.
   
  zstep. zstep.
   
  pose proof (rw_cells_merge psegsAUS _ (SP + -80) [] [CB 12 j; C4 (Z_to_bv 64 got)]
                [C8 s6'; C8 s5'; C8 s4'; C8 s3'; C8 s2'; C8 s1'; C8 s0'; C8 ra'] FR) as MG.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_mono.
  - eapply gz_avail_exit_walkAU. split; [exact MG|]. split; [exact ST|]. split; [exact MI|]. split; [exact GEO0| exact FP0].
  - intros ms' (EQ & ST'). unfold gav_done_postAU. do 2 eexists. split; [exact EQ|].
    split; [exact CA|]. split; [exact CN|]. split; [exact MU|]. split; [exact MI|]. split; [exact ST'| exact WM].
Qed.



Definition gav_tail_preAU (p ain inp size : Z) (m : mem) (RNG : footprint) (SP : Z) : Prop :=
  0 <= ain /\ ain <= size /\ size < 2 ^ 31 /\ 0 < inp /\ inp + ain < 2 ^ 64
  /\ rw_cells psegsAUS m (p + 144) [C4 (Z_to_bv 64 ain)] /\ rw_cells psegsAUS m (p + 48) [C8 (Z_to_bv 64 inp)]
  /\ rw_cells psegsAUS m (p + 40) [C4 (Z_to_bv 64 size)]
  /\ gz_blkA m p /\ nrl_fpA RNG 80 SP /\ gz_fpA RNG p.



Lemma gz_avail_load_call_walkAU :
  forall (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p ain inp size : Z) (RNG : footprint) (SP : Z),
    gav_tail_preAU p ain inp size m RNG SP ->
    evtF psegsAUS RNG
      (fun ms' =>
         ms' = MS (mkR (Z_to_bv 64 (AddrAUS.f_gz_avail + 436)) (Z_to_bv 64 (SP + -80)) gp tp t0 t1 t2
                       (Z_to_bv 64 (p + 144)) (Z_to_bv 64 (p + 48)) (Z_to_bv 64 p) (Z_to_bv 64 (ain + inp))
                       (Z_to_bv 64 (size - ain)) (Z_to_bv 64 (SP + -68)) (Z_to_bv 64 0) a5 a6 a7
                       (Z_to_bv 64 (p + 136)) (Z_to_bv 64 SHB) (Z_to_bv 64 (Z.shiftr p 3 + 17))
                       (Z_to_bv 64 (shadow_of p + 18)) (Z_to_bv 64 (shadow_of p + 6)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 AddrAUS.f_gz_load) fc None m (seg_rom psegsAUS))
      (gav_at_msAU (AddrAUS.f_gz_avail + 344) p ra (Z_to_bv 64 (SP + -80)) gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7
                   s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m).
Proof.
  intros ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m p ain inp size RNG SP
         (AIN & AS & SIZ & IP & IA & CA & CI & CS & (AL & SZ & RV) & (RIMG & RSTK) & (FPB & FPS)).
  assert (P24 : 0 <= p /\ p + 248 <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RV; lia).
  pose proof (nshz_248 p ltac:(lia) AL) as N31.
  unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
  rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
  assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
  assert (SV0 : 0 <= Z.shiftr p 3 + SHB)
    by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  unfold gav_at_msAU, shadow_of.
  set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
   
  zstep. zstep. vsh p 48 SV ESV. shz_rd SZ 6.
  zstep. zstep. if_false.
  shz_rd SZ 18. zstep.
  zstep.
  zstep. if_false.
   
  zstep. rewrite (zx32_smallL ain) by lia.
  zstep.
  zstep. brF_f B1. clear B1.
  zstep. zstep. zstep.
  replace (0 <? inp) with true by (symmetry; apply Z.ltb_lt; lia).
  replace (ain + inp <? 1) with false by (symmetry; apply Z.ltb_ge; lia).
  change (Z.lxor (Z.b2z true) (Z.b2z false)) with 1. change (Z.b2z false) with 0.
  zstep. if_false.
   
  zstep. zstep. zstep. vsh p 40 SV ESV. shz_rd SZ 5.
  zstep. zstep. if_false.
  zstep. rewrite (sx32_small size) by lia.
  zstep. rewrite (swrap32_smallL (size - ain)) by lia.
  zstep. zstep.
  unfold id in ESV. subst SV.
  try replace (SP + -80 + 12) with (SP + -68) by lia.
  apply evtF_done. reflexivity.
Qed.
