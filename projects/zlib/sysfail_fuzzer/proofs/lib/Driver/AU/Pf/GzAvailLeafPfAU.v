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

Local Lemma word_of_unsignedA : forall (a : word) p, bv_unsigned a = p -> a = Z_to_bv 64 p.
Proof. intros a p H. rewrite <- H. symmetry. apply Z_to_bv_bv_unsigned. Qed.

Local Lemma word_rangeA : forall (a : word) p, bv_unsigned a = p -> 0 <= p < 2 ^ 64.
Proof. intros a p H. rewrite <- H. pose proof (bv_unsigned_in_range _ a) as R. unfold bv_modulus in R. exact R. Qed.

Local Lemma munch_frame_postA : forall (m m' : mem) (l h : Z), munch [(l, h)] m m' ->
  forall x : word, ~ (l <= bv_unsigned x < h) -> m' x = m x.
Proof. intros m m' l h MU x Hn. apply MU. cbn [outside]. split; [lia | exact I]. Qed.

Local Lemma shr3_off : forall x k r, x mod 8 = 0 -> 0 <= x -> 0 <= k -> 0 <= r < 8 ->
  Z.shiftr (x + (8 * k + r)) 3 = Z.shiftr x 3 + k.
Proof.
  intros x k r Hm Hx Hk Hr. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

Local Lemma zeros_nth : forall (n : nat) i, (i < n)%nat -> nth_error (repeat (Z_to_bv 8 0) n) i = Some (Z_to_bv 8 0).
Proof. intros n i H. apply nth_error_repeat. exact H. Qed.

 
Local Lemma land7_al8 : forall a, 0 <= a -> a mod 8 = 0 -> Z.land a 7 = 0.
Proof. intros a Ha H. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. change (2 ^ 3) with 8. exact H. Qed.

 
Local Lemma z2bv_wrapA : forall x, Z_to_bv 64 (x + 2 ^ 64) = Z_to_bv 64 x.
Proof.
  intros x. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2 ^ 64).
  rewrite <- Z.add_mod_idemp_r by lia. rewrite Z.mod_same by lia. rewrite Z.add_0_r. reflexivity.
Qed.

Local Ltac vsh x c SV ESV :=
  let k := eval vm_compute in (c / 8) in
  let r := eval vm_compute in (c mod 8) in
  replace (Z.shiftr (x + c) 3) with (Z.shiftr x 3 + k) by (rewrite <- (shr3_off x k r) by lia; reflexivity);
  replace (Z.shiftr x 3 + k + SHB) with (SV + k) by (unfold id in ESV; lia).

Local Ltac shz_rd H k :=
  lazymatch type of H with u8ro ?segs ?m ?B (repeat (Z_to_bv 8 0) ?n) =>
    let RD := fresh "RD" in
    pose proof (u8ro_read segs m B (repeat (Z_to_bv 8 0) n) k (Z_to_bv 8 0) (wa (B + k)) H
                  (zeros_nth n (Z.to_nat k) ltac:(lia)) ltac:(lia) eq_refl) as RD
  end.

 
Definition gz_avail_idle_postA (r : Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
    (fc : bv 32) (a3 a4 a5 a6 a7 t0 t1 t2 t3 t4 t5 t6 : word) (m : mem) (lo : Z) : machine_state -> Prop :=
  fun ms' => exists (a1' a2' : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegsAUS)
    /\ (forall x : word, ~ (bv_unsigned sp - 80 <= bv_unsigned x < bv_unsigned sp) -> m' x = m x)
    /\ mem_inv psegsAUS m' /\ stk psegsAUS m' lo (bv_unsigned sp) /\ wmono psegsAUS m m'.



Definition gz_avail_idle_preA (a0 sp : word) (p err eof : Z) (m : mem) (RNG : footprint) (lo : Z) : Prop :=
  bv_unsigned a0 = p /\ -2 ^ 31 <= err < 2 ^ 31 /\ 0 <= eof < 2 ^ 31
  /\ rw_cells psegsAUS m (p + 120) [C4 (Z_to_bv 64 err)] /\ rw_cells psegsAUS m (p + 88) [C4 (Z_to_bv 64 eof)]
  /\ gz_blkA m p /\ mem_inv psegsAUS m /\ stk psegsAUS m lo (bv_unsigned sp)
  /\ nrl_geoA 80 (bv_unsigned sp) lo /\ nrl_fpA RNG 80 (bv_unsigned sp)
  /\ (p + 248 <= bv_unsigned sp - 80 \/ bv_unsigned sp <= p)
  /\ shbase_ok psegsAUS m /\ gz_fpA RNG p.

 
Local Ltac av_start PRE :=
  destruct PRE as (Ha & ER & EF & CE & CF & (AL & SZ & RV) & MI & ST & GEO & FP & APART & (GOT & SHV) & (FPB & FPS));
  match type of Ha with bv_unsigned ?a0 = ?p =>
    pose proof (word_rangeA a0 p Ha) as PR; pose proof (word_of_unsignedA a0 p Ha) as A0; subst a0 end;
  match type of ST with stk _ _ _ (bv_unsigned ?sp) =>
    pose proof (word_rangeA sp _ eq_refl) as SPR; pose proof (word_of_unsignedA sp _ eq_refl) as SPE;
    remember (bv_unsigned sp) as spz eqn:Espz; subst sp end;
  destruct GEO as (LO & SP16 & SPH & SPL & IL); destruct FP as (RIMG & RSTK);
  unfold A_SHGOT, A_SHVAR in GOT, SHV;
  match type of ST with stk _ ?m _ ?z =>
    pose proof (munch_refl [(z - 80, z)] m) as MU; pose proof (wmono_refl psegsAUS m) as WM end;
  match type of AL with ?p mod 8 = 0 =>
    match type of ST with stk _ _ _ ?z =>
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

 
Local Ltac av_exit :=
  zstep; zstep; zstep; zstep; zstep; zstep; zstep; zstep; zstep.

 
Lemma gz_avail_err_walkAU :
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p err eof : Z) (RNG : footprint) (lo : Z),
    gz_avail_idle_preA a0 sp p err eof m RNG lo -> err <> 0 -> err <> -5 ->
    evtF psegsAUS RNG
      (gz_avail_idle_postA (-1) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a3 a4 a5 a6 a7 t0 t1 t2 t3 t4 t5 t6 m lo)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gz_avail) fc None m (seg_rom psegsAUS)).
Proof.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m p err eof RNG lo PRE E0 E5.
  av_start PRE.
   
  zstep. carve_frame 80%nat ST.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  zstep. rewrite (land7_al8 p ltac:(lia) AL). zstep. brF_f Bal. clear Bal.
  zstep. zstep. zstep. zstep. zstep. zstep. vsh p 120 SV ESV. shz_rd SZ 15.
   
  zstep. zstep. if_false.
  zstep. rewrite (sx32_small err) by lia.
  destruct (Z_lt_le_dec err 0) as [NEG | POS].
  {  
    rewrite <- (z2bv_wrapA err). assert (EW : 0 <= err + 2 ^ 64 < 2 ^ 64) by lia.
    zstep. brF_f B1. clear B1. zstep. zstep. brF_t B2. clear B2.
    zstep. zstep. av_exit. release_frame FR ST spz. zstep.
    apply evtF_done. unfold gz_avail_idle_postA.
    do 3 eexists. split; [reflexivity|]. rewrite <- Espz.
    split; [intros x Hn; apply (munch_frame_postA _ _ _ _ MU x); lia|]. split; [exact MI|]. split; [exact ST| exact WM]. }
  zstep. brF_f B1. clear B1. zstep. zstep. brF_t B2. clear B2.
   
  zstep. zstep. av_exit. release_frame FR ST spz. zstep.
  apply evtF_done. unfold gz_avail_idle_postA.
  do 3 eexists. split; [reflexivity|]. rewrite <- Espz.
  split; [intros x Hn; apply (munch_frame_postA _ _ _ _ MU x); lia|]. split; [exact MI|]. split; [exact ST| exact WM].
Qed.

 
Lemma gz_avail_eof0_walkAU :
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p eof : Z) (RNG : footprint) (lo : Z),
    gz_avail_idle_preA a0 sp p 0 eof m RNG lo -> eof <> 0 ->
    evtF psegsAUS RNG
      (gz_avail_idle_postA 0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a3 a4 a5 a6 a7 t0 t1 t2 t3 t4 t5 t6 m lo)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gz_avail) fc None m (seg_rom psegsAUS)).
Proof.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m p eof RNG lo PRE EN.
  av_start PRE.
  zstep. carve_frame 80%nat ST.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  zstep. rewrite (land7_al8 p ltac:(lia) AL). zstep. brF_f Bal. clear Bal.
  zstep. zstep. zstep. zstep. zstep. zstep. vsh p 120 SV ESV. shz_rd SZ 15.
  zstep. zstep. if_false.
   
  zstep. rewrite (sx32_small 0) by lia. zstep. brF_t B1. clear B1.
   
  zstep. zstep. zstep. vsh p 88 SV ESV. shz_rd SZ 11.
  zstep. zstep. if_false.
  zstep. rewrite (sx32_small eof) by lia. zstep. brF_f B3. clear B3.
   
  zstep. zstep. av_exit. release_frame FR ST spz. zstep.
  apply evtF_done. unfold gz_avail_idle_postA.
  do 3 eexists. split; [reflexivity|]. rewrite <- Espz.
  split; [intros x Hn; apply (munch_frame_postA _ _ _ _ MU x); lia|]. split; [exact MI|]. split; [exact ST| exact WM].
Qed.

 
Lemma gz_avail_eof5_walkAU :
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p eof : Z) (RNG : footprint) (lo : Z),
    gz_avail_idle_preA a0 sp p (-5) eof m RNG lo -> eof <> 0 ->
    evtF psegsAUS RNG
      (gz_avail_idle_postA 0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a3 a4 a5 a6 a7 t0 t1 t2 t3 t4 t5 t6 m lo)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gz_avail) fc None m (seg_rom psegsAUS)).
Proof.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m p eof RNG lo PRE EN.
  av_start PRE.
  zstep. carve_frame 80%nat ST.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  zstep. rewrite (land7_al8 p ltac:(lia) AL). zstep. brF_f Bal. clear Bal.
  zstep. zstep. zstep. zstep. zstep. zstep. vsh p 120 SV ESV. shz_rd SZ 15.
  zstep. zstep. if_false.
   
  zstep. rewrite (sx32_small (-5)) by lia. zstep. brF_f B1. clear B1. zstep. zstep. brF_f B2. clear B2.
  zstep. zstep. zstep. vsh p 88 SV ESV. shz_rd SZ 11.
  zstep. zstep. if_false.
  zstep. rewrite (sx32_small eof) by lia. zstep. brF_f B3. clear B3.
  zstep. zstep. av_exit. release_frame FR ST spz. zstep.
  apply evtF_done. unfold gz_avail_idle_postA.
  do 3 eexists. split; [reflexivity|]. rewrite <- Espz.
  split; [intros x Hn; apply (munch_frame_postA _ _ _ _ MU x); lia|]. split; [exact MI|]. split; [exact ST| exact WM].
Qed.
