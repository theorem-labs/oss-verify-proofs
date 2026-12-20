(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Malloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCloseSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.   
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.


Local Lemma word_of_unsignedA : forall (a : word) p, bv_unsigned a = p -> a = Z_to_bv 64 p.
Proof. intros a p H. rewrite <- H. symmetry. apply Z_to_bv_bv_unsigned. Qed.

Local Lemma word_rangeA : forall (a : word) p, bv_unsigned a = p -> 0 <= p < 2 ^ 64.
Proof. intros a p H. rewrite <- H. pose proof (bv_unsigned_in_range _ a) as R. unfold bv_modulus in R. exact R. Qed.


Local Lemma munch_frame_postA : forall (m m' : word -> option byte) (l h : Z), munch [(l, h)] m m' ->
  forall a, 0 <= a < 2 ^ 64 -> ~ (l <= a < h) -> m' (wa a) = m (wa a).
Proof. intros m m' l h MU a Ha Hn. apply MU. rewrite wa_unsigned by lia. cbn [outside]. split; [lia | exact I]. Qed.

Local Lemma shr3_off : forall x k r, x mod 8 = 0 -> 0 <= x -> 0 <= k -> 0 <= r < 8 ->
  Z.shiftr (x + (8 * k + r)) 3 = Z.shiftr x 3 + k.
Proof.
  intros x k r Hm Hx Hk Hr. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

Local Lemma zeros_nth : forall (n : nat) i, (i < n)%nat -> nth_error (repeat (Z_to_bv 8 0) n) i = Some (Z_to_bv 8 0).
Proof. intros n i H. apply nth_error_repeat. exact H. Qed.


Local Lemma land7_al8 : forall a, 0 <= a -> a mod 8 = 0 -> Z.land a 7 = 0.
Proof. intros a Ha H. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. change (2 ^ 3) with 8. exact H. Qed.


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

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Spec Require CloseMismatchSpecAU.
Lemma r_mismatch : CloseMismatchSpecAU.call true.
Proof.
  unfold CloseMismatchSpecAU.call. cbn iota.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m p RNG lo Ha P0 CM MI ST GEO FP APART (GOT & SHV) (AL & SZ & RV) (FPB & FPS).
    pose proof (word_rangeA a0 p Ha) as PR. pose proof (word_of_unsignedA a0 p Ha) as A0. subst a0.
    pose proof (word_rangeA sp _ eq_refl) as SPR. pose proof (word_of_unsignedA sp _ eq_refl) as SPE.
    remember (bv_unsigned sp) as spz eqn:Espz. subst sp.
    destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
    pose proof (munch_refl [(spz - 32, spz)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    unfold GZ_READ, GZ_WRITE in CM.
      unfold A_SHGOT, A_SHVAR in GOT, SHV.
      pose proof (nshz_248 p ltac:(lia) AL) as N31.
      unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
      rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
      assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
      assert (P24 : 0 < p /\ p + 248 <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RV; lia).
      
      assert (SV1 : Z.shiftr p 3 + SHB + 31 <= spz - 32).
      { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. lia. }
      assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
      assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB).
      { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. lia. }
      set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
      unfold HIGHMEM_LO in SPL.
      
      zstep. carve_frame 32%nat ST. zstep. zstep. zstep. zstep. zstep. zstep. zstep. brF_f K0. clear K0.
      
      zstep. rewrite (land7_al8 p ltac:(lia) AL). zstep. brF_f Bal. clear Bal.
      
      zstep. zstep. zstep. zstep. zstep. zstep. vsh p 24 SV ESV. shz_rd SZ 3.
      
      zstep. zstep. if_false.
      
      zstep. rewrite sx32_small by lia. zstep. zstep. zstep. brF_t Bm. clear Bm.
      zstep. zstep. zstep. zstep. zstep. release_frame FR ST spz. zstep.
      apply evtF_done. unfold CloseMismatchSpecAU.post.
      do 4 eexists. split; [reflexivity|]. rewrite <- Espz.
      exact (conj MU (conj WM (conj MI ST))).
Qed.
Lemma w_mismatch : CloseMismatchSpecAU.call false.
Proof.
  unfold CloseMismatchSpecAU.call. cbn iota.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m p RNG lo Ha P0 CM MI ST GEO FP APART (GOT & SHV) (AL & SZ & RV) (FPB & FPS).
    pose proof (word_rangeA a0 p Ha) as PR. pose proof (word_of_unsignedA a0 p Ha) as A0. subst a0.
    pose proof (word_rangeA sp _ eq_refl) as SPR. pose proof (word_of_unsignedA sp _ eq_refl) as SPE.
    remember (bv_unsigned sp) as spz eqn:Espz. subst sp.
    destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
    pose proof (munch_refl [(spz - 32, spz)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    unfold GZ_READ, GZ_WRITE in CM.
      unfold A_SHGOT, A_SHVAR in GOT, SHV.
      pose proof (nshz_248 p ltac:(lia) AL) as N31.
      unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
      rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
      assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
      assert (P24 : 0 < p /\ p + 248 <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RV; lia).
      
      assert (SV1 : Z.shiftr p 3 + SHB + 31 <= spz - 32).
      { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. lia. }
      assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
      assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB).
      { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. lia. }
      set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
      unfold HIGHMEM_LO in SPL.
      
      zstep. carve_frame 32%nat ST. zstep. zstep. zstep. zstep. zstep. zstep. zstep. brF_f K0. clear K0.
      
      zstep. rewrite (land7_al8 p ltac:(lia) AL). zstep. brF_f Bal. clear Bal.
      
      zstep. zstep. zstep. zstep. zstep. zstep. vsh p 24 SV ESV. shz_rd SZ 3.
      
      zstep. zstep. if_false.
      
      zstep. rewrite sx32_small by lia. zstep. zstep. zstep. brF_t Bm. clear Bm.
      zstep. zstep. zstep. zstep. zstep. release_frame FR ST spz. zstep.
      apply evtF_done. unfold CloseMismatchSpecAU.post.
      do 4 eexists. split; [reflexivity|]. rewrite <- Espz.
      exact (conj MU (conj WM (conj MI ST))).
Qed.
