(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Malloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation rng := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng.
#[local] Abbreviation evtF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

 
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

 
Definition nrl_geoA (K sp lo : Z) : Prop :=
  lo + K <= sp /\ sp mod 16 = 0 /\ sp <= 2 ^ 47 /\ HIGHMEM_LO <= sp - K /\ AddrAS.img_hi <= lo.

 
Definition nrl_fpA (RNG : footprint) (K sp : Z) : Prop :=
  rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) /\ rng RNG (sp - K) K.

 
Definition gzfread_nr_postA (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
    (fc : bv 32) (a1 a2 a3 a7 t0 t1 t2 t3 t4 t5 t6 : word) (m : mem) (lo : Z) : machine_state -> Prop :=
  fun ms' => exists (a4' a5' a6' : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1 a2 a3 a4' a5' a6' a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegsAS)
    /\ (forall x : word, ~ (bv_unsigned sp - 64 <= bv_unsigned x < bv_unsigned sp) -> m' x = m x)
    /\ mem_inv psegsAS m' /\ stk psegsAS m' lo (bv_unsigned sp) /\ wmono psegsAS m m'.

 
Definition gzungetc_nr_postA (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
    (fc : bv 32) (a2 a3 a4 a5 a6 a7 t0 t1 t2 t3 t4 t5 t6 : word) (m : mem) (lo : Z) : machine_state -> Prop :=
  fun ms' => exists (a1' : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (-1)) a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegsAS)
    /\ (forall x : word, ~ (bv_unsigned sp - 192 <= bv_unsigned x < bv_unsigned sp) -> m' x = m x)
    /\ mem_inv psegsAS m' /\ stk psegsAS m' lo (bv_unsigned sp) /\ wmono psegsAS m m'.

Section Leaf.
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.

   
  Lemma gzrepA_mode_cellA : forall m L p g, GzStateA.gzrepA gz_defrep gz_infrep m L p g ->
    rw_cells psegsAS m (p + 24) [C4 (Z_to_bv 64 (gz_mode g))] /\ (gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE)
    /\ gz_blkA m p.
  Proof.
    intros m L p g (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                    & BS & CL & LP1 & LP2 & LZ1 & LZ2 & RG & RS & BF & MD & AP & BK).
    split; [| split; [exact MD | exact BK]].
    unfold gz_cells in CL.
    apply (proj1 (Malloc_ifaceP.rw_cells_app psegsAS m p [c4 (gz_have g); CB 4 pad1; c8 (if gz_next_live g then oa + gz_next g else nx);
                                                          c8 (gz_pos g)] _)) in CL.
    destruct CL as [_ CL]. cbn [cells_size csize c4 c8] in CL.
    replace (p + Z.of_nat (4 + (4 + (8 + (8 + 0))))) with (p + 24) in CL by lia.
    apply (proj1 (Malloc_ifaceP.rw_cells_app psegsAS m (p + 24) [C4 (Z_to_bv 64 (gz_mode g))] _)) in CL.
    exact (proj1 CL).
  Qed.

   
  Theorem gzfread_nr_walkA :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (L : N -> option ablk3) (p : Z) (g : gzst)
           (RNG : footprint) (lo : Z),
      bv_unsigned a3 = p ->
      gz_mode g <> GZ_READ ->
      GzStateA.gzrepA gz_defrep gz_infrep m L p g ->
      mem_inv psegsAS m -> stk psegsAS m lo (bv_unsigned sp) ->
      nrl_geoA 64 (bv_unsigned sp) lo -> nrl_fpA RNG 64 (bv_unsigned sp) ->
      (p + 248 <= bv_unsigned sp - 64 \/ bv_unsigned sp <= p) ->    
      (p = 0 \/ (shbase_ok psegsAS m /\ gz_fpA RNG p)) ->
      evtF psegsAS RNG
        (gzfread_nr_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a1 a2 a3 a7 t0 t1 t2 t3 t4 t5 t6 m lo)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAS.f_gzfread) fc None m (seg_rom psegsAS)).
  Proof.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m L p g RNG lo Ha Hmd HR MI ST GEO FP APART PRE.
    pose proof (word_rangeA a3 p Ha) as PR. pose proof (word_of_unsignedA a3 p Ha) as A3. subst a3.
    pose proof (word_rangeA sp _ eq_refl) as SPR. pose proof (word_of_unsignedA sp _ eq_refl) as SPE.
    remember (bv_unsigned sp) as spz eqn:Espz. subst sp.
    destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
    pose proof (munch_refl [(spz - 64, spz)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    destruct (Z.eqb_spec p 0) as [P0 | P0].
    -  
      subst p. clear PRE. unfold HIGHMEM_LO in SPL.
      zstep. carve_frame 64%nat ST. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. brF_t K0. clear K0.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST spz. zstep.
      apply evtF_done. unfold gzfread_nr_postA.
      do 4 eexists. split; [reflexivity|]. rewrite <- Espz.
      split; [intros x Hn; apply (munch_frame_postA _ _ _ _ MU x); lia|]. split; [exact MI|]. split; [exact ST| exact WM].
    - destruct PRE as [PZ | ((GOT & SHV) & (FPB & FPS))]; [contradiction|].
      destruct (gzrepA_mode_cellA m L p g HR) as (CM & MD & (AL & SZ & RV)).
      assert (MO : gz_mode g = GZ_WRITE) by (destruct MD as [E | E]; [contradiction | exact E]).
      rewrite MO in CM. unfold GZ_WRITE in CM.
      unfold A_SHGOT, A_SHVAR in GOT, SHV.
      pose proof (nshz_248 p ltac:(lia) AL) as N31.
      unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
      rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
      assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
      assert (P24 : 0 < p /\ p + 248 <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RV; lia).
       
      assert (SV1 : Z.shiftr p 3 + SHB + 31 <= spz - 64).
      { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. lia. }
      assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
      assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB).
      { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. lia. }
      set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
      unfold HIGHMEM_LO in SPL.
       
      zstep. carve_frame 64%nat ST. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. brF_f K0. clear K0.
       
      zstep. zstep. zstep. zstep. zstep. zstep. vsh p 24 SV ESV. shz_rd SZ 3.
       
      zstep. zstep. if_false.
       
      zstep. rewrite sx32_small by lia. zstep. zstep. zstep. brF_t Bm. clear Bm.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST spz. zstep.
      apply evtF_done. unfold gzfread_nr_postA.
      do 4 eexists. split; [reflexivity|]. rewrite <- Espz.
      split; [intros x Hn; apply (munch_frame_postA _ _ _ _ MU x); lia|]. split; [exact MI|]. split; [exact ST| exact WM].
  Qed.

   
  Lemma gzungetc_nr_nullA :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (RNG : footprint) (lo : Z),
      bv_unsigned a1 = 0 ->
      mem_inv psegsAS m -> stk psegsAS m lo (bv_unsigned sp) ->
      nrl_geoA 192 (bv_unsigned sp) lo -> nrl_fpA RNG 192 (bv_unsigned sp) ->
      evtF psegsAS RNG
        (gzungetc_nr_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a2 a3 a4 a5 a6 a7 t0 t1 t2 t3 t4 t5 t6 m lo)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAS.f_gzungetc) fc None m (seg_rom psegsAS)).
  Proof.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m RNG lo Ha MI ST GEO FP.
    pose proof (word_of_unsignedA a1 0 Ha) as A1. subst a1.
    pose proof (word_rangeA sp _ eq_refl) as SPR. pose proof (word_of_unsignedA sp _ eq_refl) as SPE.
    remember (bv_unsigned sp) as spz eqn:Espz. subst sp.
    destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
    pose proof (munch_refl [(spz - 192, spz)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    unfold HIGHMEM_LO in SPL.
    zstep. carve_frame 192%nat ST.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. brF_t K0. clear K0.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    release_frame FR ST spz. zstep.
    apply evtF_done. unfold gzungetc_nr_postA.
    do 2 eexists. split; [reflexivity|]. rewrite <- Espz.
    split; [intros x Hn; apply (munch_frame_postA _ _ _ _ MU x); lia|]. split; [exact MI|]. split; [exact ST| exact WM].
  Qed.

   
  Lemma gzungetc_nr_modeA :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (L : N -> option ablk3) (p : Z) (g : gzst)
           (RNG : footprint) (lo : Z),
      bv_unsigned a1 = p -> p <> 0 ->
      gz_mode g <> GZ_READ ->
      GzStateA.gzrepA gz_defrep gz_infrep m L p g ->
      mem_inv psegsAS m -> stk psegsAS m lo (bv_unsigned sp) ->
      nrl_geoA 192 (bv_unsigned sp) lo -> nrl_fpA RNG 192 (bv_unsigned sp) ->
      (p + 248 <= bv_unsigned sp - 192 \/ bv_unsigned sp <= p) ->
      shbase_ok psegsAS m -> gz_fpA RNG p ->
      evtF psegsAS RNG
        (gzungetc_nr_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a2 a3 a4 a5 a6 a7 t0 t1 t2 t3 t4 t5 t6 m lo)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAS.f_gzungetc) fc None m (seg_rom psegsAS)).
  Proof.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m L p g RNG lo Ha P0 Hmd HR MI ST GEO FP APART (GOT & SHV) (FPB & FPS).
    pose proof (word_rangeA a1 p Ha) as PR. pose proof (word_of_unsignedA a1 p Ha) as A1. subst a1.
    pose proof (word_rangeA sp _ eq_refl) as SPR. pose proof (word_of_unsignedA sp _ eq_refl) as SPE.
    remember (bv_unsigned sp) as spz eqn:Espz. subst sp.
    destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
    pose proof (munch_refl [(spz - 192, spz)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    destruct (gzrepA_mode_cellA m L p g HR) as (CM & MD & (AL & SZ & RV)).
    assert (MO : gz_mode g = GZ_WRITE) by (destruct MD as [E | E]; [contradiction | exact E]).
    rewrite MO in CM. unfold GZ_WRITE in CM.
    unfold A_SHGOT, A_SHVAR in GOT, SHV.
    pose proof (nshz_248 p ltac:(lia) AL) as N31.
    unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
    rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (P24 : 0 < p /\ p + 248 <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RV; lia).
    assert (SV1 : Z.shiftr p 3 + SHB + 31 <= spz - 192).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    unfold HIGHMEM_LO in SPL.
     
    zstep. carve_frame 192%nat ST.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. brF_f K0. clear K0. zstep. zstep.
     
    zstep. zstep. zstep. zstep. zstep. zstep. vsh p 24 SV ESV. shz_rd SZ 3.
     
    zstep. zstep. if_false.
     
    zstep. rewrite sx32_small by lia. zstep. zstep. zstep. brF_t Bm. clear Bm.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    release_frame FR ST spz. zstep.
    apply evtF_done. unfold gzungetc_nr_postA.
    do 2 eexists. split; [reflexivity|]. rewrite <- Espz.
    split; [intros x Hn; apply (munch_frame_postA _ _ _ _ MU x); lia|]. split; [exact MI|]. split; [exact ST| exact WM].
  Qed.

   
  Theorem gzungetc_nr_walkA :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (L : N -> option ablk3) (p : Z) (g : gzst)
           (RNG : footprint) (lo : Z),
      bv_unsigned a1 = p ->
      gz_mode g <> GZ_READ ->
      GzStateA.gzrepA gz_defrep gz_infrep m L p g ->
      mem_inv psegsAS m -> stk psegsAS m lo (bv_unsigned sp) ->
      nrl_geoA 192 (bv_unsigned sp) lo -> nrl_fpA RNG 192 (bv_unsigned sp) ->
      (p + 248 <= bv_unsigned sp - 192 \/ bv_unsigned sp <= p) ->    
      (p = 0 \/ (shbase_ok psegsAS m /\ gz_fpA RNG p)) ->
      evtF psegsAS RNG
        (gzungetc_nr_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a2 a3 a4 a5 a6 a7 t0 t1 t2 t3 t4 t5 t6 m lo)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAS.f_gzungetc) fc None m (seg_rom psegsAS)).
  Proof.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m L p g RNG lo Ha Hmd HR MI ST GEO FP APART PRE.
    destruct (Z.eqb_spec p 0) as [P0 | P0].
    - rewrite P0 in Ha. exact (gzungetc_nr_nullA ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                        s11 t3 t4 t5 t6 F fc m RNG lo Ha MI ST GEO FP).
    - destruct PRE as [PZ | (SB & FB)]; [contradiction|].
      exact (gzungetc_nr_modeA ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
               t5 t6 F fc m L p g RNG lo Ha P0 Hmd HR MI ST GEO FP APART SB FB).
  Qed.
End Leaf.
