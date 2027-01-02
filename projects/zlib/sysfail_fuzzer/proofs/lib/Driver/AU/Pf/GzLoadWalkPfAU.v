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

 
Definition gld_savedAU (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].



Definition gld_midAU (m : mem) (RNG : footprint) (SP lo : Z) (fr : list cell) : Prop :=
  rw_cells psegsAUS m (SP + -128) fr /\ stk psegsAUS m lo (SP + -128) /\ mem_inv psegsAUS m
  /\ nrl_geoA 128 SP lo /\ nrl_fpA RNG 128 SP.

 
Definition gld_ret_postAU (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (SP lo : Z) : machine_state -> Prop :=
  fun ms' =>
    ms' = MS (mkR ra (Z_to_bv 64 SP) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m (seg_rom psegsAUS)
    /\ stk psegsAUS m lo SP.

 
Lemma gz_load_exit_walkAU :
  forall (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (SP lo : Z) (RNG : footprint) (j : list byte)
         (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    gld_midAU m RNG SP lo (CB 24 j :: gld_savedAU s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    evtF psegsAUS RNG
      (gld_ret_postAU ra' gp tp t0 t1 t2 s0' s1' a1 a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5' s6' s7' s8' s9' s10' s11'
                      t3 t4 t5 t6 F fc m SP lo)
      (MS (mkR ra (Z_to_bv 64 (SP + -128)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gz_load + 468)) fc None m (seg_rom psegsAUS)).
Proof.
  intros ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m SP lo RNG j ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' (FR & ST & MI & GEO & FP).
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  unfold HIGHMEM_LO in SPL. unfold gld_savedAU in FR.
  zstep.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  zstep. release_frame FR ST SP. zstep.
  apply evtF_done. unfold gld_ret_postAU. split; [reflexivity | exact ST].
Qed.



Definition gld_entry_preAU (a0 sp : word) (p ag : Z) (m : mem) (RNG : footprint) (lo : Z) : Prop :=
  bv_unsigned a0 = p
  /\ rw_cells psegsAUS m (p + 76) [C4 (Z_to_bv 64 ag)]
  /\ gz_blkA m p /\ mem_inv psegsAUS m /\ stk psegsAUS m lo (bv_unsigned sp)
  /\ nrl_geoA 128 (bv_unsigned sp) lo /\ nrl_fpA RNG 128 (bv_unsigned sp)
  /\ (p + 248 <= bv_unsigned sp - 128 \/ bv_unsigned sp <= p)
  /\ shbase_ok psegsAUS m /\ gz_fpA RNG p.



Definition gld_errno_call_postAU (p : Z) (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                    t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z) : machine_state -> Prop :=
  fun ms' => exists (j : list byte) (m' : mem),
    ms' = MS (mkR (Z_to_bv 64 (AddrAUS.f_gz_load + 120)) (Z_to_bv 64 (bv_unsigned sp + -128)) gp tp t0 t1 t2
                  (Z_to_bv 64 p) a3 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7 s2 (Z_to_bv 64 (p + 76)) a2 a1
                  (Z_to_bv 64 (shadow_of p + 9)) (Z_to_bv 64 SHB) s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 AddrAUS.f___errno_location) fc None m' (seg_rom psegsAUS)
    /\ rw_cells psegsAUS m' (bv_unsigned sp + -128)
         (CB 24 j :: gld_savedAU s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)
    /\ rw_cells psegsAUS m' (p + 76) [C4 (Z_to_bv 64 0)]
    /\ munch [(bv_unsigned sp - 128, bv_unsigned sp); (p + 76, p + 80)] m m'
    /\ mem_inv psegsAUS m' /\ stk psegsAUS m' lo (bv_unsigned sp + -128) /\ wmono psegsAUS m m'.

 
Lemma gz_load_entry_walkAU :
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p ag : Z) (RNG : footprint) (lo : Z),
    gld_entry_preAU a0 sp p ag m RNG lo ->
    evtF psegsAUS RNG
      (gld_errno_call_postAU p ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
         t3 t4 t5 t6 F fc m lo)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gz_load) fc None m (seg_rom psegsAUS)).
Proof.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m p ag RNG lo
         (Ha & CG & (AL & SZ & RV) & MI & ST & GEO & FP & APART & (GOT & SHV) & (FPB & FPS)).
  pose proof (word_rangeL a0 p Ha) as PR. pose proof (word_of_unsignedL a0 p Ha) as A0. subst a0.
  pose proof (word_rangeL sp _ eq_refl) as SPR. pose proof (word_of_unsignedL sp _ eq_refl) as SPE.
  remember (bv_unsigned sp) as spz eqn:Espz. subst sp.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  unfold A_SHGOT, A_SHVAR in GOT, SHV.
  pose proof (munch_refl [(spz - 128, spz); (p + 76, p + 80)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  pose proof (nshz_248 p ltac:(lia) AL) as N31.
  unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
  rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
  assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
  assert (P24 : 0 <= p /\ p + 248 <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RV; lia).
  assert (SV1 : Z.shiftr p 3 + SHB + 31 <= spz - 128)
    by (unfold amem_rng, SHB, HIGHMEM_LO in *; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).
  assert (SV0 : 0 <= Z.shiftr p 3 + SHB)
    by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB)
    by (unfold amem_rng, SHB, HIGHMEM_LO in *; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).
  set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
  unfold HIGHMEM_LO in SPL.
   
  zstep. carve_frame 128%nat ST.
  apply (rw_cells_split_CB psegsAUS _ _ [] 128 _ [] [24; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR;
    [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
   
  zstep.
  zstep. rewrite (land7_al8L p ltac:(lia) AL).
  zstep. brF_f Bal. clear Bal.
  zstep. zstep. zstep.
  zstep. zstep. zstep.
   
  zstep. zstep. zstep. vsh p 76 SV ESV. shz_rd SZ 9.
  zstep. zstep. if_false.
  zstep.
  zstep.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold gld_errno_call_postAU, gld_savedAU, shadow_of.
  do 2 eexists. rewrite <- Espz.
  split; [reflexivity|].
  split; [exact FR|]. split; [exact CG|]. split; [exact MU|]. split; [exact MI|]. split; [exact ST| exact WM].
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

 
Local Lemma nshz_4L : forall E, 0 <= E -> E mod 4 = 0 -> nshz E 4 = 1%nat.
Proof.
  intros E H0 H4. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  replace ((E + 4 - 1) / 8 - E / 8 + 1) with 1 by (Z.div_mod_to_equations; lia). reflexivity.
Qed.

 
Local Lemma land3_al4L : forall a, 0 <= a -> a mod 4 = 0 -> Z.land a 3 = 0.
Proof.
  intros a H0 H. change 3 with (Z.ones 2). rewrite Z.land_ones by lia. change (2 ^ 2) with 4. exact H.
Qed.

Local Lemma land7_28L : forall p, p mod 8 = 0 -> Z.land (p + 28) 7 = 4.
Proof.
  intros p H. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. change (2 ^ 3) with 8.
  Z.div_mod_to_equations. lia.
Qed.



Definition gld_spillAU (p H : Z) : list cell :=
  [C8 (Z_to_bv 64 7); C8 (Z_to_bv 64 (H mod 8 + 3)); C8 (Z_to_bv 64 (shadow_of p + 9))].



Definition gld_loop_msAU (pc p H E buf : Z) (len : word) (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (SP : Z) : machine_state :=
  MS (mkR ra (Z_to_bv 64 (SP + -128)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 H) a0 a1 a2 a3 a4 a5 a6 a7
          (Z_to_bv 64 E) (Z_to_bv 64 (p + 76)) len (Z_to_bv 64 buf) (Z_to_bv 64 (p + 28)) (Z_to_bv 64 SHB)
          (Z_to_bv 64 (shadow_of E)) (Z_to_bv 64 (shadow_of p + 3)) (Z_to_bv 64 (shadow_of H))
          (Z_to_bv 64 (Z.b2z (0 <? buf))) t3 t4 t5 t6)
     F (Z_to_bv 64 pc) fc None m (seg_rom psegsAUS).



Definition gld_errno_ret_preAU (p E ev H hv : Z) (m : mem) (RNG : footprint) (SP lo : Z) (fr : list cell) : Prop :=
  0 < E /\ rw_cells psegsAUS m E [C4 (Z_to_bv 64 ev)] /\ shz psegsAUS m E 4 /\ E mod 4 = 0 /\ amem_rng E 4
  /\ rng RNG E 4 /\ rng RNG (shadow_of E) 1
  /\ rw_cells psegsAUS m H [C4 (Z_to_bv 64 hv)] /\ shz psegsAUS m H 4 /\ H mod 4 = 0 /\ amem_rng H 4
  /\ rng RNG H 4 /\ rng RNG (shadow_of H) 1
  /\ gz_blkA m p /\ gld_midAU m RNG SP lo fr
  /\ (p + 248 <= SP - 128 \/ SP <= p) /\ (E + 4 <= SP - 128 \/ SP <= E) /\ (E + 4 <= p \/ p + 248 <= E)
  /\ (H + 4 <= SP - 128 \/ SP <= H) /\ (H + 4 <= p \/ p + 248 <= H) /\ (H + 4 <= E \/ E + 4 <= H)
  /\ gz_fpA RNG p.



Definition gld_errno_ret_postAU (p H E buf : Z) (len : word) (ra gp tp t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (sv : list cell) (F : bvmap 5 word) (fc : bv 32) (m : mem) (SP lo : Z) : machine_state -> Prop :=
  fun ms' => exists (a0' a1' a2' : word) (m' : mem),
    ms' = gld_loop_msAU (AddrAUS.f_gz_load + 228) p H E buf len ra gp tp t0 t1 t2 a0' a1' a2' a3 a4 a5 a6 a7
            t3 t4 t5 t6 F fc m' SP
    /\ rw_cells psegsAUS m' (SP + -128) (gld_spillAU p H ++ sv)
    /\ rw_cells psegsAUS m' E [C4 (Z_to_bv 64 0)] /\ rw_cells psegsAUS m' H [C4 (Z_to_bv 64 0)]
    /\ munch [(SP - 128, SP); (E, E + 4); (H, H + 4)] m m'
    /\ mem_inv psegsAUS m' /\ stk psegsAUS m' lo (SP + -128) /\ wmono psegsAUS m m'.

 
Lemma gz_load_errno_ret_walkAU :
  forall (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s8 s9 s10 s11 t3 t4 t5 t6 len : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p E ev H hv buf : Z) (RNG : footprint) (SP lo : Z)
         (j : list byte) (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    gld_errno_ret_preAU p E ev H hv m RNG SP lo
      (CB 24 j :: gld_savedAU s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    0 <= buf < 2 ^ 64 ->
    evtF psegsAUS RNG
      (gld_errno_ret_postAU p H E buf len ra gp tp t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6
         (gld_savedAU s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') F fc m SP lo)
      (MS (mkR ra (Z_to_bv 64 (SP + -128)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 H) (Z_to_bv 64 E) a1 a2 a3 a4 a5
               a6 a7 s2 (Z_to_bv 64 (p + 76)) len (Z_to_bv 64 buf) (Z_to_bv 64 (shadow_of p + 9)) (Z_to_bv 64 SHB)
               s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gz_load + 120)) fc None m (seg_rom psegsAUS)).
Proof.
  intros ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s8 s9 s10 s11 t3 t4 t5 t6 len F fc m p E ev H hv buf RNG SP lo j
         ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11'
         (EP & CE & SE & E4 & RE & FPE & FPSE & CH & SH & H4 & RH & FPH & FPSH & (AL & SZ & RV)
          & (FR & ST & MI & GEO & FP) & APART & EFR & EBL & HFR & HBL & HE & (FPB & FPS)) BUF.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  pose proof (munch_refl [(SP - 128, SP); (E, E + 4); (H, H + 4)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  assert (P24 : 0 <= p /\ p + 248 <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RV; lia).
  assert (E24 : 0 <= E /\ E + 4 <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RE; lia).
  assert (H24 : 0 <= H /\ H + 4 <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RH; lia).
   
  destruct SE as (r & RO & SE). unfold shz_bytes in SE. rewrite (nshz_4L E ltac:(lia) E4) in SE.
  cbn [Nat.pred repeat app] in SE. unfold shadow_of in SE, FPSE.
  destruct SH as (r2 & RO2 & SH). unfold shz_bytes in SH. rewrite (nshz_4L H ltac:(lia) H4) in SH.
  cbn [Nat.pred repeat app] in SH. unfold shadow_of in SH, FPSH.
  assert (SE1 : Z.shiftr E 3 + SHB + 1 <= SP - 128)
    by (unfold amem_rng, SHB, HIGHMEM_LO in *; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).
  assert (SE0 : 0 <= Z.shiftr E 3 + SHB)
    by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  assert (SH1 : Z.shiftr H 3 + SHB + 1 <= SP - 128)
    by (unfold amem_rng, SHB, HIGHMEM_LO in *; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).
  assert (SH0 : 0 <= Z.shiftr H 3 + SHB)
    by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  assert (SHE : Z.shiftr H 3 + SHB + 1 <= E \/ E + 4 <= Z.shiftr H 3 + SHB)
    by (unfold amem_rng, SHB, HIGHMEM_LO in *; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).
  unfold shadow_of.
  set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
  unfold HIGHMEM_LO in SPL. unfold gld_savedAU in FR.
  apply (rw_cells_split_CB psegsAUS _ _ [] 24 _ _ [8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
   
  zstep. brF_f B0. clear B0.
  zstep.
  zstep. rewrite (land3_al4L E ltac:(lia) E4).
  zstep. brF_f B1. clear B1.
   
  zstep. zstep.
  pose proof (u8ro_read psegsAUS m (Z.shiftr E 3 + SHB) [Z_to_bv 8 r] 0 (Z_to_bv 8 r) (wa (Z.shiftr E 3 + SHB)) SE
                eq_refl ltac:(lia) ltac:(f_equal; lia)) as RDE.
  zstep.
  destruct RO as [R0 | (R1 & R2)]; [subst r; zstep; if_false |].
   
  2: rewrite (sxb_smallL r) by lia.
  2: zstep.
  2: brF_t BR.
  2: zstep.
  2: zstep.
  2: replace (Z.land E 7) with (E mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  2: assert (R3 : E mod 8 + 3 < r) by (Z.div_mod_to_equations; lia).
  2: assert (R4 : 0 <= E mod 8 < 8) by (apply Z.mod_pos_bound; lia).
  2: zstep.
  2: lazymatch goal with
     | |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
         replace c with true by (symmetry; apply lts_ltL; lia); cbv iota
     end.
   
  all: zstep.
  all: rewrite (land3_al4L H ltac:(lia) H4).
  all: zstep.
   
  all: zstep.
  all: try if_false.
  all: zstep.
  all: zstep.
  all: zstep.
   
  all: lazymatch goal with
       | SHx : u8ro _ ?mm (Z.shiftr ?hh 3 + SHB) [Z_to_bv 8 ?rr] |- _ =>
           pose proof (u8ro_read psegsAUS mm (Z.shiftr hh 3 + SHB) [Z_to_bv 8 rr] 0 (Z_to_bv 8 rr)
                         (wa (Z.shiftr hh 3 + SHB)) SHx eq_refl ltac:(lia) ltac:(f_equal; lia)) as RDH
       end.
  all: zstep.
  all: zstep.
  all: replace (Z.land H 7) with (H mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  all: assert (R6 : 0 <= H mod 8 < 8) by (apply Z.mod_pos_bound; lia).
  all: destruct RO2 as [R0' | (R1' & R2')].
  

  1, 3: rewrite R0'.
  1-2: zstep.
  1-2: if_false.
  3-4: rewrite (sxb_smallL r2) by lia.
  3-4: zstep.
  3-4: brF_t BR2.
  3-4: zstep.
  3-4: assert (R7 : H mod 8 + 3 < r2) by (Z.div_mod_to_equations; lia).
  3-4: zstep.
  3-4: lazymatch goal with
       | |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
           replace c with true by (symmetry; apply lts_ltL; lia); cbv iota
       end.
  

  1-2: zstep.
  3-4: zstep.
  all: zstep.
  all: zstep.
  1-2: zstep.
  3-4: zstep.
  all: zstep.
   
  all: zstep.
  all: zstep.
  all: rewrite (land7_28L p AL).
  all: zstep.
  all: vsh p 28 SV ESV.
  all: zstep.
  1-2: zstep.
  3-4: zstep.
  all: unfold id in ESV; subst SV.
  all: apply evtF_done; unfold gld_errno_ret_postAU, gld_loop_msAU, gld_spillAU, gld_savedAU, shadow_of.
  all: do 4 eexists.
  all: split; [reflexivity|].
  all: split; [exact FR|]; split; [exact CE|]; split; [exact CH|]; split; [exact MU|]; split; [exact MI|];
       split; [exact ST| exact WM].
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



Definition gld_loop_preAU (p fd len buf H have : Z) (m : mem) (RNG : footprint) (SP : Z) (sv : list cell) : Prop :=
  0 <= have /\ have <= len /\ len < 2 ^ 31 /\ - 2 ^ 31 <= fd < 2 ^ 31 /\ 0 < buf /\ buf + len < 2 ^ 64
  /\ rw_cells psegsAUS m (p + 28) [C4 (Z_to_bv 64 fd)]
  /\ rw_cells psegsAUS m H [C4 (Z_to_bv 64 have)] /\ shz psegsAUS m H 4 /\ H mod 4 = 0 /\ amem_rng H 4
  /\ rng RNG H 4 /\ rng RNG (shadow_of H) 1
  /\ gz_blkA m p /\ rw_cells psegsAUS m (SP + -128) (gld_spillAU p H ++ sv)
  /\ nrl_fpA RNG 128 SP /\ gz_fpA RNG p.



Definition gld_read_call_msAU (p H E buf len fd have : Z) (gp tp t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (SP : Z) : machine_state :=
  MS (mkR (Z_to_bv 64 (AddrAUS.f_gz_load + 292)) (Z_to_bv 64 (SP + -128)) gp tp t0 t1 t2
          (Z_to_bv 64 p) (Z_to_bv 64 H)
          (Z_to_bv 64 fd) (Z_to_bv 64 (have + buf)) (Z_to_bv 64 (Z.min (len - have) (2 ^ 30))) a3 a4 a5 a6 a7
          (Z_to_bv 64 E) (Z_to_bv 64 (p + 76)) (Z_to_bv 64 len) (Z_to_bv 64 buf) (Z_to_bv 64 (p + 28)) (Z_to_bv 64 SHB)
          (Z_to_bv 64 (shadow_of E)) (Z_to_bv 64 (shadow_of p + 3)) (Z_to_bv 64 (shadow_of H))
          (Z_to_bv 64 (Z.b2z (0 <? buf))) t3 t4 t5 t6)
     F (Z_to_bv 64 AddrAUS.f_tramp_sys_read) fc None m (seg_rom psegsAUS).

 
Lemma gz_load_read_call_walkAU :
  forall (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p E fd len buf H have : Z) (RNG : footprint) (SP : Z)
         (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    gld_loop_preAU p fd len buf H have m RNG SP (gld_savedAU s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    evtF psegsAUS RNG
      (fun ms' => ms' = gld_read_call_msAU p H E buf len fd have gp tp t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP)
      (gld_loop_msAU (AddrAUS.f_gz_load + 228) p H E buf (Z_to_bv 64 len) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5
         a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p E fd len buf H have RNG SP
         ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11'
         (H0 & HL & LS & FDR & BP & BS & CFD & CH & SH & H4 & RH & FPH & FPSH & (AL & SZ & RV) & FR & (RIMG & RSTK)
          & (FPB & FPS)).
  assert (P24 : 0 <= p /\ p + 248 <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RV; lia).
  assert (H24 : 0 <= H /\ H + 4 <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RH; lia).
  pose proof (nshz_248 p ltac:(lia) AL) as N31.
  unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
  rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
  assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
  assert (SV0 : 0 <= Z.shiftr p 3 + SHB)
    by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  destruct SH as (r2 & RO2 & SH). unfold shz_bytes in SH. rewrite (nshz_4L H ltac:(lia) H4) in SH.
  cbn [Nat.pred repeat app] in SH. unfold shadow_of in SH, FPSH.
  assert (SH0 : 0 <= Z.shiftr H 3 + SHB)
    by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  assert (R6 : 0 <= H mod 8 < 8) by (apply Z.mod_pos_bound; lia).
  unfold gld_spillAU, gld_savedAU, shadow_of in FR. cbn [app] in FR.
  unfold gld_loop_msAU, shadow_of.
  set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
  pose proof (u8ro_read psegsAUS m (Z.shiftr H 3 + SHB) [Z_to_bv 8 r2] 0 (Z_to_bv 8 r2) (wa (Z.shiftr H 3 + SHB)) SH
                eq_refl ltac:(lia) ltac:(f_equal; lia)) as RDH.
   
  zstep.
  destruct RO2 as [R0 | (R1 & R2)]; [subst r2; zstep; if_false |].
   
  2: rewrite (sxb_smallL r2) by lia.
  2: zstep.
  2: brF_t BR.
  2: zstep.
  2: assert (R7 : H mod 8 + 3 < r2) by (Z.div_mod_to_equations; lia).
  2: zstep.
  2: lazymatch goal with
     | |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
         replace c with true by (symmetry; apply lts_ltL; lia); cbv iota
     end.
   
  all: zstep.
  all: rewrite (zx32_smallL have) by lia.
  all: zstep.
  all: zstep.
  all: brF_f B1.
  all: clear B1.
  all: zstep.
  all: zstep.
  all: replace (0 <? buf) with true by (symmetry; apply Z.ltb_lt; lia).
  all: replace (have + buf <? 1) with false by (symmetry; apply Z.ltb_ge; lia).
  all: change (Z.lxor (Z.b2z true) (Z.b2z false)) with 1.
  all: zstep.
  all: if_false.
   
  all: zstep.
  all: rewrite (swrap32_smallL (len - have)) by lia.
  all: zstep.
  all: zstep.
  all: destruct (Z_lt_le_dec (len - have) (2 ^ 30)) as [LT | GE]; [brF_t BC | brF_f BC; zstep].
  all: clear BC.
   
  all: shz_rd SZ 3.
  all: zstep.
  all: zstep.
  all: if_false.
  all: zstep.
  all: rewrite (sx32_small fd) by lia.
  all: zstep.
  all: unfold id in ESV; subst SV.
  all: apply evtF_done; unfold gld_read_call_msAU, shadow_of.
  all: replace (0 <? buf) with true by (symmetry; apply Z.ltb_lt; lia).
   
  1, 3: rewrite Z.min_l by lia.
  3-4: rewrite Z.min_r by lia.
  all: reflexivity.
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

 
Local Ltac decide_lts b :=
  lazymatch goal with
  | |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      replace c with b
        by (symmetry; rewrite ?lts_litL by lia;
            repeat match goal with |- context [Z.ltb ?x ?y] => destruct (Z.ltb_spec x y) end;
            cbn [negb]; first [reflexivity | exfalso; lia]);
      cbv iota
  end.

 
Definition gld_rd_preAU (p H have : Z) (m : mem) (RNG : footprint) (SP lo : Z) (sv : list cell) : Prop :=
  0 <= have
  /\ rw_cells psegsAUS m H [C4 (Z_to_bv 64 have)] /\ shz psegsAUS m H 4 /\ H mod 4 = 0 /\ amem_rng H 4
  /\ rng RNG H 4 /\ rng RNG (shadow_of H) 1
  /\ gld_midAU m RNG SP lo (gld_spillAU p H ++ sv)
  /\ (H + 4 <= SP - 128 \/ SP <= H).



Lemma gz_load_read_more_walkAU :
  forall (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p E len buf H have r : Z) (RNG : footprint) (SP lo : Z)
         (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    gld_rd_preAU p H have m RNG SP lo (gld_savedAU s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    0 < r -> have + r < len -> len < 2 ^ 31 ->
    evtF psegsAUS RNG
      (fun ms' => exists (a2' : word) (m' : mem),
         ms' = gld_loop_msAU (AddrAUS.f_gz_load + 228) p H E buf (Z_to_bv 64 len) ra gp tp t0 t1 t2
                 (Z_to_bv 64 (have + r)) (Z_to_bv 64 have) a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m' SP
         /\ rw_cells psegsAUS m' H [C4 (Z_to_bv 64 (have + r))]
         /\ rw_cells psegsAUS m' (SP + -128)
              (gld_spillAU p H ++ gld_savedAU s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra')
         /\ munch [(H, H + 4)] m m' /\ mem_inv psegsAUS m' /\ stk psegsAUS m' lo (SP + -128) /\ wmono psegsAUS m m')
      (gld_loop_msAU (AddrAUS.f_gz_load + 292) p H E buf (Z_to_bv 64 len) ra gp tp t0 t1 t2 (Z_to_bv 64 r) a1
         a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p E len buf H have r RNG SP lo
         ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11'
         (H0 & CH & SH & H4 & RH & FPH & FPSH & (FR & ST & MI & GEO & FP) & HFR) R0 HR LS.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  pose proof (munch_refl [(H, H + 4)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  assert (H24 : 0 <= H /\ H + 4 <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RH; lia).
  destruct SH as (r2 & RO2 & SH). unfold shz_bytes in SH. rewrite (nshz_4L H ltac:(lia) H4) in SH.
  cbn [Nat.pred repeat app] in SH. unfold shadow_of in SH, FPSH.
  assert (SH0 : 0 <= Z.shiftr H 3 + SHB)
    by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  assert (R6 : 0 <= H mod 8 < 8) by (apply Z.mod_pos_bound; lia).
  unfold HIGHMEM_LO in SPL.
  unfold gld_spillAU, gld_savedAU in FR. cbn [app] in FR.
  unfold gld_loop_msAU.
  pose proof (u8ro_read psegsAUS m (Z.shiftr H 3 + SHB) [Z_to_bv 8 r2] 0 (Z_to_bv 8 r2) (wa (Z.shiftr H 3 + SHB)) SH
                eq_refl ltac:(lia) ltac:(f_equal; lia)) as RDH.
   
  zstep. replace (r + 0) with r by lia. rewrite (swrap32_smallL r) by lia.
  zstep. decide_lts false.
  unfold shadow_of.
  zstep.
  destruct RO2 as [R0' | (R1 & R2)]; [subst r2; zstep; if_false |].
   
  2: rewrite (sxb_smallL r2) by lia.
  2: zstep.
  2: brF_t BR.
  2: zstep.
  2: assert (R7 : H mod 8 + 3 < r2) by (Z.div_mod_to_equations; lia).
  2: zstep.
  2: lazymatch goal with
     | |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
         replace c with true by (symmetry; apply lts_ltL; lia); cbv iota
     end.
   
  all: zstep.
  all: rewrite (sx32_small have) by lia.
  all: zstep.
  all: rewrite (swrap32_smallL (have + r)) by lia.
  all: zstep.
  all: zstep.
  all: brF_t BM.
  all: clear BM.
  all: apply evtF_done; unfold gld_loop_msAU, gld_spillAU, gld_savedAU, shadow_of.
  all: do 2 eexists.
  all: split; [reflexivity|].
  all: split; [exact CH|]; split; [exact FR|]; split; [exact MU|]; split; [exact MI|]; split; [exact ST| exact WM].
Qed.



Lemma gz_load_read_enough_walkAU :
  forall (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p E len buf H have r : Z) (RNG : footprint) (SP lo : Z)
         (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    gld_rd_preAU p H have m RNG SP lo (gld_savedAU s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    0 < r -> len <= have + r -> have + r < 2 ^ 31 -> 0 <= len ->
    evtF psegsAUS RNG
      (fun ms' => exists (a2' : word) (m' : mem),
         gld_ret_postAU ra' gp tp t0 t1 t2 s0' s1' (Z_to_bv 64 0) (Z_to_bv 64 0) a2' a3 a4 a5 a6 a7 s2' s3' s4' s5' s6'
           s7' s8' s9' s10' s11' t3 t4 t5 t6 F fc m' SP lo ms'
         /\ rw_cells psegsAUS m' H [C4 (Z_to_bv 64 (have + r))]
         /\ munch [(H, H + 4)] m m' /\ mem_inv psegsAUS m' /\ wmono psegsAUS m m')
      (gld_loop_msAU (AddrAUS.f_gz_load + 292) p H E buf (Z_to_bv 64 len) ra gp tp t0 t1 t2 (Z_to_bv 64 r) a1
         a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p E len buf H have r RNG SP lo
         ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11'
         (H0 & CH & SH & H4 & RH & FPH & FPSH & (FR & ST & MI & GEO & FP) & HFR) R0 HR HS L0.
  pose proof GEO as GEO0. pose proof FP as FP0.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  pose proof (munch_refl [(H, H + 4)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  assert (H24 : 0 <= H /\ H + 4 <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RH; lia).
  destruct SH as (r2 & RO2 & SH). unfold shz_bytes in SH. rewrite (nshz_4L H ltac:(lia) H4) in SH.
  cbn [Nat.pred repeat app] in SH. unfold shadow_of in SH, FPSH.
  assert (SH0 : 0 <= Z.shiftr H 3 + SHB)
    by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  assert (R6 : 0 <= H mod 8 < 8) by (apply Z.mod_pos_bound; lia).
  unfold HIGHMEM_LO in SPL.
  unfold gld_spillAU, gld_savedAU in FR. cbn [app] in FR.
  unfold gld_loop_msAU.
  pose proof (u8ro_read psegsAUS m (Z.shiftr H 3 + SHB) [Z_to_bv 8 r2] 0 (Z_to_bv 8 r2) (wa (Z.shiftr H 3 + SHB)) SH
                eq_refl ltac:(lia) ltac:(f_equal; lia)) as RDH.
  zstep. replace (r + 0) with r by lia. rewrite (swrap32_smallL r) by lia.
  zstep. decide_lts false.
  unfold shadow_of.
  zstep.
  destruct RO2 as [R0' | (R1 & R2)]; [subst r2; zstep; if_false |].
  2: rewrite (sxb_smallL r2) by lia.
  2: zstep.
  2: brF_t BR.
  2: zstep.
  2: assert (R7 : H mod 8 + 3 < r2) by (Z.div_mod_to_equations; lia).
  2: zstep.
  2: lazymatch goal with
     | |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
         replace c with true by (symmetry; apply lts_ltL; lia); cbv iota
     end.
   
  all: zstep.
  all: rewrite (sx32_small have) by lia.
  all: zstep.
  all: rewrite (swrap32_smallL (have + r)) by lia.
  all: zstep.
  all: zstep.
  all: brF_f BM.
  all: clear BM.
  all: zstep.
  all: zstep.
   
  all: lazymatch goal with
       | FRx : rw_cells _ ?mm _ (?c1 :: ?c2 :: ?c3 :: ?rest) |- _ =>
           pose proof (rw_cells_merge psegsAUS mm (SP + -128) [] [c1; c2; c3] rest FRx) as MG
       end.
  all: eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_mono;
       [ eapply gz_load_exit_walkAU; split; [exact MG|]; split; [exact ST|]; split; [exact MI|];
         split; [exact GEO0 | exact FP0]
       | intros ms' PST; do 2 eexists; split; [exact PST|];
         split; [exact CH|]; split; [exact MU|]; split; [exact MI | exact WM] ].
Qed.

 
Local Lemma z2bv_wrapL : forall x, Z_to_bv 64 (x + 2 ^ 64) = Z_to_bv 64 x.
Proof.
  intros x. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2 ^ 64).
  rewrite <- Z.add_mod_idemp_r by lia. rewrite Z.mod_same by lia. rewrite Z.add_0_r. reflexivity.
Qed.



Lemma gz_load_read_eof_walkAU :
  forall (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 len : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p E buf H ef : Z) (RNG : footprint) (SP lo : Z)
         (j : list byte) (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    rw_cells psegsAUS m (p + 88) [C4 (Z_to_bv 64 ef)] -> gz_blkA m p ->
    gld_midAU m RNG SP lo (CB 24 j :: gld_savedAU s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    (p + 248 <= SP - 128 \/ SP <= p) -> gz_fpA RNG p ->
    evtF psegsAUS RNG
      (fun ms' => exists (m' : mem),
         gld_ret_postAU ra' gp tp t0 t1 t2 s0' s1' (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 1) a3 a4 a5 a6 a7 s2' s3'
           s4' s5' s6' s7' s8' s9' s10' s11' t3 t4 t5 t6 F fc m' SP lo ms'
         /\ rw_cells psegsAUS m' (p + 88) [C4 (Z_to_bv 64 1)]
         /\ munch [(p + 88, p + 92)] m m' /\ mem_inv psegsAUS m' /\ wmono psegsAUS m m')
      (gld_loop_msAU (AddrAUS.f_gz_load + 292) p H E buf len ra gp tp t0 t1 t2 (Z_to_bv 64 0) a1
         a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 len F fc m p E buf H ef RNG SP lo j
         ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' CF (AL & SZ & RV) MID APART (FPB & FPS).
  pose proof MID as (FR & ST & MI & GEO & FP).
  pose proof GEO as GEO0. pose proof FP as FP0.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  pose proof (munch_refl [(p + 88, p + 92)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  assert (P24 : 0 <= p /\ p + 248 <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RV; lia).
  pose proof (nshz_248 p ltac:(lia) AL) as N31.
  unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
  rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
  assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
  assert (SV1 : Z.shiftr p 3 + SHB + 31 <= SP - 128)
    by (unfold amem_rng, SHB, HIGHMEM_LO in *; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).
  assert (SV0 : 0 <= Z.shiftr p 3 + SHB)
    by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB)
    by (unfold amem_rng, SHB, HIGHMEM_LO in *; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).
  unfold gld_savedAU in FR.
  unfold gld_loop_msAU, shadow_of.
  set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
  unfold HIGHMEM_LO in SPL.
   
  zstep. change (0 + 0) with 0. try (rewrite (swrap32_smallL 0) by lia).
  zstep. first [decide_lts true | if_true | idtac].
  zstep. first [decide_lts false | if_false | idtac].
   
  zstep. zstep. zstep. vsh p 88 SV ESV. shz_rd SZ 11.
  zstep. zstep. if_false.
  zstep. zstep. zstep. zstep.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_mono.
  - eapply gz_load_exit_walkAU. split; [exact FR|]. split; [exact ST|]. split; [exact MI|]. split; [exact GEO0| exact FP0].
  - intros ms' PST. eexists. split; [exact PST|].
    split; [exact CF|]. split; [exact MU|]. split; [exact MI| exact WM].
Qed.



Lemma gz_load_read_fail_walkAU :
  forall (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 len : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p E buf H r : Z) (RNG : footprint) (SP : Z),
    nrl_fpA RNG 128 SP -> - 2 ^ 31 <= r < 0 ->
    evtF psegsAUS RNG
      (fun ms' => ms' = gld_loop_msAU (AddrAUS.f_gz_load + 408) p H E buf len ra gp tp t0 t1 t2
                          (Z_to_bv 64 r) (Z_to_bv 64 r) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP)
      (gld_loop_msAU (AddrAUS.f_gz_load + 292) p H E buf len ra gp tp t0 t1 t2 (Z_to_bv 64 r) a1
         a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 len F fc m p E buf H r RNG SP (RIMG & RSTK) RN.
  unfold gld_loop_msAU.
   
  rewrite <- (z2bv_wrapL r).
  zstep.
  match goal with
  | |- context [bv_swrap 32 ?e] =>
      replace (bv_swrap 32 e) with r
        by (unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus; change (2 ^ Z.of_N 32) with 4294967296;
            change (Z.div 4294967296 2) with 2147483648; Z.div_mod_to_equations; lia)
  end.
  zstep. decide_lts true.
  zstep. decide_lts true.
  rewrite (z2bv_wrapL r).
  apply evtF_done. reflexivity.
Qed.

 
Lemma gz_load_strerr_ret_walkAU :
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (SP : Z) (RNG : footprint),
    nrl_fpA RNG 128 SP ->
    evtF psegsAUS RNG
      (fun ms' =>
         ms' = MS (mkR (Z_to_bv 64 (AddrAUS.f_gz_load + 564)) sp gp tp t0 t1 t2 s0 s1 s0 (Z_to_bv 64 (-1)) a0
                       a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 AddrAUS.f_gz_error) fc None m (seg_rom psegsAUS))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gz_load + 548)) fc None m (seg_rom psegsAUS)).
Proof.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m SP RNG (RIMG & RSTK).
   
  zstep. zstep. zstep. zstep.
  apply evtF_done. reflexivity.
Qed.

 
Lemma gz_load_gzerr_ret_walkAU :
  forall (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (SP lo : Z) (RNG : footprint) (j : list byte)
         (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    gld_midAU m RNG SP lo (CB 24 j :: gld_savedAU s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    evtF psegsAUS RNG
      (gld_ret_postAU ra' gp tp t0 t1 t2 s0' s1' (Z_to_bv 64 (-1)) (Z_to_bv 64 (-1)) a2 a3 a4 a5 a6 a7 s2' s3' s4' s5'
                      s6' s7' s8' s9' s10' s11' t3 t4 t5 t6 F fc m SP lo)
      (MS (mkR ra (Z_to_bv 64 (SP + -128)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gz_load + 564)) fc None m (seg_rom psegsAUS)).
Proof.
  intros ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m SP lo RNG j ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' MID.
  pose proof MID as (FR & ST & MI & GEO & FP).
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  unfold HIGHMEM_LO in SPL.
   
  zstep. zstep.
  eapply gz_load_exit_walkAU. exact MID.
Qed.

 
Definition gld_err_preAU (E ev : Z) (m : mem) (RNG : footprint) (SP : Z) : Prop :=
  0 <= ev < 2 ^ 31
  /\ rw_cells psegsAUS m E [C4 (Z_to_bv 64 ev)] /\ shz psegsAUS m E 4 /\ E mod 4 = 0 /\ amem_rng E 4
  /\ nrl_fpA RNG 128 SP /\ rng RNG E 4 /\ rng RNG (shadow_of E) 1.



Lemma gz_load_err_other_walkAU :
  forall (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 len : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p E buf H ev : Z) (RNG : footprint) (SP : Z),
    gld_err_preAU E ev m RNG SP -> ev <> 11 ->
    evtF psegsAUS RNG
      (fun ms' => exists a1' : word,
         ms' = gld_loop_msAU AddrAUS.f___interceptor_trampoline_strerror p H E buf len
                 (Z_to_bv 64 (AddrAUS.f_gz_load + 548)) gp tp t0 t1 t2
                 (Z_to_bv 64 ev) a1' a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP)
      (gld_loop_msAU (AddrAUS.f_gz_load + 408) p H E buf len ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
         t3 t4 t5 t6 F fc m SP).
Proof.
  intros ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 len F fc m p E buf H ev RNG SP
         (EV & CE & SE & E4 & RE & (RIMG & RSTK) & FPE & FPSE) EN.
  assert (E24 : 0 <= E /\ E + 4 <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RE; lia).
   
  destruct SE as (r0 & RO & SE). unfold shz_bytes in SE. rewrite (nshz_4L E ltac:(lia) E4) in SE.
  cbn [Nat.pred repeat app] in SE. unfold shadow_of in SE, FPSE.
  assert (SE0 : 0 <= Z.shiftr E 3 + SHB)
    by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  pose proof (u8ro_read psegsAUS m (Z.shiftr E 3 + SHB) [Z_to_bv 8 r0] 0 (Z_to_bv 8 r0) (wa (Z.shiftr E 3 + SHB)) SE
                eq_refl ltac:(lia) ltac:(f_equal; lia)) as RDE.
  unfold gld_loop_msAU, shadow_of.
   
  zstep.
  destruct RO as [R0 | (R1 & R2)]; [subst r0; zstep; if_false |].
  2: rewrite (sxb_smallL r0) by lia.
  2: zstep.
  2: brF_t BR.
  2: zstep.
  2: zstep.
  2: replace (Z.land E 7) with (E mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  2: assert (R3 : E mod 8 + 3 < r0) by (Z.div_mod_to_equations; lia).
  2: assert (R4 : 0 <= E mod 8 < 8) by (apply Z.mod_pos_bound; lia).
  2: zstep.
  2: lazymatch goal with
     | |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
         replace c with true by (symmetry; apply lts_ltL; lia); cbv iota
     end.
   
  all: zstep.
  all: rewrite (sx32_small ev) by lia.
  all: zstep.
  all: zstep.
  all: brF_t BN.
   
  all: zstep.
  1: zstep.
  1: if_false.
  2: rewrite (sxb_smallL r0) by lia.
  2: zstep.
  2: brF_t BR2.
  2: zstep.
  2: zstep.
  2: replace (Z.land E 7) with (E mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  2: zstep.
  2: lazymatch goal with
     | |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
         replace c with true by (symmetry; apply lts_ltL; lia); cbv iota
     end.
   
  all: zstep.
  all: rewrite (sx32_small ev) by lia.
  all: zstep.
  all: apply evtF_done; unfold gld_loop_msAU, shadow_of; eexists; reflexivity.
Qed.



Definition gld_again_preAU (p E H have ag : Z) (m : mem) (RNG : footprint) (SP lo : Z) (sv : list cell) : Prop :=
  rw_cells psegsAUS m E [C4 (Z_to_bv 64 11)] /\ shz psegsAUS m E 4 /\ E mod 4 = 0 /\ amem_rng E 4
  /\ rng RNG E 4 /\ rng RNG (shadow_of E) 1
  /\ rw_cells psegsAUS m H [C4 (Z_to_bv 64 have)] /\ shz psegsAUS m H 4 /\ H mod 4 = 0 /\ amem_rng H 4
  /\ rng RNG H 4 /\ rng RNG (shadow_of H) 1
  /\ 0 <= have < 2 ^ 31
  /\ rw_cells psegsAUS m (p + 76) [C4 (Z_to_bv 64 ag)]
  /\ gz_blkA m p /\ gld_midAU m RNG SP lo (gld_spillAU p H ++ sv)
  /\ (p + 248 <= SP - 128 \/ SP <= p) /\ (E + 4 <= p \/ p + 248 <= E) /\ (H + 4 <= p \/ p + 248 <= H)
  /\ gz_fpA RNG p.



Local Ltac ga_start PRE :=
  destruct PRE as (CE & SE & E4 & RE & FPE & FPSE & CH & SH & H4 & RH & FPH & FPSH & HV & CG & (AL & SZ & RV)
                   & (FR & ST & MI & GEO & FP) & APART & EBL & HBL & (FPB & FPS));
  pose proof GEO as GEO0; pose proof FP as FP0;
  destruct GEO as (LO & SP16 & SPH & SPL & IL); destruct FP as (RIMG & RSTK);
  match type of ST with stk _ ?m _ (?SP + -128) =>
  match type of AL with ?p mod 8 = 0 =>
  match type of E4 with ?E mod 4 = 0 =>
  match type of H4 with ?H mod 4 = 0 =>
    pose proof (munch_refl [(p + 76, p + 80)] m) as MU; pose proof (wmono_refl psegsAUS m) as WM;
    assert (P24 : 0 <= p /\ p + 248 <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RV; lia);
    assert (E24 : 0 <= E /\ E + 4 <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RE; lia);
    assert (H24 : 0 <= H /\ H + 4 <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RH; lia);
    pose proof (nshz_248 p ltac:(lia) AL) as N31;
    unfold shz0 in SZ; rewrite N31 in SZ; unfold shadow_of in SZ;
    rewrite N31 in FPS; unfold shadow_of in FPS; change (Z.of_nat 31) with 31 in FPS;
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity);
    assert (SV1 : Z.shiftr p 3 + SHB + 31 <= SP - 128)
      by (unfold amem_rng, SHB, HIGHMEM_LO in *; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
          Z.div_mod_to_equations; lia);
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB)
      by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia);
    assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB)
      by (unfold amem_rng, SHB, HIGHMEM_LO in *; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
          Z.div_mod_to_equations; lia);
    assert (SE0 : 0 <= Z.shiftr E 3 + SHB)
      by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia);
    assert (SEP : Z.shiftr E 3 + SHB + 1 <= p \/ p + 248 <= Z.shiftr E 3 + SHB)
      by (unfold amem_rng, SHB, HIGHMEM_LO in *; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
          Z.div_mod_to_equations; lia);
    assert (SH0 : 0 <= Z.shiftr H 3 + SHB)
      by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia);
    assert (SHP : Z.shiftr H 3 + SHB + 1 <= p \/ p + 248 <= Z.shiftr H 3 + SHB)
      by (unfold amem_rng, SHB, HIGHMEM_LO in *; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
          Z.div_mod_to_equations; lia);
    assert (R6 : 0 <= H mod 8 < 8) by (apply Z.mod_pos_bound; lia)
  end end end end;
  unfold gld_spillAU, gld_savedAU, shadow_of in FR; cbn [app] in FR;
  unfold HIGHMEM_LO in SPL.



Lemma gz_load_err_again_walkAU :
  forall (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 len : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p E buf H have ag : Z) (RNG : footprint) (SP lo : Z)
         (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    gld_again_preAU p E H have ag m RNG SP lo (gld_savedAU s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    have <> 0 ->
    evtF psegsAUS RNG
      (fun ms' => exists (m' : mem),
         gld_ret_postAU ra' gp tp t0 t1 t2 s0' s1' (Z_to_bv 64 0) (Z_to_bv 64 0) a2 a3 a4 a5 a6 a7 s2' s3' s4' s5' s6'
           s7' s8' s9' s10' s11' t3 t4 t5 t6 F fc m' SP lo ms'
         /\ rw_cells psegsAUS m' (p + 76) [C4 (Z_to_bv 64 1)]
         /\ munch [(p + 76, p + 80)] m m' /\ mem_inv psegsAUS m' /\ wmono psegsAUS m m')
      (gld_loop_msAU (AddrAUS.f_gz_load + 408) p H E buf len ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
         t3 t4 t5 t6 F fc m SP).
Proof.
  intros ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 len F fc m p E buf H have ag RNG SP lo
         ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' PRE HNZ.
  ga_start PRE.
  destruct SE as (r0 & RO & SE). unfold shz_bytes in SE. rewrite (nshz_4L E ltac:(lia) E4) in SE.
  cbn [Nat.pred repeat app] in SE. unfold shadow_of in SE, FPSE.
  destruct SH as (r2 & RO2 & SH). unfold shz_bytes in SH. rewrite (nshz_4L H ltac:(lia) H4) in SH.
  cbn [Nat.pred repeat app] in SH. unfold shadow_of in SH, FPSH.
  unfold gld_loop_msAU, shadow_of.
  set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
  pose proof (u8ro_read psegsAUS m (Z.shiftr E 3 + SHB) [Z_to_bv 8 r0] 0 (Z_to_bv 8 r0) (wa (Z.shiftr E 3 + SHB)) SE
                eq_refl ltac:(lia) ltac:(f_equal; lia)) as RDE.
   
  zstep.
  destruct RO as [R0 | (R1 & R2)]; [rewrite R0; zstep; if_false |].
  2: rewrite (sxb_smallL r0) by lia.
  2: zstep.
  2: brF_t BR.
  2: zstep.
  2: zstep.
  2: replace (Z.land E 7) with (E mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  2: assert (R3 : E mod 8 + 3 < r0) by (Z.div_mod_to_equations; lia).
  2: assert (R4 : 0 <= E mod 8 < 8) by (apply Z.mod_pos_bound; lia).
  2: zstep.
  2: lazymatch goal with
     | |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
         replace c with true by (symmetry; apply lts_ltL; lia); cbv iota
     end.
   
  all: zstep.
  all: rewrite (sx32_small 11) by lia.
  all: zstep.
  all: zstep.
  all: first [if_false | brF_f BN].
   
  all: zstep.
  all: shz_rd SZ 9.
  all: zstep.
  all: zstep.
  all: if_false.
  all: zstep.
  1: zstep.
  2: zstep.
   
  all: pose proof (u8ro_read psegsAUS _ (Z.shiftr H 3 + SHB) [Z_to_bv 8 r2] 0 (Z_to_bv 8 r2)
                     (wa (Z.shiftr H 3 + SHB)) SH eq_refl ltac:(lia) ltac:(f_equal; lia)) as RDH.
  all: zstep.
  all: destruct RO2 as [R0' | (R1' & R2')].
  

  1, 3: rewrite R0'.
  1-2: zstep.
  1-2: if_false.
  3-4: rewrite (sxb_smallL r2) by lia.
  3-4: zstep.
  3-4: brF_t BR2.
  3-4: zstep.
  3-4: assert (R7 : H mod 8 + 3 < r2) by (Z.div_mod_to_equations; lia).
  3-4: zstep.
  3-4: lazymatch goal with
       | |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
           replace c with true by (symmetry; apply lts_ltL; lia); cbv iota
       end.
   
  all: zstep.
  all: rewrite (sx32_small have) by lia.
  all: zstep.
  all: brF_f BZ.
  all: clear BZ.
  all: zstep.
   
  all: lazymatch goal with
       | FRx : rw_cells _ ?mm _ (?c1 :: ?c2 :: ?c3 :: ?rest) |- _ =>
           pose proof (rw_cells_merge psegsAUS mm (SP + -128) [] [c1; c2; c3] rest FRx) as MG
       end.
  all: eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_mono;
       [ eapply gz_load_exit_walkAU; split; [exact MG|]; split; [exact ST|]; split; [exact MI|];
         split; [exact GEO0 | exact FP0]
       | intros ms' PST; eexists; split; [exact PST|];
         split; [exact CG|]; split; [exact MU|]; split; [exact MI | exact WM] ].
Qed.



Lemma gz_load_err_again0_walkAU :
  forall (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 len : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p E buf H ag : Z) (RNG : footprint) (SP lo : Z)
         (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    gld_again_preAU p E H 0 ag m RNG SP lo (gld_savedAU s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    evtF psegsAUS RNG
      (fun ms' => exists (a1' : word) (m' : mem),
         ms' = gld_loop_msAU AddrAUS.f___interceptor_trampoline_strerror p H E buf len
                 (Z_to_bv 64 (AddrAUS.f_gz_load + 548)) gp tp t0 t1 t2
                 (Z_to_bv 64 11) a1' a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m' SP
         /\ rw_cells psegsAUS m' (SP + -128)
              (gld_spillAU p H ++ gld_savedAU s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra')
         /\ rw_cells psegsAUS m' (p + 76) [C4 (Z_to_bv 64 1)]
         /\ munch [(p + 76, p + 80)] m m'
         /\ mem_inv psegsAUS m' /\ stk psegsAUS m' lo (SP + -128) /\ wmono psegsAUS m m')
      (gld_loop_msAU (AddrAUS.f_gz_load + 408) p H E buf len ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
         t3 t4 t5 t6 F fc m SP).
Proof.
  intros ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 len F fc m p E buf H ag RNG SP lo
         ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' PRE.
  ga_start PRE.
  destruct SE as (r0 & RO & SE). unfold shz_bytes in SE. rewrite (nshz_4L E ltac:(lia) E4) in SE.
  cbn [Nat.pred repeat app] in SE. unfold shadow_of in SE, FPSE.
  destruct SH as (r2 & RO2 & SH). unfold shz_bytes in SH. rewrite (nshz_4L H ltac:(lia) H4) in SH.
  cbn [Nat.pred repeat app] in SH. unfold shadow_of in SH, FPSH.
  unfold gld_loop_msAU, shadow_of.
  set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
  pose proof (u8ro_read psegsAUS m (Z.shiftr E 3 + SHB) [Z_to_bv 8 r0] 0 (Z_to_bv 8 r0) (wa (Z.shiftr E 3 + SHB)) SE
                eq_refl ltac:(lia) ltac:(f_equal; lia)) as RDE.
   
  zstep.
  destruct RO as [R0 | (R1 & R2)]; [rewrite R0; zstep; if_false |].
  2: rewrite (sxb_smallL r0) by lia.
  2: zstep.
  2: brF_t BR.
  2: zstep.
  2: zstep.
  2: replace (Z.land E 7) with (E mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  2: assert (R3 : E mod 8 + 3 < r0) by (Z.div_mod_to_equations; lia).
  2: assert (R4 : 0 <= E mod 8 < 8) by (apply Z.mod_pos_bound; lia).
  2: zstep.
  2: lazymatch goal with
     | |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
         replace c with true by (symmetry; apply lts_ltL; lia); cbv iota
     end.
   
  all: zstep.
  all: rewrite (sx32_small 11) by lia.
  all: zstep.
  all: zstep.
  all: first [if_false | brF_f BN].
   
  all: zstep.
  all: shz_rd SZ 9.
  all: zstep.
  all: zstep.
  all: if_false.
  all: zstep.
  1: zstep.
  2: zstep.
   
  all: pose proof (u8ro_read psegsAUS _ (Z.shiftr H 3 + SHB) [Z_to_bv 8 r2] 0 (Z_to_bv 8 r2)
                     (wa (Z.shiftr H 3 + SHB)) SH eq_refl ltac:(lia) ltac:(f_equal; lia)) as RDH.
  all: zstep.
  all: destruct RO2 as [R0' | (R1' & R2')].
   
  1, 3: rewrite R0'.
  1-2: zstep.
  1-2: if_false.
  3-4: rewrite (sxb_smallL r2) by lia.
  3-4: zstep.
  3-4: brF_t BR2.
  3-4: zstep.
  3-4: assert (R7 : H mod 8 + 3 < r2) by (Z.div_mod_to_equations; lia).
  3-4: zstep.
  3-4: lazymatch goal with
       | |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
           replace c with true by (symmetry; apply lts_ltL; lia); cbv iota
       end.
   
  all: zstep.
  all: rewrite (sx32_small 0) by lia.
  all: zstep.
  all: first [if_true | brF_t BZ].
   
  all: pose proof (u8ro_read psegsAUS _ (Z.shiftr E 3 + SHB) [Z_to_bv 8 r0] 0 (Z_to_bv 8 r0)
                     (wa (Z.shiftr E 3 + SHB)) SE eq_refl ltac:(lia) ltac:(f_equal; lia)) as RDE2.
  all: zstep.
  1, 3: rewrite R0.
  1-2: zstep.
  1-2: if_false.
  3-4: rewrite (sxb_smallL r0) by lia.
  3-4: zstep.
  3-4: brF_t BR3.
  3-4: zstep.
  3-4: zstep.
  3-4: replace (Z.land E 7) with (E mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  3-4: zstep.
  3-4: lazymatch goal with
       | |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
           replace c with true by (symmetry; apply lts_ltL; lia); cbv iota
       end.
   
  all: zstep.
  all: rewrite (sx32_small 11) by lia.
  all: zstep.
  all: unfold id in ESV; subst SV.
  all: apply evtF_done; unfold gld_loop_msAU, gld_spillAU, gld_savedAU, shadow_of.
  all: do 2 eexists.
  all: split; [reflexivity|].
  all: split; [exact FR|]; split; [exact CG|]; split; [exact MU|]; split; [exact MI|]; split; [exact ST| exact WM].
Qed.
