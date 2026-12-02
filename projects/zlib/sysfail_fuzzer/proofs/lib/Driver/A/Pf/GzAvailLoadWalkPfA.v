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

 
Definition gav_savedA (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].



Definition gav_spillA (j0 j8 : list byte) (p : Z) : list cell :=
  [CB 8 j0; CB 8 j8; C8 (Z_to_bv 64 (shadow_of p + 9)); C8 (Z_to_bv 64 (shadow_of p + 6));
   C8 (Z_to_bv 64 (shadow_of p + 18)); C8 (Z_to_bv 64 (Z.shiftr p 3 + 17)); C8 (Z_to_bv 64 (p + 136));
   C8 (Z_to_bv 64 (p + 48)); C8 (Z_to_bv 64 (p + 144))].



Definition gav_midA (m : mem) (RNG : footprint) (SP lo : Z) (fr : list cell) : Prop :=
  rw_cells psegsAS m (SP + -176) fr /\ stk psegsAS m lo (SP + -176) /\ mem_inv psegsAS m
  /\ nrl_geoA 176 SP lo /\ nrl_fpA RNG 176 SP.

 
Definition gav_ret_postA (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (SP lo : Z) : machine_state -> Prop :=
  fun ms' =>
    ms' = MS (mkR ra (Z_to_bv 64 SP) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m (seg_rom psegsAS)
    /\ stk psegsAS m lo SP.

 
Lemma gz_avail_exit_walkA :
  forall (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (SP lo : Z) (RNG : footprint) (j : list byte)
         (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    gav_midA m RNG SP lo (CB 72 j :: gav_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    evtF psegsAS RNG
      (gav_ret_postA ra' gp tp t0 t1 t2 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5' s6' s7' s8' s9' s10' s11'
                     t3 t4 t5 t6 F fc m SP lo)
      (MS (mkR ra (Z_to_bv 64 (SP + -176)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAS.f_gz_avail + 680)) fc None m (seg_rom psegsAS)).
Proof.
  intros ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m SP lo RNG j ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' (FR & ST & MI & GEO & FP).
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  unfold HIGHMEM_LO in SPL. unfold gav_savedA in FR.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  zstep. release_frame FR ST SP. zstep.
  apply evtF_done. unfold gav_ret_postA. split; [reflexivity | exact ST].
Qed.

 
Lemma gz_avail_gzerr_ret_walkA :
  forall (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (SP lo : Z) (RNG : footprint) (j : list byte)
         (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    gav_midA m RNG SP lo (CB 72 j :: gav_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    evtF psegsAS RNG
      (gav_ret_postA ra' gp tp t0 t1 t2 s0' s1' (Z_to_bv 64 (-1)) a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5' s6' s7' s8' s9'
                     s10' s11' t3 t4 t5 t6 F fc m SP lo)
      (MS (mkR ra (Z_to_bv 64 (SP + -176)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAS.f_gz_avail + 816)) fc None m (seg_rom psegsAS)).
Proof.
  intros ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m SP lo RNG j ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' MID.
  pose proof MID as (FR & ST & MI & GEO & FP).
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  unfold HIGHMEM_LO in SPL.
   
  zstep. zstep.
  eapply gz_avail_exit_walkA. exact MID.
Qed.

 
Lemma gz_avail_strerr_ret_walkA :
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (SP : Z) (RNG : footprint),
    nrl_fpA RNG 176 SP ->
    evtF psegsAS RNG
      (fun ms' =>
         ms' = MS (mkR (Z_to_bv 64 (AddrAS.f_gz_avail + 816)) sp gp tp t0 t1 t2 s0 s1 s0 (Z_to_bv 64 (-1)) a0
                       a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 AddrAS.f_gz_error) fc None m (seg_rom psegsAS))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAS.f_gz_avail + 800)) fc None m (seg_rom psegsAS)).
Proof.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m SP RNG (RIMG & RSTK).
   
  zstep. zstep. zstep. zstep.
  apply evtF_done. reflexivity.
Qed.



Definition gav_load_preA (a0 sp : word) (p err ain nin inp : Z) (m : mem) (RNG : footprint) (lo : Z) : Prop :=
  bv_unsigned a0 = p /\ (err = 0 \/ err = -5) /\ 0 <= ain < 2 ^ 31
  /\ rw_cells psegsAS m (p + 120) [C4 (Z_to_bv 64 err)] /\ rw_cells psegsAS m (p + 88) [C4 (Z_to_bv 64 0)]
  /\ rw_cells psegsAS m (p + 144) [C4 (Z_to_bv 64 ain)] /\ rw_cells psegsAS m (p + 136) [C8 (Z_to_bv 64 nin)]
  /\ rw_cells psegsAS m (p + 48) [C8 (Z_to_bv 64 inp)]
  /\ gz_blkA m p /\ mem_inv psegsAS m /\ stk psegsAS m lo (bv_unsigned sp)
  /\ nrl_geoA 176 (bv_unsigned sp) lo /\ nrl_fpA RNG 176 (bv_unsigned sp)
  /\ (p + 248 <= bv_unsigned sp - 176 \/ bv_unsigned sp <= p)
  /\ shbase_ok psegsAS m /\ gz_fpA RNG p.



Definition gav_join_postA (p : Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z) : machine_state -> Prop :=
  fun ms' => exists (a0' a1' a2' a3' a4' a5' a6' a7' : word) (j : list byte) (m' : mem),
    ms' = MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -176)) gp tp
                  (Z_to_bv 64 (p + 144)) (Z_to_bv 64 (p + 48)) (Z_to_bv 64 (p + 136))
                  (Z_to_bv 64 p) s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 (Z_to_bv 64 (p + 88)) s5 s6 s7 s8
                  (Z_to_bv 64 SHB) s10 (Z_to_bv 64 (shadow_of p + 11))
                  (Z_to_bv 64 (Z.shiftr p 3 + 17)) (Z_to_bv 64 (shadow_of p + 18)) t5 t6)
             F (Z_to_bv 64 (AddrAS.f_gz_avail + 336)) fc None m' (seg_rom psegsAS)
    /\ rw_cells psegsAS m' (bv_unsigned sp + -176) (CB 72 j :: gav_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)
    /\ munch [(bv_unsigned sp - 176, bv_unsigned sp)] m m'
    /\ mem_inv psegsAS m' /\ stk psegsAS m' lo (bv_unsigned sp + -176) /\ wmono psegsAS m m'.

 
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
    pose proof (munch_refl [(z - 176, z)] m) as MU; pose proof (wmono_refl psegsAS m) as WM;
    pose proof (nshz_248 p ltac:(lia) AL) as N31;
    unfold shz0 in SZ; rewrite N31 in SZ; unfold shadow_of in SZ;
    rewrite N31 in FPS; unfold shadow_of in FPS; change (Z.of_nat 31) with 31 in FPS;
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity);
    assert (P24 : 0 <= p /\ p + 248 <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RV; lia);
    assert (SV1 : Z.shiftr p 3 + SHB + 31 <= z - 176)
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



Local Ltac gl_eof p SV ESV SZ :=
  zstep; zstep; zstep; vsh p 88 SV ESV; shz_rd SZ 11;
  zstep; zstep; if_false;
  zstep; rewrite (sx32_small 0) by lia; zstep; (let B := fresh "B" in brF_t B; clear B);
  zstep; zstep; zstep; vsh p 144 SV ESV; shz_rd SZ 18;
  zstep; zstep; if_false;
  zstep.

 
Local Ltac gl_join SV ESV Espz FR MU MI ST WM :=
  unfold id in ESV; subst SV;
  apply evtF_done; unfold gav_join_postA;
  do 10 eexists; rewrite <- Espz;
  split; [reflexivity|];
  split; [exact FR|]; split; [exact MU|]; split; [exact MI|]; split; [exact ST| exact WM].

 
Lemma gz_avail_load_head0_walkA :
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p err nin inp : Z) (RNG : footprint) (lo : Z),
    gav_load_preA a0 sp p err 0 nin inp m RNG lo ->
    evtF psegsAS RNG
      (gav_join_postA p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t5 t6 F fc m lo)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAS.f_gz_avail) fc None m (seg_rom psegsAS)).
Proof.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m p err nin inp RNG lo PRE.
  gl_start PRE.
   
  zstep. carve_frame 176%nat ST.
  apply (rw_cells_split_CB psegsAS _ _ [] 176 _ [] [72; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR;
    [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. vsh p 120 SV ESV. shz_rd SZ 15.
  zstep. zstep. if_false.
  zstep.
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

 
Lemma gz_avail_load_headq_walkA :
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p err ain inp : Z) (RNG : footprint) (lo : Z),
    gav_load_preA a0 sp p err ain inp inp m RNG lo -> ain <> 0 -> 0 <= inp < 2 ^ 64 ->
    evtF psegsAS RNG
      (gav_join_postA p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t5 t6 F fc m lo)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAS.f_gz_avail) fc None m (seg_rom psegsAS)).
Proof.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m p err ain inp RNG lo PRE AN INR.
  gl_start PRE.
   
  zstep. carve_frame 176%nat ST.
  apply (rw_cells_split_CB psegsAS _ _ [] 176 _ [] [72; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR;
    [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. vsh p 120 SV ESV. shz_rd SZ 15.
  zstep. zstep. if_false.
  zstep.
  destruct ERR as [E | E]; subst err.
  - rewrite (sx32_small 0) by lia. zstep. brF_t B1. clear B1.
    gl_eof p SV ESV SZ.
     
    rewrite (sx32_small ain) by lia. zstep. zstep. zstep. zstep. brF_f B4. clear B4.
     
    zstep. zstep. vsh p 48 SV ESV. shz_rd SZ 6.
    zstep. zstep. if_false.
    zstep. vsh p 136 SV ESV. shz_rd SZ 17.
    zstep. zstep. if_false.
    zstep. zstep. zstep. brF_t B5. clear B5.
    gl_join SV ESV Espz FR MU MI ST WM.
  - rewrite (sx32_small (-5)) by lia. zstep. brF_f B1. clear B1. zstep. zstep. brF_f B2. clear B2.
    gl_eof p SV ESV SZ.
    rewrite (sx32_small ain) by lia. zstep. zstep. zstep. zstep. brF_f B4. clear B4.
    zstep. zstep. vsh p 48 SV ESV. shz_rd SZ 6.
    zstep. zstep. if_false.
    zstep. vsh p 136 SV ESV. shz_rd SZ 17.
    zstep. zstep. if_false.
    zstep. zstep. zstep. brF_t B5. clear B5.
    gl_join SV ESV Espz FR MU MI ST WM.
Qed.



Definition gav_tail_preA (p ain inp size ag : Z) (m : mem) (RNG : footprint) (SP lo : Z) (fr : list cell) : Prop :=
  0 <= ain < 2 ^ 31 /\ 0 <= size < 2 ^ 31
  /\ rw_cells psegsAS m (p + 144) [C4 (Z_to_bv 64 ain)] /\ rw_cells psegsAS m (p + 48) [C8 (Z_to_bv 64 inp)]
  /\ rw_cells psegsAS m (p + 40) [C4 (Z_to_bv 64 size)] /\ rw_cells psegsAS m (p + 76) [C4 (Z_to_bv 64 ag)]
  /\ gz_blkA m p /\ gav_midA m RNG SP lo fr
  /\ (p + 248 <= SP - 176 \/ SP <= p) /\ gz_fpA RNG p.



Definition gav_errno_call_postA (p ain inp size : Z) (gp tp s1 s2 s3 s6 : word) (sv : list cell)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (SP lo : Z) : machine_state -> Prop :=
  fun ms' => exists (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (j0 j8 : list byte)
                    (m' : mem),
    ms' = MS (mkR (Z_to_bv 64 (AddrAS.f_gz_avail + 448)) (Z_to_bv 64 (SP + -176)) gp tp t0' t1' t2'
                  (Z_to_bv 64 p) s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 (Z_to_bv 64 (p + 88)) (Z_to_bv 64 (p + 76)) s6
                  (Z_to_bv 64 inp) (Z_to_bv 64 size) (Z_to_bv 64 SHB) (Z_to_bv 64 ain)
                  (Z_to_bv 64 (shadow_of p + 11)) t3' t4' t5' t6')
             F (Z_to_bv 64 AddrAS.f___errno_location) fc None m' (seg_rom psegsAS)
    /\ rw_cells psegsAS m' (SP + -176) (gav_spillA j0 j8 p ++ sv)
    /\ rw_cells psegsAS m' (p + 76) [C4 (Z_to_bv 64 0)]
    /\ munch [(SP - 176, SP); (p + 76, p + 80)] m m'
    /\ mem_inv psegsAS m' /\ stk psegsAS m' lo (SP + -176) /\ wmono psegsAS m m'.

 
Lemma gz_avail_load_tail_walkA :
  forall (ra gp tp s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s6 s7 s8 s10 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p ain inp size ag : Z) (RNG : footprint) (SP lo : Z)
         (j : list byte) (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    gav_tail_preA p ain inp size ag m RNG SP lo
      (CB 72 j :: gav_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    evtF psegsAS RNG
      (gav_errno_call_postA p ain inp size gp tp s1 s2 s3 s6
         (gav_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') F fc m SP lo)
      (MS (mkR ra (Z_to_bv 64 (SP + -176)) gp tp
               (Z_to_bv 64 (p + 144)) (Z_to_bv 64 (p + 48)) (Z_to_bv 64 (p + 136))
               (Z_to_bv 64 p) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (Z_to_bv 64 (p + 88)) s5 s6 s7 s8
               (Z_to_bv 64 SHB) s10 (Z_to_bv 64 (shadow_of p + 11))
               (Z_to_bv 64 (Z.shiftr p 3 + 17)) (Z_to_bv 64 (shadow_of p + 18)) t5 t6)
          F (Z_to_bv 64 (AddrAS.f_gz_avail + 336)) fc None m (seg_rom psegsAS)).
Proof.
  intros ra gp tp s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s6 s7 s8 s10 t5 t6 F fc m p ain inp size ag RNG SP lo
         j ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11'
         (AIN & SIZ & CA & CI & CS & CG & (AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & (FPB & FPS)).
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  pose proof (munch_refl [(SP - 176, SP); (p + 76, p + 80)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  assert (P24 : 0 <= p /\ p + 248 <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RV; lia).
  pose proof (nshz_248 p ltac:(lia) AL) as N31.
  unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
  rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
  assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
  assert (SV1 : Z.shiftr p 3 + SHB + 31 <= SP - 176)
    by (unfold amem_rng, SHB, HIGHMEM_LO in *; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).
  assert (SV0 : 0 <= Z.shiftr p 3 + SHB)
    by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB)
    by (unfold amem_rng, SHB, HIGHMEM_LO in *; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).
  unfold shadow_of.
  set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
  unfold HIGHMEM_LO in SPL. unfold gav_savedA in FR.
  apply (rw_cells_split_CB psegsAS _ _ [] 72 _ _ [8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
   
  zstep. zstep. vsh p 48 SV ESV. shz_rd SZ 6. shz_rd SZ 18.
  zstep. zstep. if_false.
  zstep. zstep. zstep. if_false.
   
  zstep. zstep. zstep. vsh p 40 SV ESV. shz_rd SZ 5.
  zstep. zstep. rewrite (zx32_smallL ain) by lia. zstep. if_false.
   
  zstep. zstep. zstep. vsh p 76 SV ESV.
  zstep. shz_rd SZ 9.
  zstep. zstep. rewrite (sx32_small size) by lia. zstep. if_false.
   
  zstep. zstep. zstep. zstep. zstep. zstep.
  zstep. zstep.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold gav_errno_call_postA, gav_spillA, gav_savedA, shadow_of.
  do 18 eexists.
  split; [reflexivity|].
  split; [exact FR|]. split; [exact CG|]. split; [exact MU|]. split; [exact MI|]. split; [exact ST| exact WM].
Qed.

 
Local Lemma sxb_smallL : forall r, 0 <= r < 128 -> sxb (Z_to_bv 8 r) = Z_to_bv 64 r.
Proof.
  intros r Hr. unfold sxb. f_equal. unfold bv_signed. rewrite Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. change (2 ^ Z.of_N 8) with 256. change (Z.div 256 2) with 128.
  Z.div_mod_to_equations. lia.
Qed.

 
Local Lemma nshz_4L : forall E, 0 <= E -> E mod 4 = 0 -> nshz E 4 = 1%nat.
Proof.
  intros E H0 H4. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  replace ((E + 4 - 1) / 8 - E / 8 + 1) with 1 by (Z.div_mod_to_equations; lia). reflexivity.
Qed.



Definition gav_errno_ret_preA (p ain size E ev : Z) (m : mem) (RNG : footprint) (SP lo : Z) (fr : list cell) : Prop :=
  0 <= ain /\ ain <= size /\ size < 2 ^ 31
  /\ rw_cells psegsAS m E [C4 (Z_to_bv 64 ev)] /\ shz psegsAS m E 4 /\ E mod 4 = 0 /\ amem_rng E 4
  /\ gz_blkA m p /\ gav_midA m RNG SP lo fr
  /\ (p + 248 <= SP - 176 \/ SP <= p) /\ (E + 4 <= SP - 176 \/ SP <= E) /\ (E + 4 <= p \/ p + 248 <= E)
  /\ gz_fpA RNG p /\ rng RNG E 4 /\ rng RNG (shadow_of E) 1.

 
Local Lemma signed_smallL : forall a, 0 <= a < 2 ^ 63 -> bv_signed (Z_to_bv 64 a) = a.
Proof.
  intros a Ha. unfold bv_signed. rewrite Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. change (2 ^ Z.of_N 64) with (2 ^ 64).
  Z.div_mod_to_equations. lia.
Qed.

Local Lemma lts_ltL : forall a b, 0 <= a < 2 ^ 63 -> 0 <= b < 2 ^ 63 -> a < b ->
  bv_lts (Z_to_bv 64 a) (Z_to_bv 64 b) = true.
Proof. intros a b Ha Hb Hab. unfold bv_lts. rewrite !signed_smallL by lia. apply Z.ltb_lt. exact Hab. Qed.

 
Local Lemma swrap32_smallL : forall e, - 2 ^ 31 <= e < 2 ^ 31 -> bv_swrap 32 e = e.
Proof.
  intros e He. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.

 
Local Lemma land7_28L : forall p, p mod 8 = 0 -> Z.land (p + 28) 7 = 4.
Proof.
  intros p H. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. change (2 ^ 3) with 8.
  Z.div_mod_to_equations. lia.
Qed.



Definition gav_spill2A (j0 : list byte) (p : Z) : list cell :=
  [CB 8 j0; C8 (Z_to_bv 64 7); C8 (Z_to_bv 64 (shadow_of p + 9)); C8 (Z_to_bv 64 (shadow_of p + 6));
   C8 (Z_to_bv 64 (shadow_of p + 18)); C8 (Z_to_bv 64 (Z.shiftr p 3 + 17)); C8 (Z_to_bv 64 (p + 136));
   C8 (Z_to_bv 64 (p + 48)); C8 (Z_to_bv 64 (p + 144))].



Definition gav_loop_msA (p ain inp size E got : Z) (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (SP : Z) : machine_state :=
  MS (mkR ra (Z_to_bv 64 (SP + -176)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 (inp + ain))
          a0 a1 a2 a3 a4 a5 a6 a7
          (Z_to_bv 64 (shadow_of E)) (Z_to_bv 64 got) (Z_to_bv 64 (p + 88)) (Z_to_bv 64 (p + 76)) (Z_to_bv 64 E)
          (Z_to_bv 64 (p + 28)) (Z_to_bv 64 (shadow_of p + 3)) (Z_to_bv 64 SHB) (Z_to_bv 64 (size - ain))
          (Z_to_bv 64 (shadow_of p + 11)) t3 t4 t5 t6)
     F (Z_to_bv 64 (AddrAS.f_gz_avail + 508)) fc None m (seg_rom psegsAS).



Definition gav_errno_ret_postA (p ain inp size E : Z) (ra gp tp t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (sv : list cell) (F : bvmap 5 word) (fc : bv 32) (m : mem) (SP lo : Z) : machine_state -> Prop :=
  fun ms' => exists (a0' a1' : word) (j0 : list byte) (m' : mem),
    ms' = gav_loop_msA p ain inp size E 0 ra gp tp t0 t1 t2 a0' a1' a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m' SP
    /\ rw_cells psegsAS m' (SP + -176) (gav_spill2A j0 p ++ sv)
    /\ rw_cells psegsAS m' E [C4 (Z_to_bv 64 0)]
    /\ munch [(SP - 176, SP); (E, E + 4)] m m'
    /\ mem_inv psegsAS m' /\ stk psegsAS m' lo (SP + -176) /\ wmono psegsAS m m'.

 
Lemma gz_avail_errno_ret_walkA :
  forall (ra gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s6 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p ain inp size E ev : Z) (RNG : footprint) (SP lo : Z)
         (j0 j8 : list byte) (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    gav_errno_ret_preA p ain size E ev m RNG SP lo
      (gav_spillA j0 j8 p ++ gav_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    evtF psegsAS RNG
      (gav_errno_ret_postA p ain inp size E ra gp tp t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
         (gav_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') F fc m SP lo)
      (MS (mkR ra (Z_to_bv 64 (SP + -176)) gp tp t0 t1 t2 (Z_to_bv 64 p) s1 (Z_to_bv 64 E) a1 a2 a3 a4 a5 a6 a7 s2 s3
               (Z_to_bv 64 (p + 88)) (Z_to_bv 64 (p + 76)) s6 (Z_to_bv 64 inp) (Z_to_bv 64 size) (Z_to_bv 64 SHB)
               (Z_to_bv 64 ain) (Z_to_bv 64 (shadow_of p + 11)) t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAS.f_gz_avail + 448)) fc None m (seg_rom psegsAS)).
Proof.
  intros ra gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s6 t3 t4 t5 t6 F fc m p ain inp size E ev RNG SP lo j0 j8
         ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11'
         (AIN & AS & SIZ & CE & SE & E4 & RE & (AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & EFR & EBL
          & (FPB & FPS) & FPE & FPSE).
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  pose proof (munch_refl [(SP - 176, SP); (E, E + 4)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  assert (P24 : 0 <= p /\ p + 248 <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RV; lia).
  assert (E24 : 0 <= E /\ E + 4 <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RE; lia).
  pose proof (nshz_248 p ltac:(lia) AL) as N31.
  unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
  rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
  assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
  assert (SV1 : Z.shiftr p 3 + SHB + 31 <= SP - 176)
    by (unfold amem_rng, SHB, HIGHMEM_LO in *; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).
  assert (SV0 : 0 <= Z.shiftr p 3 + SHB)
    by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB)
    by (unfold amem_rng, SHB, HIGHMEM_LO in *; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).
   
  destruct SE as (r & RO & SE). unfold shz_bytes in SE. rewrite (nshz_4L E ltac:(lia) E4) in SE.
  cbn [Nat.pred repeat app] in SE. unfold shadow_of in SE, FPSE.
  assert (SE1 : Z.shiftr E 3 + SHB + 1 <= SP - 176)
    by (unfold amem_rng, SHB, HIGHMEM_LO in *; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).
  assert (SE0 : 0 <= Z.shiftr E 3 + SHB)
    by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  unfold shadow_of.
  set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
  unfold HIGHMEM_LO in SPL. unfold gav_spillA, gav_savedA in FR. cbn [app] in FR.
   
  zstep. zstep. zstep.
  pose proof (u8ro_read psegsAS m (Z.shiftr E 3 + SHB) [Z_to_bv 8 r] 0 (Z_to_bv 8 r) (wa (Z.shiftr E 3 + SHB)) SE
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
  all: zstep.
  all: zstep.
  all: rewrite (swrap32_smallL (size - ain)) by lia.
  all: zstep.
  all: zstep.
  all: zstep.
  all: zstep.
  all: rewrite (land7_28L p AL).
  all: zstep.
  all: vsh p 28 SV ESV.
  all: zstep.
  all: zstep.
  all: unfold id in ESV; subst SV.
  all: apply evtF_done; unfold gav_errno_ret_postA, gav_loop_msA, gav_spill2A, gav_savedA, shadow_of.
  all: do 4 eexists.
  all: split; [reflexivity|].
  all: split; [exact FR|]; split; [exact CE|]; split; [exact MU|]; split; [exact MI|]; split; [exact ST| exact WM].
Qed.



Definition gav_loop_preA (p fd size ain got : Z) (m : mem) (RNG : footprint) (SP : Z) : Prop :=
  0 <= got /\ got <= size - ain /\ size - ain < 2 ^ 31 /\ - 2 ^ 31 <= fd < 2 ^ 31
  /\ rw_cells psegsAS m (p + 28) [C4 (Z_to_bv 64 fd)] /\ gz_blkA m p
  /\ nrl_fpA RNG 176 SP /\ gz_fpA RNG p.



Definition gav_read_call_msA (p ain inp size E fd got : Z) (gp tp t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (SP : Z) : machine_state :=
  MS (mkR (Z_to_bv 64 (AddrAS.f_gz_avail + 552)) (Z_to_bv 64 (SP + -176)) gp tp t0 t1 t2
          (Z_to_bv 64 p) (Z_to_bv 64 (inp + ain))
          (Z_to_bv 64 fd) (Z_to_bv 64 (inp + ain + got)) (Z_to_bv 64 (Z.min (size - ain - got) (2 ^ 30)))
          a3 a4 a5 a6 a7
          (Z_to_bv 64 (shadow_of E)) (Z_to_bv 64 got) (Z_to_bv 64 (p + 88)) (Z_to_bv 64 (p + 76)) (Z_to_bv 64 E)
          (Z_to_bv 64 (p + 28)) (Z_to_bv 64 (shadow_of p + 3)) (Z_to_bv 64 SHB) (Z_to_bv 64 (size - ain))
          (Z_to_bv 64 (shadow_of p + 11)) t3 t4 t5 t6)
     F (Z_to_bv 64 AddrAS.f_tramp_sys_read) fc None m (seg_rom psegsAS).

 
Lemma gz_avail_read_call_walkA :
  forall (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p ain inp size E fd got : Z) (RNG : footprint) (SP : Z),
    gav_loop_preA p fd size ain got m RNG SP ->
    evtF psegsAS RNG
      (fun ms' => ms' = gav_read_call_msA p ain inp size E fd got gp tp t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP)
      (gav_loop_msA p ain inp size E got ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p ain inp size E fd got RNG SP
         (G0 & GW & WS & FDR & CFD & (AL & SZ & RV) & (RIMG & RSTK) & (FPB & FPS)).
  assert (P24 : 0 <= p /\ p + 248 <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RV; lia).
  pose proof (nshz_248 p ltac:(lia) AL) as N31.
  unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
  rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
  assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
  assert (SV0 : 0 <= Z.shiftr p 3 + SHB)
    by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  unfold gav_loop_msA, shadow_of.
  set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
   
  zstep. rewrite (swrap32_smallL (size - ain - got)) by lia.
  zstep. zstep.
  destruct (Z_lt_le_dec (size - ain - got) (2 ^ 30)) as [LT | GE]; [brF_t BC | brF_f BC; zstep].
  all: clear BC.
   
  all: shz_rd SZ 3.
  all: zstep.
  all: zstep.
  all: if_false.
  all: zstep.
  all: rewrite (sx32_small fd) by lia.
  all: zstep.
  all: zstep.
  all: zstep.
  all: zstep.
   
  all: match goal with
       | |- context [Z.land ?g ?k] =>
           replace (Z.land g k) with g
             by (change k with (Z.ones 32); rewrite Z.land_ones by lia; symmetry; apply Z.mod_small; lia)
       end.
  all: unfold id in ESV; subst SV.
  all: apply evtF_done; unfold gav_read_call_msA, shadow_of.
  1: rewrite Z.min_l by lia.
  2: rewrite Z.min_r by lia.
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

 
Definition gav_at_msA (pc p ain inp size E got : Z) (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (SP : Z) : machine_state :=
  MS (mkR ra (Z_to_bv 64 (SP + -176)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 (inp + ain))
          a0 a1 a2 a3 a4 a5 a6 a7
          (Z_to_bv 64 (shadow_of E)) (Z_to_bv 64 got) (Z_to_bv 64 (p + 88)) (Z_to_bv 64 (p + 76)) (Z_to_bv 64 E)
          (Z_to_bv 64 (p + 28)) (Z_to_bv 64 (shadow_of p + 3)) (Z_to_bv 64 SHB) (Z_to_bv 64 (size - ain))
          (Z_to_bv 64 (shadow_of p + 11)) t3 t4 t5 t6)
     F (Z_to_bv 64 pc) fc None m (seg_rom psegsAS).



Lemma gz_avail_read_more_walkA :
  forall (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p ain inp size E got r : Z) (RNG : footprint) (SP : Z),
    nrl_fpA RNG 176 SP -> 0 <= got -> 0 < r -> got + r < size - ain -> size - ain < 2 ^ 31 ->
    evtF psegsAS RNG
      (fun ms' => ms' = gav_loop_msA p ain inp size E (got + r) ra gp tp t0 t1 t2 (Z_to_bv 64 r) (Z_to_bv 64 r)
                          a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP)
      (gav_at_msA (AddrAS.f_gz_avail + 552) p ain inp size E got ra gp tp t0 t1 t2 (Z_to_bv 64 r) a1
                  a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p ain inp size E got r RNG SP
         (RIMG & RSTK) G0 R0 GR WS.
  unfold gav_at_msA.
   
  zstep. replace (r + 0) with r by lia. rewrite (swrap32_smallL r) by lia.
  zstep.
  decide_lts false.
  zstep. rewrite (swrap32_smallL (got + r)) by lia.
  zstep. brF_t BM. clear BM.
  apply evtF_done. unfold gav_loop_msA. reflexivity.
Qed.



Lemma gz_avail_read_enough_walkA :
  forall (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p ain inp size E got r : Z) (RNG : footprint) (SP : Z),
    nrl_fpA RNG 176 SP -> 0 <= got -> 0 < r -> size - ain <= got + r -> got + r < 2 ^ 31 -> 0 <= size - ain ->
    evtF psegsAS RNG
      (fun ms' => ms' = gav_at_msA (AddrAS.f_gz_avail + 608) p ain inp size E (got + r) ra gp tp t0 t1 t2
                          (Z_to_bv 64 r) (Z_to_bv 64 r) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP)
      (gav_at_msA (AddrAS.f_gz_avail + 552) p ain inp size E got ra gp tp t0 t1 t2 (Z_to_bv 64 r) a1
                  a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p ain inp size E got r RNG SP
         (RIMG & RSTK) G0 R0 GR GS WS.
  unfold gav_at_msA.
   
  zstep. replace (r + 0) with r by lia. rewrite (swrap32_smallL r) by lia.
  zstep. decide_lts false.
  zstep. rewrite (swrap32_smallL (got + r)) by lia.
  zstep. brF_f BM. clear BM.
  zstep.
  apply evtF_done. reflexivity.
Qed.

 
Local Lemma z2bv_wrapL : forall x, Z_to_bv 64 (x + 2 ^ 64) = Z_to_bv 64 x.
Proof.
  intros x. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2 ^ 64).
  rewrite <- Z.add_mod_idemp_r by lia. rewrite Z.mod_same by lia. rewrite Z.add_0_r. reflexivity.
Qed.



Lemma gz_avail_read_fail_walkA :
  forall (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p ain inp size E got r : Z) (RNG : footprint) (SP : Z),
    nrl_fpA RNG 176 SP -> - 2 ^ 31 <= r < 0 ->
    evtF psegsAS RNG
      (fun ms' => ms' = gav_at_msA (AddrAS.f_gz_avail + 740) p ain inp size E got ra gp tp t0 t1 t2
                          (Z_to_bv 64 r) (Z_to_bv 64 r) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP)
      (gav_at_msA (AddrAS.f_gz_avail + 552) p ain inp size E got ra gp tp t0 t1 t2 (Z_to_bv 64 r) a1
                  a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p ain inp size E got r RNG SP
         (RIMG & RSTK) RN.
  unfold gav_at_msA.
   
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



Definition gav_eof_preA (p ef : Z) (m : mem) (RNG : footprint) (SP : Z) : Prop :=
  rw_cells psegsAS m (p + 88) [C4 (Z_to_bv 64 ef)] /\ gz_blkA m p /\ mem_inv psegsAS m
  /\ nrl_fpA RNG 176 SP /\ gz_fpA RNG p.

 
Definition gav_eof_postA (p ain inp size E got r : Z) (ra gp tp t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (SP : Z) : machine_state -> Prop :=
  fun ms' => exists m' : mem,
    ms' = gav_at_msA (AddrAS.f_gz_avail + 608) p ain inp size E got ra gp tp t0 t1 t2
                     (Z_to_bv 64 1) (Z_to_bv 64 r) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m' SP
    /\ rw_cells psegsAS m' (p + 88) [C4 (Z_to_bv 64 1)]
    /\ munch [(p + 88, p + 92)] m m' /\ mem_inv psegsAS m' /\ wmono psegsAS m m'.

Local Lemma gz_avail_read_eof_auxA :
  forall (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p ain inp size E got ef r : Z) (RNG : footprint) (SP : Z),
    r = 0 -> gav_eof_preA p ef m RNG SP ->
    evtF psegsAS RNG
      (gav_eof_postA p ain inp size E got r ra gp tp t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP)
      (gav_at_msA (AddrAS.f_gz_avail + 552) p ain inp size E got ra gp tp t0 t1 t2 (Z_to_bv 64 r) a1
                  a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p ain inp size E got ef r RNG SP
         R0 (CF & (AL & SZ & RV) & MI & (RIMG & RSTK) & (FPB & FPS)).
  pose proof (munch_refl [(p + 88, p + 92)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  assert (P24 : 0 <= p /\ p + 248 <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RV; lia).
  pose proof (nshz_248 p ltac:(lia) AL) as N31.
  unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
  rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
  assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
  assert (SV0 : 0 <= Z.shiftr p 3 + SHB)
    by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB)
    by (unfold amem_rng, SHB, HIGHMEM_LO in *; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).
  unfold gav_at_msA, shadow_of.
  set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
   
  zstep. replace (r + 0) with r by lia. rewrite (swrap32_smallL r) by lia.
  zstep. decide_lts true.
  zstep. decide_lts false.
   
  shz_rd SZ 11.
  zstep. zstep. if_false.
  zstep. zstep.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold gav_eof_postA, gav_at_msA, shadow_of.
  eexists. split; [reflexivity|].
  split; [exact CF|]. split; [exact MU|]. split; [exact MI| exact WM].
Qed.

 
Lemma gz_avail_read_eof_walkA :
  forall (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p ain inp size E got ef : Z) (RNG : footprint) (SP : Z),
    gav_eof_preA p ef m RNG SP ->
    evtF psegsAS RNG
      (gav_eof_postA p ain inp size E got 0 ra gp tp t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP)
      (gav_at_msA (AddrAS.f_gz_avail + 552) p ain inp size E got ra gp tp t0 t1 t2 (Z_to_bv 64 0) a1
                  a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p ain inp size E got ef RNG SP PRE.
  exact (gz_avail_read_eof_auxA ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p ain inp size E got ef 0
           RNG SP eq_refl PRE).
Qed.



Definition gav_done_preA (p ain nin inp got : Z) (m : mem) (RNG : footprint) (SP lo : Z) (fr : list cell) : Prop :=
  0 <= ain /\ 0 <= got /\ ain + got < 2 ^ 31
  /\ rw_cells psegsAS m (p + 144) [C4 (Z_to_bv 64 ain)] /\ rw_cells psegsAS m (p + 136) [C8 (Z_to_bv 64 nin)]
  /\ rw_cells psegsAS m (p + 48) [C8 (Z_to_bv 64 inp)]
  /\ gz_blkA m p /\ gav_midA m RNG SP lo fr
  /\ (p + 248 <= SP - 176 \/ SP <= p) /\ gz_fpA RNG p.



Definition gav_done_postA (p ain inp got : Z)
    (ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (SP lo : Z) : machine_state -> Prop :=
  fun ms' => exists (a1' a2' : word) (m' : mem),
    ms' = MS (mkR ra (Z_to_bv 64 SP) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1' a2' a3 a4 a5 a6 a7
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegsAS)
    /\ rw_cells psegsAS m' (p + 144) [C4 (Z_to_bv 64 (ain + got))]
    /\ rw_cells psegsAS m' (p + 136) [C8 (Z_to_bv 64 inp)]
    /\ munch [(p + 144, p + 148); (p + 136, p + 144)] m m'
    /\ mem_inv psegsAS m' /\ stk psegsAS m' lo SP /\ wmono psegsAS m m'.

 
Lemma gz_avail_done_walkA :
  forall (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p ain nin inp size E got : Z) (RNG : footprint) (SP lo : Z)
         (j0 : list byte) (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    gav_done_preA p ain nin inp got m RNG SP lo
      (gav_spill2A j0 p ++ gav_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    evtF psegsAS RNG
      (gav_done_postA p ain inp got ra' gp tp t0 t1 t2 s0' s1' a3 a4 a5 a6 a7 s2' s3' s4' s5' s6' s7' s8' s9' s10'
                      s11' t3 t4 t5 t6 F fc m SP lo)
      (gav_at_msA (AddrAS.f_gz_avail + 608) p ain inp size E got ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
                  t3 t4 t5 t6 F fc m SP).
Proof.
  intros ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p ain nin inp size E got RNG SP lo j0
         ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11'
         (AIN & G0 & AG & CA & CN & CI & (AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & (FPB & FPS)).
  pose proof GEO as GEO0. pose proof FP as FP0.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  pose proof (munch_refl [(p + 144, p + 148); (p + 136, p + 144)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  assert (P24 : 0 <= p /\ p + 248 <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RV; lia).
  pose proof (nshz_248 p ltac:(lia) AL) as N31.
  unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
  rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
  assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
  assert (SV1 : Z.shiftr p 3 + SHB + 31 <= SP - 176)
    by (unfold amem_rng, SHB, HIGHMEM_LO in *; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).
  assert (SV0 : 0 <= Z.shiftr p 3 + SHB)
    by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB)
    by (unfold amem_rng, SHB, HIGHMEM_LO in *; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).
  unfold gav_spill2A, gav_savedA, shadow_of in FR. cbn [app] in FR.
  unfold gav_at_msA, shadow_of.
  set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
  unfold HIGHMEM_LO in SPL.
   
  zstep. shz_rd SZ 18.
  zstep. zstep. if_false.
  zstep. zstep. rewrite (sx32_small ain) by lia.
  zstep. zstep.
   
  zstep. shz_rd SZ 6.
  zstep. zstep. zstep. if_false.
   
  zstep. zstep. replace (Z.shiftr p 3 + 17 + SHB) with (SV + 17) by (unfold id in ESV; lia). shz_rd SZ 17.
  zstep. zstep. zstep. if_false.
   
  zstep. zstep.
   
  pose proof (rw_cells_merge psegsAS _ (SP + -176) []
                [CB 8 j0; C8 (Z_to_bv 64 7); C8 (Z_to_bv 64 (SV + 9)); C8 (Z_to_bv 64 (SV + 6));
                 C8 (Z_to_bv 64 (SV + 18)); C8 (Z_to_bv 64 (Z.shiftr p 3 + 17)); C8 (Z_to_bv 64 (p + 136));
                 C8 (Z_to_bv 64 (p + 48)); C8 (Z_to_bv 64 (p + 144))]
                [C8 s11'; C8 s10'; C8 s9'; C8 s8'; C8 s7'; C8 s6'; C8 s5'; C8 s4'; C8 s3'; C8 s2'; C8 s1'; C8 s0';
                 C8 ra'] FR) as MG.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_mono.
  - eapply gz_avail_exit_walkA. split; [exact MG|]. split; [exact ST|]. split; [exact MI|]. split; [exact GEO0| exact FP0].
  - intros ms' (EQ & ST'). unfold gav_done_postA. do 3 eexists. split; [exact EQ|].
    split; [exact CA|]. split; [exact CN|]. split; [exact MU|]. split; [exact MI|]. split; [exact ST'| exact WM].
Qed.



Definition gav_err_preA (p E ev ag : Z) (m : mem) (RNG : footprint) (SP lo : Z) (fr : list cell) : Prop :=
  0 <= ev < 2 ^ 31
  /\ rw_cells psegsAS m E [C4 (Z_to_bv 64 ev)] /\ shz psegsAS m E 4 /\ E mod 4 = 0 /\ amem_rng E 4
  /\ rw_cells psegsAS m (p + 76) [C4 (Z_to_bv 64 ag)]
  /\ gz_blkA m p /\ gav_midA m RNG SP lo fr
  /\ (p + 248 <= SP - 176 \/ SP <= p) /\ (E + 4 <= p \/ p + 248 <= E)
  /\ gz_fpA RNG p /\ rng RNG E 4 /\ rng RNG (shadow_of E) 1.



Lemma gz_avail_err_other_walkA :
  forall (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p ain inp size E got ev ag : Z) (RNG : footprint) (SP lo : Z)
         (fr : list cell),
    gav_err_preA p E ev ag m RNG SP lo fr -> ev <> 11 ->
    evtF psegsAS RNG
      (fun ms' => exists a1' : word,
         ms' = gav_at_msA AddrAS.f___interceptor_trampoline_strerror p ain inp size E got
                          (Z_to_bv 64 (AddrAS.f_gz_avail + 800)) gp tp t0 t1 t2
                          (Z_to_bv 64 ev) a1' a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP)
      (gav_at_msA (AddrAS.f_gz_avail + 740) p ain inp size E got ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
                  t3 t4 t5 t6 F fc m SP).
Proof.
  intros ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p ain inp size E got ev ag RNG SP lo fr
         (EV & CE & SE & E4 & RE & CG & (AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & EBL & (FPB & FPS)
          & FPE & FPSE) EN.
  destruct FP as (RIMG & RSTK).
  assert (E24 : 0 <= E /\ E + 4 <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RE; lia).
   
  destruct SE as (r0 & RO & SE). unfold shz_bytes in SE. rewrite (nshz_4L E ltac:(lia) E4) in SE.
  cbn [Nat.pred repeat app] in SE. unfold shadow_of in SE, FPSE.
  assert (SE0 : 0 <= Z.shiftr E 3 + SHB)
    by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  pose proof (u8ro_read psegsAS m (Z.shiftr E 3 + SHB) [Z_to_bv 8 r0] 0 (Z_to_bv 8 r0) (wa (Z.shiftr E 3 + SHB)) SE
                eq_refl ltac:(lia) ltac:(f_equal; lia)) as RDE.
  unfold gav_at_msA, shadow_of.
   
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
  all: apply evtF_done; unfold gav_at_msA, shadow_of; eexists; reflexivity.
Qed.



Definition gav_retry_postA (p : Z) (ms1 : word -> mem -> machine_state) (fr : list cell) (m : mem) (SP lo : Z)
    : machine_state -> Prop :=
  fun ms' => exists (a1' : word) (m' : mem),
    ms' = ms1 a1' m'
    /\ rw_cells psegsAS m' (SP + -176) fr /\ rw_cells psegsAS m' (p + 76) [C4 (Z_to_bv 64 1)]
    /\ munch [(p + 76, p + 80)] m m'
    /\ mem_inv psegsAS m' /\ stk psegsAS m' lo (SP + -176) /\ wmono psegsAS m m'.



Local Ltac ge_start PRE :=
  destruct PRE as (EV & CE & SE & E4 & RE & CG & (AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & EBL
                   & (FPB & FPS) & FPE & FPSE);
  destruct GEO as (LO & SP16 & SPH & SPL & IL); destruct FP as (RIMG & RSTK);
  match type of ST with stk _ ?m _ (?SP + -176) =>
  match type of AL with ?p mod 8 = 0 =>
  match type of E4 with ?E mod 4 = 0 =>
    pose proof (munch_refl [(p + 76, p + 80)] m) as MU; pose proof (wmono_refl psegsAS m) as WM;
    assert (P24 : 0 <= p /\ p + 248 <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RV; lia);
    assert (E24 : 0 <= E /\ E + 4 <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RE; lia);
    pose proof (nshz_248 p ltac:(lia) AL) as N31;
    unfold shz0 in SZ; rewrite N31 in SZ; unfold shadow_of in SZ;
    rewrite N31 in FPS; unfold shadow_of in FPS; change (Z.of_nat 31) with 31 in FPS;
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity);
    assert (SV1 : Z.shiftr p 3 + SHB + 31 <= SP - 176)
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
          Z.div_mod_to_equations; lia)
  end end end;
  unfold gav_spill2A, gav_savedA, shadow_of in FR; cbn [app] in FR;
  unfold HIGHMEM_LO in SPL.



Lemma gz_avail_err_again_walkA :
  forall (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p ain inp size E got ag : Z) (RNG : footprint) (SP lo : Z)
         (j0 : list byte) (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    gav_err_preA p E 11 ag m RNG SP lo
      (gav_spill2A j0 p ++ gav_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    0 < got < 2 ^ 31 ->
    evtF psegsAS RNG
      (gav_retry_postA p
         (fun a1' m' => gav_at_msA (AddrAS.f_gz_avail + 608) p ain inp size E got ra gp tp t0 t1 t2
                                   (Z_to_bv 64 1) a1' a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m' SP)
         (gav_spill2A j0 p ++ gav_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') m SP lo)
      (gav_at_msA (AddrAS.f_gz_avail + 740) p ain inp size E got ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
                  t3 t4 t5 t6 F fc m SP).
Proof.
  intros ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p ain inp size E got ag RNG SP lo j0
         ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' PRE GN.
  ge_start PRE.
  destruct SE as (r0 & RO & SE). unfold shz_bytes in SE. rewrite (nshz_4L E ltac:(lia) E4) in SE.
  cbn [Nat.pred repeat app] in SE. unfold shadow_of in SE, FPSE.
  pose proof (u8ro_read psegsAS m (Z.shiftr E 3 + SHB) [Z_to_bv 8 r0] 0 (Z_to_bv 8 r0) (wa (Z.shiftr E 3 + SHB)) SE
                eq_refl ltac:(lia) ltac:(f_equal; lia)) as RDE.
  unfold gav_at_msA, shadow_of.
  set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
   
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
  all: brF_f BN.
   
  all: zstep.
  all: shz_rd SZ 9.
  all: zstep.
  all: zstep.
  all: if_false.
  all: zstep.
  all: zstep.
   
  all: zstep.
  all: brF_t BG.
  all: unfold id in ESV; subst SV.
  all: apply evtF_done; unfold gav_retry_postA, gav_at_msA, gav_spill2A, gav_savedA, shadow_of.
  all: do 2 eexists.
  all: split; [reflexivity|].
  all: split; [exact FR|]; split; [exact CG|]; split; [exact MU|]; split; [exact MI|]; split; [exact ST| exact WM].
Qed.



Lemma gz_avail_err_again0_walkA :
  forall (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p ain inp size E ag : Z) (RNG : footprint) (SP lo : Z)
         (j0 : list byte) (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    gav_err_preA p E 11 ag m RNG SP lo
      (gav_spill2A j0 p ++ gav_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    evtF psegsAS RNG
      (gav_retry_postA p
         (fun a1' m' => gav_at_msA AddrAS.f___interceptor_trampoline_strerror p ain inp size E 0
                                   (Z_to_bv 64 (AddrAS.f_gz_avail + 800)) gp tp t0 t1 t2
                                   (Z_to_bv 64 11) a1' a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m' SP)
         (gav_spill2A j0 p ++ gav_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') m SP lo)
      (gav_at_msA (AddrAS.f_gz_avail + 740) p ain inp size E 0 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
                  t3 t4 t5 t6 F fc m SP).
Proof.
  intros ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p ain inp size E ag RNG SP lo j0
         ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' PRE.
  ge_start PRE.
  destruct SE as (r0 & RO & SE). unfold shz_bytes in SE. rewrite (nshz_4L E ltac:(lia) E4) in SE.
  cbn [Nat.pred repeat app] in SE. unfold shadow_of in SE, FPSE.
  pose proof (u8ro_read psegsAS m (Z.shiftr E 3 + SHB) [Z_to_bv 8 r0] 0 (Z_to_bv 8 r0) (wa (Z.shiftr E 3 + SHB)) SE
                eq_refl ltac:(lia) ltac:(f_equal; lia)) as RDE.
  unfold gav_at_msA, shadow_of.
  set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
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
  all: brF_f BN.
  all: zstep.
  all: shz_rd SZ 9.
  all: zstep.
  all: zstep.
  all: if_false.
  all: zstep.
  all: zstep.
   
  all: zstep.
  all: if_false.
   
  all: pose proof (u8ro_read psegsAS _ (Z.shiftr E 3 + SHB) [Z_to_bv 8 r0] 0 (Z_to_bv 8 r0)
                     (wa (Z.shiftr E 3 + SHB)) SE eq_refl ltac:(lia) ltac:(f_equal; lia)) as RDE2.
  all: zstep.
  1: rewrite R0.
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
  all: rewrite (sx32_small 11) by lia.
  all: zstep.
  all: unfold id in ESV; subst SV.
  all: apply evtF_done; unfold gav_retry_postA, gav_at_msA, gav_spill2A, gav_savedA, shadow_of.
  all: do 2 eexists.
  all: split; [reflexivity|].
  all: split; [exact FR|]; split; [exact CG|]; split; [exact MU|]; split; [exact MI|]; split; [exact ST| exact WM].
Qed.
