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

Local Lemma land7_offL : forall p c, p mod 8 = 0 -> Z.land (p + c) 7 = c mod 8.
Proof.
  intros p c H. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. change (2 ^ 3) with 8.
  Z.div_mod_to_equations. lia.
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

 
Definition gsk_savedAU (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].



Definition gsk_spillAU (j0 : list byte) : list cell :=
  [CB 8 j0; C8 (Z_to_bv 64 3); C8 (Z_to_bv 64 3); C8 (Z_to_bv 64 3); C8 (Z_to_bv 64 SHB)].



Definition gsk_midAU (m : mem) (RNG : footprint) (SP lo : Z) (fr : list cell) : Prop :=
  rw_cells psegsAUS m (SP + -144) fr /\ stk psegsAUS m lo (SP + -144) /\ mem_inv psegsAUS m
  /\ nrl_geoA 144 SP lo /\ nrl_fpA RNG 144 SP.

 
Definition gsk_ret_postAU (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (SP lo : Z) : machine_state -> Prop :=
  fun ms' =>
    ms' = MS (mkR ra (Z_to_bv 64 SP) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m (seg_rom psegsAUS)
    /\ stk psegsAUS m lo SP.

 
Lemma gz_skip_exit_walkAU :
  forall (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (SP lo : Z) (RNG : footprint) (j : list byte)
         (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    gsk_midAU m RNG SP lo (CB 40 j :: gsk_savedAU s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    evtF psegsAUS RNG
      (gsk_ret_postAU ra' gp tp t0 t1 t2 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5' s6' s7' s8' s9' s10' s11'
                      t3 t4 t5 t6 F fc m SP lo)
      (MS (mkR ra (Z_to_bv 64 (SP + -144)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gz_skip + 648)) fc None m (seg_rom psegsAUS)).
Proof.
  intros ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m SP lo RNG j ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' (FR & ST & MI & GEO & FP).
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  unfold HIGHMEM_LO in SPL. unfold gsk_savedAU in FR.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  zstep. release_frame FR ST SP. zstep.
  apply evtF_done. unfold gsk_ret_postAU. split; [reflexivity | exact ST].
Qed.

 
Definition gsk_entry_preAU (a0 sp : word) (p : Z) (m : mem) (RNG : footprint) (lo : Z) : Prop :=
  bv_unsigned a0 = p
  /\ gz_blkA m p /\ mem_inv psegsAUS m /\ stk psegsAUS m lo (bv_unsigned sp)
  /\ nrl_geoA 144 (bv_unsigned sp) lo /\ nrl_fpA RNG 144 (bv_unsigned sp)
  /\ (p + 248 <= bv_unsigned sp - 144 \/ bv_unsigned sp <= p)
  /\ shbase_ok psegsAUS m /\ gz_fpA RNG p.



Definition gsk_loop_msAU (pc p : Z) (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state :=
  MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 (p + 112)) a0 a1 a2 a3 a4 a5 a6 a7
          (Z_to_bv 64 (p + 8)) (Z_to_bv 64 (p + 16)) (Z_to_bv 64 (p + 88)) (Z_to_bv 64 (p + 144))
          (Z_to_bv 64 (shadow_of p)) (Z_to_bv 64 (shadow_of p + 14)) (Z_to_bv 64 (shadow_of p + 11))
          (Z_to_bv 64 (shadow_of p + 2)) (Z_to_bv 64 (shadow_of p + 18)) (Z_to_bv 64 (shadow_of p + 1)) t3 t4 t5 t6)
     F (Z_to_bv 64 pc) fc None m (seg_rom psegsAUS).



Definition gsk_entry_postAU (p : Z) (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                               t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z) : machine_state -> Prop :=
  fun ms' => exists (a0' a1' a2' : word) (j0 : list byte) (m' : mem),
    ms' = gsk_loop_msAU (AddrAUS.f_gz_skip + 184) p ra (Z_to_bv 64 (bv_unsigned sp + -144)) gp tp t0 t1 t2
            a0' a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m'
    /\ rw_cells psegsAUS m' (bv_unsigned sp + -144)
         (gsk_spillAU j0 ++ gsk_savedAU s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)
    /\ munch [(bv_unsigned sp - 144, bv_unsigned sp)] m m'
    /\ mem_inv psegsAUS m' /\ stk psegsAUS m' lo (bv_unsigned sp + -144) /\ wmono psegsAUS m m'.

 
Lemma gz_skip_entry_walkAU :
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (RNG : footprint) (lo : Z),
    gsk_entry_preAU a0 sp p m RNG lo ->
    evtF psegsAUS RNG
      (gsk_entry_postAU p ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m lo)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gz_skip) fc None m (seg_rom psegsAUS)).
Proof.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m p RNG lo
         (Ha & (AL & SZ & RV) & MI & ST & GEO & FP & APART & (GOT & SHV) & (FPB & FPS)).
  pose proof (word_rangeL a0 p Ha) as PR. pose proof (word_of_unsignedL a0 p Ha) as A0. subst a0.
  pose proof (word_rangeL sp _ eq_refl) as SPR. pose proof (word_of_unsignedL sp _ eq_refl) as SPE.
  remember (bv_unsigned sp) as spz eqn:Espz. subst sp.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  unfold A_SHGOT, A_SHVAR in GOT, SHV.
  pose proof (munch_refl [(spz - 144, spz)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  assert (P24 : 0 <= p /\ p + 248 <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RV; lia).
  assert (SV0 : 0 <= Z.shiftr p 3 + SHB)
    by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
  unfold HIGHMEM_LO in SPL.
   
  zstep. carve_frame 144%nat ST.
  apply (rw_cells_split_CB psegsAUS _ _ [] 144 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR;
    [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
   
  zstep.
  zstep. rewrite (land7_al8L p ltac:(lia) AL).
  zstep. brF_f Bal. clear Bal.
  zstep.
  zstep. zstep. zstep. zstep. zstep.
  zstep.
   
  zstep.
  zstep.
  zstep.
  zstep.
  zstep. rewrite (land7_offL p 88 AL). change (88 mod 8) with 0.
  zstep. zstep.
  zstep. rewrite (land7_offL p 144 AL). change (144 mod 8) with 0.
  zstep.
   
  zstep.
  zstep.
  zstep.
  zstep.
  zstep.
  zstep.
   
  zstep. zstep. zstep. zstep. zstep.
  zstep.
  zstep.
  vsh p 88 SV ESV. vsh p 112 SV ESV. vsh p 144 SV ESV. vsh p 8 SV ESV. vsh p 16 SV ESV.
  replace (Z.shiftr p 3 + SHB) with SV by (unfold id in ESV; lia).
  unfold id in ESV. subst SV.
  apply evtF_done. unfold gsk_entry_postAU, gsk_loop_msAU, gsk_spillAU, gsk_savedAU, shadow_of.
  do 5 eexists. rewrite <- Espz.
  split; [reflexivity|].
  split; [exact FR|]. split; [exact MU|]. split; [exact MI|]. split; [exact ST| exact WM].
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

 
Local Lemma lxor63L : forall x k, k = 2 ^ 63 -> 0 <= x < 2 ^ 63 -> Z.lxor x k = x + k.
Proof.
  intros x k -> Hx. symmetry. apply Z.add_nocarry_lxor. apply Z.bits_inj'. intros n Hn.
  rewrite Z.land_spec, Z.bits_0, Z.pow2_bits_eqb by lia.
  destruct (Z.eqb_spec 63 n) as [E | NE]; [| apply andb_false_r].
  subst n. rewrite andb_true_r.
  destruct (Z.eq_dec x 0) as [-> | NZ]; [apply Z.bits_0 |].
  apply Z.bits_above_log2; [lia |]. apply Z.log2_lt_pow2; lia.
Qed.

 
Local Ltac lx63 :=
  repeat match goal with |- context [Z.lxor ?x ?k] => rewrite (lxor63L x k eq_refl) by lia end.
Local Ltac ltb_dec :=
  repeat match goal with
         | |- context [Z.ltb ?a ?b] =>
             first [ replace (Z.ltb a b) with true by (symmetry; apply Z.ltb_lt; lia)
                   | replace (Z.ltb a b) with false by (symmetry; apply Z.ltb_ge; lia) ]
         end.



Definition gsk_step_preAU (p hv sk nx ps : Z) (m : mem) (RNG : footprint) (SP lo : Z) (fr : list cell) : Prop :=
  0 < hv < 2 ^ 31 /\ 0 < sk < 2 ^ 62 /\ 0 < nx /\ nx + hv < 2 ^ 63 /\ 0 <= ps /\ ps + hv < 2 ^ 62
  /\ rw_cells psegsAUS m p [C4 (Z_to_bv 64 hv)] /\ rw_cells psegsAUS m (p + 112) [C8 (Z_to_bv 64 sk)]
  /\ rw_cells psegsAUS m (p + 8) [C8 (Z_to_bv 64 nx)] /\ rw_cells psegsAUS m (p + 16) [C8 (Z_to_bv 64 ps)]
  /\ gz_blkA m p /\ gsk_midAU m RNG SP lo fr
  /\ (p + 248 <= SP - 144 \/ SP <= p) /\ gz_fpA RNG p.



Lemma gz_skip_step_more_walkAU :
  forall (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p hv sk nx ps : Z) (RNG : footprint) (SP lo : Z)
         (j0 : list byte) (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    gsk_step_preAU p hv sk nx ps m RNG SP lo
      (gsk_spillAU j0 ++ gsk_savedAU s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    hv < sk ->
    evtF psegsAUS RNG
      (fun ms' => exists (a0' a1' a2' a3' a4' : word) (m' : mem),
         ms' = gsk_loop_msAU (AddrAUS.f_gz_skip + 184) p ra (Z_to_bv 64 (SP + -144)) gp tp t0 t1 t2
                 a0' a1' a2' a3' a4' a5 a6 a7 t3 t4 t5 t6 F fc m'
         /\ rw_cells psegsAUS m' p [C4 (Z_to_bv 64 0)]
         /\ rw_cells psegsAUS m' (p + 112) [C8 (Z_to_bv 64 (sk - hv))]
         /\ rw_cells psegsAUS m' (p + 8) [C8 (Z_to_bv 64 (nx + hv))]
         /\ rw_cells psegsAUS m' (p + 16) [C8 (Z_to_bv 64 (ps + hv))]
         /\ rw_cells psegsAUS m' (SP + -144)
              (gsk_spillAU j0 ++ gsk_savedAU s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra')
         /\ munch [(p, p + 4); (p + 8, p + 24); (p + 112, p + 120)] m m'
         /\ mem_inv psegsAUS m' /\ stk psegsAUS m' lo (SP + -144) /\ wmono psegsAUS m m')
      (gsk_loop_msAU (AddrAUS.f_gz_skip + 184) p ra (Z_to_bv 64 (SP + -144)) gp tp t0 t1 t2
         a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m).
Proof.
  intros ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p hv sk nx ps RNG SP lo j0
         ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11'
         (HV & SK & NX & NXH & PS & PSH & CH & CS & CN & CP & (AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART
          & (FPB & FPS)) HS.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  pose proof (munch_refl [(p, p + 4); (p + 8, p + 24); (p + 112, p + 120)] m) as MU.
  pose proof (wmono_refl psegsAUS m) as WM.
  assert (P24 : 0 <= p /\ p + 248 <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RV; lia).
  pose proof (nshz_248 p ltac:(lia) AL) as N31.
  unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
  rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
  assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
  assert (SV1 : Z.shiftr p 3 + SHB + 31 <= SP - 144)
    by (unfold amem_rng, SHB, HIGHMEM_LO in *; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).
  assert (SV0 : 0 <= Z.shiftr p 3 + SHB)
    by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB)
    by (unfold amem_rng, SHB, HIGHMEM_LO in *; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).
  unfold gsk_spillAU, gsk_savedAU in FR. cbn [app] in FR.
  unfold gsk_loop_msAU, shadow_of.
  set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
  unfold HIGHMEM_LO in SPL.
  replace (Z_to_bv 64 SV) with (Z_to_bv 64 (SV + 0)) by (f_equal; lia).
  replace (Z_to_bv 64 p) with (Z_to_bv 64 (p + 0)) by (f_equal; lia).
   
  shz_rd SZ 0.
  zstep. zstep. if_false.
  zstep. rewrite (zx32_smallL hv) by lia.
  zstep. brF_f B0. clear B0.
   
  shz_rd SZ 14.
  zstep. zstep. if_false.
  zstep.
  zstep.
  zstep. decide_lts false.
  zstep.
   
  zstep. zstep. if_false.
  zstep. rewrite (swrap32_smallL (hv - hv)) by lia.
  zstep.
   
  shz_rd SZ 1.
  zstep. zstep. if_false.
  zstep.
  zstep. zstep.
  match goal with
  | |- context [Z.land hv ?k] =>
      replace (Z.land hv k) with hv
        by (change k with (Z.ones 32); rewrite Z.land_ones by lia; symmetry; apply Z.mod_small; lia)
  end.
  zstep.
   
  zstep. brF_f B1. clear B1.
  zstep. zstep. zstep.
  replace (0 <? nx) with true by (symmetry; apply Z.ltb_lt; lia).
  replace (hv + nx <? 1) with false by (symmetry; apply Z.ltb_ge; lia).
  change (Z.lxor (Z.b2z true) (Z.b2z false)) with 1.
  zstep. if_false.
  zstep. zstep. if_false.
  zstep.
   
  shz_rd SZ 2.
  zstep. zstep. if_false.
  zstep.
  zstep.
  zstep.
  zstep.
  lx63. ltb_dec. cbn [Z.b2z].
  zstep. if_false.
  zstep. zstep. if_false.
   
  zstep.
  zstep.
  zstep.
  lx63. ltb_dec. cbn [Z.b2z].
  zstep.
  zstep. if_false.
   
  shz_rd SZ 14.
  zstep. zstep. if_false.
  zstep.
  zstep. brF_t B2. clear B2.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold gsk_loop_msAU, gsk_spillAU, gsk_savedAU, shadow_of.
  do 6 eexists.
  split; [reflexivity|].
  replace (hv + nx) with (nx + hv) in CN by lia.
  replace (hv - hv) with 0 in CH by lia. replace (sk + - hv) with (sk - hv) in CS by lia.
  split; [exact CH|]. split; [exact CS|]. split; [exact CN|]. split; [exact CP|]. split; [exact FR|].
  split; [exact MU|]. split; [exact MI|]. split; [exact ST| exact WM].
Qed.

 
Local Ltac cellfix H :=
  lazymatch type of H with
  | rw_cells _ _ _ [_ (Z_to_bv 64 ?v)] =>
      lazymatch goal with
      | |- rw_cells _ _ _ [_ (Z_to_bv 64 ?w)] => replace w with v by lia; exact H
      end
  end.



Lemma gz_skip_step_done_walkAU :
  forall (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p hv sk nx ps : Z) (RNG : footprint) (SP lo : Z)
         (j0 : list byte) (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    gsk_step_preAU p hv sk nx ps m RNG SP lo
      (gsk_spillAU j0 ++ gsk_savedAU s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    sk <= hv ->
    evtF psegsAUS RNG
      (fun ms' => exists (a1' a2' a3' a4' : word) (m' : mem),
         gsk_ret_postAU ra' gp tp t0 t1 t2 s0' s1' (Z_to_bv 64 0) a1' a2' a3' a4' a5 a6 a7 s2' s3' s4' s5' s6' s7' s8'
           s9' s10' s11' t3 t4 t5 t6 F fc m' SP lo ms'
         /\ rw_cells psegsAUS m' p [C4 (Z_to_bv 64 (hv - sk))]
         /\ rw_cells psegsAUS m' (p + 112) [C8 (Z_to_bv 64 0)]
         /\ rw_cells psegsAUS m' (p + 8) [C8 (Z_to_bv 64 (nx + sk))]
         /\ rw_cells psegsAUS m' (p + 16) [C8 (Z_to_bv 64 (ps + sk))]
         /\ munch [(p, p + 4); (p + 8, p + 24); (p + 112, p + 120)] m m'
         /\ mem_inv psegsAUS m' /\ wmono psegsAUS m m')
      (gsk_loop_msAU (AddrAUS.f_gz_skip + 184) p ra (Z_to_bv 64 (SP + -144)) gp tp t0 t1 t2
         a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m).
Proof.
  intros ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p hv sk nx ps RNG SP lo j0
         ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11'
         (HV & SK & NX & NXH & PS & PSH & CH & CS & CN & CP & (AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART
          & (FPB & FPS)) HS.
  pose proof GEO as GEO0. pose proof FP as FP0.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  pose proof (munch_refl [(p, p + 4); (p + 8, p + 24); (p + 112, p + 120)] m) as MU.
  pose proof (wmono_refl psegsAUS m) as WM.
  assert (P24 : 0 <= p /\ p + 248 <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RV; lia).
  pose proof (nshz_248 p ltac:(lia) AL) as N31.
  unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
  rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
  assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
  assert (SV1 : Z.shiftr p 3 + SHB + 31 <= SP - 144)
    by (unfold amem_rng, SHB, HIGHMEM_LO in *; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).
  assert (SV0 : 0 <= Z.shiftr p 3 + SHB)
    by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB)
    by (unfold amem_rng, SHB, HIGHMEM_LO in *; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).
  unfold gsk_spillAU, gsk_savedAU in FR. cbn [app] in FR.
  unfold gsk_loop_msAU, shadow_of.
  set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
  unfold HIGHMEM_LO in SPL.
  replace (Z_to_bv 64 SV) with (Z_to_bv 64 (SV + 0)) by (f_equal; lia).
  replace (Z_to_bv 64 p) with (Z_to_bv 64 (p + 0)) by (f_equal; lia).
   
  shz_rd SZ 0.
  zstep. zstep. if_false.
  zstep. rewrite (zx32_smallL hv) by lia.
  zstep. brF_f B0. clear B0.
   
  shz_rd SZ 14.
  zstep. zstep. if_false.
  zstep.
  zstep.
  zstep.
  destruct (Z_lt_le_dec sk hv) as [LT | GE]; [decide_lts true | decide_lts false; zstep].
   
  all: zstep.
  all: zstep.
  all: if_false.
  all: zstep.
  all: match goal with |- context [bv_swrap 32 ?e] => rewrite (swrap32_smallL e) by lia end.
  all: zstep.
   
  all: shz_rd SZ 1.
  all: zstep.
  all: zstep.
  all: if_false.
  all: zstep.
  all: zstep.
  all: zstep.
  all: match goal with
       | |- context [Z.land ?x ?k] =>
           replace (Z.land x k) with x
             by (change k with (Z.ones 32); rewrite Z.land_ones by lia; symmetry; apply Z.mod_small; lia)
       end.
  all: zstep.
  all: zstep.
  all: brF_f B1.
  all: clear B1.
  all: zstep.
  all: zstep.
  all: zstep.
  all: ltb_dec.
  all: cbn [Z.b2z].
  all: change (Z.lxor 1 0) with 1.
  all: zstep.
  all: if_false.
  all: zstep.
  all: zstep.
  all: if_false.
  all: zstep.
   
  all: shz_rd SZ 2.
  all: zstep.
  all: zstep.
  all: if_false.
  all: zstep.
  all: zstep.
  all: zstep.
  all: zstep.
  all: lx63.
  all: ltb_dec.
  all: cbn [Z.b2z].
  all: zstep.
  all: if_false.
  all: zstep.
  all: zstep.
  all: if_false.
   
  all: zstep.
  all: zstep.
  all: zstep.
  all: lx63.
  all: ltb_dec.
  all: cbn [Z.b2z].
  all: zstep.
  all: zstep.
  all: if_false.
   
  all: shz_rd SZ 14.
  all: zstep.
  all: zstep.
  all: if_false.
  all: zstep.
  all: zstep.
  all: brF_f B2.
  all: clear B2.
  all: zstep.
  all: zstep.
   
  all: lazymatch goal with
       | FRx : rw_cells _ ?mm _ (?c1 :: ?c2 :: ?c3 :: ?c4 :: ?c5 :: ?rest) |- _ =>
           pose proof (rw_cells_merge psegsAUS mm (SP + -144) [] [c1; c2; c3; c4; c5] rest FRx) as MG
       end.
  all: eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_mono;
       [ eapply gz_skip_exit_walkAU; split; [exact MG|]; split; [exact ST|]; split; [exact MI|];
         split; [exact GEO0 | exact FP0]
       | intros ms' PST; do 5 eexists; split; [exact PST|];
         split; [cellfix CH|]; split; [cellfix CS|]; split; [cellfix CN|]; split; [cellfix CP|];
         split; [exact MU|]; split; [exact MI | exact WM] ].
Qed.



Local Ltac gs_sv p AL SZ RV FPS :=
  assert (P24 : 0 <= p /\ p + 248 <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RV; lia);
  pose proof (nshz_248 p ltac:(lia) AL) as N31;
  unfold shz0 in SZ; rewrite N31 in SZ; unfold shadow_of in SZ;
  rewrite N31 in FPS; unfold shadow_of in FPS; change (Z.of_nat 31) with 31 in FPS;
  assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity);
  assert (SV0 : 0 <= Z.shiftr p 3 + SHB)
    by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia);
  unfold gsk_loop_msAU, shadow_of;
  set (SV := Z.shiftr p 3 + SHB) in *; assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity; clearbody SV;
  replace (Z_to_bv 64 SV) with (Z_to_bv 64 (SV + 0)) by (f_equal; lia);
  replace (Z_to_bv 64 p) with (Z_to_bv 64 (p + 0)) by (f_equal; lia).



Definition gsk_idle_preAU (p ef ain : Z) (m : mem) (RNG : footprint) (SP : Z) : Prop :=
  0 <= ef < 2 ^ 31 /\ 0 <= ain < 2 ^ 31
  /\ rw_cells psegsAUS m p [C4 (Z_to_bv 64 0)] /\ rw_cells psegsAUS m (p + 88) [C4 (Z_to_bv 64 ef)]
  /\ rw_cells psegsAUS m (p + 144) [C4 (Z_to_bv 64 ain)]
  /\ gz_blkA m p /\ nrl_fpA RNG 144 SP /\ gz_fpA RNG p.



Lemma gz_skip_fetch_call_walkAU :
  forall (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p ef ain : Z) (RNG : footprint) (SP : Z),
    gsk_idle_preAU p ef ain m RNG SP -> ef = 0 \/ ain <> 0 ->
    evtF psegsAUS RNG
      (fun ms' => exists a1' : word,
         ms' = gsk_loop_msAU AddrAUS.f_gz_fetch p (Z_to_bv 64 (AddrAUS.f_gz_skip + 412))
                 (Z_to_bv 64 (SP + -144)) gp tp t0 t1 t2 (Z_to_bv 64 p) a1' a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m)
      (gsk_loop_msAU (AddrAUS.f_gz_skip + 184) p ra (Z_to_bv 64 (SP + -144)) gp tp t0 t1 t2
         a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m).
Proof.
  intros ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p ef ain RNG SP
         (EF & AIN & CH & CE & CA & (AL & SZ & RV) & (RIMG & RSTK) & (FPB & FPS)) CASE.
  gs_sv p AL SZ RV FPS.
   
  shz_rd SZ 0.
  zstep. zstep. if_false.
  zstep. rewrite (zx32_smallL 0) by lia.
  zstep. first [if_true | brF_t B0].
   
  shz_rd SZ 11.
  zstep. zstep. if_false.
  zstep. rewrite (sx32_small ef) by lia.
  zstep.
  destruct (Z.eq_dec ef 0) as [E0 | EN].
  -  
    brF_t B1. clear B1.
    zstep. zstep.
    unfold id in ESV. subst SV.
    apply evtF_done. unfold gsk_loop_msAU, shadow_of. eexists. reflexivity.
  -  
    assert (AN : ain <> 0) by (destruct CASE; [lia | assumption]).
    brF_f B1. clear B1.
    shz_rd SZ 18.
    zstep. zstep. if_false.
    zstep. rewrite (sx32_small ain) by lia.
    zstep. brF_f B2. clear B2.
    zstep. zstep.
    unfold id in ESV. subst SV.
    apply evtF_done. unfold gsk_loop_msAU, shadow_of. eexists. reflexivity.
Qed.



Definition gsk_fetch_ret_preAU (p hv sk : Z) (m : mem) (RNG : footprint) (SP : Z) : Prop :=
  0 <= hv < 2 ^ 31 /\ 0 <= sk < 2 ^ 62
  /\ rw_cells psegsAUS m p [C4 (Z_to_bv 64 hv)] /\ rw_cells psegsAUS m (p + 112) [C8 (Z_to_bv 64 sk)]
  /\ gz_blkA m p /\ nrl_fpA RNG 144 SP /\ gz_fpA RNG p.



Lemma gz_skip_fetch_ret_more_walkAU :
  forall (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p hv sk r : Z) (RNG : footprint) (SP : Z),
    gsk_fetch_ret_preAU p hv sk m RNG SP -> r = 0 \/ (r = -1 /\ hv <> 0) -> sk <> 0 ->
    evtF psegsAUS RNG
      (fun ms' => exists a0' a1' : word,
         ms' = gsk_loop_msAU (AddrAUS.f_gz_skip + 184) p ra (Z_to_bv 64 (SP + -144)) gp tp t0 t1 t2
                 a0' a1' a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m)
      (gsk_loop_msAU (AddrAUS.f_gz_skip + 412) p ra (Z_to_bv 64 (SP + -144)) gp tp t0 t1 t2
         (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m).
Proof.
  intros ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p hv sk r RNG SP
         (HV & SK & CH & CS & (AL & SZ & RV) & (RIMG & RSTK) & (FPB & FPS)) CASE SN.
  gs_sv p AL SZ RV FPS.
  shz_rd SZ 0. shz_rd SZ 14.
  destruct CASE as [R0 | (R1 & HNZ)]; subst r.
  -  
    zstep. zstep. first [if_true | idtac].
     
    zstep. zstep. if_false.
    zstep.
    zstep. brF_t B1. clear B1.
    unfold id in ESV. subst SV.
    apply evtF_done. unfold gsk_loop_msAU, shadow_of. do 2 eexists. reflexivity.
  -  
    zstep. zstep. first [if_false | idtac].
    zstep. zstep. if_false.
    zstep. rewrite (sx32_small hv) by lia.
    zstep. brF_f B0. clear B0.
    zstep. zstep. if_false.
    zstep.
    zstep. brF_t B1. clear B1.
    unfold id in ESV. subst SV.
    apply evtF_done. unfold gsk_loop_msAU, shadow_of. do 2 eexists. reflexivity.
Qed.



Lemma gz_skip_fetch_ret_done_walkAU :
  forall (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p hv r : Z) (RNG : footprint) (SP lo : Z)
         (j : list byte) (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    gsk_fetch_ret_preAU p hv 0 m RNG SP -> r = 0 \/ (r = -1 /\ hv <> 0) ->
    gsk_midAU m RNG SP lo (CB 40 j :: gsk_savedAU s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    evtF psegsAUS RNG
      (fun ms' => exists a1' : word,
         gsk_ret_postAU ra' gp tp t0 t1 t2 s0' s1' (Z_to_bv 64 0) a1' a2 a3 a4 a5 a6 a7 s2' s3' s4' s5' s6' s7' s8'
           s9' s10' s11' t3 t4 t5 t6 F fc m SP lo ms')
      (gsk_loop_msAU (AddrAUS.f_gz_skip + 412) p ra (Z_to_bv 64 (SP + -144)) gp tp t0 t1 t2
         (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m).
Proof.
  intros ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p hv r RNG SP lo j
         ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11'
         (HV & SK & CH & CS & (AL & SZ & RV) & (RIMG & RSTK) & (FPB & FPS)) CASE MID.
  gs_sv p AL SZ RV FPS.
  shz_rd SZ 0. shz_rd SZ 14.
  destruct CASE as [R0 | (R1 & HNZ)]; subst r.
  - zstep. zstep. first [if_true | idtac].
     
    zstep. zstep. if_false.
    zstep.
    zstep. first [if_false | brF_f B1].
    zstep. zstep.
    unfold id in ESV. subst SV.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_mono.
    + eapply gz_skip_exit_walkAU. exact MID.
    + intros ms' PST. eexists. exact PST.
  - zstep. zstep. first [if_false | idtac].
    zstep. zstep. if_false.
    zstep. rewrite (sx32_small hv) by lia.
    zstep. brF_f B0. clear B0.
    zstep. zstep. if_false.
    zstep.
    zstep. first [if_false | brF_f B1].
    zstep. zstep.
    unfold id in ESV. subst SV.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_mono.
    + eapply gz_skip_exit_walkAU. exact MID.
    + intros ms' PST. eexists. exact PST.
Qed.



Lemma gz_skip_fetch_fail_walkAU :
  forall (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p sk : Z) (RNG : footprint) (SP lo : Z)
         (j : list byte) (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    gsk_fetch_ret_preAU p 0 sk m RNG SP ->
    gsk_midAU m RNG SP lo (CB 40 j :: gsk_savedAU s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    evtF psegsAUS RNG
      (gsk_ret_postAU ra' gp tp t0 t1 t2 s0' s1' (Z_to_bv 64 (-1)) (Z_to_bv 64 (-1)) a2 a3 a4 a5 a6 a7 s2' s3' s4' s5'
         s6' s7' s8' s9' s10' s11' t3 t4 t5 t6 F fc m SP lo)
      (gsk_loop_msAU (AddrAUS.f_gz_skip + 412) p ra (Z_to_bv 64 (SP + -144)) gp tp t0 t1 t2
         (Z_to_bv 64 (-1)) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m).
Proof.
  intros ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p sk RNG SP lo j
         ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11'
         (HV & SK & CH & CS & (AL & SZ & RV) & (RIMG & RSTK) & (FPB & FPS)) MID.
  gs_sv p AL SZ RV FPS.
  shz_rd SZ 0.
   
  zstep. zstep. first [if_false | idtac].
  zstep. zstep. if_false.
  zstep. rewrite (sx32_small 0) by lia.
  zstep. first [if_true | brF_t B0].
  zstep. zstep.
  unfold id in ESV. subst SV.
  eapply gz_skip_exit_walkAU. exact MID.
Qed.



Lemma gz_skip_end_walkAU :
  forall (ra gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p sk pw : Z) (RNG : footprint) (SP lo : Z)
         (j : list byte) (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    rw_cells psegsAUS m (p + 112) [C8 (Z_to_bv 64 sk)] -> rw_cells psegsAUS m (p + 92) [C4 (Z_to_bv 64 pw)] ->
    gz_blkA m p ->
    gsk_midAU m RNG SP lo (CB 40 j :: gsk_savedAU s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    (p + 248 <= SP - 144 \/ SP <= p) -> gz_fpA RNG p ->
    evtF psegsAUS RNG
      (fun ms' => exists (a1' : word) (m' : mem),
         gsk_ret_postAU ra' gp tp t0 t1 t2 s0' s1' (Z_to_bv 64 0) a1' (Z_to_bv 64 1) a3 a4 a5 a6 a7 s2' s3' s4' s5' s6'
           s7' s8' s9' s10' s11' t3 t4 t5 t6 F fc m' SP lo ms'
         /\ rw_cells psegsAUS m' (p + 112) [C8 (Z_to_bv 64 0)]
         /\ rw_cells psegsAUS m' (p + 92) [C4 (Z_to_bv 64 1)]
         /\ munch [(p + 112, p + 120); (p + 92, p + 96)] m m'
         /\ mem_inv psegsAUS m' /\ wmono psegsAUS m m')
      (MS (mkR ra (Z_to_bv 64 (SP + -144)) gp tp t0 t1 t2 (Z_to_bv 64 p) s1 a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 SHB) s3 s4 s5 s6 (Z_to_bv 64 (shadow_of p + 14)) s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gz_skip + 604)) fc None m (seg_rom psegsAUS)).
Proof.
  intros ra gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s8 s9 s10 s11 t3 t4 t5 t6 F fc m p sk pw RNG SP lo j
         ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' CS CW (AL & SZ & RV) MID APART (FPB & FPS).
  pose proof MID as (FR & ST & MI & GEO & FP).
  pose proof GEO as GEO0. pose proof FP as FP0.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  pose proof (munch_refl [(p + 112, p + 120); (p + 92, p + 96)] m) as MU.
  pose proof (wmono_refl psegsAUS m) as WM.
  assert (P24 : 0 <= p /\ p + 248 <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RV; lia).
  pose proof (nshz_248 p ltac:(lia) AL) as N31.
  unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
  rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
  assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
  assert (SV1 : Z.shiftr p 3 + SHB + 31 <= SP - 144)
    by (unfold amem_rng, SHB, HIGHMEM_LO in *; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).
  assert (SV0 : 0 <= Z.shiftr p 3 + SHB)
    by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB)
    by (unfold amem_rng, SHB, HIGHMEM_LO in *; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).
  unfold gsk_savedAU in FR.
  unfold shadow_of.
  set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
  unfold HIGHMEM_LO in SPL.
   
  shz_rd SZ 14.
  zstep. zstep. if_false.
  zstep.
   
  zstep. zstep. zstep. vsh p 92 SV ESV. shz_rd SZ 11.
  zstep. zstep. if_false.
  zstep.
  zstep.
  zstep.
  unfold id in ESV. subst SV.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_mono.
  - eapply gz_skip_exit_walkAU. split; [exact FR|]. split; [exact ST|]. split; [exact MI|]. split; [exact GEO0| exact FP0].
  - intros ms' PST. do 2 eexists. split; [exact PST|].
    split; [exact CS|]. split; [exact CW|]. split; [exact MU|]. split; [exact MI| exact WM].
Qed.

 
Local Lemma z2bv_wrapL : forall x, Z_to_bv 64 (x + 2 ^ 64) = Z_to_bv 64 x.
Proof.
  intros x. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2 ^ 64).
  rewrite <- Z.add_mod_idemp_r by lia. rewrite Z.mod_same by lia. rewrite Z.add_0_r. reflexivity.
Qed.

 
Definition gsk_end_msAU (pc p : Z) (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state :=
  MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 (p + 112)) a0 a1 a2 a3 a4 a5 a6 a7
          (Z_to_bv 64 SHB) (Z_to_bv 64 (p + 16)) (Z_to_bv 64 (p + 88)) (Z_to_bv 64 (p + 144))
          (Z_to_bv 64 (shadow_of p)) (Z_to_bv 64 (shadow_of p + 14)) (Z_to_bv 64 (shadow_of p + 11))
          (Z_to_bv 64 (shadow_of p + 2)) (Z_to_bv 64 (shadow_of p + 18)) (Z_to_bv 64 (shadow_of p + 1)) t3 t4 t5 t6)
     F (Z_to_bv 64 pc) fc None m (seg_rom psegsAUS).



Definition gsk_end_preAU (p ef hw er : Z) (m : mem) (RNG : footprint) (SP : Z) (fr : list cell) : Prop :=
  0 < ef < 2 ^ 31 /\ 0 <= hw < 2 ^ 31 /\ - 2 ^ 31 <= er < 2 ^ 31
  /\ rw_cells psegsAUS m p [C4 (Z_to_bv 64 0)] /\ rw_cells psegsAUS m (p + 88) [C4 (Z_to_bv 64 ef)]
  /\ rw_cells psegsAUS m (p + 144) [C4 (Z_to_bv 64 0)]
  /\ rw_cells psegsAUS m (p + 72) [C4 (Z_to_bv 64 hw)] /\ rw_cells psegsAUS m (p + 120) [C4 (Z_to_bv 64 er)]
  /\ gz_blkA m p /\ rw_cells psegsAUS m (SP + -144) fr
  /\ nrl_fpA RNG 144 SP /\ gz_fpA RNG p.

 
Local Ltac ge_head p ef SV ESV SZ :=
  shz_rd SZ 0;
  zstep; zstep; if_false;
  zstep; rewrite (zx32_smallL 0) by lia;
  zstep; first [if_true | (let B := fresh "B" in brF_t B; clear B)];
  shz_rd SZ 11;
  zstep; zstep; if_false;
  zstep; rewrite (sx32_small ef) by lia;
  zstep; (let B := fresh "B" in brF_f B; clear B).



Lemma gz_skip_end_plain_walkAU :
  forall (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p ef hw er : Z) (RNG : footprint) (SP : Z)
         (j0 : list byte) (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    gsk_end_preAU p ef hw er m RNG SP
      (gsk_spillAU j0 ++ gsk_savedAU s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    hw <> 2 \/ er <> 0 ->
    evtF psegsAUS RNG
      (fun ms' => exists a0' a1' : word,
         ms' = gsk_end_msAU (AddrAUS.f_gz_skip + 604) p ra (Z_to_bv 64 (SP + -144)) gp tp t0 t1 t2
                 a0' a1' a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m)
      (gsk_loop_msAU (AddrAUS.f_gz_skip + 184) p ra (Z_to_bv 64 (SP + -144)) gp tp t0 t1 t2
         a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m).
Proof.
  intros ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p ef hw er RNG SP j0
         ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11'
         (EF & HW & ER & CH & CE & CA & CM & CR & (AL & SZ & RV) & FR & (RIMG & RSTK) & (FPB & FPS)) CASE.
  unfold gsk_spillAU, gsk_savedAU in FR. cbn [app] in FR.
  gs_sv p AL SZ RV FPS.
  ge_head p ef SV ESV SZ.
   
  shz_rd SZ 18.
  zstep. zstep. if_false.
  zstep. rewrite (sx32_small 0) by lia.
  zstep. first [if_true | brF_t B2].
   
  zstep. zstep. zstep. zstep. vsh p 72 SV ESV. shz_rd SZ 9.
  zstep. zstep. if_false.
  zstep. rewrite (sx32_small hw) by lia.
  zstep.
  zstep.
  destruct (Z.eq_dec hw 2) as [H2 | HN].
  -  
    assert (EN : er <> 0) by (destruct CASE; [lia | assumption]).
    brF_f B3. clear B3.
    zstep. zstep. zstep. vsh p 120 SV ESV. shz_rd SZ 15.
    zstep. zstep. if_false.
    zstep. rewrite (sx32_small er) by lia.
    destruct (Z_lt_le_dec er 0) as [NEG | POS].
    + rewrite <- (z2bv_wrapL er).
      zstep. brF_t B4. clear B4.
      unfold id in ESV. subst SV.
      apply evtF_done. unfold gsk_end_msAU, shadow_of. do 2 eexists. reflexivity.
    + zstep. brF_t B4. clear B4.
      unfold id in ESV. subst SV.
      apply evtF_done. unfold gsk_end_msAU, shadow_of. do 2 eexists. reflexivity.
  - brF_t B3. clear B3.
    unfold id in ESV. subst SV.
    apply evtF_done. unfold gsk_end_msAU, shadow_of. do 2 eexists. reflexivity.
Qed.



Lemma gz_skip_end_err_walkAU :
  forall (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p ef : Z) (RNG : footprint) (SP : Z)
         (j0 : list byte) (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    gsk_end_preAU p ef 2 0 m RNG SP
      (gsk_spillAU j0 ++ gsk_savedAU s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    evtF psegsAUS RNG
      (fun ms' =>
         ms' = gsk_end_msAU AddrAUS.f_gz_error p (Z_to_bv 64 (AddrAUS.f_gz_skip + 604))
                 (Z_to_bv 64 (SP + -144)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 (-5))
                 (Z_to_bv 64 AddrAUS.d_gzread____str__3) a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m)
      (gsk_loop_msAU (AddrAUS.f_gz_skip + 184) p ra (Z_to_bv 64 (SP + -144)) gp tp t0 t1 t2
         a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m).
Proof.
  intros ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p ef RNG SP j0
         ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11'
         (EF & HW & ER & CH & CE & CA & CM & CR & (AL & SZ & RV) & FR & (RIMG & RSTK) & (FPB & FPS)).
  unfold gsk_spillAU, gsk_savedAU in FR. cbn [app] in FR.
  gs_sv p AL SZ RV FPS.
  ge_head p ef SV ESV SZ.
  shz_rd SZ 18.
  zstep. zstep. if_false.
  zstep. rewrite (sx32_small 0) by lia.
  zstep. first [if_true | brF_t B2].
   
  zstep. zstep. zstep. zstep. vsh p 72 SV ESV. shz_rd SZ 9.
  zstep. zstep. if_false.
  zstep. rewrite (sx32_small 2) by lia.
  zstep.
  zstep. first [if_false | brF_f B3].
   
  zstep. zstep. zstep. vsh p 120 SV ESV. shz_rd SZ 15.
  zstep. zstep. if_false.
  zstep. rewrite (sx32_small 0) by lia.
  zstep. first [if_false | brF_f B4].
   
  zstep. zstep. zstep. zstep. zstep.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold gsk_end_msAU, shadow_of. reflexivity.
Qed.
