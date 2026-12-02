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

Definition frame_size : Z := 272.

Lemma word_of_unsignedL : forall (a : word) p, bv_unsigned a = p -> a = Z_to_bv 64 p.
Proof. intros a p H. rewrite <- H. symmetry. apply Z_to_bv_bv_unsigned. Qed.

Lemma word_rangeL : forall (a : word) p, bv_unsigned a = p -> 0 <= p < 2 ^ 64.
Proof. intros a p H. rewrite <- H. pose proof (bv_unsigned_in_range _ a) as R. unfold bv_modulus in R. exact R. Qed.

Lemma shr3_offL : forall x k r, x mod 8 = 0 -> 0 <= x -> 0 <= k -> 0 <= r < 8 ->
  Z.shiftr (x + (8 * k + r)) 3 = Z.shiftr x 3 + k.
Proof.
  intros x k r Hm Hx Hk Hr. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

Lemma zeros_nthL : forall (n : nat) i, (i < n)%nat -> nth_error (repeat (Z_to_bv 8 0) n) i = Some (Z_to_bv 8 0).
Proof. intros n i H. apply nth_error_repeat. exact H. Qed.

Lemma zx32_smallL : forall e, 0 <= e < 2 ^ 32 -> zx32 (Z_to_bv 64 e) = Z_to_bv 64 e.
Proof.
  intros e He. unfold zx32. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2 ^ 64).
  rewrite (Z.mod_small e (2 ^ 64)) by lia. rewrite Z.mod_small by lia. reflexivity.
Qed.

 

Ltac vsh x c SV ESV :=
  let k := eval vm_compute in (c / 8) in
  let r := eval vm_compute in (c mod 8) in
  replace (Z.shiftr (x + c) 3) with (Z.shiftr x 3 + k) by (rewrite <- (shr3_offL x k r) by lia; reflexivity);
  replace (Z.shiftr x 3 + k + SHB) with (SV + k) by (unfold id in ESV; lia).

 

Ltac shz_rd H k :=
  lazymatch type of H with u8ro ?segs ?m ?B (repeat (Z_to_bv 8 0) ?n) =>
    let RD := fresh "RD" in
    pose proof (u8ro_read segs m B (repeat (Z_to_bv 8 0) n) k (Z_to_bv 8 0) (wa (B + k)) H
                  (zeros_nthL n (Z.to_nat k) ltac:(lia)) ltac:(lia) eq_refl) as RD
  end.

Lemma land7_al8L : forall a, 0 <= a -> a mod 8 = 0 -> Z.land a 7 = 0.
Proof.
  intros a H0 H. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. change (2 ^ 3) with 8. exact H.
Qed.

Lemma land7_offL : forall p c, p mod 8 = 0 -> Z.land (p + c) 7 = c mod 8.
Proof.
  intros p c H. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. change (2 ^ 3) with 8.
  Z.div_mod_to_equations. lia.
Qed.

Definition grd_savedA (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Definition grd_spill0A (j j136 : list byte) (p : Z) : list cell :=
  [CB 112 j; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 (Z.shiftr p 3)); C8 (Z_to_bv 64 (p + 72)); CB 8 j136;
   C8 (Z_to_bv 64 (p + 88)); C8 (Z_to_bv 64 (p + 144)); C8 (Z_to_bv 64 (p + 8))].

Definition grd_spill1A (j : list byte) (p : Z) : list cell :=
  [CB 96 j; C8 (Z_to_bv 64 3); C8 (Z_to_bv 64 3); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 (Z.shiftr p 3));
   C8 (Z_to_bv 64 (p + 72)); C8 (Z_to_bv 64 3); C8 (Z_to_bv 64 (p + 88)); C8 (Z_to_bv 64 (p + 144));
   C8 (Z_to_bv 64 (p + 8))].

Definition grd_midA (m : mem) (RNG : footprint) (SP lo : Z) (fr : list cell) : Prop :=
  rw_cells psegsAS m (SP + -272) fr /\ stk psegsAS m lo (SP + -272) /\ mem_inv psegsAS m
  /\ nrl_geoA 272 SP lo /\ nrl_fpA RNG 272 SP.

Definition grd_st_preA (p : Z) (m : mem) (RNG : footprint) (SP lo : Z) (fr : list cell) : Prop :=
  gz_blkA m p /\ grd_midA m RNG SP lo fr /\ (p + 248 <= SP - 272 \/ SP <= p) /\ gz_fpA RNG p.

Definition grd_st_postA (m m' : mem) (SP lo : Z) (fr : list cell) : Prop :=
  rw_cells psegsAS m' (SP + -272) fr /\ mem_inv psegsAS m' /\ stk psegsAS m' lo (SP + -272) /\ wmono psegsAS m m'.

Definition grd_ms0A (pc p : Z) (s1 s2 s3 s4 s5 s6 s8 s9 s11 : word)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (SP : Z) : machine_state :=
  MS (mkR ra (Z_to_bv 64 (SP + -272)) gp tp t0 t1 t2 (Z_to_bv 64 p) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
          (Z_to_bv 64 (p + 16)) s8 s9 (Z_to_bv 64 SHB) s11 t3 t4 t5 t6)
     F (Z_to_bv 64 pc) fc None m (seg_rom psegsAS).

Definition grd_ms1A (pc p : Z) (s3 s5 : word)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (SP : Z) : machine_state :=
  grd_ms0A pc p (Z_to_bv 64 (shadow_of p + 18)) (Z_to_bv 64 (shadow_of p)) s3 (Z_to_bv 64 (shadow_of p + 14)) s5
           (Z_to_bv 64 (shadow_of p + 1)) (Z_to_bv 64 (p + 112)) (Z_to_bv 64 (shadow_of p + 11))
           (Z_to_bv 64 (shadow_of p + 2)) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP.

Lemma grd_spill1_mergeA : forall (m : mem) (B : Z) (j : list byte) (p : Z) (rest : list cell),
  rw_cells psegsAS m B (grd_spill1A j p ++ rest) -> exists j', rw_cells psegsAS m B (CB 168 j' :: rest).
Proof.
  intros m B j p rest H. unfold grd_spill1A in H. cbn [app] in H.
  pose proof (rw_cells_merge psegsAS _ B []
                [CB 96 j; C8 (Z_to_bv 64 3); C8 (Z_to_bv 64 3); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 (Z.shiftr p 3));
                 C8 (Z_to_bv 64 (p + 72)); C8 (Z_to_bv 64 3); C8 (Z_to_bv 64 (p + 88)); C8 (Z_to_bv 64 (p + 144));
                 C8 (Z_to_bv 64 (p + 8))] rest H) as MG.
  eexists. exact MG.
Qed.

Definition grd_fr_preA (sp : word) (m : mem) (RNG : footprint) (lo : Z) : Prop :=
  mem_inv psegsAS m /\ stk psegsAS m lo (bv_unsigned sp)
  /\ nrl_geoA 272 (bv_unsigned sp) lo /\ nrl_fpA RNG 272 (bv_unsigned sp).

Definition grd_entry_preA (a0 sp : word) (p sk : Z) (m : mem) (RNG : footprint) (lo : Z) : Prop :=
  bv_unsigned a0 = p /\ 0 <= sk < 2 ^ 63
  /\ rw_cells psegsAS m (p + 112) [C8 (Z_to_bv 64 sk)]
  /\ gz_blkA m p /\ mem_inv psegsAS m /\ stk psegsAS m lo (bv_unsigned sp)
  /\ nrl_geoA 272 (bv_unsigned sp) lo /\ nrl_fpA RNG 272 (bv_unsigned sp)
  /\ (p + 248 <= bv_unsigned sp - 272 \/ bv_unsigned sp <= p)
  /\ shbase_ok psegsAS m /\ gz_fpA RNG p.

Lemma swrap32_smallL : forall e, - 2 ^ 31 <= e < 2 ^ 31 -> bv_swrap 32 e = e.
Proof.
  intros e He. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.

Lemma z2bv_wrapL : forall x, Z_to_bv 64 (x + 2 ^ 64) = Z_to_bv 64 x.
Proof.
  intros x. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2 ^ 64).
  rewrite <- Z.add_mod_idemp_r by lia. rewrite Z.mod_same by lia. rewrite Z.add_0_r. reflexivity.
Qed.

Lemma signed_smallL : forall a, 0 <= a < 2 ^ 63 -> bv_signed (Z_to_bv 64 a) = a.
Proof.
  intros a Ha. unfold bv_signed. rewrite Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. change (2 ^ Z.of_N 64) with (2 ^ 64).
  Z.div_mod_to_equations. lia.
Qed.

Lemma lts_ltL : forall a b, 0 <= a < 2 ^ 63 -> 0 <= b < 2 ^ 63 -> a < b ->
  bv_lts (Z_to_bv 64 a) (Z_to_bv 64 b) = true.
Proof. intros a b Ha Hb Hab. unfold bv_lts. rewrite !signed_smallL by lia. apply Z.ltb_lt. exact Hab. Qed.

Lemma lts_geL : forall a b, 0 <= a < 2 ^ 63 -> 0 <= b < 2 ^ 63 -> b <= a ->
  bv_lts (Z_to_bv 64 a) (Z_to_bv 64 b) = false.
Proof. intros a b Ha Hb Hab. unfold bv_lts. rewrite !signed_smallL by lia. apply Z.ltb_ge. exact Hab. Qed.

 

Ltac lts_t :=
  lazymatch goal with
  | |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      replace c with true by (symmetry; apply lts_ltL; lia); cbv iota
  end.

Ltac lts_f :=
  lazymatch goal with
  | |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      replace c with false by (symmetry; apply lts_geL; lia); cbv iota
  end.

 

Ltac zx32_id :=
  match goal with
  | |- context [Z.land ?g ?k] =>
      replace (Z.land g k) with g
        by (change k with (Z.ones 32); rewrite Z.land_ones by lia; symmetry; apply Z.mod_small; lia)
  end.

 

Ltac shz_rd0 SZ SV :=
  let R := fresh "RD0" in
  pose proof (u8ro_read psegsAS _ SV (repeat (Z_to_bv 8 0) 31) 0 (Z_to_bv 8 0) (wa SV) SZ
                (zeros_nthL 31 0%nat ltac:(lia)) ltac:(lia) ltac:(f_equal; lia)) as R.

 

Ltac gr_sv p AL SZ RV FPS :=
  assert (P24 : 0 <= p /\ p + 248 <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RV; lia);
  pose proof (nshz_248 p ltac:(lia) AL) as N31;
  unfold shz0 in SZ; rewrite N31 in SZ; unfold shadow_of in SZ;
  rewrite N31 in FPS; unfold shadow_of in FPS; change (Z.of_nat 31) with 31 in FPS;
  assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity);
  assert (SV0 : 0 <= Z.shiftr p 3 + SHB)
    by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia);
  try unfold grd_ms1A; unfold grd_ms0A, shadow_of;
  set (SV := Z.shiftr p 3 + SHB) in *; assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity; clearbody SV.




Ltac gr_fr p SP AL SZ RV FPS SPL :=
  assert (SV1 : Z.shiftr p 3 + SHB + 31 <= SP - 272)
    by (unfold amem_rng, SHB, HIGHMEM_LO in *; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia);
  assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB)
    by (unfold amem_rng, SHB, HIGHMEM_LO in *; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia);
  unfold HIGHMEM_LO in SPL;
  gr_sv p AL SZ RV FPS.

Lemma grd_spill1_to0A : forall (m : mem) (B : Z) (j : list byte) (p : Z) (rest : list cell),
  rw_cells psegsAS m B (grd_spill1A j p ++ rest) ->
  exists j0 j136, rw_cells psegsAS m B (grd_spill0A j0 j136 p ++ rest).
Proof.
  intros m B j p rest H. unfold grd_spill1A in H. cbn [app] in H.
  pose proof (rw_cells_merge psegsAS _ B []
                [CB 96 j; C8 (Z_to_bv 64 3); C8 (Z_to_bv 64 3)]
                (C8 (Z_to_bv 64 0) :: C8 (Z_to_bv 64 (Z.shiftr p 3)) :: C8 (Z_to_bv 64 (p + 72))
                 :: C8 (Z_to_bv 64 3) :: C8 (Z_to_bv 64 (p + 88)) :: C8 (Z_to_bv 64 (p + 144))
                 :: C8 (Z_to_bv 64 (p + 8)) :: rest) H) as M1.
  pose proof (rw_cells_merge psegsAS _ B
                [CB 112 _; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 (Z.shiftr p 3)); C8 (Z_to_bv 64 (p + 72))]
                [C8 (Z_to_bv 64 3)]
                (C8 (Z_to_bv 64 (p + 88)) :: C8 (Z_to_bv 64 (p + 144)) :: C8 (Z_to_bv 64 (p + 8)) :: rest) M1) as M2.
  do 2 eexists. unfold grd_spill0A. exact M2.
Qed.

Definition grd_spill2A (j0 j8 j56 : list byte) (p : Z) : list cell :=
  [CB 8 j0; CB 8 j8; C8 (Z_to_bv 64 7); C8 (Z_to_bv 64 3); C8 (Z_to_bv 64 3); C8 (Z_to_bv 64 3);
   C8 (Z_to_bv 64 3); CB 8 j56; C8 (Z_to_bv 64 (p + 160)); C8 (Z_to_bv 64 (shadow_of p + 9));
   C8 (Z_to_bv 64 (p + 76)); C8 (Z_to_bv 64 (shadow_of p + 5)); C8 (Z_to_bv 64 (p + 40));
   C8 (Z_to_bv 64 (p + 168)); C8 (Z_to_bv 64 (shadow_of p + 9)); C8 (Z_to_bv 64 (shadow_of p + 11));
   C8 (Z_to_bv 64 (p + 72)); C8 (Z_to_bv 64 (p + 120)); C8 (Z_to_bv 64 (p + 88)); C8 (Z_to_bv 64 (p + 144));
   C8 (Z_to_bv 64 (p + 8))].

Definition grd_ms2A (pc p : Z) (s2 s3 s4 s5 s8 s9 : word)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (SP : Z) : machine_state :=
  grd_ms0A pc p (Z_to_bv 64 4294967295) s2 s3 s4 s5 (Z_to_bv 64 (shadow_of p)) s8 s9 (Z_to_bv 64 (p + 28))
           ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP.

Definition grd_upd_preA (p n len ps : Z) (m : mem) (RNG : footprint) (SP lo : Z) (fr : list cell) : Prop :=
  grd_st_preA p m RNG SP lo fr /\ rw_cells psegsAS m (p + 16) [C8 (Z_to_bv 64 ps)] /\ 0 <= n /\ n <= len < 2 ^ 31.

Definition grd_upd_postA (p n ps : Z) (m m' : mem) (SP lo : Z) (fr : list cell) : Prop :=
  rw_cells psegsAS m' (p + 16) [C8 (Z_to_bv 64 (ps + n))] /\ munch [(p + 16, p + 24)] m m'
  /\ grd_st_postA m m' SP lo fr.

Lemma grd_spill2_mergeA : forall (m : mem) (B : Z) (j0 j8 j56 : list byte) (p : Z) (rest : list cell),
  rw_cells psegsAS m B (grd_spill2A j0 j8 j56 p ++ rest) -> exists j', rw_cells psegsAS m B (CB 168 j' :: rest).
Proof.
  intros m B j0 j8 j56 p rest H. unfold grd_spill2A in H. cbn [app] in H.
  pose proof (rw_cells_merge psegsAS _ B []
                [CB 8 j0; CB 8 j8; C8 (Z_to_bv 64 7); C8 (Z_to_bv 64 3); C8 (Z_to_bv 64 3); C8 (Z_to_bv 64 3);
                 C8 (Z_to_bv 64 3); CB 8 j56; C8 (Z_to_bv 64 (p + 160)); C8 (Z_to_bv 64 (shadow_of p + 9));
                 C8 (Z_to_bv 64 (p + 76)); C8 (Z_to_bv 64 (shadow_of p + 5)); C8 (Z_to_bv 64 (p + 40));
                 C8 (Z_to_bv 64 (p + 168)); C8 (Z_to_bv 64 (shadow_of p + 9)); C8 (Z_to_bv 64 (shadow_of p + 11));
                 C8 (Z_to_bv 64 (p + 72)); C8 (Z_to_bv 64 (p + 120)); C8 (Z_to_bv 64 (p + 88));
                 C8 (Z_to_bv 64 (p + 144)); C8 (Z_to_bv 64 (p + 8))] rest H) as MG.
  eexists. exact MG.
Qed.

Lemma swrap32_hiL : forall e, 2 ^ 31 <= e < 2 ^ 32 -> bv_swrap 32 e = e - 2 ^ 32.
Proof.
  intros e He. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.

Lemma dbl_gtL : forall sz n, 0 <= sz < 2 ^ 31 -> 0 < n < 2 ^ 31 -> n < 2 * sz ->
  exists d, Z_to_bv 64 (bv_swrap 32 (Z.shiftl sz 1)) = Z_to_bv 64 d /\ n < d < 2 ^ 64.
Proof.
  intros sz n SR NR LT. rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 1) with 2.
  destruct (Z_lt_le_dec sz (2 ^ 30)) as [SLO | SHI].
  - exists (sz * 2). rewrite (swrap32_smallL (sz * 2)) by lia. split; [reflexivity | lia].
  - exists (sz * 2 - 2 ^ 32 + 2 ^ 64). rewrite (swrap32_hiL (sz * 2)) by lia. rewrite z2bv_wrapL.
    split; [reflexivity | lia].
Qed.
