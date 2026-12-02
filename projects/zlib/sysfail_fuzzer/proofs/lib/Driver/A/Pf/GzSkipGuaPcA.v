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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzSkipWalkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation evtF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF.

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

 
Local Lemma swrap32_smallL : forall e, - 2 ^ 31 <= e < 2 ^ 31 -> bv_swrap 32 e = e.
Proof.
  intros e He. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.

 
Local Lemma z2bv_wrapL : forall x, Z_to_bv 64 (x + 2 ^ 64) = Z_to_bv 64 x.
Proof.
  intros x. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2 ^ 64).
  rewrite <- Z.add_mod_idemp_r by lia. rewrite Z.mod_same by lia. rewrite Z.add_0_r. reflexivity.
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

Local Lemma lts_geL : forall a b, 0 <= a < 2 ^ 63 -> 0 <= b < 2 ^ 63 -> b <= a ->
  bv_lts (Z_to_bv 64 a) (Z_to_bv 64 b) = false.
Proof. intros a b Ha Hb Hab. unfold bv_lts. rewrite !signed_smallL by lia. apply Z.ltb_ge. exact Hab. Qed.

 
Local Ltac lts_t :=
  lazymatch goal with
  | |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      replace c with true by (symmetry; apply lts_ltL; lia); cbv iota
  end.
Local Ltac lts_f :=
  lazymatch goal with
  | |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      replace c with false by (symmetry; apply lts_geL; lia); cbv iota
  end.

 
Local Ltac zx32_id :=
  match goal with
  | |- context [Z.land ?g ?k] =>
      replace (Z.land g k) with g
        by (change k with (Z.ones 32); rewrite Z.land_ones by lia; symmetry; apply Z.mod_small; lia)
  end.

 
Local Ltac shz_rd H k :=
  lazymatch type of H with u8ro ?segs ?m ?B (repeat (Z_to_bv 8 0) ?n) =>
    let RD := fresh "RD" in
    pose proof (u8ro_read segs m B (repeat (Z_to_bv 8 0) n) k (Z_to_bv 8 0) (wa (B + k)) H
                  (zeros_nthL n (Z.to_nat k) ltac:(lia)) ltac:(lia) eq_refl) as RD
  end.

 
Local Ltac shz_rd0 SZ SV :=
  let R := fresh "RD0" in
  pose proof (u8ro_read psegsAS _ SV (repeat (Z_to_bv 8 0) 31) 0 (Z_to_bv 8 0) (wa SV) SZ
                (zeros_nthL 31 0%nat ltac:(lia)) ltac:(lia) ltac:(f_equal; lia)) as R.

 
Local Ltac vsh x c SV ESV :=
  let k := eval vm_compute in (c / 8) in
  let r := eval vm_compute in (c mod 8) in
  replace (Z.shiftr (x + c) 3) with (Z.shiftr x 3 + k) by (rewrite <- (shr3_offL x k r) by lia; reflexivity);
  replace (Z.shiftr x 3 + k + SHB) with (SV + k) by (unfold id in ESV; lia).

 
Local Ltac gu_site :=
  unfold gua_siteA in *;
  cbn [ss_fs ss_loop ss_tail ss_head ss_retf ss_eof ss_rete ss_done ss_str ss_fail ss_fr] in *;
  change (- 192) with (-192) in *.

 
Local Ltac gu_sv p AL SZ RV FPS :=
  assert (P24 : 0 <= p /\ p + 248 <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RV; lia);
  pose proof (nshz_248 p ltac:(lia) AL) as N31;
  unfold shz0 in SZ; rewrite N31 in SZ; unfold shadow_of in SZ;
  rewrite N31 in FPS; unfold shadow_of in FPS; change (Z.of_nat 31) with 31 in FPS;
  assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity);
  assert (SV0 : 0 <= Z.shiftr p 3 + SHB)
    by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia);
  unfold sk_msA, gua_loopA, gua_tailA in *;
  cbn [r_s0 r_s1 r_s2 r_s3 r_s4 r_s5 r_s6 r_s7 r_s8 r_s9 r_s10 r_s11] in *;
  unfold shadow_of in *;
  set (SV := Z.shiftr p 3 + SHB) in *; assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity; clearbody SV.

 
Local Ltac gu_fr p SP AL SZ RV FPS SPL :=
  assert (SV1 : Z.shiftr p 3 + SHB + 31 <= SP - 192)
    by (unfold amem_rng, SHB, HIGHMEM_LO in *; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia);
  assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB)
    by (unfold amem_rng, SHB, HIGHMEM_LO in *; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia);
  unfold HIGHMEM_LO in SPL;
  gu_sv p AL SZ RV FPS.

 
Lemma gua_partA : skp_partA gua_siteA.
Proof.
  unfold skp_partA. intros x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p hv sk nx ps RNG SP lo fr
    HF PRE CV CK CX CP HR KR.
  gu_site.
  destruct HF as (j0 & c & s11' & s10' & s9' & s8' & s7' & s6' & s5' & s4' & s3' & s2' & s1' & s0' & ra' & LJ & ->).
  destruct PRE as ((AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & (FPB & FPS)).
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  pose proof (munch_refl [(p, p + 4); (p + 8, p + 16); (p + 16, p + 24); (p + 112, p + 120)] m) as MU.
  pose proof (wmono_refl psegsAS m) as WM.
  unfold gua_spillA in FR. cbn [app] in FR.
  gu_fr p SP AL SZ RV FPS SPL.
   
  shz_rd0 SZ SV.
  zstep. zstep. if_false.
  zstep. rewrite (zx32_smallL hv) by lia.
  zstep. brF_f B1. clear B1.
  shz_rd SZ 14.
  zstep. zstep. if_false.
  zstep.
   
  zstep.
  zstep. lts_f.
  zstep.
   
  zstep. zstep. if_false.
  zstep. rewrite (swrap32_smallL (hv - hv)) by lia.
  zstep.
   
  shz_rd SZ 1.
  zstep. zstep. if_false.
  zstep.
  zstep. zstep. zx32_id.
  zstep.
  zstep.
   
  shz_rd SZ 2.
  zstep. zstep. if_false.
  zstep. zstep.
  zstep.
   
  shz_rd SZ 14.
  zstep. zstep. if_false.
  zstep.
  zstep.
  zstep.
  zstep. brF_f B2. clear B2.
  replace (hv - hv) with 0 in CV by lia.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold sk_st_postA, gua_spillA. cbn [app].
  do 16 eexists. split; [reflexivity|].
  split; [exact CV|]. split; [exact CX|]. split; [exact CP|]. split; [exact CK|].
  split; [exact MU|]. split; [exact FR|]. split; [exact MI|]. split; [exact ST| exact WM].
Qed.

 
Lemma gua_fetch_noeofA : skp_fetch_noeofA gua_siteA.
Proof.
  unfold skp_fetch_noeofA. intros x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p RNG SP lo fr
    HF PRE CV CE.
  gu_site.
  destruct HF as (j0 & c & s11' & s10' & s9' & s8' & s7' & s6' & s5' & s4' & s3' & s2' & s1' & s0' & ra' & LJ & ->).
  destruct PRE as ((AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & (FPB & FPS)).
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  unfold gua_spillA in FR. cbn [app] in FR.
  gu_fr p SP AL SZ RV FPS SPL.
   
  shz_rd0 SZ SV.
  zstep. zstep. if_false.
  zstep. rewrite (zx32_smallL 0) by lia.
  zstep. if_true.
  shz_rd SZ 11.
  zstep. zstep. if_false.
  zstep. rewrite (sx32_small 0) by lia.
  zstep. if_true.
  zstep. zstep.
  unfold id in ESV. subst SV.
  apply evtF_done. do 14 eexists. reflexivity.
Qed.

 
Lemma gua_ret_okA : skp_ret_okA gua_siteA.
Proof.
  unfold skp_ret_okA. intros x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p sk RNG SP
    (AL & SZ & RV) (RIMG & RSTK) (FPB & FPS) CK KR.
  gu_site.
  gu_sv p AL SZ RV FPS.
   
  zstep. zstep. if_true.
  shz_rd SZ 14.
  zstep. zstep. if_false.
  zstep. zstep.
  zstep. brF_f B1. clear B1.
  unfold id in ESV. subst SV.
  apply evtF_done. do 15 eexists. reflexivity.
Qed.

 
Lemma gua_eof_endA : skp_eof_endA gua_siteA.
Proof.
  unfold skp_eof_endA. intros x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 sk F fc m p pa RNG SP lo fr
    HF PRE CK CP.
  gu_site.
  destruct HF as (j0 & c & s11' & s10' & s9' & s8' & s7' & s6' & s5' & s4' & s3' & s2' & s1' & s0' & ra' & LJ & ->).
  destruct PRE as ((AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & (FPB & FPS)).
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  pose proof (munch_refl [(p + 112, p + 120); (p + 92, p + 96)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  unfold gua_spillA in FR. cbn [app] in FR.
  gu_fr p SP AL SZ RV FPS SPL.
  

  shz_rd SZ 14.
  zstep. zstep. if_false.
  zstep.
  zstep. zstep. zstep. vsh p 92 SV ESV. shz_rd SZ 11.
  zstep. zstep. if_false.
  zstep.
  zstep.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold sk_st_postA, gua_spillA. cbn [app].
  do 16 eexists. split; [reflexivity|].
  split; [exact CK|]. split; [exact CP|].
  split; [exact MU|]. split; [exact FR|]. split; [exact MI|]. split; [exact ST| exact WM].
Qed.

 
Lemma gua_done_ltA : skp_done_ltA gua_siteA.
Proof.
  unfold skp_done_ltA. intros x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p hv sk nx ps RNG SP lo fr
    HF PRE CV CK CX CP KR HR.
  gu_site.
  destruct HF as (j0 & c & s11' & s10' & s9' & s8' & s7' & s6' & s5' & s4' & s3' & s2' & s1' & s0' & ra' & LJ & ->).
  destruct PRE as ((AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & (FPB & FPS)).
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  pose proof (munch_refl [(p, p + 4); (p + 8, p + 16); (p + 16, p + 24); (p + 112, p + 120)] m) as MU.
  pose proof (wmono_refl psegsAS m) as WM.
  unfold gua_spillA in FR. cbn [app] in FR.
  gu_fr p SP AL SZ RV FPS SPL.
  shz_rd0 SZ SV.
  zstep. zstep. if_false.
  zstep. rewrite (zx32_smallL hv) by lia.
  zstep. brF_f B1. clear B1.
  shz_rd SZ 14.
  zstep. zstep. if_false.
  zstep.
   
  zstep.
  zstep. lts_t.
  zstep. zstep. if_false.
  zstep. rewrite (swrap32_smallL (hv - sk)) by lia.
  zstep.
  shz_rd SZ 1.
  zstep. zstep. if_false.
  zstep.
  zstep. zstep. zx32_id.
  zstep.
  zstep.
  shz_rd SZ 2.
  zstep. zstep. if_false.
  zstep. zstep.
  zstep.
  shz_rd SZ 14.
  zstep. zstep. if_false.
  zstep.
  zstep.
  zstep.
  zstep. brF_t BZ. clear BZ.
  match type of CK with context [C8 (Z_to_bv 64 ?e)] => replace e with 0 in CK by lia end.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold sk_st_postA, gua_spillA. cbn [app].
  do 16 eexists. split; [reflexivity|].
  split; [exact CV|]. split; [exact CX|]. split; [exact CP|]. split; [exact CK|].
  split; [exact MU|]. split; [exact FR|]. split; [exact MI|]. split; [exact ST| exact WM].
Qed.

 
Lemma gua_done_eqA : skp_done_eqA gua_siteA.
Proof.
  unfold skp_done_eqA. intros x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p sk nx ps RNG SP lo fr
    HF PRE CV CK CX CP KR.
  gu_site.
  destruct HF as (j0 & c & s11' & s10' & s9' & s8' & s7' & s6' & s5' & s4' & s3' & s2' & s1' & s0' & ra' & LJ & ->).
  destruct PRE as ((AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & (FPB & FPS)).
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  pose proof (munch_refl [(p, p + 4); (p + 8, p + 16); (p + 16, p + 24); (p + 112, p + 120)] m) as MU.
  pose proof (wmono_refl psegsAS m) as WM.
  unfold gua_spillA in FR. cbn [app] in FR.
  gu_fr p SP AL SZ RV FPS SPL.
  shz_rd0 SZ SV.
  zstep. zstep. if_false.
  zstep. rewrite (zx32_smallL sk) by lia.
  zstep. brF_f B1. clear B1.
  shz_rd SZ 14.
  zstep. zstep. if_false.
  zstep.
   
  zstep.
  zstep. lts_f.
  zstep.
  zstep. zstep. if_false.
  zstep. rewrite (swrap32_smallL (sk - sk)) by lia.
  zstep.
  shz_rd SZ 1.
  zstep. zstep. if_false.
  zstep.
  zstep. zstep. zx32_id.
  zstep.
  zstep.
  shz_rd SZ 2.
  zstep. zstep. if_false.
  zstep. zstep.
  zstep.
  shz_rd SZ 14.
  zstep. zstep. if_false.
  zstep.
  zstep.
  zstep.
  zstep. brF_t BZ. clear BZ.
  match type of CK with context [C8 (Z_to_bv 64 ?e)] => replace e with 0 in CK by lia end.
  match type of CV with context [C4 (Z_to_bv 64 ?e)] => replace e with 0 in CV by lia end.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold sk_st_postA, gua_spillA. cbn [app].
  do 16 eexists. split; [reflexivity|].
  split; [exact CV|]. split; [exact CX|]. split; [exact CP|]. split; [exact CK|].
  split; [exact MU|]. split; [exact FR|]. split; [exact MI|]. split; [exact ST| exact WM].
Qed.

 
Lemma gua_fetch_pendA : skp_fetch_pendA gua_siteA.
Proof.
  unfold skp_fetch_pendA. intros x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p ef ain RNG SP lo fr
    HF PRE CV CE CA ER EN AR.
  gu_site.
  destruct HF as (j0 & c & s11' & s10' & s9' & s8' & s7' & s6' & s5' & s4' & s3' & s2' & s1' & s0' & ra' & LJ & ->).
  destruct PRE as ((AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & (FPB & FPS)).
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  unfold gua_spillA in FR. cbn [app] in FR.
  gu_fr p SP AL SZ RV FPS SPL.
  shz_rd0 SZ SV.
  zstep. zstep. if_false.
  zstep. rewrite (zx32_smallL 0) by lia.
  zstep. if_true.
  shz_rd SZ 11.
  zstep. zstep. if_false.
  zstep. rewrite (sx32_small ef) by lia.
  

  destruct (Z_lt_le_dec ef 0) as [ENG | EPS].
  1: rewrite <- (z2bv_wrapL ef).
  1: assert (EW : 0 <= ef + 2 ^ 64 < 2 ^ 64) by lia.
  all: zstep.
  all: brF_f BE.
  all: shz_rd SZ 18.
  all: zstep.
  all: zstep.
  all: if_false.
  all: zstep.
  all: rewrite (sx32_small ain) by lia.
  all: zstep.
  all: brF_f BA.
  all: zstep.
  all: zstep.
  all: unfold id in ESV.
  all: subst SV.
  all: apply evtF_done.
  all: do 14 eexists.
  all: reflexivity.
Qed.

 
Lemma gua_endA : skp_endA gua_siteA.
Proof.
  unfold skp_endA. intros x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p ef RNG SP lo fr
    HF PRE CV CE CA ER EN.
  gu_site.
  destruct HF as (j0 & c & s11' & s10' & s9' & s8' & s7' & s6' & s5' & s4' & s3' & s2' & s1' & s0' & ra' & LJ & ->).
  destruct PRE as ((AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & (FPB & FPS)).
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  unfold gua_spillA in FR. cbn [app] in FR.
  gu_fr p SP AL SZ RV FPS SPL.
  shz_rd0 SZ SV.
  zstep. zstep. if_false.
  zstep. rewrite (zx32_smallL 0) by lia.
  zstep. if_true.
  shz_rd SZ 11.
  zstep. zstep. if_false.
  zstep. rewrite (sx32_small ef) by lia.
  destruct (Z_lt_le_dec ef 0) as [ENG | EPS].
  1: rewrite <- (z2bv_wrapL ef).
  1: assert (EW : 0 <= ef + 2 ^ 64 < 2 ^ 64) by lia.
  all: zstep.
  all: brF_f BE.
  all: shz_rd SZ 18.
  all: zstep.
  all: zstep.
  all: if_false.
  all: zstep.
  all: rewrite (sx32_small 0) by lia.
  all: zstep.
  all: if_true.
  all: unfold id in ESV.
  all: subst SV.
  all: apply evtF_done.
  all: do 15 eexists.
  all: reflexivity.
Qed.

 
Lemma gua_ret_haveA : skp_ret_haveA gua_siteA.
Proof.
  unfold skp_ret_haveA. intros x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p hv sk RNG SP
    (AL & SZ & RV) (RIMG & RSTK) (FPB & FPS) CV CK HR KR.
  gu_site.
  gu_sv p AL SZ RV FPS.
   
  zstep. zstep. if_false.
  shz_rd0 SZ SV.
  zstep. zstep. if_false.
  zstep. rewrite (sx32_small hv) by lia.
  zstep. brF_f B0. clear B0.
  shz_rd SZ 14.
  zstep. zstep. if_false.
  zstep. zstep.
  zstep. brF_f B1. clear B1.
  unfold id in ESV. subst SV.
  apply evtF_done. do 15 eexists. reflexivity.
Qed.

 
Lemma gua_ret_noneA : skp_ret_noneA gua_siteA.
Proof.
  unfold skp_ret_noneA. intros x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p RNG SP
    (AL & SZ & RV) (RIMG & RSTK) (FPB & FPS) CV.
  gu_site.
  unfold gua_failA.
  gu_sv p AL SZ RV FPS.
  zstep. zstep. if_false.
  shz_rd0 SZ SV.
  zstep. zstep. if_false.
  zstep. rewrite (sx32_small 0) by lia.
  zstep. if_true.
  unfold id in ESV. subst SV.
  apply evtF_done. split;[do 18 eexists;reflexivity|reflexivity].
Qed.

 
Lemma gua_eof_errA : skp_eof_errA gua_siteA.
Proof.
  unfold skp_eof_errA. intros x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p RNG SP lo fr
    HF PRE CH CR.
  gu_site.
  destruct HF as (j0 & c & s11' & s10' & s9' & s8' & s7' & s6' & s5' & s4' & s3' & s2' & s1' & s0' & ra' & LJ & ->).
  destruct PRE as ((AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & (FPB & FPS)).
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  unfold gua_spillA in FR. cbn [app] in FR.
  gu_fr p SP AL SZ RV FPS SPL.
  

  shz_rd SZ 9.
  zstep. zstep. zstep. if_false.
  zstep. zstep. rewrite (sx32_small 2) by lia.
  zstep. zstep.
  zstep. if_false.
  shz_rd SZ 15.
  zstep. zstep. zstep. if_false.
  zstep. zstep. rewrite (sx32_small 0) by lia.
  zstep. if_false.
  zstep. zstep. zstep. zstep. zstep.
  unfold id in ESV. subst SV.
  apply evtF_done. do 12 eexists. reflexivity.
Qed.

 
Lemma gua_eof_plain_howA : skp_eof_plain_howA gua_siteA.
Proof.
  unfold skp_eof_plain_howA. intros x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p hw RNG SP lo fr
    HF PRE CH HR HN.
  gu_site.
  destruct HF as (j0 & c & s11' & s10' & s9' & s8' & s7' & s6' & s5' & s4' & s3' & s2' & s1' & s0' & ra' & LJ & ->).
  destruct PRE as ((AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & (FPB & FPS)).
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  unfold gua_spillA in FR. cbn [app] in FR.
  gu_fr p SP AL SZ RV FPS SPL.
  shz_rd SZ 9.
  zstep. zstep. zstep. if_false.
  zstep. zstep. rewrite (sx32_small hw) by lia.
  zstep. zstep.
  destruct (Z_lt_le_dec hw 0) as [HNG | HPS].
  1: rewrite <- (z2bv_wrapL hw).
  1: assert (HW : 0 <= hw + 2 ^ 64 < 2 ^ 64) by lia.
  all: zstep.
  all: brF_t BH.
  all: unfold id in ESV.
  all: subst SV.
  all: apply evtF_done.
  all: do 15 eexists.
  all: reflexivity.
Qed.

 
Lemma gua_eof_plain_errA : skp_eof_plain_errA gua_siteA.
Proof.
  unfold skp_eof_plain_errA. intros x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p er RNG SP lo fr
    HF PRE CH CR RR RN.
  gu_site.
  destruct HF as (j0 & c & s11' & s10' & s9' & s8' & s7' & s6' & s5' & s4' & s3' & s2' & s1' & s0' & ra' & LJ & ->).
  destruct PRE as ((AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & (FPB & FPS)).
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  unfold gua_spillA in FR. cbn [app] in FR.
  gu_fr p SP AL SZ RV FPS SPL.
  shz_rd SZ 9.
  zstep. zstep. zstep. if_false.
  zstep. zstep. rewrite (sx32_small 2) by lia.
  zstep. zstep.
  zstep. if_false.
  shz_rd SZ 15.
  zstep. zstep. zstep. if_false.
  zstep. zstep. rewrite (sx32_small er) by lia.
  destruct (Z_lt_le_dec er 0) as [RNG0 | RPS].
  1: rewrite <- (z2bv_wrapL er).
  1: assert (RW : 0 <= er + 2 ^ 64 < 2 ^ 64) by lia.
  all: zstep.
  all: brF_t BR.
  all: unfold id in ESV.
  all: subst SV.
  all: apply evtF_done.
  all: do 15 eexists.
  all: reflexivity.
Qed.

 
Lemma gua_piecesA : skip_piecesA gua_siteA.
Proof.
  exact (conj gua_partA (conj gua_done_ltA (conj gua_done_eqA (conj gua_fetch_noeofA (conj gua_fetch_pendA
          (conj gua_endA (conj gua_ret_okA (conj gua_ret_haveA (conj gua_ret_noneA (conj gua_eof_errA
          (conj gua_eof_plain_howA (conj gua_eof_plain_errA gua_eof_endA)))))))))))).
Qed.
