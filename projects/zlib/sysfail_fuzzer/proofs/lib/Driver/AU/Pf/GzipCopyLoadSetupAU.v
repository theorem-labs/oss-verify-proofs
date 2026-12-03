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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzRdOpsNrLeafPfAU GzLoadWalkPfAU.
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

Local Ltac vsh x c SV ESV :=
  let k := eval vm_compute in (c / 8) in
  let r := eval vm_compute in (c mod 8) in
  replace (Z.shiftr (x + c) 3) with (Z.shiftr x 3 + k) by (rewrite <- (shr3_offL x k r) by lia; reflexivity);
  replace (Z.shiftr x 3 + k + SHB) with (SV + k) by (unfold id in ESV; lia).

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

Definition pre (p E ev H hv : Z) (m : mem) (RNG : footprint) (SP lo : Z) (fr : list cell) : Prop :=
  0 < E /\ rw_cells psegsAUS m E [C4 (Z_to_bv 64 ev)] /\ shz psegsAUS m E 4 /\ E mod 4 = 0 /\ amem_rng E 4
  /\ rng RNG E 4 /\ rng RNG (shadow_of E) 1
  /\ rw_cells psegsAUS m H [C4 (Z_to_bv 64 hv)] /\ shz psegsAUS m H 4 /\ H mod 4 = 0 /\ amem_rng H 4
  /\ rng RNG H 4 /\ rng RNG (shadow_of H) 1
  /\ gz_blkA m p /\ gld_midAU m RNG SP lo fr
  /\ (p + 248 <= SP - 128 \/ SP <= p) /\ (E + 4 <= SP - 128 \/ SP <= E) /\ (E + 4 <= p \/ p + 248 <= E)
  /\ (H + 4 <= SP - 128 \/ SP <= H) /\ (H + 4 <= E \/ E + 4 <= H)
  /\ gz_fpA RNG p.

Lemma run :
  forall (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s8 s9 s10 s11 t3 t4 t5 t6 len : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p E ev H hv buf : Z) (RNG : footprint) (SP lo : Z)
         (j : list byte) (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    pre p E ev H hv m RNG SP lo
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
          & (FR & ST & MI & GEO & FP) & APART & EFR & EBL & HFR & HE & (FPB & FPS)) BUF.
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
