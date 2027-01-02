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

Local Lemma zeros_nthL : forall (n : nat) i, (i < n)%nat -> nth_error (repeat (Z_to_bv 8 0) n) i = Some (Z_to_bv 8 0).
Proof. intros n i H. apply nth_error_repeat. exact H. Qed.

Local Ltac shz_rd H k :=
  lazymatch type of H with u8ro ?segs ?m ?B (repeat (Z_to_bv 8 0) ?n) =>
    let RD := fresh "RD" in
    pose proof (u8ro_read segs m B (repeat (Z_to_bv 8 0) n) k (Z_to_bv 8 0) (wa (B + k)) H
                  (zeros_nthL n (Z.to_nat k) ltac:(lia)) ltac:(lia) eq_refl) as RD
  end.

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

Definition pre (p E H have ag : Z) (m : mem) (RNG : footprint) (SP lo : Z) (sv : list cell) : Prop :=
  rw_cells psegsAUS m E [C4 (Z_to_bv 64 11)] /\ shz psegsAUS m E 4 /\ E mod 4 = 0 /\ amem_rng E 4
  /\ rng RNG E 4 /\ rng RNG (shadow_of E) 1
  /\ rw_cells psegsAUS m H [C4 (Z_to_bv 64 have)] /\ shz psegsAUS m H 4 /\ H mod 4 = 0 /\ amem_rng H 4
  /\ rng RNG H 4 /\ rng RNG (shadow_of H) 1
  /\ 0 <= have < 2 ^ 31
  /\ rw_cells psegsAUS m (p + 76) [C4 (Z_to_bv 64 ag)]
  /\ gz_blkA m p /\ gld_midAU m RNG SP lo (gld_spillAU p H ++ sv)
  /\ (p + 248 <= SP - 128 \/ SP <= p) /\ (E + 4 <= p \/ p + 248 <= E) /\ (H + 4 <= p + 76 \/ p + 80 <= H)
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



Lemma partial :
  forall (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 len : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p E buf H have ag : Z) (RNG : footprint) (SP lo : Z)
         (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    pre p E H have ag m RNG SP lo (gld_savedAU s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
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



Lemma empty :
  forall (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 len : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p E buf H ag : Z) (RNG : footprint) (SP lo : Z)
         (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    pre p E H 0 ag m RNG SP lo (gld_savedAU s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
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
