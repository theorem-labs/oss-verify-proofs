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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzipReadFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation evtF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF.


Lemma gz_read_load_start_walkA :
  forall (s2 s3 s4 s5 s8 s9 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 o : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (RNG : footprint) (SP lo : Z)
         (j0 j8 j56 : list byte) (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    grd_st_preA p m RNG SP lo
      (grd_spill2A j0 j8 j56 p ++ grd_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    rw_cells psegsAS m (p + 76) [C4 o] ->
    evtF psegsAS RNG
      (fun ms' => exists m' : mem,
         ms' = grd_ms2A AddrAS.f___errno_location p s2 s3 s4 s5 s8 s9
                        (Z_to_bv 64 (AddrAS.f_gz_read + 1224)) gp tp t0 t1 t2 (Z_to_bv 64 (p + 76)) a1 a2 a3
                        a4 a5 a6 a7 t3 t4 t5 t6 F fc m' SP
         /\ rw_cells psegsAS m' (p + 76) [C4 (Z_to_bv 64 0)]
         /\ munch [(p + 76, p + 80)] m m'
         /\ grd_st_postA m m' SP lo
              (grd_spill2A j0 j8 j56 p ++ grd_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra'))
      (grd_ms2A (AddrAS.f_gz_read + 1200) p s2 s3 s4 s5 s8 s9 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
                t3 t4 t5 t6 F fc m SP).
Proof.
  intros s2 s3 s4 s5 s8 s9 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 o F fc m p RNG SP lo
         j0 j8 j56 ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11'
         ((AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & (FPB & FPS)) CG.
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  pose proof (munch_refl [(p + 76, p + 80)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  unfold grd_spill2A, grd_savedA, shadow_of in FR. cbn [app] in FR.
  unfold grd_ms2A.
  gr_fr p SP AL SZ RV FPS SPL.
   
  zstep.
  shz_rd SZ 9.
  zstep. zstep. if_false.
  zstep.
  zstep.
  zstep.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold grd_ms2A, grd_ms0A, grd_st_postA, grd_spill2A, grd_savedA, shadow_of.
  eexists. split; [reflexivity|].
  split; [exact CG|].
  split; [exact MU|]. split; [exact FR|]. split; [exact MI|]. split; [exact ST| exact WM].
Qed.

Lemma sxb_smallL : forall r, 0 <= r < 128 -> sxb (Z_to_bv 8 r) = Z_to_bv 64 r.
Proof.
  intros r Hr. unfold sxb. f_equal. unfold bv_signed. rewrite Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. change (2 ^ Z.of_N 8) with 256. change (Z.div 256 2) with 128.
  Z.div_mod_to_equations. lia.
Qed.

Lemma nshz_4L : forall E, 0 <= E -> E mod 4 = 0 -> nshz E 4 = 1%nat.
Proof.
  intros E H0 H4. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  replace ((E + 4 - 1) / 8 - E / 8 + 1) with 1 by (Z.div_mod_to_equations; lia). reflexivity.
Qed.

Definition grd_spill3A (j0 : list byte) (p E : Z) : list cell :=
  [CB 8 j0; C8 (Z_to_bv 64 (shadow_of E)); C8 (Z_to_bv 64 7); C8 (Z_to_bv 64 3); C8 (Z_to_bv 64 3); C8 (Z_to_bv 64 3);
   C8 (Z_to_bv 64 3); C8 (Z_to_bv 64 E); C8 (Z_to_bv 64 (p + 160)); C8 (Z_to_bv 64 (shadow_of p + 9));
   C8 (Z_to_bv 64 (p + 76)); C8 (Z_to_bv 64 (shadow_of p + 5)); C8 (Z_to_bv 64 (p + 40));
   C8 (Z_to_bv 64 (p + 168)); C8 (Z_to_bv 64 (shadow_of p + 9)); C8 (Z_to_bv 64 (shadow_of p + 11));
   C8 (Z_to_bv 64 (p + 72)); C8 (Z_to_bv 64 (p + 120)); C8 (Z_to_bv 64 (p + 88)); C8 (Z_to_bv 64 (p + 144));
   C8 (Z_to_bv 64 (p + 8))].

Definition grd_errnoA (p E : Z) (m : mem) (RNG : footprint) (SP : Z) : Prop :=
  shz psegsAS m E 4 /\ E mod 4 = 0 /\ amem_rng E 4
  /\ (E + 4 <= SP - 272 \/ SP <= E) /\ (E + 4 <= p \/ p + 248 <= E)
  /\ rng RNG E 4 /\ rng RNG (shadow_of E) 1.




Ltac ge_facts p E SP SE E4 RE FPSE :=
  assert (E24 : 0 <= E /\ E + 4 <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RE; lia);
  destruct SE as (r0 & RO & SE); unfold shz_bytes in SE; rewrite (nshz_4L E ltac:(lia) E4) in SE;
  cbn [Nat.pred repeat app] in SE; unfold shadow_of in SE, FPSE;
  assert (SE0 : 0 <= Z.shiftr E 3 + SHB)
    by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia);
  assert (SE1 : Z.shiftr E 3 + SHB + 1 <= SP - 272)
    by (unfold amem_rng, SHB, HIGHMEM_LO in *; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia);
  assert (SEP : Z.shiftr E 3 + SHB + 1 <= p \/ p + 248 <= Z.shiftr E 3 + SHB)
    by (unfold amem_rng, SHB, HIGHMEM_LO in *; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).

 

Ltac ge_rd E SE R :=
  lazymatch type of SE with u8ro _ _ _ [Z_to_bv 8 ?r] =>
    pose proof (u8ro_read psegsAS _ (Z.shiftr E 3 + SHB) [Z_to_bv 8 r] 0 (Z_to_bv 8 r) (wa (Z.shiftr E 3 + SHB)) SE
                  eq_refl ltac:(lia) ltac:(f_equal; lia)) as R
  end.

Lemma gz_read_errno_ret_walkA :
  forall (s2 s3 s4 s5 s8 s9 ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p E ev : Z) (RNG : footprint) (SP lo : Z)
         (j0 j8 j56 : list byte) (ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' : word),
    grd_st_preA p m RNG SP lo
      (grd_spill2A j0 j8 j56 p ++ grd_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra') ->
    rw_cells psegsAS m E [C4 (Z_to_bv 64 ev)] -> grd_errnoA p E m RNG SP ->
    evtF psegsAS RNG
      (fun ms' => exists (a1' a2' : word) (m' : mem),
         ms' = grd_ms2A (AddrAS.f_gz_read + 1256) p s2 s3 s4 s5 s8 (Z_to_bv 64 0) ra gp tp t0 t1 t2
                        (Z_to_bv 64 E) a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m' SP
         /\ rw_cells psegsAS m' E [C4 (Z_to_bv 64 0)]
         /\ munch [(SP - 272, SP); (E, E + 4)] m m'
         /\ grd_st_postA m m' SP lo
              (grd_spill3A j0 p E ++ grd_savedA s11' s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0' ra'))
      (grd_ms2A (AddrAS.f_gz_read + 1224) p s2 s3 s4 s5 s8 s9 ra gp tp t0 t1 t2 (Z_to_bv 64 E) a1 a2 a3 a4
                a5 a6 a7 t3 t4 t5 t6 F fc m SP).
Proof.
  intros s2 s3 s4 s5 s8 s9 ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p E ev RNG SP lo
         j0 j8 j56 ra' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11'
         ((AL & SZ & RV) & (FR & ST & MI & GEO & FP) & APART & (FPB & FPS)) CE (SE & E4 & RE & EFR & EBL & FPE & FPSE).
  destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
  pose proof (munch_refl [(SP - 272, SP); (E, E + 4)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  unfold grd_spill2A, grd_savedA, shadow_of in FR. cbn [app] in FR.
  unfold grd_ms2A.
  ge_facts p E SP SE E4 RE FPSE.
  gr_fr p SP AL SZ RV FPS SPL.
   
  zstep. zstep.
  zstep.
  ge_rd E SE RDE.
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
  all: zstep.
  all: zstep.
  all: unfold id in ESV; subst SV.
  all: apply evtF_done; unfold grd_ms2A, grd_ms0A, grd_st_postA, grd_spill3A, grd_savedA, shadow_of.
  all: do 3 eexists.
  all: split; [reflexivity|].
  all: split; [exact CE|]; split; [exact MU|]; split; [exact FR|]; split; [exact MI|]; split; [exact ST| exact WM].
Qed.
