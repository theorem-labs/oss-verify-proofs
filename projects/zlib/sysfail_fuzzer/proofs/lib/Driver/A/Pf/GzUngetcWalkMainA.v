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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzRdOpsNrLeafPfA GzUngetcCutsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation evtF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF.
#[local] Abbreviation wz := (Z_to_bv 64).

Local Lemma shr3_offM : forall x k r, x mod 8 = 0 -> 0 <= x -> 0 <= k -> 0 <= r < 8 ->
  Z.shiftr (x + (8 * k + r)) 3 = Z.shiftr x 3 + k.
Proof.
  intros x k r Hm Hx Hk Hr. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

Local Lemma zeros_nthM : forall (n : nat) i, (i < n)%nat -> nth_error (repeat (Z_to_bv 8 0) n) i = Some (Z_to_bv 8 0).
Proof. intros n i H. apply nth_error_repeat. exact H. Qed.

Local Lemma swrap32_smallM : forall z, - 2 ^ 31 <= z < 2 ^ 31 -> bv_swrap 32 z = z.
Proof.
  intros z R. apply bv_swrap_small.
  unfold bv_half_modulus, bv_modulus. change (2 ^ Z.of_N 32 `div` 2) with (2 ^ 31). lia.
Qed.

 
Local Lemma zx32_smallM : forall x, 0 <= x < 2 ^ 32 -> zx32 (Z_to_bv 64 x) = Z_to_bv 64 x.
Proof.
  intros x R. unfold zx32. f_equal. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with (2 ^ 64). rewrite (Z.mod_small x (2 ^ 64)) by lia. apply Z.mod_small. lia.
Qed.

Local Ltac vshM x c SV ESV :=
  let k := eval vm_compute in (c / 8) in
  let r := eval vm_compute in (c mod 8) in
  replace (Z.shiftr (x + c) 3) with (Z.shiftr x 3 + k) by (rewrite <- (shr3_offM x k r) by lia; reflexivity);
  replace (Z.shiftr x 3 + k + SHB) with (SV + k) by (unfold id in ESV; lia).

Local Ltac shz_rdM H k :=
  lazymatch type of H with u8ro ?segs ?m ?B (repeat (Z_to_bv 8 0) ?n) =>
    let RD := fresh "RD" in
    pose proof (u8ro_read segs m B (repeat (Z_to_bv 8 0) n) k (Z_to_bv 8 0) (wa (B + k)) H
                  (zeros_nthM n (Z.to_nat k) ltac:(lia)) ltac:(lia) eq_refl) as RD
  end.

Local Ltac pgoal := match goal with |- ?G => idtac G end.

Section GzUngetcWalkMainA.
  Context {rc : runConstT}.

  Lemma gzua_main : forall (Q : machine_state -> Prop) (RNG : footprint) (spz lo p hv sz : Z) (m : mem)
      (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32),
    0 <= spz < 2 ^ 64 -> 0 < p -> 0 <= hv < 2 ^ 31 -> 0 <= sz < 2 ^ 30 ->
    mem_inv psegsAS m ->
    nrl_geoA 192 spz lo -> nrl_fpA RNG 192 spz ->
    gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAS m p [C4 (wz hv)] -> rw_cells psegsAS m (p + 40) [C4 (wz sz)] ->
    rw_cells psegsAS m (spz + -112) [C8 (wz (p + 120))] ->
    (hv = 0 -> forall u0 : word,
       evtF psegsAS RNG Q
         (MS (mkR ra (wz (spz + -192)) gp tp t0 t1 t2 s0 (wz p) u0 a1 (wz (Z.shiftr p 3 + SHB)) a3 (wz (p + 120)) a5
                  (wz hv) a7 (wz SHB) (wz (Z.shiftr p 3)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz GZUA_EMPTY) fc None m (seg_rom psegsAS))) ->
    (hv <> 0 -> hv <> 2 * sz -> forall u0 u1 : word,
       evtF psegsAS RNG Q
         (MS (mkR ra (wz (spz + -192)) gp tp t0 t1 t2 s0 (wz p) u0 u1 (wz (Z.shiftr p 3 + SHB)) a3 (wz (p + 120))
                  (wz (2 * sz)) (wz hv) a7 (wz SHB) (wz (Z.shiftr p 3)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz GZUA_ROOM) fc None m (seg_rom psegsAS))) ->
    (hv <> 0 -> hv = 2 * sz -> forall u0 u1 : word,
       evtF psegsAS RNG Q
         (MS (mkR ra (wz (spz + -192)) gp tp t0 t1 t2 s0 (wz p) u0 u1 (wz (Z.shiftr p 3 + SHB)) a3 (wz (p + 120))
                  (wz (2 * sz)) (wz hv) a7 (wz SHB) (wz (Z.shiftr p 3)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz GZUA_NOROOM) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR ra (wz (spz + -192)) gp tp t0 t1 t2 s0 (wz p) a0 a1 a2 a3 a4 a5 a6 a7 (wz SHB) (wz (Z.shiftr p 3)) s4 s5 s6
               s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz GZUA_MAIN) fc None m (seg_rom psegsAS)).
  Proof.
    intros Q RNG spz lo p hv sz m ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
           SPR P0 HVR SZR MI GEO FP (AL & SZ & RV) (FPB & FPS) CV C40 C80 KE KR KN.
    destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
    pose proof (nshz_248 p ltac:(lia) AL) as N31.
    unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
    rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (P24 : 0 < p /\ p + 248 <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RV; lia).
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    unfold HIGHMEM_LO in SPL. unfold GZUA_MAIN, GZUA_EMPTY, GZUA_ROOM, GZUA_NOROOM in *.
     
    zstep.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    replace SV with (SV + 0) in SZ by lia.
    shz_rdM SZ 0.
    replace (SV + 0 + 0) with SV in * by lia. replace (SV + 0) with SV in * by lia.
     
    first [ (zstep; zstep; if_false) | idtac "MAIN_SH0"; pgoal; fail 1 ].
    first [ zstep | idtac "MAIN_HAVE"; pgoal; fail 1 ].
    rewrite ?(zx32_smallM hv) by lia.
    first [ zstep | idtac "MAIN_LD80"; pgoal; fail 1 ].
    zstep.
    destruct (Z.eq_dec hv 0) as [HV0|HVN].
    { subst hv. brF_t B0. try clear B0. unfold id in ESV. subst SV.
      first [ exact (KE eq_refl _) | idtac "MAIN_EMPTY"; pgoal; fail 1 ]. }
    brF_f_by B0 ltac:(first [ lia | (Z.div_mod_to_equations; lia)
                            | (change 18446744073709551615 with (Z.ones 64) in B0; rewrite Z.land_ones in B0 by lia;
                               change (2 ^ 64) with 18446744073709551616 in B0; Z.div_mod_to_equations; lia)
                            | (change 4294967295 with (Z.ones 32) in B0; rewrite Z.land_ones in B0 by lia;
                               change (2 ^ 32) with 4294967296 in B0; Z.div_mod_to_equations; lia)
                            | (match type of B0 with ?T => idtac "MAIN_B0" T end; fail 1) ]).
    try clear B0.
     
    zstep. zstep. zstep. vshM p 40 SV ESV. shz_rdM SZ 5.
    zstep. zstep. if_false.
    zstep. rewrite (sx32_small sz) by lia. zstep. zstep. zstep.
    rewrite ?Z.shiftl_mul_pow2 by lia. change (2 ^ 1) with 2 in *.
    rewrite ?Z.add_0_r.
    repeat rewrite swrap32_smallM by lia.
    replace (sz * 2) with (2 * sz) in * by lia.
    destruct (Z.eq_dec hv (2 * sz)) as [EQ|NE].
    - brF_f_by B1 ltac:(first [ lia | (Z.div_mod_to_equations; lia)
                              | (match type of B1 with ?T => idtac "MAIN_B1F" T end; fail 1) ]).
      try clear B1. unfold id in ESV. subst SV.
      first [ exact (KN HVN EQ _ _) | idtac "MAIN_NOROOM"; pgoal; fail 1 ].
    - brF_t_by B1 ltac:(first [ lia | (Z.div_mod_to_equations; lia)
                              | (match type of B1 with ?T => idtac "MAIN_B1T" T end; fail 1) ]).
      try clear B1. unfold id in ESV. subst SV.
      first [ exact (KR HVN NE _ _) | idtac "MAIN_ROOM"; pgoal; fail 1 ].
  Qed.
End GzUngetcWalkMainA.
