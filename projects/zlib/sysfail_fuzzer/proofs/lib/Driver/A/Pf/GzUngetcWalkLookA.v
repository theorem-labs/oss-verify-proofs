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

Local Lemma shr3_offL : forall x k r, x mod 8 = 0 -> 0 <= x -> 0 <= k -> 0 <= r < 8 ->
  Z.shiftr (x + (8 * k + r)) 3 = Z.shiftr x 3 + k.
Proof.
  intros x k r Hm Hx Hk Hr. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

Local Lemma zeros_nthL : forall (n : nat) i, (i < n)%nat -> nth_error (repeat (Z_to_bv 8 0) n) i = Some (Z_to_bv 8 0).
Proof. intros n i H. apply nth_error_repeat. exact H. Qed.

 
Local Ltac vshL x c SV ESV :=
  let k := eval vm_compute in (c / 8) in
  let r := eval vm_compute in (c mod 8) in
  replace (Z.shiftr (x + c) 3) with (Z.shiftr x 3 + k) by (rewrite <- (shr3_offL x k r) by lia; reflexivity);
  replace (Z.shiftr x 3 + k + SHB) with (SV + k) by (unfold id in ESV; lia).

 
Local Ltac shz_rdL H k :=
  lazymatch type of H with u8ro ?segs ?m ?B (repeat (Z_to_bv 8 0) ?n) =>
    let RD := fresh "RD" in
    pose proof (u8ro_read segs m B (repeat (Z_to_bv 8 0) n) k (Z_to_bv 8 0) (wa (B + k)) H
                  (zeros_nthL n (Z.to_nat k) ltac:(lia)) ltac:(lia) eq_refl) as RD
  end.

Local Ltac pgoal := match goal with |- ?G => idtac G end.

Section GzUngetcWalkLookA.
  Context {rc : runConstT}.

  Lemma gzua_lookt : forall (Q : machine_state -> Prop) (RNG : footprint) (spz lo p md hw hv : Z) (m : mem)
      (ra gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32),
    0 <= spz < 2 ^ 64 -> 0 < p ->
    0 <= md < 2 ^ 31 -> 0 <= hw < 2 ^ 31 -> 0 <= hv < 2 ^ 31 ->
    mem_inv psegsAS m ->
    nrl_geoA 192 spz lo -> nrl_fpA RNG 192 spz ->
    (p + 248 <= spz - 192 \/ spz <= p) ->
    shbase_ok psegsAS m -> gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAS m (p + 24) [C4 (wz md)] -> rw_cells psegsAS m (p + 72) [C4 (wz hw)] ->
    rw_cells psegsAS m p [C4 (wz hv)] ->
     
    (md <> 7247 -> forall u0 u1 : word,
       evtF psegsAS RNG Q
         (MS (mkR ra (wz (spz + -192)) gp tp t0 t1 t2 a0 (wz p) u0 u1 a2 a3 a4 a5 a6 a7 (wz SHB) s3 s4 s5 s6 s7 s8 s9 s10
                  s11 t3 t4 t5 t6)
             F (wz GZUA_FAIL) fc None m (seg_rom psegsAS))) ->
     
    (md = 7247 -> (hw <> 0 \/ hv <> 0) -> forall u0 u1 : word,
       evtF psegsAS RNG Q
         (MS (mkR ra (wz (spz + -192)) gp tp t0 t1 t2 a0 (wz p) u0 u1 a2 a3 a4 a5 a6 a7 (wz SHB) (wz (Z.shiftr p 3)) s4
                  (wz (p + 72)) (wz (Z.shiftr p 3 + SHB + 9)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz GZUA_RET_LOOK) fc None m (seg_rom psegsAS))) ->
     
    (md = 7247 -> hw = 0 -> hv = 0 -> forall u1 : word,
       evtF psegsAS RNG Q
         (MS (mkR (wz GZUA_RET_LOOK) (wz (spz + -192)) gp tp t0 t1 t2 a0 (wz p) (wz p) u1 a2 a3 a4 a5 a6 a7 (wz SHB)
                  (wz (Z.shiftr p 3)) s4 (wz (p + 72)) (wz (Z.shiftr p 3 + SHB + 9)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz AddrAS.f_gz_look) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR ra (wz (spz + -192)) gp tp t0 t1 t2 s0 s1 a0 (wz p) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz GZUA_LOOKT) fc None m (seg_rom psegsAS)).
  Proof.
    intros Q RNG spz lo p md hw hv m ra gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
           t3 t4 t5 t6 F fc SPR P0 MDR HWR HVR MI GEO FP APART (GOT & SHV) (AL & SZ & RV) (FPB & FPS) CM CH CV
           KF KN KL.
    destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
    unfold A_SHGOT, A_SHVAR in GOT, SHV.
    pose proof (nshz_248 p ltac:(lia) AL) as N31.
    unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
    rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (P24 : 0 < p /\ p + 248 <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RV; lia).
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    unfold HIGHMEM_LO in SPL. unfold GZUA_LOOKT, GZUA_FAIL, GZUA_RET_LOOK in *.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. vshL p 24 SV ESV. shz_rdL SZ 3.
     
    zstep. zstep. if_false.
    zstep. rewrite sx32_small by lia. zstep. zstep. zstep.
    destruct (Z.eq_dec md 7247) as [MDE|MDN].
    2: { brF_t Bm. try clear Bm.
         first [ exact (KF MDN _ _) | (unfold id in ESV; subst SV; exact (KF MDN _ _)) | idtac "LOOKT_FAIL"; pgoal; fail 1 ]. }
    subst md. brF_f Bm. try clear Bm.
     
    zstep. zstep. zstep. vshL p 72 SV ESV. shz_rdL SZ 9.
    zstep. zstep. if_false.
    zstep. rewrite sx32_small by lia. zstep. zstep.
    destruct (Z.eq_dec hw 0) as [HWE|HWN].
    2: { brF_t Bh. try clear Bh. unfold id in ESV. subst SV.
         first [ exact (KN eq_refl (or_introl HWN) _ _) | idtac "LOOKT_NOLOOK1"; pgoal; fail 1 ]. }
    subst hw. brF_f Bh. try clear Bh.
     
    zstep.
    first [ replace (Z.shiftr p 3 + SHB) with (SV + 0) by (unfold id in ESV; lia) | idtac ].
    shz_rdL SZ 0.
    zstep. zstep. if_false.
    zstep. rewrite sx32_small by lia. zstep.
    destruct (Z.eq_dec hv 0) as [HVE|HVN].
    2: { brF_t Bv. try clear Bv. unfold id in ESV. subst SV.
         first [ exact (KN eq_refl (or_intror HVN) _ _) | idtac "LOOKT_NOLOOK2"; pgoal; fail 1 ]. }
    subst hv. brF_f Bv. try clear Bv.
     
    zstep. zstep. unfold id in ESV. subst SV.
    first [ exact (KL eq_refl eq_refl eq_refl _) | idtac "LOOKT_CALL"; pgoal; fail 1 ].
  Qed.
End GzUngetcWalkLookA.
