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

Local Lemma shr3_offS : forall x k r, x mod 8 = 0 -> 0 <= x -> 0 <= k -> 0 <= r < 8 ->
  Z.shiftr (x + (8 * k + r)) 3 = Z.shiftr x 3 + k.
Proof.
  intros x k r Hm Hx Hk Hr. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

Local Lemma zeros_nthS : forall (n : nat) i, (i < n)%nat -> nth_error (repeat (Z_to_bv 8 0) n) i = Some (Z_to_bv 8 0).
Proof. intros n i H. apply nth_error_repeat. exact H. Qed.

Local Ltac vshS x c SV ESV :=
  let k := eval vm_compute in (c / 8) in
  let r := eval vm_compute in (c mod 8) in
  replace (Z.shiftr (x + c) 3) with (Z.shiftr x 3 + k) by (rewrite <- (shr3_offS x k r) by lia; reflexivity);
  replace (Z.shiftr x 3 + k + SHB) with (SV + k) by (unfold id in ESV; lia).

Local Ltac shz_rdS H k :=
  lazymatch type of H with u8ro ?segs ?m ?B (repeat (Z_to_bv 8 0) ?n) =>
    let RD := fresh "RD" in
    pose proof (u8ro_read segs m B (repeat (Z_to_bv 8 0) n) k (Z_to_bv 8 0) (wa (B + k)) H
                  (zeros_nthS n (Z.to_nat k) ltac:(lia)) ltac:(lia) eq_refl) as RD
  end.

Local Ltac pgoal := match goal with |- ?G => idtac G end.

Section GzUngetcWalkSeekA.
  Context {rc : runConstT}.

  Lemma gzua_seekt : forall (Q : machine_state -> Prop) (RNG : footprint) (p sk : Z) (m : mem)
      (ra sp gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32),
    0 < p -> 0 <= sk < 2 ^ 64 ->
    mem_inv psegsAS m ->
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAS m (p + 112) [C8 (wz sk)] ->
    (sk = 0 ->
       evtF psegsAS RNG Q
         (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz p) (wz sk) a1 a2 a3 a4 a5 a6 a7 (wz SHB) s3 (wz (p + 112)) s5 s6 s7 s8
                  (wz (Z.shiftr p 3 + SHB + 14)) s10 s11 t3 t4 t5 t6)
             F (wz GZUA_NOSEEK) fc None m (seg_rom psegsAS))) ->
    (sk <> 0 ->
       evtF psegsAS RNG Q
         (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz p) (wz sk) a1 a2 a3 a4 a5 a6 a7 (wz SHB) s3 (wz (p + 112)) s5 s6 s7 s8
                  (wz (Z.shiftr p 3 + SHB + 14)) s10 s11 t3 t4 t5 t6)
             F (wz GZUA_SKIP_SETUP) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz p) a0 a1 a2 a3 a4 a5 a6 a7 (wz SHB) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz GZUA_SEEKT) fc None m (seg_rom psegsAS)).
  Proof.
    intros Q RNG p sk m ra sp gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
           P0 SKR MI RIMG (AL & SZ & RV) (FPB & FPS) CS K0 K1.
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
    unfold GZUA_SEEKT, GZUA_NOSEEK, GZUA_SKIP_SETUP in *.
     
    zstep. zstep. zstep. vshS p 112 SV ESV. shz_rdS SZ 14.
    zstep. zstep. if_false.
    zstep. zstep.
    destruct (Z.eq_dec sk 0) as [SK0|SKN].
    - subst sk. brF_t B. try clear B. unfold id in ESV. subst SV.
      first [ exact (K0 eq_refl) | idtac "SEEKT_NOSEEK"; pgoal; fail 1 ].
    - brF_f B. try clear B. unfold id in ESV. subst SV.
      first [ exact (K1 SKN) | idtac "SEEKT_SETUP"; pgoal; fail 1 ].
  Qed.

  Lemma gzua_noseek : forall (Q : machine_state -> Prop) (RNG : footprint) (c : Z) (m : mem)
      (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32),
    - 2 ^ 31 <= c < 2 ^ 31 ->
    (0 <= c ->
       evtF psegsAS RNG Q
         (MS (mkR ra sp gp tp t0 t1 t2 (wz c) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 (wz c))
             F (wz GZUA_MAIN) fc None m (seg_rom psegsAS))) ->
    (c < 0 ->
       evtF psegsAS RNG Q
         (MS (mkR ra sp gp tp t0 t1 t2 (wz c) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 (wz c))
             F (wz GZUA_FAIL) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 (wz c) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz GZUA_NOSEEK) fc None m (seg_rom psegsAS)).
  Proof.
    intros Q RNG c m ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
           CR KM KF.
    unfold GZUA_NOSEEK, GZUA_MAIN, GZUA_FAIL in *.
     
    zstep. zstep.
    destruct (Z.ltb_spec c 0) as [NEG|POS].
    - brF_f_by B ltac:(first [ lia | (Z.div_mod_to_equations; lia)
                             | (change 18446744073709551615 with (Z.ones 64) in B; rewrite Z.land_ones in B by lia;
                                change (2 ^ 64) with 18446744073709551616 in B; Z.div_mod_to_equations; lia)
                             | (match type of B with ?T => idtac "NOSEEK_BF" T end; fail 1) ]).
      try clear B. zstep.
      first [ exact (KF NEG) | idtac "NOSEEK_FAIL"; pgoal; fail 1 ].
    - brF_t_by B ltac:(first [ lia | (Z.div_mod_to_equations; lia)
                             | (change 18446744073709551615 with (Z.ones 64) in B; rewrite Z.land_ones in B by lia;
                                change (2 ^ 64) with 18446744073709551616 in B; Z.div_mod_to_equations; lia)
                             | (match type of B with ?T => idtac "NOSEEK_BT" T end; fail 1) ]).
      try clear B.
      first [ exact (KM POS) | idtac "NOSEEK_MAIN"; pgoal; fail 1 ].
  Qed.
End GzUngetcWalkSeekA.
