(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Segs6a RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require A_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hclearA A_flag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require Import A_drkStmt A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdPrimeA1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA.
Definition A_DPA : Z := AddrAS.f_deflateParams.
Definition apaA_frame (sp : Z) (m : mem) (j : list byte) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 : word) : Prop :=
  rw_cells psegsAS m (sp - 96) [CB 8 j; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].
Definition apaA_geo (sp lo pv S : Z) : Prop :=
  lo + 96 <= sp /\ sp mod 16 = 0 /\ sp <= 2 ^ 47 /\ HIGHMEM_LO <= sp - 96
  /\ 0 < pv /\ pv mod 8 = 0 /\ amem_rng pv 112 /\ (pv + 112 <= lo \/ sp <= pv)
  /\ 0 < S /\ S mod 8 = 0 /\ amem_rng S 5968 /\ (S + 5968 <= lo \/ sp <= S)
  /\ (pv + 112 <= S \/ S + 5968 <= pv) /\ AddrAS.img_hi <= S /\ AddrAS.img_hi <= pv /\ AddrAS.img_hi <= lo.
Definition apaA_fp (RNG : footprint) (sp pv S : Z) : Prop :=
  rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) /\ rng RNG (sp - 96) 96 /\ rng RNG pv 112 /\ rng RNG (shadow_of pv) 14
  /\ rng RNG S 5968 /\ rng RNG (shadow_of S) 746.
Definition lvlA (level : Z) : Z := if level =? -1 then 6 else level.
Lemma ltu_cA : forall c x, 0 <= c < 2 ^ 31 -> -2 ^ 63 <= x < 2 ^ 63 ->
  bv_ltu (Z_to_bv 64 c) (Z_to_bv 64 x) = true <-> (x < 0 \/ c < x).
Proof.
  intros c x Hc H. unfold bv_ltu. rewrite !unsigned_lit_wrap, Z.ltb_lt.
  rewrite (Z.mod_small c) by lia. Z.div_mod_to_equations. lia.
Qed.
Lemma eqb_lit_neqA : forall x y, -2 ^ 63 <= x < 2 ^ 63 -> -2 ^ 63 <= y < 2 ^ 63 -> x <> y ->
  bv_eqb (Z_to_bv 64 x) (Z_to_bv 64 y) = false.
Proof. intros x y Hx Hy N. unfold bv_eqb. rewrite !unsigned_lit_wrap. apply Z.eqb_neq. Z.div_mod_to_equations. lia. Qed.
Local Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_rd H k := A_u16.shz_rd H k.
Local Ltac hide H := let T := type of H in change (id T) in H.
Local Ltac unhide H := unfold id in H.
Section Walk.
Context {rc : runConstT}.
Lemma apa_epiA : forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo : Z) (Q : machine_state -> Prop) (m : mem)
    (j : list byte) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 : word)
    (y1 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31
       : word),
  lo + 96 <= sp -> sp mod 16 = 0 -> sp <= 2 ^ 47 -> HIGHMEM_LO <= sp - 96 ->
  rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG (sp - 96) 96 ->
  stk psegsAS m lo (sp - 96) -> mem_inv psegsAS m -> apaA_frame sp m j x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 ->
  (forall (m' : mem),
     munch [(sp - 96, sp)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> stk psegsAS m' lo sp ->
     Q (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 y5 y6 y7 x8 x9 y10 y11 y12 y13 y14 y15 y16 y17
               x18 x19 x20 x21 x22 x23 x24 x25 y26 y27 y28 y29 y30 y31) F (ret_pc x1) fc None m' (seg_rom psegsAS))) ->
  evtF psegsAS RNG Q
    (MS (mkR y1 (Z_to_bv 64 (sp - 96)) y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17
             y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 (AddrAS.f_deflateParams + 0xb4)) fc None m (seg_rom psegsAS)).
Proof.
  intros RNG F fc sp lo Q m j x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25
    y1 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31
    LO SP16 SPH SPL RIMG RSTK ST MI FR K.
  unfold apaA_frame in FR. unfold HIGHMEM_LO in SPL.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  pose proof (munch_refl [(sp - 96, sp)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  do 12 zstep. release_frame FR ST sp.
  zstep.
  apply evtF_done.
  match goal with |- context [Z_to_bv 64 (?a + 96)] => replace (a + 96) with sp by lia end.
  eapply K; eassumption.
Qed.
Lemma apa_headA : forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop)
    (m : mem) (za zf st level strategy : Z)
    (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  apaA_geo sp lo pv S -> apaA_fp RNG sp pv S -> stk psegsAS m lo sp -> mem_inv psegsAS m -> rt_cellsA m ->
  rw_cells psegsAS m (pv + 56) [C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 za); C8 (Z_to_bv 64 zf)] ->
  rw_cells psegsAS m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 st)] ->
  shz0 psegsAS m pv 112 -> shz0 psegsAS m S 5968 ->
  0 < za < 2 ^ 64 -> 0 < zf < 2 ^ 64 -> drk_status_ok st -> -2 ^ 31 <= level < 2 ^ 31 -> -2 ^ 31 <= strategy < 2 ^ 31 ->
  (forall (m' : mem) (y5 y11 y15 y16 y17 : word),
     munch [(sp - 96, sp)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> rt_cellsA m' -> stk psegsAS m' lo sp ->
     (strategy < 0 \/ 4 < strategy \/ lvlA level < 0 \/ 9 < lvlA level) ->
     Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 y5 x6 x7 x8 x9 (Z_to_bv 64 (-2)) y11 (Z_to_bv 64 strategy) x13
               (Z_to_bv 64 (pv + 56)) y15 y16 y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (ret_pc x1) fc None m' (seg_rom psegsAS))) ->
  (forall (m' : mem) (j : list byte) (y5 y17 : word),
     munch [(sp - 96, sp)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> rt_cellsA m' -> stk psegsAS m' lo (sp - 96) ->
     apaA_frame sp m' j x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 ->
     0 <= strategy <= 4 -> 0 <= lvlA level <= 9 ->
     evtF psegsAS RNG Q
       (MS (mkR x1 (Z_to_bv 64 (sp - 96)) x3 x4 y5 x6 x7 x8 x9 (Z_to_bv 64 (-2)) (Z_to_bv 64 (lvlA level))
                (Z_to_bv 64 strategy) x13 (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 9) (Z_to_bv 64 (shadow_of (pv + 56))) y17
                x18 (Z_to_bv 64 pv) (Z_to_bv 64 2147450880) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 (AddrAS.f_deflateParams + 0x144)) fc None m' (seg_rom psegsAS))) ->
  evtF psegsAS RNG Q
    (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 level) (Z_to_bv 64 strategy)
             x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 A_DPA) fc None m (seg_rom psegsAS)).
Proof.
  intros RNG F fc sp lo pv S Q m za zf st level strategy x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21
    x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 GEO FP ST MI RT ZS SC SZP SZS ZA ZF SOK LR SR' KX KL.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & PI & LI).
  hide PVA. hide SA. hide PS.
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Segs6a.s6a_segs with psegsAS in GOT, SHV.
  unfold A_DPA in *.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  hide PVM. hide SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  unfold shz0 in SZP, SZS. rewrite (nshz_al pv 112) in SZP by (clear - PV0 PV8; Z.div_mod_to_equations; lia).
  rewrite (nshz_al S 5968) in SZS by (clear - S0 S8; Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (5968 / 8)) with 746%nat in SZS.
  unfold shadow_of in SZP, SZS, RPVS, RSS. unfold SHB in SZP, SZS, RPVS, RSS, SHV.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (unhide PVM; clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 5968 <= 2 ^ 47) by (unhide SM; clear - S0 SM; lia).
  assert (SPS : 2147450880 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= 17592186044416 + 2147450880)
    by (clear - PVR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SSS : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 746 <= 17592186044416 + 2147450880)
    by (clear - SR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  assert (STR : -2 ^ 31 <= st < 2 ^ 31) by (unfold drk_status_ok in SOK; cbn [In] in SOK; clear - SOK; lia).
  pose proof (munch_refl [(sp - 96, sp)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  zstep. carve_frame 96%nat ST. unhide PVA. unhide SA.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  hide PVA. hide SA.
  zstep. zstep. zstep. brF_f K0. clear K0.
  do 6 zstep. sh_atx ESVP SVP pv (pv + 64) 8. sh_rd SZP 8.
  zstep. zstep. if_false. zstep. zstep. brF_f K1. clear K1.
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 72) 9. sh_rd SZP 9.
  zstep. zstep. if_false. zstep. zstep. brF_f K2. clear K2.
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 56) 7. sh_rd SZP 7.
  zstep. zstep. if_false. zstep. zstep. brF_f K3. clear K3.
  zstep. zstep. replace (Z.shiftr S 3 + 2147450880) with (SVS + 0) by (unfold id in ESVS; rewrite ESVS; lia).
  sh_rd SZS 0. zstep. zstep. if_false. zstep. zstep. brF_t K4. clear K4.
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 8) 1. sh_rd SZS 1. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false. zstep. rewrite (sx32_small st) by lia.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M0 _) =>
    assert (TAIL : forall t0' a7' : word,
      evtF psegsAS RNG Q
        (MS (mkR x1 (Z_to_bv 64 (sp + -96)) x3 x4 t0' x6 x7 x8 x9 (Z_to_bv 64 (-2)) (Z_to_bv 64 level)
                 (Z_to_bv 64 strategy) x13 (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 st) (Z_to_bv 64 (SVP + 7)) a7'
                 x18 (Z_to_bv 64 pv) (Z_to_bv 64 2147450880) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (Z_to_bv 64 (AddrAS.f_deflateParams + 0x120)) fc None M0 (seg_rom psegsAS)))
  end.
  { intros t0' a7'.
    sh_rd SZP 7. zstep. zstep. if_false. zstep. zstep.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M1 _) =>
      assert (TAIL2 :
        evtF psegsAS RNG Q
          (MS (mkR x1 (Z_to_bv 64 (sp + -96)) x3 x4 t0' x6 x7 x8 x9 (Z_to_bv 64 (-2)) (Z_to_bv 64 (lvlA level))
                   (Z_to_bv 64 strategy) x13 (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 (-1)) (Z_to_bv 64 (SVP + 7)) a7'
                   x18 (Z_to_bv 64 pv) (Z_to_bv 64 2147450880) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (Z_to_bv 64 (AddrAS.f_deflateParams + 0x134)) fc None M1 (seg_rom psegsAS)))
    end.
    { assert (LVR : -2 ^ 31 <= lvlA level < 2 ^ 31) by (unfold lvlA; destruct (level =? -1); lia).
      zstep. zstep.
      pose proof (ltu_cA 4 strategy ltac:(lia) ltac:(lia)) as LT4.
      destruct (bv_ltu (Z_to_bv 64 4) (Z_to_bv 64 strategy)) eqn:K6.
      -
        pose proof (proj1 LT4 eq_refl) as BB. clear K6 LT4.
        do 12 zstep. release_frame FR ST sp. zstep. apply evtF_done.
        try (match goal with |- context [Z_to_bv 64 (?a + 96)] => replace (a + 96) with sp by lia end).
        eapply KX; try eassumption; [eapply A_dkitF.rt_cellsA_hi; [exact RT | eassumption | eassumption | lia] | lia].
      - assert (BS : 0 <= strategy <= 4).
        { destruct (Z_lt_le_dec strategy 0) as [BN|BN0]; [discriminate (proj2 LT4 (or_introl BN))|].
          destruct (Z_lt_le_dec 4 strategy) as [BH|BH]; [discriminate (proj2 LT4 (or_intror BH))|]. lia. }
        clear K6 LT4.
        zstep. zstep.
        pose proof (ltu_cA 9 (lvlA level) ltac:(lia) ltac:(lia)) as LT9.
        destruct (bv_ltu (Z_to_bv 64 9) (Z_to_bv 64 (lvlA level))) eqn:K7.
        + pose proof (proj1 LT9 eq_refl) as BL. clear K7 LT9.
          do 12 zstep. release_frame FR ST sp. zstep. apply evtF_done.
          try (match goal with |- context [Z_to_bv 64 (?a + 96)] => replace (a + 96) with sp by lia end).
          eapply KX; try eassumption; [eapply A_dkitF.rt_cellsA_hi; [exact RT | eassumption | eassumption | lia] | lia].
        + assert (BL : 0 <= lvlA level <= 9).
          { destruct (Z_lt_le_dec (lvlA level) 0) as [BN|BN0]; [discriminate (proj2 LT9 (or_introl BN))|].
            destruct (Z_lt_le_dec 9 (lvlA level)) as [BH|BH]; [discriminate (proj2 LT9 (or_intror BH))|]. lia. }
          clear K7 LT9.
          replace (SVP + 7) with (shadow_of (pv + 56))
            by (unfold shadow_of, SHB; unfold id in ESVP; rewrite ESVP; rewrite !Z.shiftr_div_pow2 by lia;
                change (2 ^ 3) with 8; clear - PV8 PV0; Z.div_mod_to_equations; lia).
          replace (sp + -96) with (sp - 96) in * by lia.
          eapply KL; try eassumption;
            first [ (eapply A_dkitF.rt_cellsA_hi; [exact RT | eassumption | eassumption | lia]) | lia ]. }
    destruct (Z.eq_dec level (-1)) as [EL|EL].
    - subst level. brF_f K5. clear K5. zstep. exact TAIL2.
    - rewrite (eqb_lit_neqA level (-1)) by lia. cbn [negb].
      replace (lvlA level) with level in TAIL2 by (unfold lvlA; rewrite (proj2 (Z.eqb_neq level (-1)) EL); reflexivity).
      exact TAIL2. }
  unfold drk_status_ok in SOK. cbn [In] in SOK.
  destruct SOK as [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]; subst st.
  -
    zstep. zstep. zstep. brF_t K5. clear K5. zstep. zstep. brF_f K6. clear K6. zstep. zstep. brF_f K7. clear K7.
    zstep. apply TAIL.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  -
    zstep. zstep. zstep. brF_t K5. clear K5. zstep. zstep. brF_t K6. clear K6. apply TAIL.
Qed.
End Walk.
