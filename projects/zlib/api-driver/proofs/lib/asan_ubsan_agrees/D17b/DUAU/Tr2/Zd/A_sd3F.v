From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require A_u16.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hclearA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_drkStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_dkitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_dikitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_sdStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.

Local Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_new E X B k := match goal with |- context [Z.shiftr ?a 3 + 2147450880] => sh_atx E X B a k end.
Local Ltac sh_back E X B a k :=
  replace (X + k) with (Z.shiftr a 3 + 2147450880)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_rd H k := A_u16.shz_rd H k.
Local Ltac sx0 := replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
Local Ltac disj := cbn [disjoint_from cells_size csize Nat.add length]; rewrite ?repeat_length; repeat split; try exact I; lia.

Section Walk.
Context {rc : runConstT}.

Lemma asdA_adl_ok : asdA_adl.
Proof using .
  unfold asdA_adl.
  intros RNG F fc sp lo pv S Q m dp dl ad wsz nxt avl adl0 jA
    x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    y1 y3 y4 y5 y6 y7 y9 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31
    GEO FP ST MI RT FR ZPV ZAD SW SWZ SZP SZS DPR DLR ADR WSR NXR AVR DPDL K.
  assert (LX : Z.lxor dp 18446744073709551615 = 18446744073709551615 - dp).
  { clear - DPR.
    assert (E : 18446744073709551615 - dp = Z.lnot dp mod 2 ^ 64).
    { unfold Z.lnot. change (2 ^ 64) with 18446744073709551616. Z.div_mod_to_equations. lia. }
    rewrite E. rewrite <- (Z.mod_small dp (2 ^ 64)) at 1 by lia.
    change 18446744073709551615 with (Z.ones 64).
    apply Z.bits_inj'. intros k Hk. rewrite Z.lxor_spec.
    destruct (Z_lt_le_dec k 64) as [LK|GK].
    - rewrite !Z.mod_pow2_bits_low by lia. rewrite Z.ones_spec_low by lia. rewrite Z.lnot_spec by lia.
      destruct (Z.testbit dp k); reflexivity.
    - rewrite !Z.mod_pow2_bits_high by lia. rewrite Z.ones_spec_high by lia. reflexivity. }
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  unfold A_SD_RA_ADL, A_SD_RA_FW, asdA_frame, asdA_fwframe in *.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 5968 <= 2 ^ 47) by (clear - S0 SM; lia).
  unfold shz0 in SZP, SZS. rewrite (nshz_al pv 112) in SZP by (clear - PV8 PV0; Z.div_mod_to_equations; lia).
  rewrite (nshz_al S 5968) in SZS by (clear - S8 S0; Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (5968 / 8)) with 746%nat in SZS.
  unfold shadow_of in SZP, SZS, RPVS, RSS, K |- *. unfold SHB in SZP, SZS, RPVS, RSS, K |- *.
  assert (SPB : 2147450880 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= 17594333495296)
    by (clear - PVR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SSB : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 746 <= 17594333495296)
    by (clear - SR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  sh_atx ESVP SVP pv (pv + 96) 12. sh_atx ESVS SVS S (S + 48) 6.
  pose proof (munch_refl [(sp - 288, sp); (pv, pv + 12); (pv + 96, pv + 104); (S + 48, S + 52)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  sh_rd SZP 12. zstep. zstep. if_false. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  zstep. zstep. sh_rd SZS 6. zstep. sx0. zstep. if_false. zstep.
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 80) 10. sh_rd SZS 10. zstep. sx0. zstep. if_false.
  zstep. rewrite (sx32_small wsz) by lia.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M1 _) =>
    assert (TAILW : forall (d1 d2 : Z) (a2' a4' : word), d1 = asd_dp dp dl wsz -> d2 = asd_dl dl wsz ->
      evtF psegs RNG Q
        (MS (mkR y1 (Z_to_bv 64 (sp - 288)) y3 y4 (Z_to_bv 64 (SVS + 6)) (Z_to_bv 64 S) y7 (Z_to_bv 64 (SVS + 10)) y9
                 (Z_to_bv 64 pv) (Z_to_bv 64 d1) a2' (Z_to_bv 64 d2) a4' y15 y16 (Z_to_bv 64 (S + 48))
                 (Z_to_bv 64 (S + 172)) (Z_to_bv 64 (S + 80)) (Z_to_bv 64 dl) (Z_to_bv 64 (S + 48))
                 (Z_to_bv 64 2147450880) (Z_to_bv 64 1) (Z_to_bv 64 (SVS + 6)) (Z_to_bv 64 (S + 180))
                 (Z_to_bv 64 (Z.shiftr (S + 180) 3 + 2147450880)) (Z_to_bv 64 (S + 152)) y28 y29 y30 y31)
            F (Z_to_bv 64 (AddrAU.f_deflateSetDictionary + 0x3f0)) fc None M1 (seg_rom psegs)))
  end.
  { intros d1 d2 a2' a4' E1 E2.
    assert (D1R : 0 < d1 < 2 ^ 64) by (subst d1; unfold asd_dp; destruct (Z.leb_spec wsz dl); lia).
    assert (D2R : 0 <= d2 < 2 ^ 31) by (subst d2; unfold asd_dl; destruct (Z.leb_spec wsz dl); lia).
    zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 8) 1. zstep. sh_rd SZP 1. zstep. sx0. zstep. if_false.
    zstep. zstep. replace (Z.shiftr pv 3 + 2147450880) with (SVP + 0) by (unfold id in ESVP; rewrite ESVP; lia).
    sh_rd SZP 0. zstep. zstep. if_false.
    zstep. zstep. zstep. rewrite (sx32_small avl) by lia. zstep. zstep. zstep. zstep. zstep.
    replace (SVP + 1) with (Z.shiftr (pv + 8) 3 + 2147450880) in FR
      by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]).
    replace (SVS + 6) with (Z.shiftr (S + 48) 3 + 2147450880) in FR
      by (let E' := fresh "E'" in pose proof ESVS as E'; unfold id in E'; apply (shb_off S); [lia | lia | exact E' | lia | lia]).
    replace (SVP + 0) with (Z.shiftr pv 3 + 2147450880) by (unfold id in ESVP; rewrite ESVP; lia).
    sh_back ESVS SVS S (S + 48) 6.
    subst d1 d2.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      assert (SZP1 : shz0 psegs mm pv 112)
        by (unfold shz0; rewrite (nshz_al pv 112) by (clear - PV8 PV0; Z.div_mod_to_equations; lia);
            change (Z.to_nat (112 / 8)) with 14%nat; unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP);
      assert (SZS1 : shz0 psegs mm S 5968)
        by (unfold shz0; rewrite (nshz_al S 5968) by (clear - S8 S0; Z.div_mod_to_equations; lia);
            change (Z.to_nat (5968 / 8)) with 746%nat; unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS);
      assert (RT1 : rt_cellsA mm)
        by (eapply A_hclearA.rt_cellsA_munch; [exact RT| exact MU| exact WM|];
            intros xx Hxx; cbn [outside]; repeat split; try exact I; lia)
    end.
    eapply K; [exact MU | exact WM | exact MI | exact RT1 | exact ST | exact FR | exact ZPV | exact ZAD | exact SW
              | exact SWZ | exact SZP1 | exact SZS1]. }
  destruct (Z_lt_le_dec dl wsz) as [LT|GE].
  -
    brF_f K9. clear K9. zstep. zstep.
    eapply TAILW; unfold asd_dp, asd_dl; destruct (Z.leb_spec wsz dl); lia.
  -
    brF_t K9. clear K9.
    zstep. if_true.
    sh_rd SZS 10. zstep. sx0. zstep. if_false.
    zstep. rewrite (sx32_small wsz) by lia. zstep. rewrite swrap32_id by lia. zstep. zstep.
    rewrite (Z.mod_small (dl - wsz) 4294967296) by lia.
    zstep. rewrite LX.
    zstep. brF_f K11. clear K11. zstep.
    eapply TAILW; unfold asd_dp, asd_dl; destruct (Z.leb_spec wsz dl); lia.
Qed.

End Walk.
