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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_drkStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_dkitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_dikitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_sdStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_sdF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_sdcStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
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
Local Ltac hide H := let T := type of H in change (id T) in H.

Lemma zx32_fitC : forall w, 0 <= w < 2 ^ 32 -> zx32 (Z_to_bv 64 w) = Z_to_bv 64 w.
Proof. intros w Hw. unfold zx32. rewrite (unsigned_lit w) by lia. rewrite (Z.mod_small w) by lia. reflexivity. Qed.

Section Walk.
Context {rc : runConstT}.

Lemma asdA_clr_ok : asdA_clr.
Proof using .
  unfold asdA_clr.
  intros RNG F fc sp lo pv S Q m dp dl wsz nxt avl bs ss ins sld jA jB
    x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    y1 y3 y4 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y21 y24 y28 y29 y30 y31
    GEO FP ST MI RT FR ZPV SWZ SBS SSS SIN SSL SZP SZS DPR DLR WSR NXR AVR DPDL K.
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
  unfold A_SD_RA_MS, A_SD_RA_FW, asdA_cframe, asdA_fwframe in *.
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
  sh_atx ESVS SVS S (S + 80) 10. sh_atx ESVS SVS S (S + 180) 22.
  pose proof (munch_refl [(sp - 288, sp); (pv, pv + 12); (S + 152, S + 160); (S + 172, S + 176); (S + 5932, S + 5936);
                          (S + 5960, S + 5964)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  zstep. zstep. zstep. zstep. sh_new ESVS SVS S 745. sh_rd SZS 745. zstep. sx0. zstep. if_false. zstep.
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 172) 21. sh_rd SZS 21. zstep. sx0. zstep. zstep. zstep. if_false. zstep.
  zstep. zstep. sh_atx ESVS SVS S (S + 152) 19. sh_rd SZS 19. zstep. zstep. zstep. if_false. zstep. zstep.
  zstep. zstep. sh_atx ESVS SVS S (S + 5932) 741. sh_rd SZS 741. zstep. sx0. zstep. zstep. if_false. zstep.
  sh_rd SZS 10. zstep. sx0. zstep. if_false.
  zstep. rewrite (sx32_small wsz) by lia. zstep. rewrite swrap32_id by lia. zstep. zstep.
  rewrite (Z.mod_small (dl - wsz) 4294967296) by lia.
  zstep. rewrite LX.
  zstep. brF_f K11. clear K11. zstep.
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 8) 1. zstep. sh_rd SZP 1. zstep. sx0. zstep. if_false.
  zstep. zstep. replace (Z.shiftr pv 3 + 2147450880) with (SVP + 0) by (unfold id in ESVP; rewrite ESVP; lia).
  sh_rd SZP 0. zstep. zstep. if_false.
  zstep. zstep. zstep. rewrite (sx32_small avl) by lia. zstep. zstep. zstep. zstep. zstep.
  replace (SVP + 1) with (Z.shiftr (pv + 8) 3 + 2147450880) in FR
    by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]).
  replace (SVP + 0) with (Z.shiftr pv 3 + 2147450880) by (unfold id in ESVP; rewrite ESVP; lia).
  sh_back ESVS SVS S (S + 180) 22.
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
  eapply K; [exact MU | exact WM | exact MI | exact RT1 | exact ST | exact FR | exact ZPV | exact SWZ | exact SBS
            | exact SSS | exact SIN | exact SSL | exact SZP1 | exact SZS1].
Qed.

Lemma asdA_enter0c_ok : asdA_enter0c.
Proof using .
  unfold asdA_enter0c.
  intros RNG F fc sp lo pv S Q m za zf st dp dl wsz hd hs jih ss jhl
    x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    GEO FP HGEO HFP ST MI RT ZS SC SW SWZ SH SBS SSS SL SHL SZP SZS SZH ZA ZF SOK DPR DLR WSR JIR SSR K.
  pose proof GEO as GEO0. pose proof FP as FP0.
  eapply asd_head; [exact GEO0 | exact FP0 | exact ST | exact MI | exact RT | exact ZS | exact SC | exact SZP | exact SZS
                   | exact ZA | exact ZF | exact SOK | ].
  intros m0 jA t0 a7 MU WM MI0 RT0 ST0 FR ZS0 SC0 SZP0 SZS0.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  destruct HGEO as (H0 & H8 & HM & HA & HS & HP & HI & HSR).
  destruct HFP as (RH & RHS).
  pose proof (land7_mod8 S ltac:(lia) S8) as S7.
  assert (HL1 : Z.land (hd + 2 * (hs - 1)) 1 = 0).
  { change (Z.land (hd + 2 * (hs - 1)) 1) with (Z.land (hd + 2 * (hs - 1)) (Z.ones 1)).
    rewrite Z.land_ones by lia. change (2 ^ 1) with 2. clear - H8. Z.div_mod_to_equations. lia. }
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM, HM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 5968 <= 2 ^ 47) by (clear - S0 SM; lia).
  assert (HR : 0 < hd /\ hd + 2 * hs <= 2 ^ 47) by (clear - H0 HM; lia).
  assert (SW0 : rw_cells psegs m0 (S + 48) [C4 (Z_to_bv 64 0)])
    by (eapply rw_cells_transport; [exact SW | exact MU | exact WM | disj]).
  assert (SWZ0 : rw_cells psegs m0 (S + 80) [C4 (Z_to_bv 64 wsz)])
    by (eapply rw_cells_transport; [exact SWZ | exact MU | exact WM | disj]).
  assert (SH0 : rw_cells psegs m0 (S + 120) [C8 (Z_to_bv 64 hd); C4 (Z_to_bv 64 jih); C4 (Z_to_bv 64 hs)])
    by (eapply rw_cells_transport; [exact SH | exact MU | exact WM | disj]).
  assert (SBS0 : rw_cells psegs m0 (S + 152) [C8 (Z_to_bv 64 ss)])
    by (eapply rw_cells_transport; [exact SBS | exact MU | exact WM | disj]).
  assert (SSS0 : rw_cells psegs m0 (S + 172) [C4 (Z_to_bv 64 ss)])
    by (eapply rw_cells_transport; [exact SSS | exact MU | exact WM | disj]).
  assert (SL0 : rw_cells psegs m0 (S + 180) [C4 (Z_to_bv 64 0)])
    by (eapply rw_cells_transport; [exact SL | exact MU | exact WM | disj]).
  assert (SHL0 : rw_cells psegs m0 (hd + 2 * (hs - 1)) [C2 jhl])
    by (eapply rw_cells_transport; [exact SHL | exact MU | exact WM | disj]).
  assert (SZH0 : shz0 psegs m0 hd (2 * hs)).
  { eapply shz0_transport; [exact SZH | exact MU |].
    unfold shadow_of, SHB, nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    rewrite Z2Nat.id by (clear - H0 HSR; Z.div_mod_to_equations; lia).
    cbn [disjoint_from]. split; [| exact I]. clear - SPL HR HSR. Z.div_mod_to_equations. lia. }
  clear SW SWZ SH SBS SSS SL SHL ZS SC SZP SZS SZH.
  assert (MU' : munch [(sp - 288, sp); (S + 48, S + 52); (hd + 2 * (hs - 1), hd + 2 * hs)] m m0)
    by (eapply munch_weaken; [| exact MU]; unfold sub_fp; intros xx Hxx; cbn [outside] in *; clear - Hxx; intuition lia).
  clear MU. rename MU' into MU.
  unfold A_SD_RA_MS, asd_strm, asdA_cframe in *.
  unfold shz0 in SZP0, SZS0, SZH0. rewrite (nshz_al pv 112) in SZP0 by (clear - PV8 PV0; Z.div_mod_to_equations; lia).
  rewrite (nshz_al S 5968) in SZS0 by (clear - S8 S0; Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP0. change (Z.to_nat (5968 / 8)) with 746%nat in SZS0.
  unfold shadow_of in SZP0, SZS0, SZH0, RPVS, RSS, RHS, K |- *. unfold SHB in SZP0, SZS0, SZH0, RPVS, RSS, RHS, K |- *.
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  set (NH := nshz hd (2 * hs)) in *.
  assert (HNH : Z.of_nat (length (repeat (Z_to_bv 8 0) NH)) = (2 * hs + 7) / 8).
  { rewrite repeat_length. subst NH. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    rewrite Z2Nat.id by (clear - H0 HSR; Z.div_mod_to_equations; lia). clear - H0 H8 HSR. Z.div_mod_to_equations. lia. }
  assert (HNH' : Z.of_nat NH = (2 * hs + 7) / 8) by (rewrite <- HNH, repeat_length; reflexivity).
  assert (SVPB : 2147450880 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= 17594333495296)
    by (clear - PVR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SVSB : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 746 <= 17594333495296)
    by (clear - SR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SVHB : 2147450880 <= Z.shiftr hd 3 + 2147450880 /\ Z.shiftr hd 3 + 2147450880 + (2 * hs + 7) / 8 <= 17594333495296)
    by (clear - HR HSR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  set (SVH := Z.shiftr hd 3 + 2147450880) in *.
  assert (ESVH : id (SVH = Z.shiftr hd 3 + 2147450880)) by reflexivity. clearbody SVH.
  sh_atx ESVP SVP pv (pv + 56) 7.
  hide PVM. hide PVA. hide SM. hide SA. hide HM. hide HA. hide PS. hide HS. hide HP.
  zstep. brF_f K5. clear K5.
  sh_rd SZP0 7. zstep. zstep. if_false. zstep.
  zstep. brF_f KTa. clear KTa. zstep. zstep. brF_f KTb. clear KTb.
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 48) 6. sh_rd SZS0 6. zstep. sx0. zstep. if_false.
  zstep. rewrite (sx32_small 0) by lia. zstep. zstep. if_false.
  zstep. zstep. if_true.
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 180) 22. sh_rd SZS0 22. zstep. sx0. zstep. if_false.
  zstep. rewrite (sx32_small 0) by lia. zstep. if_false.
  zstep. zstep. unfold id in PVA, SA, HA. zstep. zstep. zstep. hide PVA. hide SA. hide HA.
  zstep. if_true.
  zstep. zstep. sh_atx ESVS SVS S (S + 172) 21. sh_rd SZS0 21. zstep. sx0. zstep. if_false.
  zstep. zstep. sh_atx ESVS SVS S (S + 152) 19. sh_rd SZS0 19. zstep. zstep. if_false.
  zstep. rewrite (zx32_fitC ss) by lia. zstep. zstep. brF_f K8. clear K8.
  unfold id in PVA, SA, HA. zstep. zstep. hide PVA. hide SA. hide HA.
  sh_rd SZS0 6. zstep. sx0. zstep. if_false. unfold id in PS, HS, SA, SM. zstep. hide PS. hide HS. hide SA. hide SM.
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 80) 10. sh_rd SZS0 10. zstep. sx0. zstep. if_false.
  zstep. rewrite (sx32_small wsz) by lia.
  zstep. zstep. zstep. unfold id in PVA, SA, HA. zstep. zstep. zstep. zstep. zstep. hide PVA. hide SA. hide HA.
  zstep. brF_t K9. clear K9.
  zstep. if_false.
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 120) 15. sh_rd SZS0 15. zstep. zstep. if_false.
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 132) 16. sh_rd SZS0 16. zstep. sx0. zstep. zstep. if_false.
  zstep. rewrite (sx32_small hs) by lia. zstep. zstep. zstep.
  rewrite (lsl32_mod_srl31 hs) by lia. zstep.
  zstep. brF_f KTe. clear KTe.
  zstep. zstep. zstep.
  replace (0 <? hd) with true by (symmetry; apply Z.ltb_lt; lia).
  replace (hd + 2 * (hs - 1) <? 1) with false by (symmetry; apply Z.ltb_ge; lia).
  change (Z.lxor (Z.b2z true) (Z.b2z false)) with 1.
  zstep. brF_f KTf. clear KTf.
  zstep. brF_f KTg. clear KTg.
  zstep. rewrite HL1. zstep. brF_f KTh. clear KTh.
  zstep. zstep. zstep. zstep.
  replace (Z.shiftr (hd + 2 * (hs - 1)) 3 + 2147450880) with (SVH + (2 * (hs - 1)) / 8)
    by (symmetry; unfold id in ESVH; apply (shb_offg hd); [lia | lia | exact ESVH | lia]).
  sh_rd SZH0 ((2 * (hs - 1)) / 8). zstep. sx0. zstep. if_false.
  remember (hd + 2 * (hs - 1)) as ha eqn:Eha in *. unfold id in HP, HS, HA, HM. move RH at bottom. zstep. subst ha.
  hide HP. hide HS. hide HA. hide HM.
  zstep. zstep. zstep.
  sh_back ESVS SVS S (S + 80) 10. sh_back ESVS SVS S (S + 180) 22.
  replace (SVS + 6) with (Z.shiftr (S + 48) 3 + 2147450880) in FR
    by (let E' := fresh "E'" in pose proof ESVS as E'; unfold id in E'; apply (shb_off S); [lia | lia | exact E' | lia | lia]).
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (SZP1 : shz0 psegs mm pv 112)
      by (unfold shz0; rewrite (nshz_al pv 112) by (clear - PV8 PV0; Z.div_mod_to_equations; lia);
          change (Z.to_nat (112 / 8)) with 14%nat; unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP0) end.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (SZS1 : shz0 psegs mm S 5968)
      by (unfold shz0; rewrite (nshz_al S 5968) by (clear - S8 S0; Z.div_mod_to_equations; lia);
          change (Z.to_nat (5968 / 8)) with 746%nat; unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS0) end.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (SZH1 : shz0 psegs mm hd (2 * hs))
      by (unfold shz0; fold NH; unfold shadow_of, SHB; unfold id in ESVH; rewrite <- ESVH; exact SZH0) end.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (RT1 : rt_cellsA mm)
      by (eapply A_hclearA.rt_cellsA_munch; [exact RT| exact MU| exact WM|];
          intros xx Hxx; cbn [outside]; repeat split; try exact I;
          first [lia | (unfold id in PVM, PVA, SM, SA, HM, HA, PS, HS, HP; lia)]) end.
  unfold id in PVM, PVA, SM, SA, HM, HA, PS, HS, HP.
  eapply K; [exact MU | exact WM | exact MI0 | exact RT1 | exact ST0 | exact FR | exact ZS0 | exact SC0 | exact SW0
            | exact SWZ0 | exact SH0 | exact SBS0 | exact SSS0 | exact SL0 | exact SHL0 | exact SZP1 | exact SZS1
            | exact SZH1].
Qed.

End Walk.
