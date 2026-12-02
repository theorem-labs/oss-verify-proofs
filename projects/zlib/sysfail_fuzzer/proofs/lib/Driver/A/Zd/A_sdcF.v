(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Segs6a RtCellsA Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require A_u16.                            
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hclearA.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require Import A_drkStmt A_dkitF A_dikitF A_sdStmt A_sdF A_sdcStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require LiaFastL.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA.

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
Proof.
  unfold asdA_clr.
  intros RNG F fc sp lo pv S Q m dp dl wsz nxt avl bs ss ins sld jA j40 j48 j56 j64 jB
    x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31
    GEO FP ST MI RT FR ZPV SWZ SBS SSS SIN SSL SZP SZS DPR DLR WSR NXR AVR DPDL K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  unfold A_SD_RA_MS, A_SD_RA_FW, asdA_cframe, asdA_fwframe in *.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 5968 <= 2 ^ 47) by (clear - S0 SM; lia).
   
  apply (rw_cells_split_CB psegsAS m (sp - 304) [CB 48 jA; CB 8 j40; CB 8 j48; CB 8 j56; CB 8 j64] 96 jB _
           [8%nat; 88%nat]) in FR; [| reflexivity].
  cbn [app mk_CB_cells] in FR.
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
  sh_atx ESVS SVS S (S + 48) 6. sh_atx ESVS SVS S (S + 172) 21. sh_atx ESVS SVS S (S + 152) 19.
  pose proof (munch_refl [(sp - 304, sp); (pv, pv + 12); (S + 152, S + 160); (S + 172, S + 176); (S + 5932, S + 5936);
                          (S + 5960, S + 5964)] m) as MU.
  pose proof (wmono_refl psegsAS m) as WM.
   
  zstep. zstep. zstep. sh_new ESVS SVS S 745. sh_rd SZS 745. zstep. sx0. zstep. if_false. zstep.
   
  sh_rd SZS 21. zstep. sx0. zstep. zstep. zstep. zstep. if_false. zstep.
   
  sh_rd SZS 19. zstep. zstep. if_false. zstep.
   
  zstep. zstep. sh_atx ESVS SVS S (S + 5932) 741. sh_rd SZS 741. zstep. sx0. zstep. zstep. if_false. zstep.
   
  zstep. zstep. sh_atx ESVS SVS S (S + 80) 10. sh_rd SZS 10. zstep. sx0. zstep. if_true.
   
  zstep. rewrite (sx32_small wsz) by lia. zstep. rewrite swrap_id32 by lia. zstep. zstep.
  rewrite (Z.mod_small (dl - wsz) 4294967296) by lia. zstep. zstep.
   
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 8) 1. zstep. sh_rd SZP 1. zstep. sx0. zstep. if_false.
   
  zstep. zstep. zstep. replace (Z.shiftr pv 3 + 2147450880) with (SVP + 0) by (unfold id in ESVP; rewrite ESVP; lia).
  zstep. sh_rd SZP 0. zstep. zstep. if_false.
  

  zstep. zstep. zstep. rewrite (sx32_small avl) by lia. zstep. zstep. zstep. zstep. zstep.
  replace (SVP + 0) with (Z.shiftr pv 3 + 2147450880) in FR by (unfold id in ESVP; rewrite ESVP; lia).
  replace (SVP + 1) with (Z.shiftr (pv + 8) 3 + 2147450880) in FR
    by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]).
  sh_back ESVS SVS S (S + 48) 6. sh_back ESVS SVS S (S + 152) 19.
   
  apply (rw_cells_merge psegsAS _ _ [_; _; _; _; _; _] [CB 88 _; C8 _; C8 _] _) in FR.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (SZP1 : shz0 psegsAS mm pv 112)
      by (unfold shz0; rewrite (nshz_al pv 112) by (clear - PV8 PV0; Z.div_mod_to_equations; lia);
          change (Z.to_nat (112 / 8)) with 14%nat; unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP);
    assert (SZS1 : shz0 psegsAS mm S 5968)
      by (unfold shz0; rewrite (nshz_al S 5968) by (clear - S8 S0; Z.div_mod_to_equations; lia);
          change (Z.to_nat (5968 / 8)) with 746%nat; unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS);
    assert (RT1 : rt_cellsA mm)
      by (eapply A_hclearA.rt_cellsA_munch; [exact RT| exact MU| exact WM|];
          intros xx Hxx; unfold A_hclearA.A_rt_pages in Hxx; cbn [outside]; repeat split; try exact I; lia)
  end.
  eapply K; [exact MU | exact WM | exact MI | exact RT1 | exact ST | exact FR | exact ZPV | exact SWZ | exact SBS
            | exact SSS | exact SIN | exact SSL | exact SZP1 | exact SZS1].
Qed.

Lemma asdA_enter0c_ok : asdA_enter0c.
Proof.
  unfold asdA_enter0c.
  intros RNG F fc sp lo pv S Q m za zf st dp dl wsz hd hs jih ss jhl
    x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    GEO FP HGEO HFP ST MI RT ZS SC SW SWZ SH SBS SSS SL SHL SZP SZS SZH ZA ZF SOK DPR DLR WSR JIR SSR K.
  pose proof GEO as GEO0. pose proof FP as FP0.
  eapply asd_head; [exact GEO0 | exact FP0 | exact ST | exact MI | exact RT | exact ZS | exact SC | exact SZP | exact SZS
                   | exact ZA | exact ZF | exact SOK | ].
  intros m0 jA j40 j48 j56 j64 jB j176 t0 a7 MU WM MI0 RT0 ST0 FR ZS0 SC0 SZP0 SZS0.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  destruct HGEO as (H0 & H8 & HM & HA & HS & HP & HI & HSR).
  destruct HFP as (RH & RHS).
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM, HM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 5968 <= 2 ^ 47) by (clear - S0 SM; lia).
  assert (HR : 0 < hd /\ hd + 2 * hs <= 2 ^ 47) by (clear - H0 HM; lia).
  assert (SW0 : rw_cells psegsAS m0 (S + 48) [C4 (Z_to_bv 64 0)])
    by (eapply rw_cells_transport; [exact SW | exact MU | exact WM | disj]).
  assert (SWZ0 : rw_cells psegsAS m0 (S + 80) [C4 (Z_to_bv 64 wsz)])
    by (eapply rw_cells_transport; [exact SWZ | exact MU | exact WM | disj]).
  assert (SH0 : rw_cells psegsAS m0 (S + 120) [C8 (Z_to_bv 64 hd); C4 (Z_to_bv 64 jih); C4 (Z_to_bv 64 hs)])
    by (eapply rw_cells_transport; [exact SH | exact MU | exact WM | disj]).
  assert (SBS0 : rw_cells psegsAS m0 (S + 152) [C8 (Z_to_bv 64 ss)])
    by (eapply rw_cells_transport; [exact SBS | exact MU | exact WM | disj]).
  assert (SSS0 : rw_cells psegsAS m0 (S + 172) [C4 (Z_to_bv 64 ss)])
    by (eapply rw_cells_transport; [exact SSS | exact MU | exact WM | disj]).
  assert (SL0 : rw_cells psegsAS m0 (S + 180) [C4 (Z_to_bv 64 0)])
    by (eapply rw_cells_transport; [exact SL | exact MU | exact WM | disj]).
  assert (SHL0 : rw_cells psegsAS m0 (hd + 2 * (hs - 1)) [C2 jhl])
    by (eapply rw_cells_transport; [exact SHL | exact MU | exact WM | disj]).
  assert (SZH0 : shz0 psegsAS m0 hd (2 * hs)).
  { eapply shz0_transport; [exact SZH | exact MU |].
    unfold shadow_of, SHB, nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    rewrite Z2Nat.id by (clear - H0 HSR; Z.div_mod_to_equations; lia).
    cbn [disjoint_from]. split; [| exact I]. clear - SPL HR HSR. Z.div_mod_to_equations. lia. }
  clear SW SWZ SH SBS SSS SL SHL ZS SC SZP SZS SZH.
  assert (MU' : munch [(sp - 304, sp); (S + 48, S + 52); (hd + 2 * (hs - 1), hd + 2 * hs)] m m0)
    by (eapply munch_weaken; [| exact MU]; unfold sub_fp; intros xx Hxx; cbn [outside] in *; clear - Hxx; intuition lia).
  clear MU. rename MU' into MU.
  unfold A_SD_RA_MS, asd_strm, asdA_frame, asdA_cframe in *.
   
  apply (rw_cells_split_CB psegsAS m0 (sp - 304) [CB 48 jA; CB 8 j40; CB 8 j48; CB 8 j56; CB 8 j64] 112 jB _
           [96%nat; 8%nat; 8%nat]) in FR; [| reflexivity].
  cbn [app mk_CB_cells] in FR.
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
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 48) 6. sh_rd SZS0 6. zstep. sx0. zstep. if_false.
  zstep. rewrite (sx32_small 0) by lia. zstep. zstep. if_false.
   
  zstep. zstep. zstep. zstep. unfold id in PVA, SA, HA. zstep. hide PVA. hide SA. hide HA. zstep. if_true.
   
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 180) 22. sh_rd SZS0 22. zstep. sx0. zstep. if_false.
  zstep. rewrite (sx32_small 0) by lia. zstep. if_false.
   
  zstep. if_true.
   
  zstep. zstep. zstep. zstep. sh_atx ESVS SVS S (S + 172) 21. sh_rd SZS0 21. zstep. sx0. zstep. if_false.
   
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 152) 19. sh_rd SZS0 19. zstep. zstep. if_false.
   
  zstep. rewrite (zx32_fitC ss) by lia. zstep. zstep. brF_f K6. clear K6.
   
  sh_rd SZS0 6. zstep. sx0. zstep. if_false. unfold id in PS, HS, SA, SM. zstep. hide PS. hide HS. hide SA. hide SM.
   
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 80) 10. sh_rd SZS0 10. zstep. sx0. zstep. if_false.
  zstep. rewrite (sx32_small wsz) by lia. zstep. brF_t K7. clear K7.
  

  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 120) 15. sh_rd SZS0 15. zstep. zstep. if_false.
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 132) 16. sh_rd SZS0 16. zstep. sx0. zstep. zstep. if_false.
   
  unfold id in PVA, SA, HA. zstep. zstep. hide PVA. hide SA. hide HA.
  zstep. rewrite (sx32_small hs) by lia. zstep. zstep. zstep.
  rewrite (lsl32_mod_srl31 hs) by lia.
   
  zstep. zstep. zstep.
  replace (Z.shiftr (hd + 2 * (hs - 1)) 3 + 2147450880) with (SVH + (2 * (hs - 1)) / 8)
    by (symmetry; unfold id in ESVH; apply (shb_offg hd); [lia | lia | exact ESVH | lia]).
  sh_rd SZH0 ((2 * (hs - 1)) / 8). zstep. sx0. zstep. if_false.
   
  zstep. remember (hd + 2 * (hs - 1)) as ha eqn:Eha in *. unfold id in HP, HS, HA, HM. zstep. subst ha.
  hide HP. hide HS. hide HA. hide HM.
  zstep. rewrite (m32_dbl hs) by lia. zstep. zstep.
  sh_back ESVP SVP pv (pv + 56) 7. sh_back ESVS SVS S (S + 48) 6.
  sh_back ESVS SVS S (S + 172) 21. sh_back ESVS SVS S (S + 152) 19.
  

  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (SZP1 : shz0 psegsAS mm pv 112)
      by (unfold shz0; rewrite (nshz_al pv 112) by (clear - PV8 PV0; Z.div_mod_to_equations; lia);
          change (Z.to_nat (112 / 8)) with 14%nat; unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP0);
    assert (SZS1 : shz0 psegsAS mm S 5968)
      by (unfold shz0; rewrite (nshz_al S 5968) by (clear - S8 S0; Z.div_mod_to_equations; lia);
          change (Z.to_nat (5968 / 8)) with 746%nat; unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS0);
    assert (SZH1 : shz0 psegsAS mm hd (2 * hs))
      by (unfold shz0; fold NH; unfold shadow_of, SHB; unfold id in ESVH; rewrite <- ESVH; exact SZH0);
    assert (RT1 : rt_cellsA mm)
      by (eapply A_hclearA.rt_cellsA_munch; [exact RT| exact MU| exact WM|];
          intros xx Hxx; unfold A_hclearA.A_rt_pages in Hxx; cbn [outside]; repeat split; try exact I;
          first [lia | (unfold id in PVM, PVA, SM, SA, HM, HA, PS, HS, HP; lia)])
  end.
  unfold id in PVM, PVA, SM, SA, HM, HA, PS, HS, HP.
  eapply K; [exact MU | exact WM | exact MI0 | exact RT1 | exact ST0 | exact FR | exact ZS0 | exact SC0 | exact SW0
            | exact SWZ0 | exact SH0 | exact SBS0 | exact SSS0 | exact SL0 | exact SHL0 | exact SZP1 | exact SZS1
            | exact SZH1].
Qed.

End Walk.
