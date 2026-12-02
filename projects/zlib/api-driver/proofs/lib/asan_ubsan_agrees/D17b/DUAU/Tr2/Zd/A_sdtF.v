From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require A_u16.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hclearA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_dkitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_sdStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_sdtStmt.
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
Local Ltac sh_rd H k := A_u16.shz_rd H k.
Local Ltac sx0 := replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).

Section Walk.
Context {rc : runConstT}.

Lemma asdA_tail_ok : asdA_tail.
Proof using .
  unfold asdA_tail.
  intros RNG F fc sp lo pv S Q m nxt avl wr la ss bs x160 x168 x176 x184 ins w0 cn ca jA jC
    x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    y3 y4 y5 y6 y7 y8 y9 y11 y12 y13 y14 y16 y17 y19 y20 y21 y23 y24 y25 y26 y27 y28 y29 y31
    GEO FP ST MI RT FR ZPV SW SBS SMS SIN SZP SZS NXR AVR WRR LAR SSR SLR K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  unfold asdA_tframe in *.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 5968 <= 2 ^ 47) by (clear - S0 SM; lia).
  unfold shz0 in SZP, SZS. rewrite (nshz_al pv 112) in SZP by (clear - PV8 PV0; Z.div_mod_to_equations; lia).
  rewrite (nshz_al S 5968) in SZS by (clear - S8 S0; Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (5968 / 8)) with 746%nat in SZS.
  unfold shadow_of in SZP, SZS, RPVS, RSS |- *. unfold SHB in SZP, SZS, RPVS, RSS |- *.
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
  sh_atx ESVS SVS S (S + 180) 22.
  pose proof (munch_refl [(pv, pv + 12); (S + 48, S + 52); (S + 152, S + 164); (S + 168, S + 188); (S + 5932, S + 5936)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  zstep. zstep. sh_atx ESVS SVS S (S + 172) 21. sh_rd SZS 21. zstep. sx0. zstep. if_false.
  zstep. rewrite (sx32_small ss) by lia.
  zstep. zstep. zstep. zstep. zstep. sh_atx ESVS SVS S (S + 152) 19. sh_rd SZS 19. zstep.
  do 6 zstep. zstep. if_false.
  zstep. zstep. rewrite (Z.mod_small (ss + la) 4294967296) by lia. zstep.
  zstep. zstep. sh_atx ESVS SVS S (S + 5932) 741. sh_rd SZS 741. zstep. sx0. zstep. if_false. zstep.
  sh_rd SZS 22. zstep. sx0. zstep. if_false. zstep.
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 184) 23. sh_rd SZS 23. zstep. sx0. zstep. if_false. zstep. zstep. zstep.
  zstep. zstep. sh_atx ESVS SVS S (S + 160) 20. sh_rd SZS 20. zstep. sx0. zstep. if_false. zstep.
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 168) 21. sh_rd SZS 21. zstep. sx0. zstep. if_false. zstep.
  unfold shadow_of, SHB.
  replace (Z.shiftr pv 3 + 2147450880) with (SVP + 0) by (unfold id in ESVP; rewrite ESVP; lia).
  sh_rd SZP 0. zstep. zstep. if_false. zstep. zstep.
  zstep. unfold shadow_of, SHB. sh_atx ESVP SVP pv (pv + 8) 1. sh_rd SZP 1. zstep. sx0. zstep. if_false. zstep. zstep.
  sh_atx ESVS SVS S (S + 48) 6. sh_rd SZS 6. zstep. sx0. zstep. if_false. zstep. zstep. zstep.
  zstep. do 14 zstep. release_frame FR ST sp. zstep. apply evtF_done.
  try (match goal with |- context [Z_to_bv 64 (?a + 288)] => replace (a + 288) with sp by lia end).
  replace (SVS + 22) with (shadow_of (S + 180))
    by (unfold shadow_of, SHB; unfold id in ESVS; apply (shb_off S); [lia | lia | exact ESVS | lia | lia]).
  lazymatch goal with |- Q (MS _ _ _ _ _ ?mm _) =>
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
  eapply K; [exact MU | exact WM | exact MI | exact RT1 | exact ST | exact ZPV | exact SW | exact SBS | exact SMS
            | exact SIN | exact SZP1 | exact SZS1].
Qed.

Lemma asdA_tail0_ok : asdA_tail0.
Proof using .
  unfold asdA_tail0.
  intros RNG F fc sp lo pv S Q m nxt avl wr la ss bs x160 x168 x176 x184 ins w0 cn ca jA jC
    x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    y1 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y16 y17 y19 y20 y21 y23 y24 y25 y26 y27 y28 y29 y31
    GEO FP ST MI RT FR ZPV SW SBS SMS SIN SZP SZS NXR AVR WRR LAR SSR SLR K.
  pose proof GEO as GEO0. pose proof FP as FP0. pose proof FR as FR0.
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & PI & LI).
  unfold asdA_tframe in FR.
  zstep. zstep.
  eapply asdA_tail_ok; [exact GEO0 | exact FP0 | exact ST | exact MI | exact RT | exact FR0 | exact ZPV | exact SW
                       | exact SBS | exact SMS | exact SIN | exact SZP | exact SZS | lia | lia | lia | lia | lia | lia
                       | exact K].
Qed.

End Walk.
