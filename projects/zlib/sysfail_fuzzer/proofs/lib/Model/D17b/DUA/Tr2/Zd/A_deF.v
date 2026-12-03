(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require A_u16.                            
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Zd Require Import A_drkStmt A_dkitF A_deStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA.

Local Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_rd H k := A_u16.shz_rd H k.

Section Walk.
Context {rc : runConstT}.

 
Lemma ade_head : forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop)
    (m : mem) (za zf opq st pb : Z)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  adeA_geo sp lo pv S -> adeA_fp RNG sp pv S -> stk psegs m lo sp -> mem_inv psegs m -> rt_cellsA m ->
  rw_cells psegs m (pv + 56) (ade_strm S za zf opq) ->
  rw_cells psegs m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 st)] -> rw_cells psegs m (S + 16) [C8 (Z_to_bv 64 pb)] ->
  shz0 psegs m pv 112 -> shz0 psegs m S 128 ->
  0 < za < 2 ^ 64 -> 0 < zf < 2 ^ 64 -> drk_status_ok st -> 0 <= pb < 2 ^ 64 ->
  (forall (m0 : mem) (j : list byte) (a3 a4 : word),
     munch [(sp - 80, sp)] m m0 -> wmono psegs m m0 -> mem_inv psegs m0 -> rt_cellsA m0 -> stk psegs m0 lo (sp - 80) ->
     adeA_frame sp m0 j x1 x8 x9 x18 x19 x20 x21 x22 x23 ->
     rw_cells psegs m0 (pv + 56) (ade_strm S za zf opq) ->
     rw_cells psegs m0 S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 st)] -> rw_cells psegs m0 (S + 16) [C8 (Z_to_bv 64 pb)] ->
     shz0 psegs m0 pv 112 -> shz0 psegs m0 S 128 ->
     evtF psegs RNG Q
       (MS (mkR x1 (Z_to_bv 64 (sp - 80)) x3 x4 x5 x6 x7 (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 (pv + 72))
                (Z_to_bv 64 pv) (Z_to_bv 64 pb) (Z_to_bv 64 S) a3 a4 x15 x16 x17
                (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of (pv + 56)))
                (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 st) (Z_to_bv 64 pv) x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 (AddrA.f_deflateEnd + 0x124)) fc None m0 (seg_rom psegs))) ->
  evtF psegs RNG Q
    (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 A_DE) fc None m (seg_rom psegs)).
Proof.
  intros RNG F fc sp lo pv S Q m za zf opq st pb x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
    x23 x24 x25 x26 x27 x28 x29 x30 x31 GEO FP ST MI RT ZS SC SPB SZP SZS ZA ZF SOK PB K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in GOT, SHV.
  unfold A_DE, adeA_frame, ade_strm in *.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  unfold shz0 in SZP, SZS. rewrite (nshz_al pv 112) in SZP by (Z.div_mod_to_equations; lia).
  rewrite (nshz_al S 128) in SZS by (Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (128 / 8)) with 16%nat in SZS.
  unfold shadow_of in SZP, SZS, RPVS, RSS. unfold SHB in SZP, SZS, RPVS, RSS, SHV.
  assert (SPS : 0 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= sp - 80)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SSS : 0 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 16 <= sp - 80)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN16 : Z.of_nat (length (repeat (Z_to_bv 8 0) 16)) = 16) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 128 <= 2 ^ 47) by (clear - S0 SM; lia).
  assert (STR : -2 ^ 31 <= st < 2 ^ 31) by (unfold drk_status_ok in SOK; cbn [In] in SOK; lia).
  pose proof (munch_refl [(sp - 80, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
   
  zstep. carve_frame 80%nat ST. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  zstep. zstep. brF_f K0. clear K0.
   
  do 3 zstep. do 3 zstep. sh_atx ESVP SVP pv (pv + 64) 8. sh_rd SZP 8.
  zstep. zstep. if_false. zstep. zstep. brF_f K1. clear K1.
   
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 72) 9. sh_rd SZP 9.
  zstep. zstep. if_false. zstep. zstep. brF_f K2. clear K2.
   
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 56) 7. sh_rd SZP 7.
  zstep. zstep. if_false. zstep. zstep. brF_f K3. clear K3.
   
  zstep. zstep. replace (Z.shiftr S 3 + 2147450880) with (SVS + 0) by (unfold id in ESVS; rewrite ESVS; lia).
  sh_rd SZS 0. zstep. zstep. if_false. zstep. zstep. brF_f K4. clear K4.
   
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 8) 1. sh_rd SZS 1. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false. zstep. rewrite (sx32_small st) by lia.
   
  pose proof (rt_cellsA_hi _ _ m _ RT MU WM ltac:(lia)) as RT1.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M0 _) =>
    assert (TAIL : forall a3' a4' : word,
      evtF psegs RNG Q
        (MS (mkR x1 (Z_to_bv 64 (sp + -80)) x3 x4 x5 x6 x7 (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 pv)
                 (Z_to_bv 64 (-2)) (Z_to_bv 64 st) a3' a4' x15 x16 x17 x18 (Z_to_bv 64 2147450880) (Z_to_bv 64 (SVP + 7))
                 (Z_to_bv 64 (SVP + 9)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (Z_to_bv 64 (AddrA.f_deflateEnd + 0xe0)) fc None M0 (seg_rom psegs)))
  end.
  { intros a3' a4'.
     
    sh_rd SZP 7. zstep. zstep. if_false. zstep.
     
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 8) 1. sh_rd SZS 1. zstep.
    replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
    zstep. if_false.
     
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 16) 2. sh_rd SZS 2. zstep. zstep. if_false.
     
    zstep. zstep. rewrite (sx32_small st) by lia. zstep. zstep.
    replace (SVP + 7) with (shadow_of (pv + 56))
      by (unfold shadow_of, SHB; unfold id in ESVP; apply (shb_off pv); [lia | lia | exact ESVP | lia | lia]).
    replace (SVP + 9) with (shadow_of (pv + 72))
      by (unfold shadow_of, SHB; unfold id in ESVP; apply (shb_off pv); [lia | lia | exact ESVP | lia | lia]).
    replace (sp - 80) with (sp + -80) by lia.
    eapply K; try eassumption.
    - unfold shz0. rewrite (nshz_al pv 112) by (Z.div_mod_to_equations; lia). change (Z.to_nat (112 / 8)) with 14%nat.
      unfold shadow_of, SHB. unfold id in ESVP. rewrite <- ESVP. exact SZP.
    - unfold shz0. rewrite (nshz_al S 128) by (Z.div_mod_to_equations; lia). change (Z.to_nat (128 / 8)) with 16%nat.
      unfold shadow_of, SHB. unfold id in ESVS. rewrite <- ESVS. exact SZS. }
  unfold drk_status_ok in SOK. cbn [In] in SOK.
  destruct SOK as [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]; subst st.
  -  
    zstep. zstep. zstep. brF_t K5. clear K5. zstep. zstep. brF_f K6. clear K6. zstep. zstep. brF_t K7. clear K7.
    apply TAIL.
  -  
    zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  -  
    zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  -  
    zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  -  
    zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  -  
    zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  -  
    zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  -  
    zstep. zstep. zstep. brF_t K5. clear K5. zstep. zstep. brF_t K6. clear K6. apply TAIL.
Qed.

Lemma adeA_enterW_ok : adeA_enterW.
Proof.
  unfold adeA_enterW.
  intros RNG F fc sp lo pv S Q m za zf opq st pb x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
    x23 x24 x25 x26 x27 x28 x29 x30 x31 GEO FP ST MI RT ZS SC SPB SZP SZS ZA ZF ZF2 ZO SOK PB K.
  pose proof GEO as GEO0. pose proof FP as FP0.
  eapply ade_head; [exact GEO0 | exact FP0 | exact ST | exact MI | exact RT | exact ZS | exact SC | exact SPB | exact SZP
                   | exact SZS | exact ZA | exact ZF | exact SOK | lia | ].
  intros m0 j a3 a4 MU WM MI0 RT0 ST0 FR0 ZS0 SC0 SPB0 SZP0 SZS0.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  unfold A_DE_RA_PB, ade_strm in *.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  pose proof SZP0 as SZP1.
  unfold shz0 in SZP1. rewrite (nshz_al pv 112) in SZP1 by (Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP1.
  unfold shadow_of in SZP1, RPVS |- *. unfold SHB in SZP1, RPVS |- *.
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
   
  zstep. brF_f K0. clear K0.
   
  sh_atx ESVP SVP pv (pv + 72) 9. sh_rd SZP1 9. zstep. zstep. if_false.
   
  zstep. zstep. sh_atx ESVP SVP pv (pv + 80) 10. sh_rd SZP1 10. zstep. zstep. if_false.
   
  zstep. zstep. zstep.
  rewrite ret_pc_even by lia.
  replace (SVP + 9) with (Z.shiftr (pv + 72) 3 + 2147450880)
    by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]).
  eapply K; eassumption.
Qed.

Lemma adeA_enter0_ok : adeA_enter0.
Proof.
  unfold adeA_enter0.
  intros RNG F fc sp lo pv S Q m za zf opq st x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
    x23 x24 x25 x26 x27 x28 x29 x30 x31 GEO FP ST MI RT ZS SC SPB SZP SZS ZA ZF ZF2 ZO SOK K.
  pose proof GEO as GEO0. pose proof FP as FP0.
  eapply ade_head; [exact GEO0 | exact FP0 | exact ST | exact MI | exact RT | exact ZS | exact SC | exact SPB | exact SZP
                   | exact SZS | exact ZA | exact ZF | exact SOK | lia | ].
  intros m0 j a3 a4 MU WM MI0 RT0 ST0 FR0 ZS0 SC0 SPB0 SZP0 SZS0.
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
   
  zstep. brF_t K0. clear K0.
  eapply K; eassumption.
Qed.

End Walk.
