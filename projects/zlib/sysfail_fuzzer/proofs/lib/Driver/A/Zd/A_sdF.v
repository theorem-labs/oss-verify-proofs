(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require InitMem.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Segs6a RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require A_u16.                            
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hclearA.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require Import A_drkStmt A_dkitF A_diStmt A_dikitF A_sdStmt.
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
Local Ltac sh_rd H k := A_u16.shz_rd H k.
Local Ltac sx0 := replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
Local Ltac hide H := let T := type of H in change (id T) in H.    
 
Local Ltac bad_tail FR ST K MU WM RT sp PVA SA :=
  

  repeat match goal with H : _ \/ _ |- _ => clear H end;
  zstep; do 14 zstep; release_frame FR ST sp; zstep; apply evtF_done;
  try (match goal with |- context [Z_to_bv 64 (?a + 304)] => replace (a + 304) with sp by lia end);
  lazymatch goal with |- _ (MS _ _ _ _ _ ?mm _) =>
    let RT1 := fresh "RT1" in
    assert (RT1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA mm)
      by (eapply A_hclearA.rt_cellsA_munch; [exact RT| exact MU| exact WM|];
          intros xx Hxx; unfold A_hclearA.A_rt_pages in Hxx; cbn [outside]; repeat split; try exact I; lia);
    eapply K; [exact MU | exact WM | assumption | exact RT1 | exact ST]
  end.



Definition asd_slots (j : list byte) : list cell :=
  [CB 48 (sl j 0 48); CB 8 (sl j 48 8); CB 8 (sl j 56 8); CB 8 (sl j 64 8); CB 8 (sl j 72 8); CB 112 (sl j 80 112);
   CB 8 (sl j 192 8); CB 8 (sl j 200 8); CB 8 (sl j 208 8); CB 8 (sl j 216 8); CB 8 (sl j 224 8); CB 8 (sl j 232 8);
   CB 8 (sl j 240 8); CB 8 (sl j 248 8); CB 8 (sl j 256 8); CB 8 (sl j 264 8); CB 8 (sl j 272 8); CB 8 (sl j 280 8);
   CB 8 (sl j 288 8); CB 8 (sl j 296 8)].

Lemma asd_frame_split : forall (m : mem) A j,
  rw_cells psegsAS m A [CB 304 j] -> rw_cells psegsAS m A (asd_slots j).
Proof.
  intros m A j H.
  assert (L : length j = 304%nat) by (destruct H as [[WF _] _]; cbn [cells_wf cell_wf] in WF; tauto).
  eapply InitMem.rw_cells_recast; [exact H| | |].
  - unfold asd_slots. cbn [cells_wf cell_wf].
    repeat (split; [apply sl_len; rewrite L; apply Nat.leb_le; reflexivity|]). exact I.
  - unfold asd_slots. cbn [cells_bytes cbytes]. rewrite !app_nil_r.
    repeat (rewrite sl_cat by reflexivity).
    unfold sl. cbn [skipn]. apply firstn_all2. rewrite L. apply Nat.leb_le. reflexivity.
  - reflexivity.
Qed.

Section Walk.
Context {rc : runConstT}.



  Lemma asdA_bad_tailS : forall (RNG : footprint)
      (F : bvmap 5 word)
      (fc : bv 32)
      (sp lo pv S : Z)
      (Q : machine_state -> Prop)
      (m : mem)
      (za zf st dp dl wr la : Z)
      (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (LO : lo + 304 <= sp)
      (SP16 : sp mod 16 = 0)
      (SPH : sp <= 2 ^ 47)
      (SPL : 17594333495296 <= sp + -304)
      (PV0 : 0 < pv)
      (PV8 : pv mod 8 = 0)
      (PVM : 0 <= pv /\ pv + 112 <= 2147450880 \/ 17594333495296 <= pv /\ pv + 112 <= 2 ^ 47)
      (PVA : pv + 112 <= lo \/ sp <= pv)
      (S0 : 0 < S)
      (S8 : S mod 8 = 0)
      (SM : 0 <= S /\ S + 5968 <= 2147450880 \/ 17594333495296 <= S /\ S + 5968 <= 2 ^ 47)
      (SA : S + 5968 <= lo \/ sp <= S)
      (PS : id (pv + 112 <= S \/ S + 5968 <= pv))
      (SI : AddrAS.img_hi <= S)
      (PI : AddrAS.img_hi <= pv)
      (LI : AddrAS.img_hi <= lo)
      (RIMG : rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo))
      (RSTK : rng RNG (sp + -304) 304)
      (RPV : rng RNG pv 112)
      (SVP : Z)
      (RPVS : rng RNG SVP 14)
      (RS : rng RNG S 5968)
      (SVS : Z)
      (RSS : rng RNG SVS 746)
      (m0 : mem)
      (MI : mem_inv psegsAS m0)
      (RT : rt_cellsA m)
      (ZS : rw_cells psegsAS m0 (pv + 56) [C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 za); C8 (Z_to_bv 64 zf)])
      (SC : rw_cells psegsAS m0 S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 st)])
      (SW : rw_cells psegsAS m0 (S + 48) [C4 (Z_to_bv 64 wr)])
      (SL : rw_cells psegsAS m0 (S + 180) [C4 (Z_to_bv 64 la)])
      (SZP : u8ro psegsAS m0 SVP (repeat (Z_to_bv 8 0) 14))
      (SZS : u8ro psegsAS m0 SVS (repeat (Z_to_bv 8 0) 746))
      (ZA : 0 < za < 2 ^ 64)
      (ZF : 0 < zf < 2 ^ 64)
      (SOK : drk_status_ok st)
      (DPR : 0 <= dp < 2 ^ 64)
      (DLR : 0 <= dl < 2 ^ 31)
      (WRR : - 2 ^ 31 <= wr < 2 ^ 31)
      (LAR : - 2 ^ 31 <= la < 2 ^ 31)
      (BAD : id (dp = 0 \/ wr = 2 \/ wr = 1 /\ st <> 42 \/ la <> 0))
      (K : forall (m' : mem) (t0 a1 a2 a4 a5 a6 a7 : word), munch [(sp + -304, sp)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> rt_cellsA m' -> stk psegsAS m' lo sp -> Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 t0 x6 x7 x8 x9 (Z_to_bv 64 (-2)) a1 a2 (Z_to_bv 64 (-2)) a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m' (seg_rom psegsAS)))
      (GOT : rw_cells psegsAS m0 AddrAS.a__Z23MemcmpInterceptorCommonPvPFiPKvS1_mES1_S1_m_2 [C8 (Z_to_bv 64 AddrAS.d___asan_shadow_memory_dynamic_address)])
      (SHV : rw_cells psegsAS m0 AddrAS.d___asan_shadow_memory_dynamic_address [C8 (Z_to_bv 64 2147450880)])
      (LO0 : 0 <= lo)
      (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47)
      (SR : 0 < S /\ S + 5968 <= 2 ^ 47)
      (STR : - 2 ^ 31 <= st < 2 ^ 31)
      (SPB : 2147450880 <= SVP /\ SVP + 14 <= 17594333495296)
      (SSB : 2147450880 <= SVS /\ SVS + 746 <= 17594333495296)
      (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14)
      (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746)
      (ESVP : id (SVP = (Z.shiftr pv 3) + 2147450880))
      (ESVS : id (SVS = (Z.shiftr S 3) + 2147450880))
      (MU : munch [(sp + -304, sp)] m m0)
      (WM : wmono psegsAS m m0)
      (ST : stk psegsAS m0 lo (sp + -304))
      (junk : list byte)
      (FR : rw_cells psegsAS m0 (sp + -304) [CB 48 (sl junk 0 48); CB 8 (sl junk 48 8); CB 8 (sl junk 56 8); CB 8 (sl junk 64 8); CB 8 (sl junk 72 8); CB 112 (sl junk 80 112); CB 8 (sl junk 192 8); C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1])
      (RD : ov_read_bytes psegsAS m0 (wa (SVP + 8)) 1 = Some [Z_to_bv 8 0])
      (RD0 : ov_read_bytes psegsAS m0 (wa (SVP + 9)) 1 = Some [Z_to_bv 8 0])
      (RD1 : ov_read_bytes psegsAS m0 (wa (SVP + 7)) 1 = Some [Z_to_bv 8 0])
      (RD2 : ov_read_bytes psegsAS m0 (wa (SVS + 0)) 1 = Some [Z_to_bv 8 0])
      (RD3 : ov_read_bytes psegsAS m0 (wa (SVS + 1)) 1 = Some [Z_to_bv 8 0]),
    forall a7' t0' : word, evtF psegsAS RNG Q (MS (mkR x1 (Z_to_bv 64 (sp + -304)) x3 x4 t0' x6 x7 (Z_to_bv 64 2147450880) x9 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 dl) (Z_to_bv 64 (-2)) (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 st) (Z_to_bv 64 (SVP + 7)) a7' x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 (AddrAS.f_deflateSetDictionary + 304)) fc None m0 (seg_rom psegsAS)).
Proof.
intros RNG F fc sp lo pv S Q m za zf st dp dl wr la x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 LO SP16 SPH SPL PV0 PV8 PVM PVA S0 S8 SM SA PS SI PI LI RIMG RSTK RPV SVP RPVS RS SVS RSS m0 MI RT ZS SC SW SL SZP SZS ZA ZF SOK DPR DLR WRR LAR BAD K GOT SHV LO0 PVR SR STR SPB SSB HN14 HN744 ESVP ESVS MU WM ST junk FR RD RD0 RD1 RD2 RD3.
  intros a7' t0'.
    destruct (Z.eq_dec dp 0) as [D0|D0].
    -  
      subst dp. zstep. if_true. abstract (bad_tail FR ST K MU WM RT sp PVA SA).
    - zstep. brF_f K5. clear K5. hide D0.
      

      sh_rd SZP 7. zstep. zstep. if_false. zstep.
      zstep. zstep. zstep. sh_atx ESVS SVS S (S + 48) 6. sh_rd SZS 6. zstep. sx0. zstep. if_false.
      zstep. rewrite (sx32_small wr) by lia. zstep.
      destruct (Z.eq_dec wr 2) as [W2|W2].
      + subst wr. zstep. if_true. abstract (bad_tail FR ST K MU WM RT sp PVA SA).
      + zstep. brF_f K6. clear K6. hide W2.
         
        zstep. zstep. zstep. zstep. zstep. zstep.
        destruct (Z.eq_dec wr 1) as [W1|W1].
        * subst wr. if_false.
           
          zstep. zstep. zstep. sh_atx ESVS SVS S (S + 8) 1. sh_rd SZS 1. zstep. sx0. zstep. if_false.
          zstep. rewrite (sx32_small st) by lia. zstep. zstep.
          destruct (Z.eq_dec st 42) as [S42|S42].
          -- brF_f K7. clear K7.
              
             zstep. zstep. zstep. sh_atx ESVS SVS S (S + 180) 22. sh_rd SZS 22. zstep. sx0. zstep. if_false.
             zstep. rewrite (sx32_small la) by lia. zstep.
             assert (LA0 : la <> 0) by (clear - BAD D0 S42; unfold id in BAD, D0; lia).
             brF_t K8. clear K8. hide LA0. abstract (bad_tail FR ST K MU WM RT sp PVA SA).
          -- brF_t K7. clear K7. hide S42. abstract (bad_tail FR ST K MU WM RT sp PVA SA).
        * brF_t K7. clear K7. hide W1.
           
          zstep. zstep. zstep. sh_atx ESVS SVS S (S + 180) 22. sh_rd SZS 22. zstep. sx0. zstep. if_false.
          zstep. rewrite (sx32_small la) by lia. zstep.
          assert (LA0 : la <> 0) by (clear - BAD D0 W1 W2; unfold id in BAD, D0, W1, W2; lia).
          brF_t K8. clear K8. hide LA0. abstract (bad_tail FR ST K MU WM RT sp PVA SA).
Qed.

Lemma asdA_bad_ok : asdA_bad.
Proof.
  unfold asdA_bad.
  intros RNG F fc sp lo pv S Q m za zf st dp dl wr la
    x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    GEO FP ST MI RT ZS SC SW SL SZP SZS ZA ZF SOK DPR DLR WRR LAR BAD K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Segs6a.s6a_segs with psegsAS in GOT, SHV.
  unfold A_SD, asd_strm in *.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 5968 <= 2 ^ 47) by (clear - S0 SM; lia).
  assert (STR : -2 ^ 31 <= st < 2 ^ 31) by (change (In st [42;57;69;73;91;103;113;666]) in SOK; cbn [In] in SOK; lia).
  unfold shz0 in SZP, SZS. rewrite (nshz_al pv 112) in SZP by (clear - PV8 PV0; Z.div_mod_to_equations; lia).
  rewrite (nshz_al S 5968) in SZS by (clear - S8 S0; Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (5968 / 8)) with 746%nat in SZS.
  unfold shadow_of in SZP, SZS, RPVS, RSS. unfold SHB in SZP, SZS, RPVS, RSS, SHV.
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
  pose proof (munch_refl [(sp - 304, sp)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  

  hide PS. hide BAD.
   
  zstep. carve_frame 304%nat ST. apply asd_frame_split in FR. unfold asd_slots in FR.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.    
  zstep. zstep. brF_f K0. clear K0.
   
  do 6 zstep. sh_atx ESVP SVP pv (pv + 64) 8. sh_rd SZP 8. zstep. zstep. if_false. zstep. zstep. brF_f K1. clear K1.
   
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 72) 9. sh_rd SZP 9. zstep. zstep. if_false. zstep. zstep. brF_f K2. clear K2.
   
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 56) 7. sh_rd SZP 7. zstep. zstep. if_false. zstep. zstep. brF_f K3. clear K3.
   
  zstep. zstep. replace (Z.shiftr S 3 + 2147450880) with (SVS + 0) by (unfold id in ESVS; rewrite ESVS; lia).
  sh_rd SZS 0. zstep. zstep. if_false. zstep. zstep. brF_t K4. clear K4.
   
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 8) 1. sh_rd SZS 1. zstep. sx0. zstep. if_false. zstep.
  rewrite (sx32_small st) by lia.
   
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M0 _) =>
    assert (TAIL : forall a7' t0' : word,
      evtF psegsAS RNG Q
        (MS (mkR x1 (Z_to_bv 64 (sp + -304)) x3 x4 t0' x6 x7 (Z_to_bv 64 2147450880) x9 (Z_to_bv 64 pv) (Z_to_bv 64 dp)
                 (Z_to_bv 64 dl) (Z_to_bv 64 (-2)) (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 st) (Z_to_bv 64 (SVP + 7)) a7'
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (Z_to_bv 64 (AddrAS.f_deflateSetDictionary + 0x130)) fc None M0 (seg_rom psegsAS)))
  end.
  { exact (asdA_bad_tailS RNG F fc sp lo pv S Q m za zf st dp dl wr la x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 LO SP16 SPH SPL PV0 PV8 PVM PVA S0 S8 SM SA PS SI PI LI RIMG RSTK RPV SVP RPVS RS SVS RSS m0 MI RT ZS SC SW SL SZP SZS ZA ZF SOK DPR DLR WRR LAR BAD K GOT SHV LO0 PVR SR STR SPB SSB HN14 HN744 ESVP ESVS MU WM ST junk FR RD RD0 RD1 RD2 RD3). }
  unfold drk_status_ok in SOK. cbn [In] in SOK.
  destruct SOK as [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]; subst st.
  -  
    zstep. zstep. zstep. brF_t K5. clear K5. zstep. zstep. if_false. zstep. zstep. if_false. zstep. apply TAIL.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  -  
    zstep. zstep. zstep. brF_t K5. clear K5. zstep. zstep. if_true. apply TAIL.
Qed.



Lemma asd_head : forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop)
    (m : mem) (za zf st dp dl : Z)
    (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  asdA_geo sp lo pv S -> asdA_fp RNG sp pv S -> stk psegsAS m lo sp -> mem_inv psegsAS m -> rt_cellsA m ->
  rw_cells psegsAS m (pv + 56) (asd_strm S za zf) -> rw_cells psegsAS m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 st)] ->
  shz0 psegsAS m pv 112 -> shz0 psegsAS m S 5968 -> 0 < za < 2 ^ 64 -> 0 < zf < 2 ^ 64 -> drk_status_ok st ->
  (forall (m0 : mem) (jA j40 j48 j56 j64 jB j176 : list byte) (t0 a7 : word),
     munch [(sp - 304, sp)] m m0 -> wmono psegsAS m m0 -> mem_inv psegsAS m0 -> rt_cellsA m0 -> stk psegsAS m0 lo (sp - 304) ->
     asdA_frame sp m0 jA (CB 8 j40) (CB 8 j48) (CB 8 j56) (CB 8 j64) jB (CB 8 j176)
       x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
     rw_cells psegsAS m0 (pv + 56) (asd_strm S za zf) -> rw_cells psegsAS m0 S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 st)] ->
     shz0 psegsAS m0 pv 112 -> shz0 psegsAS m0 S 5968 ->
     evtF psegsAS RNG Q
       (MS (mkR x1 (Z_to_bv 64 (sp - 304)) x3 x4 t0 x6 x7 (Z_to_bv 64 SHB) x9 (Z_to_bv 64 pv) (Z_to_bv 64 dp)
                (Z_to_bv 64 dl) (Z_to_bv 64 (-2)) (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 st)
                (Z_to_bv 64 (shadow_of (pv + 56))) a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 (AddrAS.f_deflateSetDictionary + 0x130)) fc None m0 (seg_rom psegsAS))) ->
  evtF psegsAS RNG Q
    (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 dl) x13 x14 x15 x16
             x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 A_SD) fc None m (seg_rom psegsAS)).
Proof.
  intros RNG F fc sp lo pv S Q m za zf st dp dl
    x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    GEO FP ST MI RT ZS SC SZP SZS ZA ZF SOK K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Segs6a.s6a_segs with psegsAS in GOT, SHV.
  unfold A_SD, asd_strm, asdA_frame in *.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 5968 <= 2 ^ 47) by (clear - S0 SM; lia).
  assert (STR : -2 ^ 31 <= st < 2 ^ 31) by (change (In st [42;57;69;73;91;103;113;666]) in SOK; cbn [In] in SOK; lia).
  unfold shz0 in SZP, SZS. rewrite (nshz_al pv 112) in SZP by (clear - PV8 PV0; Z.div_mod_to_equations; lia).
  rewrite (nshz_al S 5968) in SZS by (clear - S8 S0; Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (5968 / 8)) with 746%nat in SZS.
  unfold shadow_of in SZP, SZS, RPVS, RSS, K. unfold SHB in SZP, SZS, RPVS, RSS, SHV, K.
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
  pose proof (munch_refl [(sp - 304, sp)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  zstep. carve_frame 304%nat ST. apply asd_frame_split in FR. unfold asd_slots in FR.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.    
  zstep. zstep. brF_f K0. clear K0.
  do 6 zstep. sh_atx ESVP SVP pv (pv + 64) 8. sh_rd SZP 8. zstep. zstep. if_false. zstep. zstep. brF_f K1. clear K1.
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 72) 9. sh_rd SZP 9. zstep. zstep. if_false. zstep. zstep. brF_f K2. clear K2.
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 56) 7. sh_rd SZP 7. zstep. zstep. if_false. zstep. zstep. brF_f K3. clear K3.
  zstep. zstep. replace (Z.shiftr S 3 + 2147450880) with (SVS + 0) by (unfold id in ESVS; rewrite ESVS; lia).
  sh_rd SZS 0. zstep. zstep. if_false. zstep. zstep. brF_t K4. clear K4.
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 8) 1. sh_rd SZS 1. zstep. sx0. zstep. if_false. zstep.
  rewrite (sx32_small st) by lia.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M0 _) =>
    assert (TAIL : forall a7' t0' : word,
      evtF psegsAS RNG Q
        (MS (mkR x1 (Z_to_bv 64 (sp + -304)) x3 x4 t0' x6 x7 (Z_to_bv 64 2147450880) x9 (Z_to_bv 64 pv) (Z_to_bv 64 dp)
                 (Z_to_bv 64 dl) (Z_to_bv 64 (-2)) (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 st) (Z_to_bv 64 (SVP + 7)) a7'
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (Z_to_bv 64 (AddrAS.f_deflateSetDictionary + 0x130)) fc None M0 (seg_rom psegsAS)))
  end.
  { intros a7' t0'.
    replace (SVP + 7) with (Z.shiftr (pv + 56) 3 + 2147450880)
      by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]).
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
    eapply K; [exact MU | exact WM | exact MI | exact RT1 | exact ST | exact FR | exact ZS | exact SC | exact SZP1
              | exact SZS1]. }
  unfold drk_status_ok in SOK. cbn [In] in SOK.
  destruct SOK as [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]; subst st.
  - zstep. zstep. zstep. brF_t K5. clear K5. zstep. zstep. if_false. zstep. zstep. if_false. zstep. apply TAIL.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  - zstep. zstep. zstep. brF_t K5. clear K5. zstep. zstep. if_true. apply TAIL.
Qed.

End Walk.
