(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require CalleeR6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require A_u16.                            
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd Require Import A_drkStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd Require Import A_drStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd Require Import A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.

 
Lemma adr_land1_even : forall x, x mod 2 = 0 -> Z.land x 1 = 0.
Proof. intros x H. change 1 with (Z.ones 1). rewrite Z.land_ones by lia. change (2 ^ 1) with 2. exact H. Qed.

 
Lemma cfgA_bounds : forall lv, 0 <= lv <= 9 ->
  0 <= cfgA_good lv < 2 ^ 16 /\ 0 <= cfgA_lazy lv < 2 ^ 16 /\ 0 <= cfgA_nice lv < 2 ^ 16 /\ 0 <= cfgA_chain lv < 2 ^ 16.
Proof.
  intros lv H.
  assert (HIN : In lv [0; 1; 2; 3; 4; 5; 6; 7; 8; 9]).
  { destruct (Z.eq_dec lv 0) as [->|N0]; [cbn; tauto|]. destruct (Z.eq_dec lv 1) as [->|N1]; [cbn; tauto|].
    destruct (Z.eq_dec lv 2) as [->|N2]; [cbn; tauto|]. destruct (Z.eq_dec lv 3) as [->|N3]; [cbn; tauto|].
    destruct (Z.eq_dec lv 4) as [->|N4]; [cbn; tauto|]. destruct (Z.eq_dec lv 5) as [->|N5]; [cbn; tauto|].
    destruct (Z.eq_dec lv 6) as [->|N6]; [cbn; tauto|]. destruct (Z.eq_dec lv 7) as [->|N7]; [cbn; tauto|].
    destruct (Z.eq_dec lv 8) as [->|N8]; [cbn; tauto|]. assert (lv = 9) by lia. subst lv. cbn; tauto. }
  destruct HIN as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]]];
    unfold cfgA_good, cfgA_lazy, cfgA_nice, cfgA_chain; cbn; lia.
Qed.

Section Walk.
Context {rc : runConstT}.

Lemma adrA_enter_ok : adrA_enter.
Proof.
  unfold adrA_enter.
  intros RNG F fc sp lo pv Q m x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
    x27 x28 x29 x30 x31 LO SP16 SPH SPL RIMG RSTK ST MI RT K.
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in GOT, SHV.
  unfold A_DR, A_DR_RA, A_DRK, drA_frame in *. unfold HIGHMEM_LO in SPL.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  pose proof (munch_refl [(sp - 48, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
   
  zstep. carve_frame 48%nat ST. do 5 zstep. do 5 zstep.
  pose proof (rt_cellsA_hi _ _ m _ RT MU WM ltac:(lia)) as RT1.
  replace (sp + -48) with (sp - 48) in * by lia.
  eapply K; try eassumption. eexists; exact FR.
Qed.

Local Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_rd H k := A_u16.shz_rd H k.
Local Ltac hide H := let T := type of H in change (id T) in H.



Lemma adr_lm1 : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S hd hs wsz : Z)
    (Q : machine_state -> Prop) (m : mem) (jws jih jhl : word)
    (y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd.A_drStmt.drA_geo sp lo pv S hd hs -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd.A_drStmt.drA_fp RNG sp pv S hd hs ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m lo (sp - 48) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m (pv + 56) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 S)] ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m (S + 80) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 wsz)] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m (S + 104) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 jws] ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m (S + 120) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 hd); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 jih; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 hs)] ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m (hd + 2 * (hs - 1)) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C2 jhl] ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m pv 112 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m S 5968 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m hd (2 * hs) ->
  0 <= wsz < 2 ^ 31 -> 256 <= hs <= 65536 ->
  (forall (m1 : mem) (a3 a4 a5 : word),
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(S + 104, S + 112); (hd + 2 * (hs - 1), hd + 2 * hs)] m m1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m m1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m1 ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m1 lo (sp - 48) ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m1 (S + 104) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (2 * wsz))] ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m1 (hd + 2 * (hs - 1)) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C2 (Z_to_bv 64 0)] ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs RNG Q
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd.A_drStmt.A_DR + 0x124)) (Z_to_bv 64 (sp - 48)) y3 y4 y5 y6 y7 (Z_to_bv 64 (S + 5928))
                (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.SHB)
                (Z_to_bv 64 hd) (Z_to_bv 64 0) (Z_to_bv 64 (2 * (hs - 1))) a3 a4 a5 y16 y17
                (Z_to_bv 64 S) (Z_to_bv 64 0) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
           F (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A.Callee6a.A6A_ASAN_MEMSET) fc None m1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs))) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs RNG Q
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR y1 (Z_to_bv 64 (sp - 48)) y3 y4 y5 y6 y7 (Z_to_bv 64 pv) (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.SHB) (Z_to_bv 64 0) y11 y12 y13 y14
             y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd.A_drStmt.A_DR_RA) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs)).
Proof.
  intros RNG F fc sp lo pv S hd hs wsz Q m jws jih jhl y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21
    y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 GEO FP ST MI CST CW CWS CH CHL SZP SZS SZH WSR HSR K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & H0 & H8 & HM & HA & PS & HS & HP
                   & SI & PI & HI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS & RH & RHS & RCS & RWIN).
   
  pose proof (land7_mod8 pv ltac:(lia) PV8) as PV7. pose proof (land7_mod8 S ltac:(lia) S8) as S7.
  pose proof (adr_land1_even (hd + 2 * (hs - 1)) ltac:(clear - H8; Z.div_mod_to_equations; lia)) as HL1.
  unfold A_DR, A_DR_RA in *.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM, HM.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in *.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 5968 <= 2 ^ 47) by (clear - S0 SM; lia).
  assert (HR : 0 < hd /\ hd + 2 * hs <= 2 ^ 47) by (clear - H0 HM; lia).
  unfold shz0 in SZP, SZS, SZH.
  rewrite (nshz_al pv 112) in SZP by (first [ (clear - PV0 PV8; Z.div_mod_to_equations; lia) | (Z.div_mod_to_equations; lia) ]).
  rewrite (nshz_al S 5968) in SZS by (first [ (clear - S0 S8; Z.div_mod_to_equations; lia) | (Z.div_mod_to_equations; lia) ]).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (5968 / 8)) with 746%nat in SZS.
  unfold shadow_of in SZP, SZS, SZH, RPVS, RSS, RHS. unfold SHB in SZP, SZS, SZH, RPVS, RSS, RHS.
  unfold shadow_of, SHB.
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  set (NH := nshz hd (2 * hs)) in *.
  assert (HNH : Z.of_nat (length (repeat (Z_to_bv 8 0) NH)) = (2 * hs + 7) / 8).
  { rewrite repeat_length. subst NH. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
     
    rewrite Z2Nat.id by (first [ (clear - H0 H8 HR; Z.div_mod_to_equations; lia) | (Z.div_mod_to_equations; lia) ]).
    first [ (clear - H8; Z.div_mod_to_equations; lia) | (Z.div_mod_to_equations; lia) ]. }
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  set (SVH := Z.shiftr hd 3 + 2147450880) in *.
  assert (ESVH : id (SVH = Z.shiftr hd 3 + 2147450880)) by reflexivity. clearbody SVH.
  

  assert (SVPB : 2147450880 <= SVP /\ SVP + 14 <= 17594333495296)
    by (unfold id in ESVP; rewrite ESVP, Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        first [ (clear - PVR; Z.div_mod_to_equations; lia) | (Z.div_mod_to_equations; lia) ]).
  assert (SVSB : 2147450880 <= SVS /\ SVS + 746 <= 17594333495296)
    by (unfold id in ESVS; rewrite ESVS, Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        first [ (clear - SR; Z.div_mod_to_equations; lia) | (Z.div_mod_to_equations; lia) ]).
  assert (SVHB : 2147450880 <= SVH /\ SVH + (2 * hs + 7) / 8 <= 17594333495296)
    by (unfold id in ESVH; rewrite ESVH, Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        first [ (clear - HR; Z.div_mod_to_equations; lia) | (Z.div_mod_to_equations; lia) ]).
   
  hide PVM. hide PVA. hide SM. hide SA. hide HM. hide HA. hide PS. hide HS. hide HP.
  pose proof (munch_refl [(S + 104, S + 112); (hd + 2 * (hs - 1), hd + 2 * hs)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
   
  zstep. if_false.
   
  zstep. brF_f KTa. clear KTa. zstep. zstep. brF_f KTb. clear KTb.
   
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 56) 7. sh_rd SZP 7. zstep. zstep. if_false. zstep.
   
  zstep. brF_f KTc. clear KTc. zstep. zstep. brF_f KTd. clear KTd.
   
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 80) 10. sh_rd SZS 10. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false.
   
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 104) 13. sh_rd SZS 13. zstep. zstep. if_false.
  zstep. zstep. zstep. rewrite (zx32_dbl wsz) by lia. unfold id in PS, HS, SM. zstep. hide PS. hide HS. hide SM.
  

  zstep. zstep. sh_atx ESVS SVS S (S + 120) 15. sh_rd SZS 15. zstep. zstep. if_false.
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 132) 16. sh_rd SZS 16. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. zstep. if_false.
  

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
   
  zstep.
  assert (HNH' : Z.of_nat NH = (2 * hs + 7) / 8) by (rewrite <- HNH, repeat_length; reflexivity).
  zstep. zstep.
  replace (Z.shiftr (hd + 2 * (hs - 1)) 3 + 2147450880) with (SVH + (2 * (hs - 1)) / 8)
    by (symmetry; unfold id in ESVH; apply (shb_offg hd); [lia | lia | exact ESVH | lia]).
  sh_rd SZH ((2 * (hs - 1)) / 8). zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false.
  

  zstep. zstep. zstep.
  remember (hd + 2 * (hs - 1)) as ha eqn:Eha in *. unfold id in HP, HS, HM.
  

   
  destruct HM as [HM | HM]; destruct HP as [HP | HP]; destruct HS as [HS | HS].
  1: zstep.
  2: zstep.
  3: zstep.
  4: zstep.
  5: zstep.
  6: zstep.
  7: zstep.
  8: zstep.
  all: subst ha.
  all: hide HP. all: hide HS. all: hide HM.
  all: zstep. all: zstep. all: zstep.
  all: eapply K; eassumption.
Qed.



Local Ltac lm2_row SZC SZS ESVS SVS S kc :=
  

  zstep; zstep; zstep; zstep; zstep; zstep; zstep; sh_rd SZC kc; zstep;
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity);
  zstep; if_false;
   
  zstep; zstep; zstep; sh_atx ESVS SVS S (S + 192) 24; sh_rd SZS 24; zstep;
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity);
  zstep; zstep; zstep; if_false; zstep;
   
  zstep; zstep; sh_rd SZC kc; zstep;
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity);
  zstep; if_false;
  zstep; zstep; zstep; sh_atx ESVS SVS S (S + 204) 25; sh_rd SZS 25; zstep;
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity);
  zstep; zstep; if_false; zstep;
  

  zstep; zstep; zstep; sh_rd SZC kc; zstep;
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity);
  zstep; if_false;
  zstep; zstep; zstep; sh_atx ESVS SVS S (S + 208) 26; sh_rd SZS 26; zstep;
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity);
  zstep; zstep; if_false; zstep;
  

  zstep; zstep; zstep; sh_rd SZC kc; zstep;
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity);
  zstep; if_false;
  zstep; zstep; zstep; sh_atx ESVS SVS S (S + 188) 23; sh_rd SZS 23; zstep;
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity);
  zstep; zstep; if_false; zstep.





Local Ltac lm2_ms1 SZS ESVS SVS S :=
  zstep; zstep; zstep; sh_atx ESVS SVS S (S + 172) 21; sh_rd SZS 21; zstep;
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity);
  zstep; if_false; zstep;
  zstep; zstep; zstep; sh_atx ESVS SVS S (S + 152) 19; sh_rd SZS 19; zstep; zstep; if_false; zstep.
Local Ltac lm2_ms2 SZS ESVS SVS S :=
  zstep; zstep; zstep; sh_atx ESVS SVS S (S + 180) 22; sh_rd SZS 22; zstep;
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity);
  zstep; if_false; zstep;
  zstep; zstep; zstep;
  first [sh_atx ESVS SVS S (S + 5932) 741 | sh_atx ESVS SVS S (S + 5928 + 4) 741]; sh_rd SZS 741; zstep;
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity);
  zstep; if_false; zstep.
Local Ltac lm2_ms3 SZS ESVS SVS S :=
  zstep; zstep; zstep; sh_atx ESVS SVS S (S + 184) 23; sh_rd SZS 23; zstep;
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity);
  zstep; if_false; zstep; zstep; zstep;
  zstep; zstep; sh_atx ESVS SVS S (S + 160) 20; sh_rd SZS 20; zstep;
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity);
  zstep; if_false; zstep.
Local Ltac lm2_ms4 SZS ESVS SVS S :=
  zstep; zstep; zstep; sh_atx ESVS SVS S (S + 168) 21; sh_rd SZS 21; zstep;
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity);
  zstep; if_false; zstep;
  zstep; zstep; zstep; sh_atx ESVS SVS S (S + 128) 16; sh_rd SZS 16; zstep;
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity);
  zstep; if_false; zstep.



Lemma adr_lm2 : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S hd hs lv : Z)
    (Q : machine_state -> Prop) (m : mem) (bs ml pm ma ss msx la pl mc mlz st gm nm jih jins jmt jsl : word)
    (x1 x8 x9 x18 x19 y3 y4 y5 y6 y7 a1 a2 a3 a4 a5 a6 a7 y20 y21 y22 y23 y24 y25 y26 y27 t3 t4 t5 t6 : word),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd.A_drStmt.drA_geo sp lo pv S hd hs -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd.A_drStmt.drA_fp RNG sp pv S hd hs ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m lo (sp - 48) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd.A_drStmt.drA_frame sp m x1 x8 x9 x18 x19 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m (S + 120) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 hd); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 jih; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 hs)] ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m (S + 152) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd.A_drStmt.drA_ms bs ml pm ma ss msx la pl mc mlz (Z_to_bv 64 lv) st gm nm) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m (S + 5928) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 jmt; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 jins] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m (S + 5960) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 jsl] ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.ro_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.AddrAU.d_configuration_table + 16 * lv) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd.A_drStmt.cfgA_row lv) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m S 5968 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.AddrAU.d_configuration_table 160 ->
  0 <= lv <= 9 ->
  (forall (m' : mem) (z11 z12 z13 z14 z15 z16 z17 : word),
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(S + 128, S + 132); (S + 152, S + 212); (S + 5928, S + 5936); (S + 5960, S + 5964)] m m' ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m' lo sp ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m' (S + 120) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 hd); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 0); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 hs)] ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m' (S + 152)
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd.A_drStmt.drA_ms (Z_to_bv 64 0) (Z_to_bv 64 2) pm (Z_to_bv 64 0) (Z_to_bv 64 0) msx (Z_to_bv 64 0) (Z_to_bv 64 2)
               (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd.A_drStmt.cfgA_chain lv)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd.A_drStmt.cfgA_lazy lv)) (Z_to_bv 64 lv) st
               (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd.A_drStmt.cfgA_good lv)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd.A_drStmt.cfgA_nice lv))) ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m' (S + 5928) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 0); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 0)] ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m' (S + 5960) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 0)] ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs RNG Q
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 (Z_to_bv 64 sp) y3 y4 y5 y6 y7 x8 x9 (Z_to_bv 64 0) z11 z12 z13 z14 z15 z16 z17
                x18 x19 y20 y21 y22 y23 y24 y25 y26 y27 t3 t4 t5 t6)
           F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc x1) fc None m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs))) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs RNG Q
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd.A_drStmt.A_DR + 0x124)) (Z_to_bv 64 (sp - 48)) y3 y4 y5 y6 y7 (Z_to_bv 64 (S + 5928))
             (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.SHB)
             (Z_to_bv 64 hd) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 S) (Z_to_bv 64 0) y20 y21 y22 y23 y24 y25 y26 y27 t3 t4 t5 t6)
        F (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd.A_drStmt.A_DR + 0x124)) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs)).
Proof.
  intros RNG F fc sp lo pv S hd hs lv Q m bs ml pm ma ss msx la pl mc mlz st gm nm jih jins jmt jsl x1 x8 x9 x18 x19 y3 y4 y5 y6
    y7 a1 a2 a3 a4 a5 a6 a7 y20 y21 y22 y23 y24 y25 y26 y27 t3 t4 t5 t6 GEO FP ST MI FR CH CM CI CSL CT SZS SZC LVR K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & H0 & H8 & HM & HA & PS & HS & HP
                   & SI & PI & HI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS & RH & RHS & RCS & RWIN).
  unfold A_DR, drA_frame, drA_ms, cfgA_row in *. destruct FR as (jf & FR).
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM, HM.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in *.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SR : 0 < S /\ S + 5968 <= 2 ^ 47) by (clear - S0 SM; lia).
   
  clear PVM PVA PS HS HP HM HA PV0 PV8 H0 H8 RPV RPVS RH RHS RWIN.
  unfold shz0 in SZS, SZC. rewrite (nshz_al S 5968) in SZS by (Z.div_mod_to_equations; lia).
  rewrite (nshz_al AddrAU.d_configuration_table 160) in SZC by (vm_compute; try reflexivity; discriminate).
  change (Z.to_nat (5968 / 8)) with 746%nat in SZS. change (Z.to_nat (160 / 8)) with 20%nat in SZC.
  unfold shadow_of in SZS, SZC, RSS, RCS. unfold SHB in SZS, SZC, RSS, RCS.
  let v := eval vm_compute in (Z.shiftr AddrAU.d_configuration_table 3 + 2147450880) in
    change (Z.shiftr AddrAU.d_configuration_table 3 + 2147450880) with v in SZC, RCS.
  unfold shadow_of, SHB.
  assert (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  assert (HN20 : Z.of_nat (length (repeat (Z_to_bv 8 0) 20)) = 20) by (rewrite repeat_length; reflexivity).
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  assert (SVSB : 2147450880 <= SVS /\ SVS + 746 <= 17594333495296)
    by (unfold id in ESVS; rewrite ESVS, Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  pose proof (munch_refl [(S + 128, S + 132); (S + 152, S + 212); (S + 5928, S + 5936); (S + 5960, S + 5964)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
   
  zstep. zstep. zstep.
  first [sh_atx ESVS SVS S (S + 5960) 745 | sh_atx ESVS SVS S (S + 5928 + 32) 745]. sh_rd SZS 745. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false. zstep.
   
  zstep. zstep. sh_atx ESVS SVS S (S + 5928) 741. sh_rd SZS 741. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false. zstep.
   
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 196) 24. sh_rd SZS 24. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. zstep. if_false. zstep. rewrite (sx32_small lv) by lia.
   
  zstep. zstep. brF_f KTa. clear KTa.
  

  zstep. rewrite (shl4_mul lv) by lia. zstep. zstep.
  zstep. zstep. brF_f KTb. clear KTb.
  zstep.
   
  remember (AddrAU.d_configuration_table + 16 * lv) as cb eqn:Ecb in *. zstep. zstep. zstep.
  rewrite (cfg_shc_d cb lv 2 Ecb) by lia. (let v := eval vm_compute in (shadow_of AddrAU.d_configuration_table) in change (shadow_of AddrAU.d_configuration_table) with v). sh_rd SZC (2 * lv). zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false.
   
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 192) 24. sh_rd SZS 24. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. zstep. if_false. zstep.
   
  zstep. zstep. rewrite (cfg_shc_0 cb lv Ecb) by lia. (let v := eval vm_compute in (shadow_of AddrAU.d_configuration_table) in change (shadow_of AddrAU.d_configuration_table) with v). sh_rd SZC (2 * lv). zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false.
   
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 204) 25. sh_rd SZS 25. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. zstep. if_false. zstep.
   
  zstep. zstep. zstep. rewrite (cfg_shc_d cb lv 4 Ecb) by lia. (let v := eval vm_compute in (shadow_of AddrAU.d_configuration_table) in change (shadow_of AddrAU.d_configuration_table) with v). sh_rd SZC (2 * lv). zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false.
   
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 208) 26. sh_rd SZS 26. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. zstep. if_false. zstep.
   
  zstep. zstep. zstep. rewrite (cfg_shc_d cb lv 6 Ecb) by lia. (let v := eval vm_compute in (shadow_of AddrAU.d_configuration_table) in change (shadow_of AddrAU.d_configuration_table) with v). sh_rd SZC (2 * lv). zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false.
   
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 188) 23. sh_rd SZS 23. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. zstep. if_false. zstep.
   
  lm2_ms1 SZS ESVS SVS S. lm2_ms2 SZS ESVS SVS S. lm2_ms3 SZS ESVS SVS S. lm2_ms4 SZS ESVS SVS S.
   
  do 6 zstep. release_frame FR ST sp. zstep.
  replace (sp - 48 + 48) with sp by lia.
  pose proof (cfgA_bounds lv LVR) as (BG & BL & BN & BC).
  rewrite (zx16_small (cfgA_good lv)), (zx16_small (cfgA_lazy lv)), (zx16_small (cfgA_nice lv)),
    (zx16_small (cfgA_chain lv)) in CM by lia.
  eapply K; [exact MU | exact WM | exact MI | exact ST | exact CH | exact CM | exact CI | exact CSL].
Qed.

End Walk.
