(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require A_u16.                            
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hclearA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_flag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import A_drkStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdPendingA1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd Require ZdPrimeKitA.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdLiftKit3A.    
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import ZdPrimeA1.

 
Local Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_dkitF.shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_rd H k := A_u16.shz_rd H k.
 
Local Ltac sh_rd0 H :=
  lazymatch type of H with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Arr.u8ro ?segs ?m ?B (repeat (Z_to_bv 8 0) 1) =>
    let RD := fresh "RD" in let RD' := fresh "RD" in
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Arr.u8ro_read segs m B (repeat (Z_to_bv 8 0) 1) 0 (Z_to_bv 8 0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa B) H eq_refl ltac:(lia)
                  ltac:(rewrite Z.add_0_r; reflexivity)) as RD;
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Arr.u8ro_read segs m B (repeat (Z_to_bv 8 0) 1) 0 (Z_to_bv 8 0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (B + 0)) H eq_refl ltac:(lia)
                  eq_refl) as RD'
  end.
Local Ltac hide H := let T := type of H in change (id T) in H.
Local Ltac unhide H := unfold id in H.
 
Local Ltac showst tag := lazymatch goal with |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF _ _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS ?R _ ?pc _ _ _ _) => idtac "DPRDBG" tag pc R end.

Section Walk.
Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.

 
Lemma apr_epiA : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo : Z) (Q : machine_state -> Prop) (m : mem)
    (j : list byte) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
    (y1 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31
       : word),
  lo + 128 <= sp -> sp mod 16 = 0 -> sp <= 2 ^ 47 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO <= sp - 128 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (sp - 128) 128 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m lo (sp - 128) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdPrimeA1.aprA_frame sp m j x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
  (forall (m' : mem),
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(sp - 128, sp)] m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' lo sp ->
     Q (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 (Z_to_bv 64 sp) y3 y4 y5 y6 y7 x8 x9 y10 y11 y12 y13 y14 y15 y16 y17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31) F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc x1) fc None m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS))) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR y1 (Z_to_bv 64 (sp - 128)) y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17
             y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_deflatePrime + 0x294)) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).
Proof.
  intros RNG F fc sp lo Q m j x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    y1 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31
    LO SP16 SPH SPL RIMG RSTK ST MI FR K.
  unfold aprA_frame in FR. unfold HIGHMEM_LO in SPL.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  pose proof (munch_refl [(sp - 128, sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
   
  do 14 zstep. release_frame FR ST sp.
   
  zstep.
  apply evtF_done.
  match goal with |- context [Z_to_bv 64 (?a + 128)] => replace (a + 128) with sp by lia end.
  eapply K; eassumption.
Qed.



Lemma apr_headA : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop)
    (m : mem) (za zf st bits value : Z)
    (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdPrimeA1.aprA_geo sp lo pv S -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdPrimeA1.aprA_fp RNG sp pv S -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m lo sp -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m -> rt_cellsA m ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (pv + 56) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 S); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 za); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 zf)] ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m S [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 pv); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 st)] ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m pv 112 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m S 5968 ->
  0 < za < 2 ^ 64 -> 0 < zf < 2 ^ 64 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_drkStmt.drk_status_ok st -> -2 ^ 31 <= bits < 2 ^ 31 -> -2 ^ 31 <= value < 2 ^ 31 ->
  (forall (m' : mem) (y11 y12 y13 y14 y15 y16 : word),
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(sp - 128, sp)] m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' -> rt_cellsA m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' lo sp ->
     (bits < 0 \/ 16 < bits) ->
     Q (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (-5)) y11 y12 y13 y14 y15 y16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc x1) fc None m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS))) ->
  (forall (m' : mem) (j : list byte) (a3' a4' a5' : word),
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(sp - 128, sp)] m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' -> rt_cellsA m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' lo (sp - 128) ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdPrimeA1.aprA_frame sp m' j x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
     0 <= bits <= 16 ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 (Z_to_bv 64 (sp - 128)) x3 x4 x5 x6 x7 (Z_to_bv 64 value) x9 (Z_to_bv 64 (-5))
                (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 16) a3' a4' a5' (Z_to_bv 64 2147450880) x17
                x18 x19 x20 x21 x22 x23 x24 x25 x26 (Z_to_bv 64 bits) x28 x29 x30 x31)
           F (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_deflatePrime + 0x120)) fc None m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS))) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 bits) (Z_to_bv 64 value)
             x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdPrimeA1.A_DPR) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).
Proof.
  intros RNG F fc sp lo pv S Q m za zf st bits value x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21
    x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 GEO FP ST MI RT ZS SC SZP SZS ZA ZF SOK BR VR KX KL.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & PI & LI).
  hide PVA. hide SA. hide PS.
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in GOT, SHV.
  unfold A_DPR in *.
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
  pose proof (munch_refl [(sp - 128, sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
   
   
  zstep. carve_frame 128%nat ST. unhide PVA. unhide SA.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  hide PVA. hide SA.
  zstep. zstep. zstep. zstep. brF_f K0. clear K0.
   
  zstep. zstep. zstep. rewrite (land7_mod8 pv) by lia. brF_f KU0. clear KU0.
   
  do 6 zstep. sh_atx ESVP SVP pv (pv + 64) 8. sh_rd SZP 8.
  zstep. zstep. if_false. zstep. zstep. brF_f K1. clear K1.
   
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 72) 9. sh_rd SZP 9.
  zstep. zstep. if_false. zstep. zstep. brF_f K2. clear K2.
   
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 56) 7. sh_rd SZP 7.
  zstep. zstep. if_false. zstep. zstep. brF_f K3. clear K3.
   
  zstep. zstep. rewrite (land7_mod8 S) by lia. brF_f KU1. clear KU1.
   
  zstep. zstep. replace (Z.shiftr S 3 + 2147450880) with (SVS + 0) by (unfold id in ESVS; rewrite ESVS; lia).
  sh_rd SZS 0. zstep. zstep. if_false. zstep. zstep. brF_f K4. clear K4.
   
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 8) 1. sh_rd SZS 1. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false. zstep. rewrite (sx32_small st) by lia.
   
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M0 _) =>
    assert (TAIL : forall a3' a5' : word,
      evtF psegsAUS RNG Q
        (MS (mkR x1 (Z_to_bv 64 (sp + -128)) x3 x4 x5 x6 x7 (Z_to_bv 64 value) x9 (Z_to_bv 64 (-2))
                 (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 st) a3' (Z_to_bv 64 (SVP + 7)) a5' (Z_to_bv 64 2147450880) x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 (Z_to_bv 64 bits) x28 x29 x30 x31)
            F (Z_to_bv 64 (AddrAUS.f_deflatePrime + 0x10c)) fc None M0 (seg_rom psegsAUS)))
  end.
  { intros a3' a5'.
     
    sh_rd SZP 7. zstep. zstep. if_false. zstep. zstep. zstep.
    pose proof (ltu16A bits ltac:(lia)) as LT16.
    destruct (bv_ltu (Z_to_bv 64 16) (Z_to_bv 64 bits)) eqn:K5.
    -  
      pose proof (proj1 LT16 eq_refl) as BB. clear K5 LT16.
      do 14 zstep. release_frame FR ST sp. zstep. apply evtF_done.
      try (match goal with |- context [Z_to_bv 64 (?a + 128)] => replace (a + 128) with sp by lia end).
      eapply KX; try eassumption; eapply A_dkitF.rt_cellsA_hi; [exact RT | eassumption | eassumption | lia].
    - assert (BB : 0 <= bits <= 16).
      { destruct (Z_lt_le_dec bits 0) as [BN|BN0]; [discriminate (proj2 LT16 (or_introl BN))|].
        destruct (Z_lt_le_dec 16 bits) as [BH|BH]; [discriminate (proj2 LT16 (or_intror BH))|]. lia. }
      clear K5 LT16.
      replace (sp + -128) with (sp - 128) in * by lia.
      eapply KL; try eassumption;
        first [ (eapply A_dkitF.rt_cellsA_hi; [exact RT | eassumption | eassumption | lia]) | lia ]. }
  unfold drk_status_ok in SOK. cbn [In] in SOK.
  destruct SOK as [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]; subst st.
  -  
    zstep. zstep. zstep. brF_t K5. clear K5. zstep. zstep. brF_t K6. clear K6. apply TAIL.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  -  
    zstep. zstep. zstep. brF_t K5. clear K5. zstep. zstep. brF_f K6. clear K6. zstep. zstep. brF_t K7. clear K7.
    apply TAIL.
Qed.



Lemma apr_ptrsA : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x12 x13 x14 x15 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (pv S pb po pend : Z),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG pv 112 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG S 5968 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of S) 746 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m -> 0 < pv -> pv + 112 <= 2 ^ 47 -> 0 < S -> S mod 8 = 0 -> S + 5968 <= 2 ^ 47 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (pv + 56) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 S)] ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (S + 16) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 pb)] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (S + 32) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 po)] ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (S + 40) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 pend)] ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m S 5968 -> 0 <= pb < 2 ^ 62 -> 0 <= po < 2 ^ 62 -> 0 <= pend < 2 ^ 62 ->
  (po = pb ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 x2 x3 x4 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (S + 16))) (Z_to_bv 64 po) (Z_to_bv 64 pb) x8 x9 x10
                (Z_to_bv 64 (S + 40)) (Z_to_bv 64 (S + 32)) (Z_to_bv 64 (S + 16)) x14 x15 (Z_to_bv 64 2147450880)
                (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (S + 32))) (Z_to_bv 64 S) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_deflatePrime + 0x22c)) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS))) ->
  (po <> pb -> pend = 0 -> forall a4' : word,
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 x2 x3 x4 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (S + 16))) (Z_to_bv 64 po) (Z_to_bv 64 pb) x8 x9 x10
                (Z_to_bv 64 (S + 40)) (Z_to_bv 64 (S + 32)) (Z_to_bv 64 (S + 16)) a4' x15 (Z_to_bv 64 2147450880)
                (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (S + 32))) (Z_to_bv 64 S) x19 x20 x21 x22 x23 x24 x25 x26 x27
                (Z_to_bv 64 pend) x29 x30 x31)
           F (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_deflatePrime + 0x214)) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS))) ->
  (po <> pb -> pend <> 0 ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 x2 x3 x4 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (S + 16))) (Z_to_bv 64 po) (Z_to_bv 64 pb) x8 x9 x10
                (Z_to_bv 64 (S + 40)) (Z_to_bv 64 (S + 32)) (Z_to_bv 64 (S + 16)) (Z_to_bv 64 pb) (Z_to_bv 64 po)
                (Z_to_bv 64 2147450880)
                (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (S + 32))) (Z_to_bv 64 S) x19 x20 x21 x22 x23 x24 x25 x26 x27
                (Z_to_bv 64 pend) (Z_to_bv 64 1) (Z_to_bv 64 2) x31)
           F (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_deflatePrime + 0x190)) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS))) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (Z_to_bv 64 (pv + 56)) x12 x13 x14 x15 (Z_to_bv 64 2147450880) x17
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_deflatePrime + 0x120)) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).
Proof.
  intros RNG Q m F fc x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x12 x13 x14 x15 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28
    x29 x30 x31 pv S pb po pend RIMG RPV RS RSS MI PV0 PVH S0 S8 SH CST CPB CPO CPN SZS PBR POR PNR KS KZ KM.
  unfold shz0 in SZS. rewrite (nshz_al S 5968) in SZS by (clear - S0 S8; Z.div_mod_to_equations; lia).
  change (Z.to_nat (5968 / 8)) with 746%nat in SZS.
  unfold shadow_of in SZS, RSS. unfold SHB in SZS, RSS.
  assert (SSS : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 746 <= 17592186044416 + 2147450880)
    by (clear - S0 SH; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  assert (E16 : shadow_of (S + 16) = Z.shiftr S 3 + 2147450880 + 2)
    by (unfold shadow_of, SHB; exact (sh_offA S _ 16 2 S0 S8 eq_refl ltac:(lia) eq_refl)).
  assert (E32 : shadow_of (S + 32) = Z.shiftr S 3 + 2147450880 + 4)
    by (unfold shadow_of, SHB; exact (sh_offA S _ 32 4 S0 S8 eq_refl ltac:(lia) eq_refl)).
  rewrite E16, E32 in KS, KZ, KM.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
   
  zstep. zstep. brF_f KU0. clear KU0.
  zstep. zstep. rewrite (land7_mod8 S) by lia. brF_f KU1. clear KU1.
   
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 32) 4. sh_rd SZS 4. zstep. zstep. if_false.
   
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 16) 2. sh_rd SZS 2. zstep. zstep. if_false.
   
  zstep. zstep. zstep. zstep.
  destruct (Z.eq_dec po pb) as [EQ|NE].
  - brF_t K0. clear K0. apply (KS EQ).
  - brF_f K0. clear K0.
     
    zstep. zstep. sh_atx ESVS SVS S (S + 40) 5. sh_rd SZS 5. zstep. zstep. if_false. zstep. zstep.
    destruct (Z.eq_dec pend 0) as [PZ|PN].
    + brF_t K1. clear K1. apply (KZ NE PZ).
    + brF_f K1. clear K1.
       
      zstep. zstep. zstep. zstep. apply (KM NE PN).
Qed.



Lemma apr_mvA : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x8 x9 x10 x11 x12 x13 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x31 : word)
    (src dst n b bo : Z),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG src 1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG dst 1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of src) 1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of dst) 1 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m -> 0 < dst -> dst < src -> src + 1 <= 2 ^ 47 -> 0 < n < 2 ^ 62 -> 0 <= b < 256 ->
  (dst + 1 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of src \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of src + 1 <= dst) -> (dst + 1 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of dst \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of dst + 1 <= dst) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m src [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C1 (Z_to_bv 8 b)] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m dst [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C1 (Z_to_bv 8 bo)] ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Arr.u8ro OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of src) (repeat (Z_to_bv 8 0) 1) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Arr.u8ro OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of dst) (repeat (Z_to_bv 8 0) 1) ->
  (forall (m1 : mem) (y9 y19 y31 : word),
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(dst, dst + 1)] m m1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m m1 ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m1 dst [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C1 (Z_to_bv 8 b)] -> n - 1 <> 0 ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 x2 x3 x4 x5 (Z_to_bv 64 (src + 1)) (Z_to_bv 64 (dst + 1)) x8 y9 x10 x11 x12 x13
                (Z_to_bv 64 (dst + 1)) (Z_to_bv 64 (src + 1)) (Z_to_bv 64 2147450880) x17
                x18 y19 x20 x21 x22 x23 x24 x25 x26 x27 (Z_to_bv 64 (n - 1)) (Z_to_bv 64 1) (Z_to_bv 64 2) y31)
           F (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_deflatePrime + 0x190)) fc None m1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS))) ->
  (forall (m1 : mem) (y9 y19 y31 : word),
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(dst, dst + 1)] m m1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m m1 ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m1 dst [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C1 (Z_to_bv 8 b)] -> n - 1 = 0 ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 x2 x3 x4 x5 (Z_to_bv 64 (src + 1)) (Z_to_bv 64 (dst + 1)) x8 y9 x10 x11 x12 x13
                (Z_to_bv 64 (dst + 1)) (Z_to_bv 64 (src + 1)) (Z_to_bv 64 2147450880) x17
                x18 y19 x20 x21 x22 x23 x24 x25 x26 x27 (Z_to_bv 64 (n - 1)) (Z_to_bv 64 1) (Z_to_bv 64 2) y31)
           F (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_deflatePrime + 0x214)) fc None m1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS))) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 x2 x3 x4 x5 (Z_to_bv 64 src) (Z_to_bv 64 dst) x8 x9 x10 x11 x12 x13
             (Z_to_bv 64 dst) (Z_to_bv 64 src) (Z_to_bv 64 2147450880) x17
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 (Z_to_bv 64 n) (Z_to_bv 64 1) (Z_to_bv 64 2) x31)
        F (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_deflatePrime + 0x190)) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).
Proof.
  intros RNG Q m F fc x1 x2 x3 x4 x5 x8 x9 x10 x11 x12 x13 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x31
    src dst n b bo RIMG RSRC RDST RSS RSD MI D0 DS SH NR BR DJS DJD CS CD SHS SHD KM KD.
  set (SVs := shadow_of src) in *.
  assert (ESVs : id (SVs = Z.shiftr src 3 + 2147450880)) by reflexivity. clearbody SVs.
  set (SVd := shadow_of dst) in *.
  assert (ESVd : id (SVd = Z.shiftr dst 3 + 2147450880)) by reflexivity. clearbody SVd.
  assert (SVsR : 2147450880 <= SVs < 2147450880 + 2 ^ 44)
    by (unfold id in ESVs; rewrite ESVs; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        clear - D0 DS SH; Z.div_mod_to_equations; lia).
  assert (SVdR : 2147450880 <= SVd < 2147450880 + 2 ^ 44)
    by (unfold id in ESVd; rewrite ESVd; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        clear - D0 DS SH; Z.div_mod_to_equations; lia).
  assert (HN1 : Z.of_nat (length (repeat (Z_to_bv 8 0) 1)) = 1) by reflexivity.
  hide DJS. hide DJD.
  pose proof (munch_refl [(dst, dst + 1)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
   
  zstep. zstep. brF_f KU0. clear KU0. zstep. zstep. brF_f KU1. clear KU1.
   
  zstep. zstep. replace (Z.shiftr src 3 + 2147450880) with SVs by (unfold id in ESVs; exact ESVs).
  sh_rd0 SHS. zstep. replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false.
   
  zstep. zstep. replace (Z.shiftr dst 3 + 2147450880) with SVd by (unfold id in ESVd; exact ESVd).
  sh_rd0 SHD. zstep. replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. rewrite ?(unsigned_lit8 b) by lia.
  zstep. if_false.
   
  zstep. unhide DJS. unhide DJD. zstep. rewrite ?ShadowKitA.le1_Z. try mem_after_store. hide DJS. hide DJD.
  zstep. zstep. zstep. zstep. zstep.
  try (replace (n + -1) with (n - 1) in * by lia).
   
  rewrite ?(unsigned_lit8 b) in * by lia.
  destruct (Z.eq_dec (n - 1) 0) as [NZ|NN].
  - brF_f K0. clear K0.
     
    zstep. eapply KD; eassumption.
  - brF_t K0. clear K0. eapply KM; eassumption.
Qed.



Lemma apr_poA : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x6 x7 x8 x9 x10 x11 x14 x15 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (S pb po : Z),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG S 5968 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of S) 746 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m -> 0 < S -> S mod 8 = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng S 5968 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (S + 16) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 pb)] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (S + 32) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 po)] ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m S 5968 -> 0 <= pb < 2 ^ 62 ->
  (forall (m1 : mem) (a4' : word),
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(S + 32, S + 40)] m m1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m m1 ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m1 (S + 32) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 pb)] ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 x2 x3 x4 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (S + 16))) x6 x7 x8 x9 x10 x11 (Z_to_bv 64 (S + 32))
                (Z_to_bv 64 pb) a4' x15 (Z_to_bv 64 2147450880) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (S + 32)))
                x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_deflatePrime + 0x22c)) fc None m1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS))) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 x2 x3 x4 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (S + 16))) x6 x7 x8 x9 x10 x11 (Z_to_bv 64 (S + 32))
             (Z_to_bv 64 (S + 16)) x14 x15 (Z_to_bv 64 2147450880) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (S + 32)))
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_deflatePrime + 0x214)) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).
Proof.
  intros RNG Q m F fc x1 x2 x3 x4 x6 x7 x8 x9 x10 x11 x14 x15 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    S pb po RIMG RS RSS MI S0 S8 SM CPB CPO SZS PBR K.
  unfold amem_rng, HIGHMEM_LO, SHB in SM.
  assert (SH : S + 5968 <= 2 ^ 47) by (clear - S0 SM; lia).
  unfold shz0 in SZS. rewrite (nshz_al S 5968) in SZS by (clear - S0 S8; Z.div_mod_to_equations; lia).
  change (Z.to_nat (5968 / 8)) with 746%nat in SZS.
  unfold shadow_of in SZS, RSS. unfold SHB in SZS, RSS.
  assert (SSS : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 746 <= 17592186044416 + 2147450880)
    by (clear - S0 SH; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  assert (E16 : shadow_of (S + 16) = Z.shiftr S 3 + 2147450880 + 2)
    by (unfold shadow_of, SHB; exact (sh_offA S _ 16 2 S0 S8 eq_refl ltac:(lia) eq_refl)).
  assert (E32 : shadow_of (S + 32) = Z.shiftr S 3 + 2147450880 + 4)
    by (unfold shadow_of, SHB; exact (sh_offA S _ 32 4 S0 S8 eq_refl ltac:(lia) eq_refl)).
  rewrite E16, E32 in K |- *.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  hide SM.
  pose proof (munch_refl [(S + 32, S + 40)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
   
  sh_rd SZS 2. zstep. zstep. if_false. sh_rd SZS 4. zstep. zstep. if_false.
  zstep. unhide SM. zstep. hide SM.
  eapply K; eassumption.
Qed.

 
Lemma apr_swrap0A : forall z, -2 ^ 31 <= z < 2 ^ 31 -> bv_swrap 32 (z + 0) = z.
Proof. intros z Hz. rewrite Z.add_0_r. apply ZdPrimeKitA.swrap_id32. exact Hz. Qed.



Lemma apr_frame_mergeA : forall (m : mem) (adr : Z) (jb : list byte) (va vb : word) (rest : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cell),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m adr (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 jb :: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 va :: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 vb :: rest) ->
  exists jb' : list byte, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m adr (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 24 jb' :: rest).
Proof.
  intros m adr jb va vb rest H. exists (cells_bytes [CB 8 jb; C8 va; C8 vb]).
  exact (rw_cells_merge psegsAUS m adr [] [CB 8 jb; C8 va; C8 vb] rest H).
Qed.



Lemma apr_roomA : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo S : Z) (Q : machine_state -> Prop)
    (m : mem) (j : list byte) (o1 o8 o9 o18 o19 o20 o21 o22 o23 o24 o25 o26 o27 : word)
    (x1 x3 x4 x5 x6 x7 x9 x12 x13 x14 x15 x17 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31 : word)
    (bits value pbs pend bv : Z),
  lo + 128 <= sp -> sp mod 16 = 0 -> sp <= 2 ^ 47 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO <= sp - 128 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (sp - 128) 128 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG S 5968 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of S) 746 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m lo (sp - 128) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdPrimeA1.aprA_frame sp m j o1 o8 o9 o18 o19 o20 o21 o22 o23 o24 o25 o26 o27 ->
  0 < S -> S mod 8 = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng S 5968 -> (S + 5968 <= lo \/ sp <= S) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (S + 24) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 pbs)] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (S + 40) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 pend)] ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (S + 5940) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 bv)] ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m S 5968 ->
  0 <= bits <= 16 -> 0 <= bv <= 16 -> 0 <= pend <= pbs -> pbs < 2 ^ 62 ->
  (forall (m' : mem) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(sp - 128, sp)] m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' lo sp ->
     pbs - pend < Z.shiftr (bv + bits) 3 ->
     Q (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR o1 (Z_to_bv 64 sp) x3 x4 y5 y6 y7 o8 o9 (Z_to_bv 64 (-5)) y11 y12 y13 y14 y15 y16 y17
               o18 o19 o20 o21 o22 o23 o24 o25 o26 o27 y28 y29 y30 y31) F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc o1) fc None m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS))) ->
  (forall (m' : mem) (j' : list byte) (a0' a1' a2' a3' a4' : word),
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(sp - 128, sp)] m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' lo (sp - 128) ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdPrimeA1.aprA_frame sp m' j' o1 o8 o9 o18 o19 o20 o21 o22 o23 o24 o25 o26 o27 ->
     Z.shiftr (bv + bits) 3 <= pbs - pend ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 (Z_to_bv 64 (sp - 128)) x3 x4 x5 x6 x7 (Z_to_bv 64 value) x9 a0'
                a1' a2' a3' a4' x15 (Z_to_bv 64 2147450880) x17
                (Z_to_bv 64 S) (Z_to_bv 64 (S + 5940)) (Z_to_bv 64 (S + 5936)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (S + 5936)))
                (Z_to_bv 64 16) (Z_to_bv 64 30) (Z_to_bv 64 (-1)) (Z_to_bv 64 31) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (S + 5936)))
                (Z_to_bv 64 bits) x28 x29 x30 x31)
           F (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_deflatePrime + 0x300)) fc None m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS))) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 (Z_to_bv 64 (sp - 128)) x3 x4 x5 x6 x7 (Z_to_bv 64 value) x9 (Z_to_bv 64 (-5))
             (Z_to_bv 64 (S + 40)) x12 x13 x14 x15 (Z_to_bv 64 2147450880) x17
             (Z_to_bv 64 S) x19 x20 x21 x22 x23 x24 x25 x26 (Z_to_bv 64 bits) x28 x29 x30 x31)
        F (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_deflatePrime + 0x22c)) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).
Proof.
  intros RNG F fc sp lo S Q m j o1 o8 o9 o18 o19 o20 o21 o22 o23 o24 o25 o26 o27
    x1 x3 x4 x5 x6 x7 x9 x12 x13 x14 x15 x17 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31
    bits value pbs pend bv LO SP16 SPH SPL RIMG RSTK RS RSS ST MI FR S0 S8 SM SA CPS CPN CBV SZS BR BVR PNR PBS KX KL.
  unfold aprA_frame in FR. unfold HIGHMEM_LO in SPL.
  unfold amem_rng, HIGHMEM_LO, SHB in SM.
  assert (SH : S + 5968 <= 2 ^ 47) by (clear - S0 SM; lia).
  hide SM. hide SA.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  unfold shz0 in SZS. rewrite (nshz_al S 5968) in SZS by (clear - S0 S8; Z.div_mod_to_equations; lia).
  change (Z.to_nat (5968 / 8)) with 746%nat in SZS.
  unfold shadow_of in SZS, RSS. unfold SHB in SZS, RSS.
  assert (SSS : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 746 <= 17592186044416 + 2147450880)
    by (clear - S0 SH; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  assert (E59 : shadow_of (S + 5936) = Z.shiftr S 3 + 2147450880 + 742)
    by (unfold shadow_of, SHB; exact (sh_offA S _ 5936 742 S0 S8 eq_refl ltac:(lia) eq_refl)).
  rewrite E59 in KL.
  pose proof (sh_offA S _ 5940 742 S0 S8 eq_refl ltac:(lia) eq_refl) as E5940.
  pose proof (sh_offA S _ 5936 742 S0 S8 eq_refl ltac:(lia) eq_refl) as E5936.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  pose proof (munch_refl [(sp - 128, sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
   
  zstep. zstep. zstep. zstep. zstep. zstep.
  try (replace (S + 5936 + 4) with (S + 5940) in * by lia).
  rewrite ?E5940. sh_rd SZS 742. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false.
   
  zstep. rewrite ?(sx32_small bv) by lia. zstep. zstep. zstep.
  rewrite ?(ZdLiftKit3A.swrap32_small (bv + bits)) by lia.
  brF_f KU0. clear KU0.
   
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 24) 3. sh_rd SZS 3. zstep. zstep. if_false.
   
  zstep. zstep. sh_atx ESVS SVS S (S + 40) 5. sh_rd SZS 5. zstep. zstep. if_false.
   
  zstep. zstep. zstep. zstep. zstep.
  rewrite ?(sraiw3A (bv + bits)) by lia.
  try (replace (pbs + - pend) with (pbs - pend) in * by lia).
  assert (SHR : 0 <= Z.shiftr (bv + bits) 3 <= 4)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear - BR BVR; Z.div_mod_to_equations; lia).
  rewrite ?(ltu_litA (pbs - pend) (Z.shiftr (bv + bits) 3)) by lia.
  destruct (Z_lt_le_dec (pbs - pend) (Z.shiftr (bv + bits) 3)) as [RB|RO].
  -  
    brF_f K6. clear K6.
    do 14 zstep. release_frame FR ST sp. zstep. apply evtF_done.
    try (match goal with |- context [Z_to_bv 64 (?a + 128)] => replace (a + 128) with sp by lia end).
    eapply KX; eassumption.
  - brF_t K6. clear K6.
    

    do 9 zstep.
    unhide SA. zstep. hide SA.
    zstep.
    unhide SA. zstep. hide SA.
    rewrite ?E5936.
    try (replace (sp + -128) with (sp - 128) in * by lia).
    lazymatch goal with
    | H : rw_cells _ ?M0 _ (CB 8 _ :: _) |- evtF _ _ _ (MS _ _ _ _ _ ?M0 _) =>
        let j' := fresh "j'" in let FR' := fresh "FR'" in
        destruct (apr_frame_mergeA _ _ _ _ _ _ H) as [j' FR']; clear H;
        eapply (KL _ j'); try eassumption
    end.
Qed.



Lemma apr_iterA : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word)
    (S bits value bv bb put : Z),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (S + 5936) 8 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (S + 5936)) 1 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m -> 0 <= bits <= 16 -> -2 ^ 31 <= value < 2 ^ 31 -> 0 < S -> S mod 8 = 0 -> S + 5968 <= 2 ^ 47 ->
  (S + 5944 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (S + 5936) \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (S + 5936) + 1 <= S + 5936) ->
  0 <= bv <= 16 -> 0 <= bb < 2 ^ 16 -> put = (if bits <? 16 - bv then bits else 16 - bv) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (S + 5936) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C2 (Z_to_bv 64 bb)] ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (S + 5940) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 bv)] ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Arr.u8ro OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (S + 5936)) (repeat (Z_to_bv 8 0) 1) ->
  (forall (m1 : mem) (a1' a2' : word),
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(S + 5936, S + 5938); (S + 5940, S + 5944)] m m1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m m1 ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m1 (S + 5936) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C2 (Z_to_bv 64 (Z.lor bb (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.wrap16 (Z.shiftl (Z.land value (Z.shiftl 1 put - 1)) bv))))] ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m1 (S + 5940) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 (bv + put))] ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdPrimeA1.A_DPR_RA) x2 x3 x4 x5 x6 x7 (Z_to_bv 64 value) (Z_to_bv 64 put)
                (Z_to_bv 64 S) a1' a2' x13 x14 x15 x16 x17
                (Z_to_bv 64 S) (Z_to_bv 64 (S + 5940)) (Z_to_bv 64 (S + 5936)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (S + 5936)))
                (Z_to_bv 64 16) (Z_to_bv 64 30) (Z_to_bv 64 (-1)) (Z_to_bv 64 31) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (S + 5936)))
                (Z_to_bv 64 bits) x28 x29 x30 x31)
           F (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f__tr_flush_bits) fc None m1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS))) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 value) x9 x10 x11 x12 x13 x14 x15 x16 x17
             (Z_to_bv 64 S) (Z_to_bv 64 (S + 5940)) (Z_to_bv 64 (S + 5936)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (S + 5936)))
             (Z_to_bv 64 16) (Z_to_bv 64 30) (Z_to_bv 64 (-1)) (Z_to_bv 64 31) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (S + 5936)))
             (Z_to_bv 64 bits) x28 x29 x30 x31)
        F (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_deflatePrime + 0x300)) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).
Proof.
  intros RNG Q m F fc x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31
    S bits value bv bb put RIMG RBB RSH MI BR VR S0 S8 S47 DJ BVR BBR EP CBB CBV SHZ K.
  assert (PR : 0 <= put <= 16 - bv /\ put <= bits) by (subst put; destruct (Z.ltb_spec bits (16 - bv)); lia).
  unfold A_DPR_RA.
  set (SV := shadow_of (S + 5936)) in *.
  assert (ESV : id (SV = Z.shiftr (S + 5936) 3 + 2147450880)) by reflexivity. clearbody SV.
  assert (SVR : 2147450880 <= SV < 2147450880 + 2 ^ 44)
    by (unfold id in ESV; rewrite ESV; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        clear - S0 S47; Z.div_mod_to_equations; lia).
  hide ESV.
  assert (HN1 : Z.of_nat (length (repeat (Z_to_bv 8 0) 1)) = 1) by reflexivity.
  pose proof (munch_refl [(S + 5936, S + 5938); (S + 5940, S + 5944)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
   
  sh_rd0 SHZ. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false.
   
  zstep. rewrite ?(sx32_small bv) by lia. zstep. zstep. zstep.
  rewrite ?(ZdLiftKit3A.swrap32_small (16 - bv)), ?(ZdLiftKit3A.swrap32_small (16 + - bv)) by lia.
  try (replace (16 + - bv) with (16 - bv) in * by lia).
  brF_f KU0. clear KU0.
   
  zstep. rewrite ?(apr_swrap0A (16 - bv)) by lia.
  zstep. rewrite ?(ZdPrimeKitA.lts_lit (16 - bv) bits) by lia.

   
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M0 _) =>
    assert (TAIL : forall a1' : word,
      evtF psegsAUS RNG Q
        (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 value) (Z_to_bv 64 put) (Z_to_bv 64 bv) a1'
                 x12 x13 x14 x15 x16 x17
                 (Z_to_bv 64 S) (Z_to_bv 64 (S + 5940)) (Z_to_bv 64 (S + 5936)) (Z_to_bv 64 SV) (Z_to_bv 64 16)
                 (Z_to_bv 64 30) (Z_to_bv 64 (-1)) (Z_to_bv 64 31) (Z_to_bv 64 SV) (Z_to_bv 64 bits) x28 x29 x30 x31)
            F (Z_to_bv 64 (AddrAUS.f_deflatePrime + 0x324)) fc None M0 (seg_rom psegsAUS)))
  end.
  { intros a1'.
     
    zstep. brF_f KU1. clear KU1. zstep. brF_f KU2. clear KU2.
     
    zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite ?(ZdPrimeKitA.dp_mask put value), ?(dp_maskM put value) by lia.
    pose proof (ZdPrimeKitA.dp_mask_range put value ltac:(lia)) as MR.

    rewrite ?(ZdPrimeKitA.dp_shift_ok _ bv put) by lia.
    brF_f KU3. clear KU3.
     
    sh_rd0 SHZ. zstep. replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
    zstep. if_false.
    zstep. zstep. zstep.
    unhide DJ. zstep. hide DJ.
     
    sh_rd0 SHZ. zstep. replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
    zstep. if_false.
    zstep. unhide DJ. zstep. hide DJ. zstep. zstep.
     
    eapply rw_C2_le2A in CBB;
      [| first [apply (ZdPrimeKitA.dp_bb_store bb bv put value) | apply (dp_bb_storeM bb bv put value)
               | apply (dp_bb_storeA bb bv put value)]; lia].
    replace (put + bv) with (bv + put) in CBV by lia.
    try (replace (SV + 0) with SV by lia).
    eapply K; eassumption. }
  destruct (Z_lt_ge_dec (16 - bv) bits) as [PL|PG].
  - brF_t K0. clear K0.
    assert (EQ : put = 16 - bv) by (subst put; destruct (Z.ltb_spec bits (16 - bv)); lia). rewrite EQ in TAIL.
    exact (TAIL _).
  - brF_f K0. clear K0. zstep.
    assert (EQ : put = bits) by (subst put; destruct (Z.ltb_spec bits (16 - bv)); lia). rewrite EQ in TAIL.
    exact (TAIL _).
Qed.



Lemma apr_back_moreA : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31 : word)
    (bits value put : Z),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
  0 <= put <= bits -> bits <= 16 -> -2 ^ 31 <= value < 2 ^ 31 -> bits - put <> 0 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 (Z.shiftr value put)) (Z_to_bv 64 put) (Z_to_bv 64 0)
             x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 (Z_to_bv 64 (bits - put)) x28 x29 x30 x31)
        F (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_deflatePrime + 0x300)) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 value) (Z_to_bv 64 put) x10 x11 x12 x13 x14 x15 x16 x17
             x18 x19 x20 x21 x22 x23 x24 x25 x26 (Z_to_bv 64 bits) x28 x29 x30 x31)
        F (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdPrimeA1.A_DPR_RA) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).
Proof.
  intros RNG Q m F fc x1 x2 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
    x28 x29 x30 x31 bits value put RIMG PR BR VR NZ K.
  unfold A_DPR_RA.
  zstep. zstep. zstep. rewrite ?(ZdPrimeKitA.swrap_id32 (bits - put)) by lia. rewrite ?(ZdPrimeKitA.dp_sraw value put), ?(dp_srawM value put) by lia.
  zstep. brF_t B0. clear B0. exact K.
Qed.

 
Lemma apr_back_doneA : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31 : word)
    (bits value put : Z),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
  0 <= put <= bits -> bits <= 16 -> -2 ^ 31 <= value < 2 ^ 31 -> bits - put = 0 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 (Z.shiftr value put)) (Z_to_bv 64 put) (Z_to_bv 64 0)
             x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 (Z_to_bv 64 (bits - put)) x28 x29 x30 x31)
        F (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_deflatePrime + 0x294)) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 value) (Z_to_bv 64 put) x10 x11 x12 x13 x14 x15 x16 x17
             x18 x19 x20 x21 x22 x23 x24 x25 x26 (Z_to_bv 64 bits) x28 x29 x30 x31)
        F (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdPrimeA1.A_DPR_RA) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).
Proof.
  intros RNG Q m F fc x1 x2 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
    x28 x29 x30 x31 bits value put RIMG PR BR VR Z0 K.
  unfold A_DPR_RA.
  zstep. zstep. zstep. rewrite ?(ZdPrimeKitA.swrap_id32 (bits - put)) by lia. rewrite ?(ZdPrimeKitA.dp_sraw value put), ?(dp_srawM value put) by lia.
  zstep. brF_f B0. clear B0. zstep. exact K.
Qed.

End Walk.
