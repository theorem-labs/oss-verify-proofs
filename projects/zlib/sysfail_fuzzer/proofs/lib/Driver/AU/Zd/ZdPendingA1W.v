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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import A_drkStmtS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import ZdPendingA1.

 
Local Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_dkitF.shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_rd H k := A_u16.shz_rd H k.
Local Ltac hide H := let T := type of H in change (id T) in H.
Local Ltac unhide H := unfold id in H.

 
Lemma land3A : forall x, 0 <= x -> x mod 4 = 0 -> Z.land x 3 = 0.
Proof. intros x H Hm. change 3 with (Z.ones 2). rewrite Z.land_ones by lia. change (2 ^ 2) with 4. exact Hm. Qed.


Section Walk.
Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.

Lemma apd_walkA : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S pc bc : Z)
    (Q : machine_state -> Prop) (m : mem) (za zf st pend bv : Z) (jp jb : word)
    (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdPendingA1.apdA_geo sp lo pv S pc bc -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdPendingA1.apdA_fp RNG sp pv S pc bc -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m lo sp -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m -> rt_cellsA m ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (pv + 56) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 S); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 za); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 zf)] ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m S [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 pv); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 st)] ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (S + 40) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 pend)] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (S + 5940) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 bv)] ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m pc [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 jp] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m bc [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 jb] ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m pv 112 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m S 5968 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m pc 4 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m bc 4 ->
  0 < za < 2 ^ 64 -> 0 < zf < 2 ^ 64 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_drkStmtS.drk_status_ok st -> -2 ^ 31 <= bv < 2 ^ 31 -> 0 <= pend < 2 ^ 32 ->
  (forall (m' : mem) (y5 y11 y12 y13 y14 y15 y16 y17 : word),
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(sp - 16, sp); (pc, pc + 4); (bc, bc + 4)] m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' -> rt_cellsA m' ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' lo sp ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' pc [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 pend)] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' bc [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 bv)] ->
     Q (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 (Z_to_bv 64 sp) x3 x4 y5 x6 x7 x8 x9 (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc x1) fc None m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS))) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 pc) (Z_to_bv 64 bc) x13 x14 x15 x16 x17
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdPendingA1.A_DPD) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).
Proof.
  intros RNG F fc sp lo pv S pc bc Q m za zf st pend bv jp jb x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21
    x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 GEO FP ST MI RT ZS SC C40 C5940 CPC CBC SZP SZS ZPC ZBC ZA ZF SOK BVR PND K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & PI & LI
                   & PCI & PC4 & PCM & PCK & PCV & PCS & BCI & BC4 & BCM & BCK & BCV & BCS & PCB).
  

  hide PVA. hide SA. hide PS. hide PCK. hide PCV. hide PCS. hide BCK. hide BCV. hide BCS. hide PCB.
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS & RPC & RPCS & RBC & RBCS).
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in GOT, SHV.
  unfold A_DPD in *.
  destruct (shz4_byteA m pc PC4 ltac:(clear - PCI; lia) ZPC) as (r1 & R1 & UPC). hide R1.
  destruct (shz4_byteA m bc BC4 ltac:(clear - BCI; lia) ZBC) as (r2 & R2 & UBC). hide R2.
  clear ZPC ZBC.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM, PCM, BCM.
  hide PVM. hide SM. hide PCM. hide BCM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  unfold shz0 in SZP, SZS. rewrite (nshz_al pv 112) in SZP by (clear - PV0 PV8; Z.div_mod_to_equations; lia).
  rewrite (nshz_al S 5968) in SZS by (clear - S0 S8; Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (5968 / 8)) with 746%nat in SZS.
  unfold shadow_of in SZP, SZS, RPVS, RSS, UPC, UBC, RPCS, RBCS. unfold SHB in SZP, SZS, RPVS, RSS, SHV, UPC, UBC, RPCS, RBCS.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (unhide PVM; clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 5968 <= 2 ^ 47) by (unhide SM; clear - S0 SM; lia).
  assert (PCR : 0 < pc /\ pc + 4 <= 2 ^ 47) by (unhide PCM; clear - PCI PCM; lia).
  assert (BCR : 0 < bc /\ bc + 4 <= 2 ^ 47) by (unhide BCM; clear - BCI BCM; lia).
  assert (SPS : 2147450880 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= 17592186044416 + 2147450880)
    by (clear - PVR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SSS : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 746 <= 17592186044416 + 2147450880)
    by (clear - SR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SCS : 2147450880 <= Z.shiftr pc 3 + 2147450880 /\ Z.shiftr pc 3 + 2147450880 + 1 <= 17592186044416 + 2147450880)
    by (clear - PCR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SBS : 2147450880 <= Z.shiftr bc 3 + 2147450880 /\ Z.shiftr bc 3 + 2147450880 + 1 <= 17592186044416 + 2147450880)
    by (clear - BCR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  set (SVC := Z.shiftr pc 3 + 2147450880) in *.
  assert (ESVC : id (SVC = Z.shiftr pc 3 + 2147450880)) by reflexivity. clearbody SVC.
  set (SVB := Z.shiftr bc 3 + 2147450880) in *.
  assert (ESVB : id (SVB = Z.shiftr bc 3 + 2147450880)) by reflexivity. clearbody SVB.
  assert (STR : -2 ^ 31 <= st < 2 ^ 31) by (unfold drk_status_ok in SOK; cbn [In] in SOK; clear - SOK; lia).
   
  assert (DJ1 : pc + 4 <= SVP \/ SVP + 14 <= pc) by (unhide PCM; clear - PCM SPS; lia).
  assert (DJ2 : pc + 4 <= SVS \/ SVS + 746 <= pc) by (unhide PCM; clear - PCM SSS; lia).
  assert (DJ3 : pc + 4 <= SVB \/ SVB + 1 <= pc) by (unhide PCM; clear - PCM SBS; lia).
  assert (DJ4 : pc + 4 <= SVC \/ SVC + 1 <= pc) by (unhide PCM; clear - PCM SCS; lia).
  hide DJ1. hide DJ2. hide DJ3. hide DJ4.
   
  assert (DJB1 : bc + 4 <= SVP \/ SVP + 14 <= bc) by (unhide BCM; clear - BCM SPS; lia).
  assert (DJB2 : bc + 4 <= SVS \/ SVS + 746 <= bc) by (unhide BCM; clear - BCM SSS; lia).
  assert (DJB3 : bc + 4 <= SVC \/ SVC + 1 <= bc) by (unhide BCM; clear - BCM SCS; lia).
  assert (DJB4 : bc + 4 <= SVB \/ SVB + 1 <= bc) by (unhide BCM; clear - BCM SBS; lia).
  hide DJB1. hide DJB2. hide DJB3. hide DJB4.
  assert (LPC : Z.land pc 7 = pc mod 8) by (apply land7A; clear - PCR; lia).
  assert (LBC : Z.land bc 7 = bc mod 8) by (apply land7A; clear - BCR; lia).
  pose proof (munch_refl [(sp - 16, sp); (pc, pc + 4); (bc, bc + 4)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  

   
  zstep. carve_frame 16%nat ST. unhide PVA. unhide SA. unhide PCK. unhide BCK. zstep.
  hide PVA. hide SA. hide PCK. hide BCK.
  zstep. zstep. brF_f K0. clear K0.
   
  zstep. zstep. zstep. rewrite (land7_mod8 pv) by lia. brF_f KU0. clear KU0.
   
   
  do 6 zstep. sh_atx ESVP SVP pv (pv + 64) 8. sh_rd SZP 8.
  zstep. zstep. if_false. zstep. zstep. brF_f K1. clear K1.
   
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 72) 9. sh_rd SZP 9.
  zstep. zstep. if_false. zstep. zstep. brF_f K2. clear K2.
   
   
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 56) 7. sh_rd SZP 7.
  zstep. zstep. if_false. zstep. zstep. brF_f K3. clear K3.
   
  zstep. zstep. rewrite (land7_mod8 S) by lia. brF_f KU1. clear KU1.
   
  zstep. zstep. replace (Z.shiftr S 3 + 2147450880) with (SVS + 0) by (unfold id in ESVS; rewrite ESVS; lia).
  sh_rd SZS 0. zstep. zstep. if_false. zstep. zstep. brF_t K4. clear K4.
   
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 8) 1. sh_rd SZS 1. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false. zstep. rewrite (sx32_small st) by lia.
   
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M0 _) =>
    assert (TAIL : forall a5' t0' : word,
      evtF psegsAUS RNG Q
        (MS (mkR x1 (Z_to_bv 64 (sp + -16)) x3 x4 t0' x6 x7 x8 x9 (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 pc) (Z_to_bv 64 bc)
                 (Z_to_bv 64 (-2)) (Z_to_bv 64 st) a5' (Z_to_bv 64 2147450880) (Z_to_bv 64 (SVP + 7))
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (Z_to_bv 64 (AddrAUS.f_deflatePending + 0xe4)) fc None M0 (seg_rom psegsAUS)))
  end.
  { intros a5' t0'.
     
    zstep. brF_f K5. clear K5.
    sh_rd SZP 7. zstep. zstep. if_false. zstep.
    

    zstep. brF_f KU2. clear KU2.
    zstep. zstep. rewrite (land7_mod8 S) by lia. brF_f KU3. clear KU3.
    zstep. zstep. rewrite (land3A bc) by lia. brF_f KU4. clear KU4.
    zstep. zstep. zstep.
     
    zstep. zstep. sh_atx ESVS SVS S (S + 5940) 742. sh_rd SZS 742. zstep.
    replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
    zstep. if_false.
    zstep. zstep. replace (Z.shiftr bc 3 + 2147450880) with (SVB + 0) by (unfold id in ESVB; rewrite ESVB; lia).
    pose proof (u8ro_read psegsAUS _ _ _ 0 (Z_to_bv 8 r2) (wa (SVB + 0)) UBC eq_refl ltac:(lia) eq_refl) as RDBC.
    zstep. rewrite (A_flag.sxb_small r2) by (unhide R2; clear - R2; lia). zstep. rewrite (sx32_small bv) by lia. zstep.
     
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M1 _) =>
      assert (TAIL2 : forall a5'' : word,
        evtF psegsAUS RNG Q
          (MS (mkR x1 (Z_to_bv 64 (sp + -16)) x3 x4 t0' x6 x7 x8 x9 (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 pc) (Z_to_bv 64 bc)
                   (Z_to_bv 64 bv) (Z_to_bv 64 r2) a5'' (Z_to_bv 64 2147450880) (Z_to_bv 64 (SVP + 7))
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (Z_to_bv 64 (AddrAUS.f_deflatePending + 0x138)) fc None M1 (seg_rom psegsAUS)))
    end.
    { intros a5''.
      

      unhide BCK. unhide BCV. unhide BCS. unhide PCB. unhide DJB1. unhide DJB2. unhide DJB3. unhide DJB4. zstep.
      hide BCK. hide BCV. hide BCS. hide PCB. hide DJB1. hide DJB2. hide DJB3. hide DJB4. zstep. brF_f K6. clear K6.
      sh_rd SZP 7. zstep. zstep. if_false. zstep.
      

      zstep. brF_f KU5. clear KU5.
      zstep. zstep. rewrite (land7_mod8 S) by lia. brF_f KU6. clear KU6.
      zstep. zstep. rewrite (land3A pc) by lia. brF_f KU7. clear KU7.
      zstep. zstep. zstep. sh_atx ESVS SVS S (S + 40) 5. sh_rd SZS 5.
      zstep. zstep. if_false.
       
      zstep. zstep. replace (Z.shiftr pc 3 + 2147450880) with (SVC + 0) by (unfold id in ESVC; rewrite ESVC; lia).
      pose proof (u8ro_read psegsAUS _ _ _ 0 (Z_to_bv 8 r1) (wa (SVC + 0)) UPC eq_refl ltac:(lia) eq_refl) as RDPC.
      zstep. rewrite (A_flag.sxb_small r1) by (unhide R1; clear - R1; lia). zstep. zstep.
       
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M2 _) =>
        assert (TAIL3 : forall a3'' : word,
          evtF psegsAUS RNG Q
            (MS (mkR x1 (Z_to_bv 64 (sp + -16)) x3 x4 t0' x6 x7 x8 x9 (Z_to_bv 64 pend) (Z_to_bv 64 pc) (Z_to_bv 64 r1)
                     a3'' (Z_to_bv 64 r2) a5'' (Z_to_bv 64 2147450880) (Z_to_bv 64 (SVP + 7))
                     x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                F (Z_to_bv 64 (AddrAUS.f_deflatePending + 0x188)) fc None M2 (seg_rom psegsAUS)))
      end.
      { intros a3''.
         
        zstep. zstep. zstep. zstep.
        assert (E32 : Z.shiftr pend 32 = 0) by (rewrite Z.shiftr_div_pow2 by lia; apply Z.div_small; lia).
        rewrite ?E32.
        change (Z.b2z (0 <? 1) + -1) with 0.
        change (0 mod 18446744073709551616) with 0.
        rewrite ?Z.lor_0_l.
         
        unhide PCK. unhide PCB. zstep. hide PCK. hide PCB. zstep.
        change (Z.land 0 18446744073709551611) with 0.
        zstep. zstep. release_frame FR ST sp.
        zstep.
        apply evtF_done.
        try (match goal with |- context [Z_to_bv 64 (?a + 16)] => replace (a + 16) with sp by lia end).
        eapply K; try eassumption.
        eapply A_dkitF.rt_cellsA_hiW; [exact RT | eassumption | eassumption |].
        repeat (apply Forall_cons; [cbn [fst]; lia|]). apply Forall_nil. }
      unhide R1. destruct R1 as [E1|(P8 & R1)].
      - subst r1. brF_f K7. clear K7. apply TAIL3.
      - brF_t K7. clear K7. zstep. zstep. zstep. rewrite LPC, P8, (blt3A r1 R1). apply TAIL3. }
    unhide R2. destruct R2 as [E2|(B8 & R2)].
    - subst r2. brF_f K6. clear K6. apply TAIL2.
    - brF_t K6. clear K6. zstep. zstep. zstep. rewrite LBC, B8, (blt3A r2 R2). apply TAIL2. }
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
