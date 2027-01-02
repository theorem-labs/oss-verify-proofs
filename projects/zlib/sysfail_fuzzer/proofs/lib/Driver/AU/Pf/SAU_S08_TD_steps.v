(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU SAUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_tr_regs SAU_S08_TDB_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hclearA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require dsl_hclear_segA_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation lregsSAU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpInv.lregsSAU.
#[local] Abbreviation actxA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.actxA.
#[local] Abbreviation V_A := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.V_A.
#[local] Abbreviation ac_sp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ac_sp.
#[local] Abbreviation ac_gp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ac_gp.
#[local] Abbreviation ac_fr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ac_fr.
#[local] Abbreviation evtF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation MS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS.
#[local] Abbreviation seg_rom := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom.
#[local] Abbreviation ret_pc_even := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc_even.
#[local] Abbreviation mem_inv := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv.
#[local] Abbreviation hclr_mem := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hclearA.hclr_mem.
#[local] Abbreviation A_DSL_HCLEAR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hclearA.A_DSL_HCLEAR.
#[local] Abbreviation A_DEFLATE_END := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hclearA.A_DEFLATE_END.
#[local] Abbreviation A_INFLATE_END := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hclearA.A_INFLATE_END.
#[local] Abbreviation A_GZCLOSE := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.dsl_hclear_segA_r2.A_GZCLOSE.

Section TrTDS.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Hypothesis HCLR : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.dsl_hclear_segA_r2.dsl_hclear_segA_r2_stmt rc.

  Definition hcl_pre (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (m : word -> option byte) (SP V lo i : Z) (v : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.vmc) (kd p n : Z) : Prop :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VAT OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m V v /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.vmc_wf v /\ V mod 8 = 0 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng V OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VSIZE /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= V /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m
    /\ 0 <= i < 16 /\ nth_error (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_h v) (Z.to_nat i) = Some (kd, p, n)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m V OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VSIZE /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hclearA.vhull_ok RNG m V
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m lo SP /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP <= lo /\ lo <= SP - 4128 /\ V + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VSIZE <= lo /\ SP mod 16 = 0 /\ SP <= 2 ^ 47
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m SP 4128
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG lo (SP - lo) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo)) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG V OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VSIZE /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of V) (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz V OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VSIZE)).

  

Lemma SAU_tr_TD2_step : forall (RNG : footprint) (Q : machine_state -> Prop) (F : actxA) (SPE lo i : Z) (v : vmc)
      (kd p n : Z) (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x22 x24 x28 x29 x30 x31 : word),
    hcl_pre RNG m (ac_sp F) (V_A F) lo i v kd p n ->
    (kd = 0 -> forall (m' : word -> option byte) (y10 y11 y12 y13 y14 : word),
       VAT psegsAUS m' (V_A F) v ->
       munch [(V_A F + VH_OFF + 24 * i, V_A F + VH_OFF + 24 * i + 24); (ac_sp F - 32, ac_sp F)] m m' ->
       wmono psegsAUS m m' -> mem_inv psegsAUS m' -> stk psegsAUS m' lo (ac_sp F) ->
       evtF psegsAUS RNG Q (MS (lregsSAU F SPE (wz SAU_TD2_TAIL) x5 x6 x7 y10 y11 y12 y13 y14 x15 x16 x17
                                  (wz i) x22 x24 x28 x29 x30 x31)
                            FR (wz SAU_TD2_TAIL) fc None m' (seg_rom psegsAUS))) ->
    (kd <> 0 -> kd <> 3 -> kd <> 4 -> kd <> 5 -> forall (m' : word -> option byte) (y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       hclr_mem (V_A F) i (ac_sp F) lo v m m' ->
       evtF psegsAUS RNG Q (MS (lregsSAU F SPE (wz SAU_TD2_TAIL) y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17
                                  (wz i) x22 x24 y28 y29 y30 y31)
                            FR (wz SAU_TD2_TAIL) fc None m' (seg_rom psegsAUS))) ->
    (kd = 3 -> forall (m' : word -> option byte) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       hclr_mem (V_A F) i (ac_sp F) lo v m m' ->
       evtF psegsAUS RNG Q (MS (lregsSAU F SPE (wz SAU_TD2_TAIL) y5 y6 y7 (wz p) y11 y12 y13 y14 y15 y16 y17
                                  (wz i) x22 x24 y28 y29 y30 y31)
                            FR (wz A_DEFLATE_END) fc None m' (seg_rom psegsAUS))) ->
    (kd = 4 -> forall (m' : word -> option byte) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       hclr_mem (V_A F) i (ac_sp F) lo v m m' ->
       evtF psegsAUS RNG Q (MS (lregsSAU F SPE (wz SAU_TD2_TAIL) y5 y6 y7 (wz p) y11 y12 y13 y14 y15 y16 y17
                                  (wz i) x22 x24 y28 y29 y30 y31)
                            FR (wz A_INFLATE_END) fc None m' (seg_rom psegsAUS))) ->
    (kd = 5 -> forall (m' : word -> option byte) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       hclr_mem (V_A F) i (ac_sp F) lo v m m' ->
       evtF psegsAUS RNG Q (MS (lregsSAU F SPE (wz SAU_TD2_TAIL) y5 y6 y7 (wz p) y11 y12 y13 y14 y15 y16 y17
                                  (wz i) x22 x24 y28 y29 y30 y31)
                            FR (wz A_GZCLOSE) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (lregsSAU F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (wz i) x22 x24 x28 x29 x30 x31)
                         FR (wz SAU_TD2_STEP) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros PRE KA KB KC KD KE.
    destruct PRE as (V0 & WF & VA & VR & VI & MI & IR & NTH & RT & SZV & VHU & ST & LOA & LOS & VLO & SP16 & SP47 & SZS & FSTK & FIMG
                     & FV & FVS).
    unfold lregsSAU in *.
    apply (SAU_tr_TD2_call RNG Q (ac_sp F) (ac_gp F) SPE (V_A F) (ac_fr F) i m FR fc x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x22 x24 x28 x29 x30 x31).
    unfold lregs0SAU. change SAU_HCLEAR with A_DSL_HCLEAR.
    eapply (HCLR Q RNG (V_A F) i (ac_sp F) lo v kd p n m FR fc); try eassumption.
    - intros E0 m' y10 y11 y12 y13 y14 V' MU' WM' MI' ST'. rewrite (ret_pc_even SAU_TD2_TAIL); [| unfold SAU_TD2_TAIL; lia| reflexivity].
      exact (KA E0 m' y10 y11 y12 y13 y14 V' MU' WM' MI' ST').
    - intros N0 N3 N4 N5 m' y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 HM. rewrite (ret_pc_even SAU_TD2_TAIL); [| unfold SAU_TD2_TAIL; lia| reflexivity].
      exact (KB N0 N3 N4 N5 m' y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 HM).
  Qed.

   
Lemma SAU_tr_TD1_step : forall (RNG : footprint) (Q : machine_state -> Prop) (F : actxA) (SPE lo k i : Z) (v : vmc)
      (kd p n : Z) (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word),
    hcl_pre RNG m (ac_sp F) (V_A F) lo i v kd p n -> 1 <= k <= 64 ->
    (kd <> k -> forall y10 : word,
       evtF psegsAUS RNG Q (MS (lregsSAU F SPE x1 x5 x6 x7 y10 x11 x12 x13 x14 x15 x16 x17
                                  (wz i) (wz k) (wz (V_A F + 192 + 24 * i)) x28 x29 x30 x31)
                            FR (wz SAU_TD_ITAIL) fc None m (seg_rom psegsAUS))) ->
    (kd = k -> k <> 3 -> k <> 4 -> k <> 5 -> forall (m' : word -> option byte) (y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       hclr_mem (V_A F) i (ac_sp F) lo v m m' ->
       evtF psegsAUS RNG Q (MS (lregsSAU F SPE (wz SAU_TD_ITAIL) y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17
                                  (wz i) (wz k) (wz (V_A F + 192 + 24 * i)) y28 y29 y30 y31)
                            FR (wz SAU_TD_ITAIL) fc None m' (seg_rom psegsAUS))) ->
    (kd = k -> k = 3 -> forall (m' : word -> option byte) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       hclr_mem (V_A F) i (ac_sp F) lo v m m' ->
       evtF psegsAUS RNG Q (MS (lregsSAU F SPE (wz SAU_TD_ITAIL) y5 y6 y7 (wz p) y11 y12 y13 y14 y15 y16 y17
                                  (wz i) (wz k) (wz (V_A F + 192 + 24 * i)) y28 y29 y30 y31)
                            FR (wz A_DEFLATE_END) fc None m' (seg_rom psegsAUS))) ->
    (kd = k -> k = 4 -> forall (m' : word -> option byte) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       hclr_mem (V_A F) i (ac_sp F) lo v m m' ->
       evtF psegsAUS RNG Q (MS (lregsSAU F SPE (wz SAU_TD_ITAIL) y5 y6 y7 (wz p) y11 y12 y13 y14 y15 y16 y17
                                  (wz i) (wz k) (wz (V_A F + 192 + 24 * i)) y28 y29 y30 y31)
                            FR (wz A_INFLATE_END) fc None m' (seg_rom psegsAUS))) ->
    (kd = k -> k = 5 -> forall (m' : word -> option byte) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       hclr_mem (V_A F) i (ac_sp F) lo v m m' ->
       evtF psegsAUS RNG Q (MS (lregsSAU F SPE (wz SAU_TD_ITAIL) y5 y6 y7 (wz p) y11 y12 y13 y14 y15 y16 y17
                                  (wz i) (wz k) (wz (V_A F + 192 + 24 * i)) y28 y29 y30 y31)
                            FR (wz A_GZCLOSE) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (lregsSAU F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17
                               (wz i) (wz k) (wz (V_A F + 192 + 24 * i)) x28 x29 x30 x31)
                         FR (wz SAU_TD_ISTEP) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros PRE KR KA KB KC KD KE.
    pose proof PRE as (V0 & WF & VA & VR & VI & MI & IR & NTH & RT & SZV & VHU & ST & LOA & LOS & VLO & SP16 & SP47 & SZS & FSTK & FIMG
                     & FV & FVS).
    unfold lregsSAU in *.
    apply (SAU_tr_TD1_call RNG Q (ac_sp F) (ac_gp F) SPE (V_A F) (ac_fr F) k i v kd p n m FR fc x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31).
    - exact VI.
    - lia.
    - exact V0.
    - exact WF.
    - exact FV.
    - exact MI.
    - exact IR.
    - exact NTH.
    - exact KR.
    - intros NK y10. unfold lregs0SAU. exact (KA NK y10).
    - intros EK. subst kd. unfold lregs0SAU. change SAU_HCLEAR with A_DSL_HCLEAR.
      eapply (HCLR Q RNG (V_A F) i (ac_sp F) lo v k p n m FR fc); try eassumption.
      + intros E0. exfalso. lia.
      + intros _ N3 N4 N5 m' y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 HM. rewrite (ret_pc_even SAU_TD_ITAIL); [| unfold SAU_TD_ITAIL; lia| reflexivity].
        exact (KB eq_refl N3 N4 N5 m' y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 HM).
      + intros E3 m' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 HM. exact (KC eq_refl E3 m' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 HM).
      + intros E4 m' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 HM. exact (KD eq_refl E4 m' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 HM).
      + intros E5 m' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 HM. exact (KE eq_refl E5 m' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 HM).
  Qed.
End TrTDS.
