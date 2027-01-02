(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS DslZlibDS.
Import -(notations) DslZlibS.
Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DriverD DslMonad DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SpinePure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import HclearListS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCloseS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import U_dsl_hclear_seg_SU U_dsl_hclear_seg_SU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU SUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require kill_stmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ExitKitUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import P_fr_lib P_fr_td.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require Import SU_S08_TD.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Definition td_entrySU (k : Z) : Z := if k =? 3 then SU_DEFLATE_END else if k =? 4 then SU_INFLATE_END else SU_GZCLOSE.

Local Ltac unf_td := unfold lregsSU, slregsSU, KLink.wz, SU_VH_OFF, SU_VH_END, SU_TD_HEAD, SU_TD_OHEAD, SU_TD_ISTEP, SU_TD_ITAIL,
  SU_TD_OTAIL, SU_TD2_STEP, SU_TD2_TAIL, SU_E0 in *.

 
 
 
Section TdWalkSU.
  Context {rc : runConstT}.

   
  Lemma frag_TD_head_proofSU : frag_TD_head_stmtSU.
  Proof using.
    unfold frag_TD_head_stmtSU. intros. unf_td.
    zstep. zstep. zstep. zstep. apply evt_done. reflexivity.
  Qed.

   
  Lemma frag_TD_ohead_proofSU : frag_TD_ohead_stmtSU.
  Proof using.
    unfold frag_TD_ohead_stmtSU. intros. unf_td.
    zstep. zstep. zstep. apply evt_done. reflexivity.
  Qed.

   
  Lemma frag_TD_itail_proofSU : frag_TD_itail_stmtSU.
  Proof using.
    unfold frag_TD_itail_stmtSU. intros F rep k i m x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 FR fc SP0 SPB IR.
    unfold SU_TR_FRAME in SPB. unf_td.
    zstep. zstep. zstep.
    destruct (Z.eq_dec (i + 1) 16) as [E16|N16].
    - br_f Br. clear Br. apply evt_done.
      match goal with |- context [bv_swrap 32 (i + 1)] => rewrite (swrap32_id (i + 1)) by lia | _ => idtac end.
      rewrite E16. replace (ac_sp F + 624 + 24 * i + 24) with (ac_sp F + 624 + 24 * 16) by lia. reflexivity.
    - br_t Br. clear Br. apply evt_done.
      match goal with |- context [bv_swrap 32 (i + 1)] => rewrite (swrap32_id (i + 1)) by lia | _ => idtac end.
      rewrite (proj2 (Z.ltb_lt (i + 1) 16) ltac:(lia)).
      replace (ac_sp F + 624 + 24 * i + 24) with (ac_sp F + 624 + 24 * (i + 1)) by lia. reflexivity.
  Qed.

   
  Lemma frag_TD_otail_proofSU : frag_TD_otail_stmtSU.
  Proof using.
    unfold frag_TD_otail_stmtSU. intros F rep k m x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x27 x28 x29 x30 x31 FR fc KR. unf_td.
    zstep. match goal with |- context [bv_swrap 32 ?e] => rewrite (swrap32_id e) by lia | _ => idtac end.
    try (replace (k + -1) with (k - 1) by lia).
    zstep. destruct (Z.eq_dec k 1) as [E1|N1].
    - br_f Br. clear Br. zstep. apply evt_done. subst k. reflexivity.
    - br_t Br. clear Br. apply evt_done. rewrite (proj2 (Z.ltb_lt 1 k) ltac:(lia)). reflexivity.
  Qed.

   
  Lemma frag_TD2_tail_proofSU : frag_TD2_tail_stmtSU.
  Proof using.
    unfold frag_TD2_tail_stmtSU. intros F rep i m x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x25 x27 x28 x29 x30 x31 FR fc IR. unf_td.
    zstep. match goal with |- context [bv_swrap 32 ?e] => rewrite (swrap32_id e) by lia | _ => idtac end.
    zstep. destruct (Z.eq_dec (i + 1) 16) as [E16|N16].
    - br_f Br. clear Br. apply evt_done. rewrite E16. reflexivity.
    - br_t Br. clear Br. apply evt_done. rewrite (proj2 (Z.ltb_lt (i + 1) 16) ltac:(lia)). reflexivity.
  Qed.

   
  Lemma tr_TD_istepSU : forall (Q : machine_state -> Prop) (SPF rep k i : Z) (v : vmc) (kd p n : Z) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32) (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word),
    AddrUS.img_hi <= SPF -> SPF + SU_TR_FRAME <= 2^64 -> SPF mod 16 = 0 -> 1 <= k <= 64 -> 0 <= i < 16 ->
    VAT psegsUS m (SPF + SU_V_OFF) v -> vmc_wf v -> mem_inv psegsUS m -> nth_error (mv_h v) (Z.to_nat i) = Some (kd, p, n) ->
    (kd <> k -> forall y10 : word,
       evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 y10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 i) (Z_to_bv 64 k)
                            (Z_to_bv 64 (SPF + SU_VH_OFF + 24 * i)) x28 x29 x30 x31)
                        F (Z_to_bv 64 SU_TD_ITAIL) fc None m (seg_rom psegsUS))) ->
    (kd = k -> k <> 3 -> k <> 4 -> k <> 5 -> forall (m' : word -> option byte) (y11 y12 y13 : word),
       VAT psegsUS m' (SPF + SU_V_OFF) (set_h v (hclear_list (mv_h v) (Z.to_nat i))) ->
       munch [(SPF + SU_VH_OFF + 24 * i, SPF + SU_VH_OFF + 24 * i + 24)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       evt psegsUS Q (MS (slregsSU SPF rep (Z_to_bv 64 SU_TD_ITAIL) x3 x4 x5 x6 x7 (Z_to_bv 64 p) y11 y12 y13 x14 x15 x16 x17
                            (Z_to_bv 64 i) (Z_to_bv 64 k) (Z_to_bv 64 (SPF + SU_VH_OFF + 24 * i)) x28 x29 x30 x31)
                        F (Z_to_bv 64 SU_TD_ITAIL) fc None m' (seg_rom psegsUS))) ->
    (kd = k -> k = 3 \/ k = 4 \/ k = 5 -> forall (m' : word -> option byte) (y11 y12 y13 : word),
       VAT psegsUS m' (SPF + SU_V_OFF) (set_h v (hclear_list (mv_h v) (Z.to_nat i))) ->
       munch [(SPF + SU_VH_OFF + 24 * i, SPF + SU_VH_OFF + 24 * i + 24)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       evt psegsUS Q (MS (slregsSU SPF rep (Z_to_bv 64 SU_TD_ITAIL) x3 x4 x5 x6 x7 (Z_to_bv 64 p) y11 y12 y13 x14 x15 x16 x17
                            (Z_to_bv 64 i) (Z_to_bv 64 k) (Z_to_bv 64 (SPF + SU_VH_OFF + 24 * i)) x28 x29 x30 x31)
                        F (Z_to_bv 64 (td_entrySU k)) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 i) (Z_to_bv 64 k)
                          (Z_to_bv 64 (SPF + SU_VH_OFF + 24 * i)) x28 x29 x30 x31)
                    F (Z_to_bv 64 SU_TD_ISTEP) fc None m (seg_rom psegsUS)).
  Proof using.
    intros until x31. intros SP0 SPB SP16 KR IR V WF MI NTH KA KB KC.
    unfold SU_TR_FRAME, SU_V_OFF, SU_VH_OFF in *. unfold slregsSU, SU_VH_END, SU_TD_ISTEP, SU_TD_ITAIL in *.
    pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF.
    pose proof (proj1 (Forall_forall _ _) HWF _ (nth_error_In _ _ NTH)) as EWF. cbn in EWF. unfold zi31, zu64 in EWF.
    pose proof V as V0.
    apply (proj1 (VAT_hsplit psegsUS m (SPF + 432) v HL)) in V. destruct V as (VLO & VH & VHI).
    destruct (nth_error_split _ _ _ NTH) as (pre & post & EHS & LPRE). rewrite EHS in VH.
    apply (proj1 (hcells_split3 psegsUS m (SPF + 432 + 192) pre (kd, p, n) post)) in VH. destruct VH as (VH1 & VE & VH2).
    rewrite LPRE, Z2Nat.id in VE by lia. unfold hcell in VE.
    replace (SPF + 432 + 192 + 24 * i) with (SPF + 624 + 24 * i) in VE by lia.
    remember (SPF + 624 + 24 * i) as hA eqn:EhA.
     
    zstep. rewrite (sx32_small kd) by lia. zstep.
    destruct (Z.eq_dec kd k) as [EK|NK].
    2:{ br_t Br. clear Br. apply (KA NK). }
    br_f Br. clear Br. subst kd.
     
    zstep. zstep. zstep. clear VLO VH1 VE VH2 VHI.
    eapply (U_dsl_hclear_seg_SU_proof _ (SPF + 432) i v k p n m F fc);
      [exact V0| exact WF| lia| lia| unfold VSIZE; lia| exact MI| lia| exact NTH| | | | |].
    - intros E0. exfalso. lia.
    - intros _ N3 N4 N5 m' y11 y12 y13 V' MU' WM' MI'. unfold VH_OFF in MU'. subst hA.
      rewrite (ret_pc_even (addr! (AddrUS.f_target_run + 0xa64))) by lia.
      eapply (KB eq_refl N3 N4 N5);
        [exact V'| replace (SPF + 624 + 24 * i) with (SPF + 432 + 192 + 24 * i) by lia; exact MU'| exact WM'| exact MI'].
    - intros E3 m' y11 y12 y13 V' MU' WM' MI'. unfold VH_OFF in MU'. subst hA. subst k.
      eapply (KC eq_refl (or_introl eq_refl));
        [exact V'| replace (SPF + 624 + 24 * i) with (SPF + 432 + 192 + 24 * i) by lia; exact MU'| exact WM'| exact MI'].
    - intros E4 m' y11 y12 y13 V' MU' WM' MI'. unfold VH_OFF in MU'. subst hA. subst k.
      eapply (KC eq_refl (or_intror (or_introl eq_refl)));
        [exact V'| replace (SPF + 624 + 24 * i) with (SPF + 432 + 192 + 24 * i) by lia; exact MU'| exact WM'| exact MI'].
    - intros E5 m' y11 y12 y13 V' MU' WM' MI'. unfold VH_OFF in MU'. subst hA. subst k.
      eapply (KC eq_refl (or_intror (or_intror eq_refl)));
        [exact V'| replace (SPF + 624 + 24 * i) with (SPF + 432 + 192 + 24 * i) by lia; exact MU'| exact WM'| exact MI'].
  Qed.

   
  Lemma tr_TD2_stepSU : forall (Q : machine_state -> Prop) (SPF rep i : Z) (v : vmc) (kd p n : Z) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32) (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x25 x27 x28 x29 x30 x31 : word),
    AddrUS.img_hi <= SPF -> SPF + SU_TR_FRAME <= 2^64 -> SPF mod 16 = 0 -> 0 <= i < 16 ->
    VAT psegsUS m (SPF + SU_V_OFF) v -> vmc_wf v -> mem_inv psegsUS m -> nth_error (mv_h v) (Z.to_nat i) = Some (kd, p, n) ->
    (kd = 0 -> forall y10 y11 y12 : word,
       evt psegsUS Q (MS (slregsSU SPF rep (Z_to_bv 64 SU_TD2_TAIL) x3 x4 x5 x6 x7 y10 y11 y12 x13 x14 x15 x16 x17 (Z_to_bv 64 i) x25 x27
                            x28 x29 x30 x31)
                        F (Z_to_bv 64 SU_TD2_TAIL) fc None m (seg_rom psegsUS))) ->
    (kd <> 0 -> kd <> 3 -> kd <> 4 -> kd <> 5 -> forall (m' : word -> option byte) (y11 y12 y13 : word),
       VAT psegsUS m' (SPF + SU_V_OFF) (set_h v (hclear_list (mv_h v) (Z.to_nat i))) ->
       munch [(SPF + SU_VH_OFF + 24 * i, SPF + SU_VH_OFF + 24 * i + 24)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       evt psegsUS Q (MS (slregsSU SPF rep (Z_to_bv 64 SU_TD2_TAIL) x3 x4 x5 x6 x7 (Z_to_bv 64 p) y11 y12 y13 x14 x15 x16 x17
                            (Z_to_bv 64 i) x25 x27 x28 x29 x30 x31)
                        F (Z_to_bv 64 SU_TD2_TAIL) fc None m' (seg_rom psegsUS))) ->
    (kd = 3 \/ kd = 4 \/ kd = 5 -> forall (m' : word -> option byte) (y11 y12 y13 : word),
       VAT psegsUS m' (SPF + SU_V_OFF) (set_h v (hclear_list (mv_h v) (Z.to_nat i))) ->
       munch [(SPF + SU_VH_OFF + 24 * i, SPF + SU_VH_OFF + 24 * i + 24)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       evt psegsUS Q (MS (slregsSU SPF rep (Z_to_bv 64 SU_TD2_TAIL) x3 x4 x5 x6 x7 (Z_to_bv 64 p) y11 y12 y13 x14 x15 x16 x17
                            (Z_to_bv 64 i) x25 x27 x28 x29 x30 x31)
                        F (Z_to_bv 64 (td_entrySU kd)) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 i) x25 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 SU_TD2_STEP) fc None m (seg_rom psegsUS)).
  Proof using.
    intros until x31. intros SP0 SPB SP16 IR V WF MI NTH KA KB KC.
    unfold SU_TR_FRAME, SU_V_OFF, SU_VH_OFF in *. unfold slregsSU, SU_VH_END, SU_TD2_STEP, SU_TD2_TAIL in *.
     
    zstep. zstep. zstep.
    eapply (U_dsl_hclear_seg_SU_proof _ (SPF + 432) i v kd p n m F fc);
      [exact V| exact WF| lia| lia| unfold VSIZE; lia| exact MI| lia| exact NTH| | | | |].
    - intros E0 y10 y11 y12.
      rewrite (ret_pc_even (addr! (AddrUS.f_target_run + 0xa88))) by lia. apply (KA E0).
    - intros N0 N3 N4 N5 m' y11 y12 y13 V' MU' WM' MI'. unfold VH_OFF in MU'.
      rewrite (ret_pc_even (addr! (AddrUS.f_target_run + 0xa88))) by lia.
      eapply (KB N0 N3 N4 N5);
        [exact V'| replace (SPF + 624 + 24 * i) with (SPF + 432 + 192 + 24 * i) by lia; exact MU'| exact WM'| exact MI'].
    - intros E3 m' y11 y12 y13 V' MU' WM' MI'. unfold VH_OFF in MU'. subst kd.
      eapply (KC (or_introl eq_refl));
        [exact V'| replace (SPF + 624 + 24 * i) with (SPF + 432 + 192 + 24 * i) by lia; exact MU'| exact WM'| exact MI'].
    - intros E4 m' y11 y12 y13 V' MU' WM' MI'. unfold VH_OFF in MU'. subst kd.
      eapply (KC (or_intror (or_introl eq_refl)));
        [exact V'| replace (SPF + 624 + 24 * i) with (SPF + 432 + 192 + 24 * i) by lia; exact MU'| exact WM'| exact MI'].
    - intros E5 m' y11 y12 y13 V' MU' WM' MI'. unfold VH_OFF in MU'. subst kd.
      eapply (KC (or_intror (or_intror eq_refl)));
        [exact V'| replace (SPF + 624 + 24 * i) with (SPF + 432 + 192 + 24 * i) by lia; exact MU'| exact WM'| exact MI'].
  Qed.
End TdWalkSU.

 
 
 
 
Lemma td_kit_outsideSU : forall (F : actxSU) (W : Z -> Prop) a,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.ExitKitUS.exit_kit_cellsSU a -> pclientSU F W a.
Proof.
  intros F W a Ha.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.ExitKitUS.exit_kit_cells_imgSU a Ha) as (R & N1 & N2 & N3 & N4).
  right; right. split; [first [exact R| (unfold PRELRO_LO, GLOBALS_TOP; lia)]|].
  unfold plib_wSU. tauto.
Qed.

Lemma td_exit_kitSU : forall (F : actxSU) (W : Z -> Prop) (m m' : word -> option byte), presSU F W m m' ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.ExitKitUS.exit_kitSU m ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.ExitKitUS.exit_kitSU m'.
Proof.
  intros F W m m' PR K. apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.ExitKitUS.exit_kitSU_frame m m' K).
  intros a Ha HC. exact (PR a Ha (td_kit_outsideSU F W a HC)).
Qed.

 
Lemma td_ticksSU : forall i (d d' : DS), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePure.hclear_rel i d d' ->
  d_alloc_n d' <= d_alloc_n d + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseM.GZCLOSE_TICKS_S.
Proof.
  intros i d d' R. pose proof R as R0.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePure.hclear_rel_keep in R0.
  destruct R0 as (T & _ & _).
  first [ exact (proj2 T)
        | (eapply Z.le_trans; [exact (proj2 T)|]; apply Z.add_le_mono_l; apply Z.le_refl) ].
Qed.

 
Lemma td1_tailSU : forall k i (d d' : DS) (m' : word -> option byte),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePure.td1_rel k i d d' ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.ExitKitUS.exit_kitSU m' ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePure.td1_rel k i d d'
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.ExitKitUS.exit_kitSU m'
  /\ d_alloc_n d' <= d_alloc_n d + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseM.GZCLOSE_TICKS_S.
Proof.
  intros k i d d' m' R K. split; [exact R|]. split; [exact K|].
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePure.td1_rel in R. revert R.
  match goal with |- (if ?b then _ else _) -> _ => destruct b end; intros R.
  - exact (td_ticksSU i d d' R).
  - subst d'. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseM.GZCLOSE_TICKS_S. lia.
Qed.

Lemma td2_tailSU : forall i (d d' : DS) (m' : word -> option byte),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePure.hclear_rel i d d' ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.ExitKitUS.exit_kitSU m' ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePure.hclear_rel i d d'
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.ExitKitUS.exit_kitSU m'
  /\ d_alloc_n d' <= d_alloc_n d + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseM.GZCLOSE_TICKS_S.
Proof.
  intros i d d' m' R K. split; [exact R|]. split; [exact K|]. exact (td_ticksSU i d d' R).
Qed.

Section TdSU.
  Context {rc : runConstT}.
  #[local] Abbreviation mem := (word -> option byte).
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable librep    : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp        : option DslZlibS.zobj -> Z -> Prop.
  Variable GZCLOSE_STACK_SU : Z.
  Hypothesis LR_FRAME   : LR_FRAME_lawSU librep.
  Hypothesis LR_CLEAR   : LR_CLEAR_lawSU librep.
  Hypothesis LR_KINDS   : LR_KINDS_lawSU gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis LR_HP_NONE : LR_HP_NONE_lawSU hp.
  Hypothesis KILL_SU    : kill_stmtSU.KILL_SU_stmt zkill_def zkill_inf zkill_gz librep hp GZCLOSE_STACK_SU.
  Hypothesis GZS_LE     : 0 <= GZCLOSE_STACK_SU <= GzCloseS.GZCLOSE_STACK_S.

  #[local] Abbreviation KILL := (@z_killS PState bptr zkill_def zkill_inf zkill_gz).
  #[local] Abbreviation MINV := (MemInvSU librep hp).

   
  Lemma td_post_orSU : forall (KF : DS -> DS -> Prop) F LA pv c (dc : DS) (m : mem)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) r s' ms',
    (forall x y, KF x y -> kill_frame x y \/ kill_frame_gz x y) ->
    kill_stmtSU.kill_postPSU librep hp KF F LA pv c dc m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r s' ms' ->
    kill_stmtSU.kill_postPSU librep hp (fun x y => kill_frame x y \/ kill_frame_gz x y) F LA pv c dc m
      ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r s' ms'.
  Proof using.
    intros KF F LA pv c dc m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r s' ms' HK PO.
    unfold kill_stmtSU.kill_postPSU in *.
    destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m' &
                    H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9).
    exists t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m'.
    exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj (HK _ _ H8) H9)))))))).
  Qed.

   
  Lemma td_slotSU : forall F (d : DS) st (m : mem) c i,
    suactx_ok F -> MemInvSUc librep hp F d st m c -> 0 <= i < 16 ->
    vmc_wf c /\ AddrUS.img_hi <= ac_sp F /\ ac_sp F + SU_TR_FRAME <= 2^64 /\ ac_sp F mod 16 = 0
    /\ VAT psegsUS m (ac_sp F + SU_V_OFF) c /\ mem_inv psegsUS m /\ In (nthN (Z.to_N i) (d_h d) h_empty) (d_h d)
    /\ exists kd p n, nth_error (mv_h c) (Z.to_nat i) = Some (kd, p, n)
       /\ kd = h_kind (nthN (Z.to_N i) (d_h d) h_empty) /\ 0 <= kd <= 64
       /\ (kd = K_DEF <-> exists z ds, h_p (nthN (Z.to_N i) (d_h d) h_empty) = Some (ZO_def z ds))
       /\ (kd = K_INF <-> exists z st, h_p (nthN (Z.to_N i) (d_h d) h_empty) = Some (ZO_inf z st))
       /\ (kd = K_GZ <-> exists g, h_p (nthN (Z.to_N i) (d_h d) h_empty) = Some (ZO_gz g)).
  Proof using LR_KINDS.
    intros F d st m c i AOK MC IR.
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CB & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX & G23).
    pose proof AOK as (A16 & ALO & ASTK & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    unfold SU_TR_FRAME, ARM_STACK_SU, SU_DS_FRAME in *.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    assert (WFC : vmc_wf c).
    { eapply (vm_rel_wf hp (ac_pay F) (ac_cfg F) d c REL WF); unfold zlength in *; try lia.
      all: try (eapply (arena_head_range st); [exact CH| exact HP| intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb]).
      all: exact (proj1 (VAT_lengths _ _ _ V)). }
    destruct (slot_facts _ _ _ _ _ _ LR_KINDS F d c m (pws c) LA LBL i REL WF LR IR)
      as (kd & p & n & NTH & EKD & HPP & PR & EN & KD & KI & K0 & KDR).
    pose proof (vw_h_len _ WF) as HLd. unfold NHANDLES in HLd.
    assert (IN : In (nthN (Z.to_N i) (d_h d) h_empty) (d_h d)).
    { rewrite nthN_nth. apply nth_In. rewrite Z_nat_N by lia. lia. }
    pose proof (proj1 (LR_KINDS m d (pws c) LA LBL LR) _ IN) as (_ & _ & _ & _ & _ & _ & KG & _).
    split; [exact WFC|]. split; [lia|]. split; [lia|]. split; [exact A16|]. split; [exact V|]. split; [exact MEMI|].
    split; [exact IN|].
    exists kd, p, n. split; [exact NTH|]. split; [exact EKD|]. split; [exact KDR|]. split; [exact KD|]. split; [exact KI|].
    rewrite <- EKD in KG. exact KG.
  Qed.

   
  Lemma td_clearSU : forall F (d : DS) st (m m' : mem) s sv c i kd p n,
    suactx_ok F -> MemInvSUc librep hp F d st m c -> sprivSU F s sv m -> vmc_wf c -> 0 <= i < 16 ->
    nth_error (mv_h c) (Z.to_nat i) = Some (kd, p, n) ->
    VAT psegsUS m' (ac_sp F + SU_V_OFF) (set_h c (hclear_list (mv_h c) (Z.to_nat i))) ->
    munch [(ac_sp F + SU_VH_OFF + 24 * i, ac_sp F + SU_VH_OFF + 24 * i + 24)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
    sprivSU F s sv m' /\ presSU F (winSpSU F) m m'
    /\ (lib_payload (h_p (nthN (Z.to_N i) (d_h d) h_empty)) = false -> MINV F (hclr (Z.to_N i) d) st m')
    /\ exists LA LBL, MemInvSUKc librep hp F (Z.to_N i) p d st m' (set_h c (hclear_list (mv_h c) (Z.to_nat i))) LA LBL.
  Proof using LR_FRAME LR_CLEAR LR_HP_NONE.
    intros F d st m m' s sv c i kd p n AOK MC SPR WFC IR NTH V' MU WM MI'.
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CB & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX & G23).
    pose proof AOK as (A16 & ALO & ASTK & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    pose proof (wf_h_len _ WFC) as HL16. unfold NHANDLES in HL16.
    unfold SU_TR_FRAME, ARM_STACK_SU, SU_DS_FRAME, SU_V_OFF, SU_VH_OFF in *.
    assert (WBV : wbelow [(ac_sp F + 624 + 24 * i, ac_sp F + 624 + 24 * i + 24)] (ac_sp F + 432) (ac_sp F + 432 + 648))
      by (unfold wbelow; repeat constructor; cbn; lia).
    assert (WB : wbelow [(ac_sp F + 624 + 24 * i, ac_sp F + 624 + 24 * i + 24)] (ac_lo F) (ac_sp F + 432 + 648))
      by (unfold wbelow; repeat constructor; cbn; lia).
    assert (ST' : stk psegsUS m' (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU| exact WM| cbn; lia]).
    assert (REL' : vm_rel hp (ac_pay F) (ac_cfg F) (hclr (Z.to_N i) d) (set_h c (hclear_list (mv_h c) (Z.to_nat i)))).
    { unfold hclr. pose proof REL as RR. unfold vm_rel in RR |- *. dvcbn_in RR. dvcbn.
      repeat match type of RR with _ /\ _ => destruct RR as [? RR] end.
      repeat (split; [first [assumption| reflexivity]|]); try (split; [| split; [assumption| assumption]]).
      rewrite set_nthN_set_nth, Z_nat_N by lia. apply (hs_rel_clear hp LR_HP_NONE); [assumption| lia]. }
    assert (PWSC : pws (set_h c (hclear_list (mv_h c) (Z.to_nat i))) = set_nthN (Z.to_N i) (pws c) 0).
    { rewrite set_nthN_set_nth, Z_nat_N by lia. apply pws_hclear. lia. }
    assert (IL : (N.to_nat (Z.to_N i) < length (mv_h c))%nat) by (rewrite Z_nat_N by lia; lia).
    assert (ABO : arena_blocks_of d LA) by (eapply arena_chain_blocks_of; exact CH).
    assert (CEND : ac_cfg F + zlength (d_cfg d) <= blk_addr (ac_buf F) + blk_size (ac_buf F)) by (unfold zlength in *; lia).
    split; [| split; [| split]].
    - eapply sprivSU_frame; [exact SPR| exact MU| exact WM| |].
      + eapply wbelow_disjoint; [exact WBV| unfold SU_V_OFF; lia].
      + eapply wbelow_disjoint; [exact WBV| unfold SU_SAVES_OFF, SU_TR_FRAME; lia].
    - eapply (presSU_of_munch F st (LA ++ LBL)); [exact HP| exact ALO| exact MU| exact WM| unfold SU_TR_FRAME, wbelow; repeat constructor; cbn; lia].
    - intros NLP.
      exact (minv_reframe_clear librep hp LR_FRAME LR_CLEAR F d (Z.to_N i) st m m' _ c _ LA LBL V REL WF CH SCR HP CB LR AEF SO PAY CFG
               IB1 IB2 IB3 ERR UP UR SYS SB AUX G23 AOK IB3 CEND ABO NLP MU WM WB MI' ST' V' REL' eq_refl PWSC IL).
    - exists LA, LBL. rewrite <- (pws_nthN c i kd p n ltac:(lia) NTH).
      exact (minvK_reframe librep hp LR_FRAME F d (Z.to_N i) st m m' _ c _ LA LBL V REL WF CH SCR HP CB LR AEF SO PAY CFG
               IB1 IB2 IB3 ERR UP UR SYS SB AUX G23 AOK IB3 CEND ABO MU WM WB MI' ST' V' REL' eq_refl PWSC IL).
  Qed.

   
  Lemma td_killSU : forall F (i : N) pv (d : DS) kd n st (m : mem) c LA LBL
      (ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    h_kind (nthN i (d_h d) h_empty) = kd -> kd = 3 \/ kd = 4 \/ kd = 5 ->
    (kd = K_DEF <-> exists z ds, h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds)) ->
    (kd = K_INF <-> exists z st, h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st)) ->
    (kd = K_GZ <-> exists g, h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g)) ->
    suactx_ok F -> MemInvSUKc librep hp F i pv d st m c LA LBL -> dinv d -> frm0 fc -> bv_unsigned ra mod 2 = 0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.ExitKitUS.exit_kitSU m ->
    d_alloc_n d + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseM.GZCLOSE_TICKS_S < 2^31 ->
    implM psegsUS (KILL kd (h_p (nthN i (d_h d) h_empty)) n (hclr i d)) st
      (kill_stmtSU.kill_postPSU librep hp (fun x y => kill_frame x y \/ kill_frame_gz x y) F LA pv c (hclr i d) m
         ra (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
      (MS (mkR ra (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 s0 s1 (wz pv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          FR (wz (td_entrySU kd)) fc None m (seg_rom psegsUS)).
  Proof using KILL_SU GZS_LE.
    intros F i pv d kd n st m c LA LBL ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
      EKD KK KD KI KG AOK MK DINV FRM RA XK TKR.
    pose proof AOK as (A16 & ALO & ASTK & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof GZS_LE as G.
    unfold GzCloseS.GZCLOSE_STACK_S in G. unfold ARM_STACK_SU, SU_DS_FRAME in ASTK. unfold SU_TR_FRAME in AAB.
    assert (SPU : bv_unsigned (wz (ac_sp F)) = ac_sp F) by (unfold KLink.wz; apply unsigned_lit; lia).
    pose proof (KILL_SU F d i pv) as KS. unfold kill_stmtSU.kill_stmtSU in KS.
    destruct KK as [K3|[K4|K5]].
    - destruct (proj1 KD ltac:(rewrite K3; reflexivity)) as (z & ds & EP). rewrite EP in KS |- *. cbv beta iota in KS.
      rewrite K3. change (td_entrySU 3) with SU_DEFLATE_END. unfold z_killS.
      eapply implMD_mono;
        [eapply (KS st); [exact AOK| exact MK| exact DINV| rewrite SPU; unfold kill_stmtSU.KILL_STACK_SU; lia| rewrite SPU; exact A16
                         | reflexivity| reflexivity| exact RA| reflexivity| exact FRM| exact (proj2 (proj2 XK))| exact TKR]|].
      intros r s' ms' PO. eapply td_post_orSU; [| exact PO]. intros x y H. left. exact H.
    - destruct (proj1 KI ltac:(rewrite K4; reflexivity)) as (z & st0 & EP). rewrite EP in KS |- *. cbv beta iota in KS.
      rewrite K4. change (td_entrySU 4) with SU_INFLATE_END. unfold z_killS.
      eapply implMD_mono;
        [eapply (KS st); [exact AOK| exact MK| exact DINV| rewrite SPU; unfold kill_stmtSU.KILL_STACK_SU; lia| rewrite SPU; exact A16
                         | reflexivity| reflexivity| exact RA| reflexivity| exact FRM| exact (proj2 (proj2 XK))| exact TKR]|].
      intros r s' ms' PO. eapply td_post_orSU; [| exact PO]. intros x y H. left. exact H.
    - destruct (proj1 KG ltac:(rewrite K5; reflexivity)) as (g & EP). rewrite EP in KS |- *. cbv beta iota in KS.
      rewrite K5. change (td_entrySU 5) with SU_GZCLOSE. unfold z_killS.
      eapply implMD_mono;
        [eapply (KS st); [exact AOK| exact MK| exact DINV| rewrite SPU; lia| rewrite SPU; exact A16
                         | reflexivity| reflexivity| exact RA| reflexivity| exact FRM| exact (proj2 (proj2 XK))| exact TKR]|].
      intros r s' ms' PO. eapply td_post_orSU; [| exact PO]. intros x y H. right. exact H.
  Qed.

   
  Lemma frag_TD1_body_proofSU : frag_TD1_body_stmtSU zkill_def zkill_inf zkill_gz librep hp.
  Proof using LR_FRAME LR_CLEAR LR_KINDS LR_HP_NONE KILL_SU GZS_LE.
    unfold frag_TD1_body_stmtSU. intros F K d st m s sv rep k i x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 FR fc
      SP MI SPR DC DINV KR IR FRM XK TKR.
    pose proof MI as MI0. destruct MI as (c & MC). pose proof (proj1 SP) as AOK.
    destruct (td_slotSU F d st m c i AOK MC IR) as (WFC & SPH & SPB & SP16 & V & MEMI & IN0 & kd & p & n & NTH & EKD & KDR & KD & KI & KG).
    pose proof SPB as SPB'. unfold SU_TR_FRAME in SPB'.
    set (e0 := nthN (Z.to_N i) (d_h d) h_empty) in *.
    unfold lregsSU, KLink.wz.
    unfold handle_at. apply implMD_pure_bind. cbn [fst snd]. fold e0. rewrite <- EKD.
    apply implM_prefix'.
    eapply (tr_TD_istepSU _ (ac_sp F) rep k i c kd p n m FR fc);
      [exact SPH| exact SPB| exact SP16| exact KR| exact IR| exact V| exact WFC| exact MEMI| exact NTH| | |].
    -  
      intros NK y10. apply evt_done. rewrite (proj2 (Z.eqb_neq _ _) NK). apply implMD_ret. apply evt_done.
      exists x1, x5, x6, x7, y10, x11, x12, x13, x14, x15, x16, x17, x28, x29, x30, x31, FR, fc, m.
      split; [reflexivity|]. split; [exact FRM|]. split; [exact MI0|]. split; [exact SPR|]. split; [apply presSU_refl|].
      split; [exact DINV|].
      apply td1_tailSU; [| exact XK].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePure.td1_rel. subst e0.
      rewrite <- EKD, (proj2 (Z.eqb_neq _ _) NK). reflexivity.
    -  
      intros EK N3 N4 N5 m' y11 y12 y13 V' MU WM MI'. apply evt_done. rewrite (proj2 (Z.eqb_eq _ _) EK).
      unfold dsl_hclear, handle_at. apply implMD_pure_bind. cbn [fst snd]. fold e0. rewrite <- EKD.
      rewrite (proj2 (Z.eqb_neq kd 0) ltac:(lia)). apply implMD_modify_bind. cbv beta.
      destruct (td_clearSU F d st m m' s sv c i kd p n AOK MC SPR WFC IR NTH V' MU WM MI') as (SPR' & PR1 & MCL & _).
      pose proof (td_exit_kitSU F _ m m' PR1 XK) as XK1.
      assert (NLP : lib_payload (h_p e0) = false).
      { unfold lib_payload. destruct (h_p e0) as [o|] eqn:EP; [| reflexivity]. destruct o; try reflexivity; exfalso.
        all: first [ solve [apply N3; rewrite <- EK; apply (proj2 KD); eauto]
                   | solve [apply N4; rewrite <- EK; apply (proj2 KI); eauto]
                   | solve [apply N5; rewrite <- EK; apply (proj2 KG); eauto] ]. }
      pose proof (MCL NLP) as MINV'.
      revert NLP. destruct (h_p e0) as [o|] eqn:EP; [destruct o|]; intros NLP; try discriminate NLP.
      all: apply implMD_ret; apply evt_done.
      all: exists (Z_to_bv 64 SU_TD_ITAIL), x5, x6, x7, (Z_to_bv 64 p), y11, y12, y13, x14, x15, x16, x17, x28, x29, x30, x31, FR, fc, m'.
      all: split; [reflexivity|]; split; [exact FRM|]; split; [exact MINV'|]; split; [exact SPR'|]; split; [exact PR1|].
      all: split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePure.dinv_clear_slot; exact DINV|].
      all: apply td1_tailSU; [| exact XK1].
      all: unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePure.td1_rel; subst e0;
           rewrite <- EKD, (proj2 (Z.eqb_eq _ _) EK).
      all: unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePure.hclear_rel; right.
      all: split; [rewrite <- EKD; lia| left; constructor; [reflexivity| apply incl_refl]].
    -  
      intros EK KK m' y11 y12 y13 V' MU WM MI'. apply evt_done. rewrite (proj2 (Z.eqb_eq _ _) EK).
      unfold dsl_hclear, handle_at. apply implMD_pure_bind. cbn [fst snd]. fold e0. rewrite <- EKD.
      rewrite (proj2 (Z.eqb_neq kd 0) ltac:(lia)). apply implMD_modify_bind. cbv beta.
      destruct (td_clearSU F d st m m' s sv c i kd p n AOK MC SPR WFC IR NTH V' MU WM MI') as (SPR' & PR1 & _ & LA & LBL & MK).
      pose proof (td_exit_kitSU F _ m m' PR1 XK) as XK1.
      rewrite <- EK.
      eapply implMD_mono.
      { eapply (td_killSU F (Z.to_N i) p d kd (h_n e0) st m' _ LA LBL);
          [symmetry; exact EKD| lia| exact KD| exact KI| exact KG| exact AOK| exact MK| exact DINV| exact FRM
          | unfold SU_TD_ITAIL; rewrite unsigned_lit by lia; reflexivity| exact XK1| exact TKR]. }
      cbv beta. intros [[] d'] st' ms' PO. unfold kill_stmtSU.kill_postPSU in PO. cbn [snd] in PO.
      destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m'' & -> & FRM' & MI2 & PR2
                      & PA2 & AB2 & DINV' & KF & VW2).
      rewrite (ret_pc_even SU_TD_ITAIL) by (unfold SU_TD_ITAIL; lia).
      exists (Z_to_bv 64 SU_TD_ITAIL), t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m''.
      split; [reflexivity|]. split; [exact FRM'|]. split; [eexists; exact MI2|].
      assert (WTR : forall a, a < bv_unsigned (wz (ac_sp F)) -> winTRSU F a).
      { intros a Ha. unfold winTRSU. unfold KLink.wz in Ha. rewrite unsigned_lit in Ha by lia. exact Ha. }
      split. { eapply (sprivSU_presSU F _ s sv m' m'' SPR' PR2); [intros a Ha; right; exact (WTR a Ha)| lia| exact SPB]. }
      split. { eapply presSU_trans; [exact PR1|]. eapply presSU_mono; [| exact PR2]. intros a Ha. right. exact (WTR a Ha). }
      split; [exact DINV'|].
      apply td1_tailSU; [| exact (td_exit_kitSU F _ m' m'' PR2 XK1)].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePure.td1_rel. subst e0. rewrite <- EKD, Z.eqb_refl.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePure.hclear_rel. right.
      split; [rewrite <- EKD; lia| exact KF].
  Qed.

   
  Lemma frag_TD2_body_proofSU : frag_TD2_body_stmtSU zkill_def zkill_inf zkill_gz librep hp.
  Proof using LR_FRAME LR_CLEAR LR_KINDS LR_HP_NONE KILL_SU GZS_LE.
    unfold frag_TD2_body_stmtSU. intros F K d st m s sv rep i x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x25 x27 x28 x29 x30 x31 FR fc
      SP MI SPR DC DINV IR FRM XK TKR.
    pose proof MI as MI0. destruct MI as (c & MC). pose proof (proj1 SP) as AOK.
    destruct (td_slotSU F d st m c i AOK MC IR) as (WFC & SPH & SPB & SP16 & V & MEMI & IN0 & kd & p & n & NTH & EKD & KDR & KD & KI & KG).
    pose proof SPB as SPB'. unfold SU_TR_FRAME in SPB'.
    set (e0 := nthN (Z.to_N i) (d_h d) h_empty) in *.
    unfold lregsSU, KLink.wz.
    unfold dsl_hclear, handle_at. apply implMD_pure_bind. cbn [fst snd]. fold e0. rewrite <- EKD.
    apply implM_prefix'.
    eapply (tr_TD2_stepSU _ (ac_sp F) rep i c kd p n m FR fc);
      [exact SPH| exact SPB| exact SP16| exact IR| exact V| exact WFC| exact MEMI| exact NTH| | |].
    -  
      intros K00 y10 y11 y12. apply evt_done. rewrite (proj2 (Z.eqb_eq _ _) K00). apply implMD_ret. apply evt_done.
      exists (Z_to_bv 64 SU_TD2_TAIL), x5, x6, x7, y10, y11, y12, x13, x14, x15, x16, x17, x28, x29, x30, x31, FR, fc, m.
      split; [reflexivity|]. split; [exact FRM|]. split; [exact MI0|]. split; [exact SPR|]. split; [apply presSU_refl|].
      split; [exact DINV|].
      apply td2_tailSU; [| exact XK].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePure.hclear_rel. left. split; [| reflexivity].
      pose proof (proj1 (Forall_forall _ _) (di_h0 _ DINV) e0 IN0) as H00. apply H00. rewrite <- EKD. exact K00.
    -  
      intros N0 N3 N4 N5 m' y11 y12 y13 V' MU WM MI'. apply evt_done.
      rewrite (proj2 (Z.eqb_neq kd 0) N0). apply implMD_modify_bind. cbv beta.
      destruct (td_clearSU F d st m m' s sv c i kd p n AOK MC SPR WFC IR NTH V' MU WM MI') as (SPR' & PR1 & MCL & _).
      pose proof (td_exit_kitSU F _ m m' PR1 XK) as XK1.
      assert (NLP : lib_payload (h_p e0) = false).
      { unfold lib_payload. destruct (h_p e0) as [o|] eqn:EP; [| reflexivity]. destruct o; try reflexivity; exfalso.
        all: first [ solve [apply N3; apply (proj2 KD); eauto]
                   | solve [apply N4; apply (proj2 KI); eauto]
                   | solve [apply N5; apply (proj2 KG); eauto] ]. }
      pose proof (MCL NLP) as MINV'.
      revert NLP. destruct (h_p e0) as [o|] eqn:EP; [destruct o|]; intros NLP; try discriminate NLP.
      all: apply implMD_ret; apply evt_done.
      all: exists (Z_to_bv 64 SU_TD2_TAIL), x5, x6, x7, (Z_to_bv 64 p), y11, y12, y13, x14, x15, x16, x17, x28, x29, x30, x31, FR, fc, m'.
      all: split; [reflexivity|]; split; [exact FRM|]; split; [exact MINV'|]; split; [exact SPR'|]; split; [exact PR1|].
      all: split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePure.dinv_clear_slot; exact DINV|].
      all: apply td2_tailSU; [| exact XK1].
      all: unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePure.hclear_rel; right.
      all: split; [subst e0; rewrite <- EKD; exact N0| left; constructor; [reflexivity| apply incl_refl]].
    -  
      intros KK m' y11 y12 y13 V' MU WM MI'. apply evt_done.
      rewrite (proj2 (Z.eqb_neq kd 0) ltac:(lia)). apply implMD_modify_bind. cbv beta.
      destruct (td_clearSU F d st m m' s sv c i kd p n AOK MC SPR WFC IR NTH V' MU WM MI') as (SPR' & PR1 & _ & LA & LBL & MK).
      pose proof (td_exit_kitSU F _ m m' PR1 XK) as XK1.
      eapply implMD_mono.
      { eapply (td_killSU F (Z.to_N i) p d kd (h_n e0) st m' _ LA LBL);
          [symmetry; exact EKD| exact KK| exact KD| exact KI| exact KG| exact AOK| exact MK| exact DINV| exact FRM
          | unfold SU_TD2_TAIL; rewrite unsigned_lit by lia; reflexivity| exact XK1| exact TKR]. }
      cbv beta. intros [[] d'] st' ms' PO. unfold kill_stmtSU.kill_postPSU in PO. cbn [snd] in PO.
      destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m'' & -> & FRM' & MI2 & PR2
                      & PA2 & AB2 & DINV' & KF & VW2).
      rewrite (ret_pc_even SU_TD2_TAIL) by (unfold SU_TD2_TAIL; lia).
      exists (Z_to_bv 64 SU_TD2_TAIL), t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m''.
      split; [reflexivity|]. split; [exact FRM'|]. split; [eexists; exact MI2|].
      assert (WTR : forall a, a < bv_unsigned (wz (ac_sp F)) -> winTRSU F a).
      { intros a Ha. unfold winTRSU. unfold KLink.wz in Ha. rewrite unsigned_lit in Ha by lia. exact Ha. }
      split. { eapply (sprivSU_presSU F _ s sv m' m'' SPR' PR2); [intros a Ha; right; exact (WTR a Ha)| lia| exact SPB]. }
      split. { eapply presSU_trans; [exact PR1|]. eapply presSU_mono; [| exact PR2]. intros a Ha. right. exact (WTR a Ha). }
      split; [exact DINV'|].
      apply td2_tailSU; [| exact (td_exit_kitSU F _ m' m'' PR2 XK1)].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePure.hclear_rel. right.
      split; [subst e0; rewrite <- EKD; lia| exact KF].
  Qed.

  Theorem SU_S08_TD_proof : frag_TD_head_stmtSU /\ frag_TD_ohead_stmtSU
    /\ frag_TD1_body_stmtSU zkill_def zkill_inf zkill_gz librep hp /\ frag_TD_itail_stmtSU /\ frag_TD_otail_stmtSU
    /\ frag_TD2_body_stmtSU zkill_def zkill_inf zkill_gz librep hp /\ frag_TD2_tail_stmtSU.
  Proof using LR_FRAME LR_CLEAR LR_KINDS LR_HP_NONE KILL_SU GZS_LE.
    split; [exact frag_TD_head_proofSU|]. split; [exact frag_TD_ohead_proofSU|].
    split; [exact frag_TD1_body_proofSU|]. split; [exact frag_TD_itail_proofSU|]. split; [exact frag_TD_otail_proofSU|].
    split; [exact frag_TD2_body_proofSU|]. exact frag_TD2_tail_proofSU.
  Qed.
End TdSU.
