(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzInHeapSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import LibRepAP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import SrepMonoA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).
#[local] Notation INB := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.in_ablk3.
#[local] Notation ARENA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.lib_arenaA.
#[local] Notation AHEAP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP.
#[local] Notation AIface := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DeflateDictionarySlotA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepRefileA.
Section RefileA.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable srep_defA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state -> Prop.
  Variable srep_infA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state -> Prop.
  Variable trepA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.mem -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.
  Hypothesis SDF : SREP_DEF_FRAME_A srep_defA.
  Hypothesis SIF : SREP_INF_FRAME_A srep_infA.
  Hypothesis SDM : SREP_DEF_MAP_A srep_defA.
  Hypothesis SIM : SREP_INF_MAP_A srep_infA.
  Hypothesis TRF : TREP_FRAME_A trepA tfpA.
  Hypothesis TFP : TREP_FP_A trepA tfpA.
  Hypothesis TRA : TREP_ARENA_A trepA tfpA.
  Hypothesis TRC : TREP_CELLS_A trepA.
  Hypothesis TRB : TREP_BEGIN_A trepA.
  Variable gz_defrepA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.mem -> (N -> option ablk3) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state -> Prop.
  Variable gz_infrepA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.mem -> (N -> option ablk3) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state -> Prop.
  Variable gz_rhinvA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.mem -> (N -> option ablk3) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst -> Prop.
  Hypothesis GZDF : GZ_DEFREP_FRAME_A gz_defrepA.
  Hypothesis GZIF : GZ_INFREP_FRAME_A gz_infrepA.
  Hypothesis GZRF : GZ_RHINV_FRAME_A gz_rhinvA.
  Hypothesis GZDM : GZ_DEFREP_MAP_A gz_defrepA.
  Hypothesis GZIM : GZ_INFREP_MAP_A gz_infrepA.
  Hypothesis GZRM : GZ_RHINV_MAP_A gz_rhinvA.
  Hypothesis TRT : TREP_T_A trepA.
  Hypothesis TFT : TFP_T_A tfpA.
  #[local] Notation LX := (librepAx srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA).
  #[local] Notation SR := (slot_repA srep_defA srep_infA gz_defrepA gz_infrepA gz_rhinvA).
  #[local] Notation LR := (librepA srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA).
  Lemma lr_slot_defR : forall (AI : AIface), DeflateDictionarySlotA.slot LR AI srep_defA.
  Proof.
    intros AI m d ps LA LBL i z ds (HA & LX) Hi Hz HH.
    pose proof LX as (ST & (TR & SL) & LB & PM & AP & HL & H16 & P16 & DW & ZI & BT).
    rewrite nthN_nth in Hz.
    assert (Hi' : (N.to_nat i < 16)%nat) by lia.
    destruct (SL (N.to_nat i) Hi') as (Ki & HPi & Ri). rewrite Hz in Ri, HPi. destruct Ri as [IAi SRi].
    assert (HSi : (exists z0 ds0, h_p (nth (N.to_nat i) (d_h d) h_empty) = Some (ZO_def z0 ds0))
                  \/ (exists z0 st0, h_p (nth (N.to_nat i) (d_h d) h_empty) = Some (ZO_inf z0 st0)))
      by (left; exists z, ds; exact Hz).
    destruct HH as (L0 & RNG0 & S0 & LB0 & FK0 & HP).
    exists HA. split; [rewrite nthN_nth; exact SRi|].
    intros m' d' LBL' z' ds' s' e' F nb NL Eh Et Ea HF Eb EL Hnb ND ND' PM' ZI' SR' AG APN.
    exists HA. rewrite !nthN_nth in *. rewrite set_nthN_set_nth in Eh.
    assert (EO : obj_blksA (h_p (nth (N.to_nat i) (d_h d) h_empty)) = def_blksA ds) by (rewrite Hz; reflexivity).
    assert (KT : keepsA m m' (fun a => with_shadowA (fun x => INB (ARENA LA) x /\ ~ fp_strmA (nth (N.to_nat i) ps 0) x) a
                                       \/ (statics_rngA a \/ ihdr_rangeA a))).
    { intros a Ha0 Ha. apply (AG a Ha0). destruct Ha as [Ha|Ha]; [left| right; exact Ha].
      revert Ha. apply with_shadowA_monoA. intros x Hx. right. exact Hx. }
    destruct (LibRepRefileA.trep_moveR srep_defA srep_infA trepA tfpA TRF TFP gz_defrepA gz_infrepA gz_rhinvA TRT TFT m m' d d' ps LA LBL HA (N.to_nat i) LX Hi' HSi
                ltac:(rewrite Et; reflexivity) ltac:(rewrite Et; reflexivity) ltac:(rewrite Et; reflexivity) ltac:(rewrite Et; reflexivity) KT)
      as [TRm TF].
    eapply (LibRepRefileA.lu_refile_strmR srep_defA srep_infA trepA tfpA SDF SIF SDM SIM gz_defrepA gz_infrepA gz_rhinvA GZDF GZIF GZRF GZDM GZIM GZRM AI L0 RNG0 S0 LB0 FK0 m m' d d' ps LA LBL LBL' HA (N.to_nat i) _ (def_blksA ds) (fun _ => False) F nb NL
              LX Hi' HSi EO Eh TRm TF (fun a H => False_ind _ H) HF Eb EL Hnb (proj1 (stdpp.base.NoDup_ListNoDup _) ND) (proj1 (stdpp.base.NoDup_ListNoDup _) ND') PM' ZI' HP).
    - intros a Ha0 Ha. apply (AG a Ha0). destruct Ha as [Ha|Ha]; [left| right; exact Ha].
      revert Ha. apply with_shadowA_monoA. intros x [Hx|(Hx1 & Hx2 & _)]; [left; exact Hx| right; exact (conj Hx1 Hx2)].
    - unfold slot_repA. cbn [h_kind h_p]. split; [reflexivity| split; [exact HPi| split; [exact IAi| exact SR']]].
    - left. exists z', ds'. reflexivity.
  Qed.
End RefileA.
Section Close.
 Context {rc:RunConst.runConstT}.
  Theorem close : forall srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA (AI : AIface),
    rep_lawsA srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA ->
    DeflateDictionarySlotA.slot
      (librepA srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA) AI srep_defA.
  Proof.
    intros sd si tr tf gd gi gr AI RL.
    pose proof RL as (SDF & SIF & SDM & SIM & TRF & TFP & TRA & TRC & TRB & TRT & GZDF & GZIF & GZRF & GZDM & GZIM & GZRM & TFT).
    eapply lr_slot_defR; eassumption.
  Qed.
End Close.
