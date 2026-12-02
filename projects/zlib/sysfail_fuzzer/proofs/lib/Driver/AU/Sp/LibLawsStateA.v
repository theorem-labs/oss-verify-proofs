(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg ArmStmtSAU ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA LibRepA LibRepAP.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).

 
Lemma obj_blksA_LibInvD : forall o, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.obj_blksA o = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.obj_blks o.
Proof. intros [[]|]; reflexivity. Qed.

Lemma slots_blksA_LibInvD : forall h, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.slots_blksA h = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks h.
Proof.
  intros h. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.slots_blksA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks.
  induction h as [|e h IH]; [reflexivity|]. cbn [flat_map]. rewrite IH, obj_blksA_LibInvD. reflexivity.
Qed.

Section LibLawsStateA.
  Variable librep : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.

  Definition LR_ZTINV_lawA : Prop := forall m d ps LA LBL, librep m d ps LA LBL -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv d.

  Definition LR_BLKS_lawA : Prop := forall m d ps LA LBL, librep m d ps LA LBL ->
      Permutation (map fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d))
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lbl_relA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL.

  Definition LR_TSYS_lawA : Prop :=
    forall (m m' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem) (d d' : DS) (ps : list Z) (LA LBL : list ablk3)
           (s' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.sysS) (e' : Z),
      librep m d ps LA LBL -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_arena d' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_arena d ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_set_errno (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_set_sys (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d) s') e' ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.keepsA m m' (fun a => (exists b, In b LBL /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size b) \/ (exists b, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.lib_arenaA LA) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size b)
                            \/ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.statics_rngA a \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.ihdr_rangeA a)
                            \/ (exists a', ((exists b, In b LBL /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b <= a' < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size b) \/ (exists b, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.lib_arenaA LA) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b <= a' < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size b)) /\ a = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of a')) ->
      - 2 ^ 31 <= e' < 2 ^ 31 ->
      librep m' d' ps LA LBL.
End LibLawsStateA.

Section InstSA.
  Variable srep_defA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state -> Prop.
  Variable srep_infA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state -> Prop.
  Variable trepA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.
  Variable gz_defrepA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem -> (N -> option ablk3) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state -> Prop.
  Variable gz_infrepA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem -> (N -> option ablk3) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state -> Prop.
  Variable gz_rhinvA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem -> (N -> option ablk3) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst -> Prop.
  Hypothesis RL : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.rep_lawsA srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA.

  #[local] Notation LR := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.librepA srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA).

  Theorem LR_ZTINV_lawA_ok : LR_ZTINV_lawA LR.
  Proof.
    intros m d ps LA LBL [HA (ST & (TR & SL) & LB & PM & AP & HL & H16 & P16 & DW & ZI & BT)]. exact ZI.
  Qed.

  Theorem LR_BLKS_lawA_ok : LR_BLKS_lawA LR.
  Proof.
    intros m d ps LA LBL [HA (ST & (TR & SL) & LB & PM & AP & HL & H16 & P16 & DW & ZI & BT)].
    split; [rewrite <- slots_blksA_LibInvD; exact PM| exact LB].
  Qed.

  Theorem LR_TSYS_lawA_ok : LR_TSYS_lawA LR.
  Proof.
    unfold LR_TSYS_lawA.
    intros m m' d d' ps LA LBL s' e' [HA LX] Eh Eb Ea Et K HE. exists HA.
    destruct RL as (SDF & SIF & SDM & SIM & TRF & TFP & TRA & TRC & TRB & TRT & GZDF & GZIF & GZRF & GZDM & GZIM & GZRM & TFT).
    assert (LX' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.librepAx srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA m' d ps LA LBL HA).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.lrx_frame_genA
        with (Sx := fun a => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.statics_rngA a \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.ihdr_rangeA a);
        [assumption .. | exact (fun a x => or_introl x) | exact (fun a x => or_intror x) | exact LX | exact K]. }
    assert (ZI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv d)
      by (destruct LX as (ST & (TR & SL) & LB & PM & AP & HL & H16 & P16 & DW & ZI & BT); exact ZI).
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.lrx_tA with (m := m') (d := d);
      [assumption .. | exact LX' | exact Eh | exact Eb | rewrite Et; reflexivity | rewrite Et; reflexivity
       | rewrite Et; reflexivity | rewrite Et; reflexivity |].
    revert ZI.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.HDR_IDS_FRESH,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.IBUF_IDS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.DEF_GZHEAD_NUL,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.INF_HEAD_IDS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.IHDR_VIEW,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.INF_HEAD_FIT, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.DEF_GZHEAD_XLEN,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.HEAD_ROLES, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.INF_CAR,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.WIN_BYTES, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.DEF_HDRP,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.GZ_SLOT_MODE, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ZT_ERRNO_RANGE in *.
    rewrite Eh, Et. intros (Z1 & Z2 & Z3 & Z4 & Z5 & Z6 & Z7 & Z8 & Z9 & Z10 & Z11 & Z12 & _).
    exact (conj Z1 (conj Z2 (conj Z3 (conj Z4 (conj Z5 (conj Z6 (conj Z7 (conj Z8 (conj Z9 (conj Z10 (conj Z11 (conj Z12 HE)))))))))))).
  Qed.
End InstSA.
