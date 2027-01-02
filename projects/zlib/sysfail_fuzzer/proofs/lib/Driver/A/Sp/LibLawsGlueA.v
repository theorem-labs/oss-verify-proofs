(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS DASImg ArmStmtSA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA LibRepA LibRepAP.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).

Section LibLawsGlueA.
  Variable librep : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj -> Z -> Prop.

  Definition LR_FRAME_lawA : Prop := forall m m' d ps LA LBL, librep m d ps LA LBL ->
      (forall a, 0 <= a < 2^64 ->
         ((exists b, In b LBL /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr b <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_size b) \/ (exists b, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.lib_arenaA LA) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr b <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_size b) \/ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.A_DSLC_LO <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.A_DSLC_HI)
          \/ (exists a', ((exists b, In b LBL /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr b <= a' < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_size b) \/ (exists b, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.lib_arenaA LA) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr b <= a' < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_size b)) /\ a = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.shadow_of a')) ->
         m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) /\ (wview OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.psegsAS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) <> None -> wview OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.psegsAS m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) <> None)) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.arena_blocks_ofA d LA -> librep m' d ps LA LBL.

  Definition LR_FRAME_S_lawA : Prop := forall m m' d ps LA LBL, librep m d ps LA LBL ->
      (forall a, 0 <= a < 2^64 ->
         ((exists b, In b LBL /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr b <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_size b) \/ (exists b, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.lib_arenaA LA) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr b <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_size b) \/ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.d_fa_ready <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.d_sc_win + 32)
          \/ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.d_dsl_alloc_armed <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.d_dsl_alloc_armed + 32)
          \/ (exists a', ((exists b, In b LBL /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr b <= a' < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_size b) \/ (exists b, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.lib_arenaA LA) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr b <= a' < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_size b)) /\ a = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.shadow_of a')) ->
         m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) /\ (wview OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.psegsAS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) <> None -> wview OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.psegsAS m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) <> None)) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.arena_blocks_ofA d LA -> librep m' d ps LA LBL.

  Definition LR_VM_lawA : Prop := forall m d d' ps LA LBL, librep m d ps LA LBL -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_arena d' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_arena d -> librep m d' ps LA LBL.

  Definition LR_ARENA_lawA : Prop := forall m d ps LA LBL b p A n, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_arena d = (p, n) :: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_arena b -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h b -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t b ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks b -> librep m b ps LA LBL -> librep m d ps ((p, A, n) :: LA) LBL.

  Definition LR_CLEAR_lawA : Prop := forall m d ps LA LBL i, librep m d ps LA LBL -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.lib_payload (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.nthN i (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty)) = false ->
      librep m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.hclr i d) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.set_nthN i ps 0) LA LBL.

  Definition LR_FA_READY_lawA : Prop := forall m d ps LA LBL, librep m d ps LA LBL -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.psegsAS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.d_fa_ready [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C1 (Z_to_bv 8 1)].

  Definition LR_BYTES_lawA : Prop := forall m d ps LA LBL i o bs, librep m d ps LA LBL -> (i < 16)%N ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.nthN i (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty) = Some o -> (o = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_raw bs \/ o = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_zbuf bs) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_n (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.nthN i (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength bs /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.psegsAS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.nthN i ps 0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Stdio.to_bytes bs)
      /\ exists p A t, In (p, A, t) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.lib_arenaA LA) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.nthN i ps 0 = A + 16 /\ 16 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength bs <= t.

  Definition LR_HP_SOME_lawA : Prop := forall o pv, 0 < pv < 2^64 -> hp (Some o) pv.

  Definition LR_HP_NZ_lawA : Prop := forall o pv, hp (Some o) pv -> 0 < pv.

  Definition LR_ZSTRM_lawA : Prop := forall m d ps LA LBL i o, librep m d ps LA LBL -> (i < 16)%N -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.nthN i (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty) = Some o ->
      ((exists z ds, o = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_def z ds) \/ (exists z st, o = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_inf z st)) -> exists p A t, In (p, A, t) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.lib_arenaA LA) /\ A + 16 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.nthN i ps 0 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.nthN i ps 0 + 112 <= A + t.

  Definition LR_ZSTRM_EQ_lawA : Prop := forall m d ps LA LBL i o, librep m d ps LA LBL -> (i < 16)%N -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.nthN i (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty) = Some o ->
      ((exists z ds, o = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_def z ds) \/ (exists z st, o = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_inf z st)) ->
      exists p A t, In (p, A, t) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.lib_arenaA LA) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.nthN i ps 0 = A + 16 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.nthN i ps 0 + 112 <= A + t.

  Lemma LR_FRAME_lawA_of : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.lib_lawsA librep hp -> LR_FRAME_lawA.
  Proof. intros L. destruct L. unfold LR_FRAME_lawA. assumption. Qed.

  Lemma LR_FRAME_S_lawA_of : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.lib_lawsA librep hp -> LR_FRAME_S_lawA.
  Proof. intros L. destruct L. unfold LR_FRAME_S_lawA. assumption. Qed.

  Lemma LR_VM_lawA_of : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.lib_lawsA librep hp -> LR_VM_lawA.
  Proof. intros L. destruct L. unfold LR_VM_lawA. assumption. Qed.

  Lemma LR_ARENA_lawA_of : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.lib_lawsA librep hp -> LR_ARENA_lawA.
  Proof. intros L. destruct L. unfold LR_ARENA_lawA. assumption. Qed.

  Lemma LR_CLEAR_lawA_of : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.lib_lawsA librep hp -> LR_CLEAR_lawA.
  Proof. intros L. destruct L. unfold LR_CLEAR_lawA. assumption. Qed.

  Lemma LR_FA_READY_lawA_of : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.lib_lawsA librep hp -> LR_FA_READY_lawA.
  Proof. intros L. destruct L. unfold LR_FA_READY_lawA. assumption. Qed.

  Lemma LR_BYTES_lawA_of : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.lib_lawsA librep hp -> LR_BYTES_lawA.
  Proof. intros L. destruct L. unfold LR_BYTES_lawA. assumption. Qed.

  Lemma LR_HP_SOME_lawA_of : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.lib_lawsA librep hp -> LR_HP_SOME_lawA.
  Proof. intros L. destruct L. unfold LR_HP_SOME_lawA. assumption. Qed.

  Lemma LR_HP_NZ_lawA_of : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.lib_lawsA librep hp -> LR_HP_NZ_lawA.
  Proof. intros L. destruct L. unfold LR_HP_NZ_lawA. assumption. Qed.

  Lemma LR_ZSTRM_lawA_of : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.lib_lawsA librep hp -> LR_ZSTRM_lawA.
  Proof. intros L. destruct L. unfold LR_ZSTRM_lawA. assumption. Qed.

End LibLawsGlueA.

Section InstLA.
  Variable srep_defA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state -> Prop.
  Variable srep_infA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state -> Prop.
  Variable trepA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.mem -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.
  Variable gz_defrepA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.mem -> (N -> option ablk3) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state -> Prop.
  Variable gz_infrepA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.mem -> (N -> option ablk3) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state -> Prop.
  Variable gz_rhinvA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.mem -> (N -> option ablk3) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst -> Prop.
  Hypothesis RL : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.rep_lawsA srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA.

  #[local] Notation LR := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.librepA srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA).

  Theorem LR_FRAME_lawA_ok : LR_FRAME_lawA LR.
  Proof. apply (LR_FRAME_lawA_of LR OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA). exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepAP.LIB_LAWS_A_ok srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA RL). Qed.

  Theorem LR_FRAME_S_lawA_ok : LR_FRAME_S_lawA LR.
  Proof. apply (LR_FRAME_S_lawA_of LR OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA). exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepAP.LIB_LAWS_A_ok srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA RL). Qed.

  Theorem LR_VM_lawA_ok : LR_VM_lawA LR.
  Proof. apply (LR_VM_lawA_of LR OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA). exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepAP.LIB_LAWS_A_ok srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA RL). Qed.

  Theorem LR_ARENA_lawA_ok : LR_ARENA_lawA LR.
  Proof. apply (LR_ARENA_lawA_of LR OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA). exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepAP.LIB_LAWS_A_ok srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA RL). Qed.

  Theorem LR_CLEAR_lawA_ok : LR_CLEAR_lawA LR.
  Proof. apply (LR_CLEAR_lawA_of LR OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA). exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepAP.LIB_LAWS_A_ok srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA RL). Qed.

  Theorem LR_FA_READY_lawA_ok : LR_FA_READY_lawA LR.
  Proof. apply (LR_FA_READY_lawA_of LR OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA). exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepAP.LIB_LAWS_A_ok srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA RL). Qed.

  Theorem LR_BYTES_lawA_ok : LR_BYTES_lawA LR.
  Proof. apply (LR_BYTES_lawA_of LR OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA). exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepAP.LIB_LAWS_A_ok srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA RL). Qed.

  Theorem LR_HP_SOME_lawA_ok : LR_HP_SOME_lawA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
  Proof. apply (LR_HP_SOME_lawA_of LR OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA). exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepAP.LIB_LAWS_A_ok srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA RL). Qed.

  Theorem LR_HP_NZ_lawA_ok : LR_HP_NZ_lawA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
  Proof. apply (LR_HP_NZ_lawA_of LR OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA). exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepAP.LIB_LAWS_A_ok srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA RL). Qed.

  Theorem LR_ZSTRM_lawA_ok : LR_ZSTRM_lawA LR.
  Proof. apply (LR_ZSTRM_lawA_of LR OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA). exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepAP.LIB_LAWS_A_ok srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA RL). Qed.

  Theorem LR_ZSTRM_EQ_lawA_ok : LR_ZSTRM_EQ_lawA LR.
  Proof.
    unfold LR_ZSTRM_EQ_lawA.
    intros m d ps LA LBL i o (HA & ST & (TR & SL) & _) Hi Ho HLp. rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.nthN_nth in *.
    destruct (SL (N.to_nat i) ltac:(lia)) as (K & HP & R). rewrite Ho in R.
    destruct HLp as [(z & ds & ->)|(z & st & ->)]; destruct R as [([[p A] t] & Hin & E & Rr) _];
      exists p, A, t; (split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepAP.pay_arenaA_sub; exact Hin|]);
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_size in *; cbn [fst snd] in *; lia.
  Qed.

End InstLA.
