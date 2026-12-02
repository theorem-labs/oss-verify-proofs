(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepAP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepLawsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZtRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZtRepLawsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzRepsCAU GzRepsCFrameAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.

Section Inst.
  Variable srep_defA : (word -> option byte) -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Hypothesis SDF : LibRepA.SREP_DEF_FRAME_A srep_defA.
  Hypothesis SDM : LibRepA.SREP_DEF_MAP_A srep_defA.

  Definition librepC_A := LibRepA.librepA srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA.
  Definition librepC_AH (HA : Z -> option Z) := LibRepA.librepAH srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA HA.

  Theorem rep_lawsA_inst : LibRepA.rep_lawsA srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA.
  Proof.
    exact (conj SDF (conj ZiRepLawsA.srep_infA_frame (conj SDM (conj ZiRepLawsA.srep_infA_map (conj ZtRepLawsA.trepA_frame (conj ZtRepLawsA.trepA_fp (conj ZtRepLawsA.trepA_arena (conj ZtRepLawsA.trepA_cells (conj ZtRepLawsA.trepA_begin (conj ZtRepLawsA.trepA_t (conj GzRepsCFrameAU.gz_defrepCA_frame (conj GzRepsCFrameAU.gz_infrepCA_frame (conj GzRhinvCAU.gz_rhinv_frame_CA (conj GzRepsCFrameAU.gz_defrepCA_map (conj GzRepsCFrameAU.gz_infrepCA_map (conj GzRhinvCAU.gz_rhinv_map_CA ZtRepLawsA.tfpA_t)))))))))))))))).
  Qed.

  Theorem lib_lawsA_inst : LibRepA.lib_lawsA librepC_A LibRepA.hpA.
  Proof. exact (LibRepAP.LIB_LAWS_A_ok _ _ _ _ _ _ _ rep_lawsA_inst). Qed.
  Theorem lib_lawsAH_inst : forall HA, LibRepA.lib_lawsA (librepC_AH HA) LibRepA.hpA.
  Proof. exact (LibRepAP.LIB_LAWS_AH_ok _ _ _ _ _ _ _ rep_lawsA_inst). Qed.
  Theorem lr_fileAH_inst : forall HA, LibRepA.lr_file_stmtA (librepC_AH HA).
  Proof. exact (LibRepAP.LR_FILE_AH_ok _ _ _ _ _ _ _ rep_lawsA_inst). Qed.
End Inst.
