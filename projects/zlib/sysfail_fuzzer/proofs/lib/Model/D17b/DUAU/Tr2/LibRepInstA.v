(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp Require LibRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp Require LibRepAP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zi Require ZiRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zi Require ZiRepLawsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require ZtRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require ZtRepLawsA.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.

Section Inst.
  Variable srep_defA : (word -> option byte) -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Hypothesis SDF : LibRepA.SREP_DEF_FRAME_A srep_defA.
  Hypothesis SDM : LibRepA.SREP_DEF_MAP_A srep_defA.

   
  Definition librepC_A := LibRepA.librepA srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA.
  Definition librepC_AH (HA : Z -> option Z) := LibRepA.librepAH srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA HA.

  Theorem rep_lawsA_inst : LibRepA.rep_lawsA srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA.
  Proof.
    exact (conj SDF (conj ZiRepLawsA.srep_infA_frame (conj SDM (conj ZiRepLawsA.srep_infA_map
             (conj ZtRepLawsA.trepA_frame (conj ZtRepLawsA.trepA_fp (conj ZtRepLawsA.trepA_arena
             (conj ZtRepLawsA.trepA_cells (conj ZtRepLawsA.trepA_begin ZtRepLawsA.trepA_t))))))))).
  Qed.

  Theorem lib_lawsA_inst : LibRepA.lib_lawsA librepC_A LibRepA.hpA.
  Proof. exact (LibRepAP.LIB_LAWS_A_ok _ _ _ _ rep_lawsA_inst). Qed.
  Theorem lib_lawsAH_inst : forall HA, LibRepA.lib_lawsA (librepC_AH HA) LibRepA.hpA.
  Proof. exact (LibRepAP.LIB_LAWS_AH_ok _ _ _ _ rep_lawsA_inst). Qed.
  Theorem lr_fileAH_inst : forall HA, LibRepA.lr_file_stmtA (librepC_AH HA).
  Proof. exact (LibRepAP.LR_FILE_AH_ok _ _ _ _ rep_lawsA_inst). Qed.
End Inst.
