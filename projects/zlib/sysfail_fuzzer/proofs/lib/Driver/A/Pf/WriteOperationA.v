(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require stage_siteSA_stmt stage_siteSA_io_proof GzRepsCA LibRepFullA ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require PublicWriteCallA PublicWriteBindingA GzipErrorResultA
  SA_A44_proof SA_A44_write_defs SA_A44_write_pre SA_A53_slot.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverOperationsA GzRhinvCA LibLawsGlueA LibLawsStateA
  LibRepA LibRepAP AciRowsSA PinnedGzipCloseA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Section Operation.
  Context {rc : runConstT}.
  Local Notation AI := (@AInstanceFSA.AI_SA rc).
  Local Notation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA.
  Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
  Local Notation gd := GzRepsCA.gz_defrepCA.
  Local Notation gi := GzRepsCA.gz_infrepCA.
  Local Notation gr := GzRhinvCA.gz_rhinvCA.
  Local Ltac dsl := rewrite AInstanceFSA.AI_SA_aci;apply AciRowsSA.covb_ok;vm_compute;reflexivity.
  Lemma stage : stage_siteSA_stmt.stage_siteSA_io_stmt LR hp AI.
  Proof.
    apply stage_siteSA_io_proof.stage_siteSA_io; first [operation_frame|dsl
        |exact (LibLawsGlueA.LR_FRAME_S_lawA_of LR hp OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.lib_lawsA_full)
        |exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.ll_hp_noneA _ _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.lib_lawsA_full)
        |exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.ll_bytesA _ _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.lib_lawsA_full)
        |intros m d ps LA LBL e L I;pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.ll_kindsA _ _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.lib_lawsA_full _ _ _ _ _ _ L I)
          as (D & H & N & P & R & B & _);exact (conj D (conj H (conj N (conj P (conj R B)))))].
  Qed.
  Lemma blocks : SA_A44_write_defs.write_blocks44 LR.
  Proof. exact (LibLawsStateA.LR_BLKS_lawA_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA gd gi gr). Qed.
  Lemma slot : SA_A53_slot.slot_rep53_law LR gr gd gi.
  Proof. exact (LibRepAP.LR_GZ_REP_LAW_A_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA gd gi gr). Qed.
  Theorem write resv (compress : PinnedGzipCloseA.compress resv) (initialize : PinnedGzipCloseA.initialize resv)
      (diagnostic : GzipErrorResultA.either_allocation resv) : DriverOperationsA.operation resv 44%N.
  Proof.
    apply SA_A44_proof.sa44_armx; first [operation_frame|exact hget0_call|exact stage|exact note_call|exact slot|exact blocks
      |exact (PublicWriteCallA.call resv compress initialize diagnostic)|unfold SA_A44_write_pre.write_aci44;dsl|reflexivity].
  Qed.
End Operation.
