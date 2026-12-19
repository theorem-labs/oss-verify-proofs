(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.StreamDeflate Require PumpUbsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Update Require AdjustUbsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Params Require ParametersUbsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateDictionary Require ReadDictionaryUbsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateReset Require RestartUbsan.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZtRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require CalleeKits6u DeflEarly6u DeflRank6u DeflFront6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZdStmt2DU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRepU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdDeqResetU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdParamsU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdDeflBlockU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdLib2DU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiStmtU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRdiDeflU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRdiProjU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdParamsU ZdRdiProjU.    
Open Scope Z_scope.



Definition SAFEU3 (gzh : gz_header) (ds : deflate_state) (f : Z) : Prop :=
  (ZdLib2DU.SAFEU gzh ds f \/ DeflRank6u.SAFER gzh ds f) \/ DeflFront6u.SAFEF gzh ds f.

Definition DRGU3 : forall fx : Model.PropExec.FPState, @DeflEarly6u.deflate_run6uge fx CalleeKits6u.ROM6u SAFEU3 :=
  fun fx => ZdLib2DU.uge_or fx CalleeKits6u.ROM6u _ _
              (ZdLib2DU.uge_or fx CalleeKits6u.ROM6u _ _ (ZdLib2DU.DRGU fx) (@DeflRank6u.deflate_run6uge_rank_U6 fx))
              (@DeflFront6u.deflate_run6uge_front_U6 fx).

Section Lib3DU.
Context {rc : runConstT}.
Hypothesis DFACTS6x3 : ZdLib2DU.dfacts_stmt SAFEU3.
Hypothesis BS_ROOM_SD : forall (m : word -> option byte) L HA pv z ds, ZdRepU.srep_def m L HA pv z ds ->
  ds_strstart ds - ds_block_start ds <= 2^61.
Hypothesis SETDICT : ZdStmt2DU.deflateSetDictionary_stmtU ZdRepU.srep_def.
Hypothesis COPY : @ZdStmt2DU.deflateCopy_stmtU rc ZdRepU.srep_def.
Hypothesis RDIS : ZdRdiStmtU.rdi_apisU.
Hypothesis RDI_PSW : ZdHzPswU.RDI_PARAMS_SWITCH14.
Hypothesis GSN_PU : ZdParamsU.gsn_stmtU.    



Theorem zd_lib3DU_of : @ZdStmt2DU.zd_lib2DU rc ZdRepU.srep_def ZtRepU.trep.
Proof.
  constructor.
  - exact (PumpUbsan.lower SAFEU3 DRGU3 DFACTS6x3 ZdRdiDeflU.rdi_deflate_ok ZdRdiProjU.byx_U).
  - eapply ParametersUbsan.lower;
      first [ exact (ZdDeflBlockU.zd_block_of SAFEU3 DRGU3 DFACTS6x3 ZdRdiDeflU.rdi_deflate_ok ZdRdiProjU.byx_U)
            | exact (ZdLib2DU.bs_room_of BS_ROOM_SD) | exact RDI_PSW | exact GSN_PU | exact ZdRdiProjU.byx_U ].
  - exact (AdjustUbsan.tune RDIS).
  - exact SETDICT.
  - exact ReadDictionaryUbsan.lower.
  - exact (RestartUbsan.reset RDIS).
  - exact (RestartUbsan.keep RDIS).
  - exact (AdjustUbsan.header RDIS).
  - exact (AdjustUbsan.prime RDIS).
  - exact COPY.
Qed.
End Lib3DU.
