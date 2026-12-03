(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZtRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Ck Require CkLibP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require CalleeKits6p DeflEarly6p DeflRank6p DeflFront6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqSmallU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiStmtU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdRdiDeflU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZdStmt2DP.   From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdRepP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdLiftP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdParamsP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdDeflTopP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdDeflBlockP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdDeqResetP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdLib2DP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdRdiProjP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdParamsP ZdRdiProjP.    
Open Scope Z_scope.



Definition SAFEP3 (gzh : gz_header) (ds : deflate_state) (f : Z) : Prop :=
  (ZdLib2DP.SAFEP gzh ds f \/ DeflRank6p.SAFER gzh ds f) \/ DeflFront6p.SAFEF gzh ds f.

Definition DRGP3 : forall fx : PropExec.FPState, @DeflEarly6p.deflate_run6pge fx CalleeKits6p.ROM6p SAFEP3 :=
  fun fx => ZdLib2DP.pge_or fx CalleeKits6p.ROM6p _ _
              (ZdLib2DP.pge_or fx CalleeKits6p.ROM6p _ _ (ZdLib2DP.DRGP fx) (@DeflRank6p.deflate_run6pge_rank_P6 fx))
              (@DeflFront6p.deflate_run6pge_front_P6 fx).

Section Lib3DP.
Context {rc : runConstT}.
Hypothesis DFACTS6xp3 : ZdLib2DP.dfacts_stmtP SAFEP3.
Hypothesis SETDICT : ZdStmt2DP.deflateSetDictionary_stmtP ZdRepP.srep_def.
Hypothesis COPY : @ZdStmt2DP.deflateCopy_stmtP rc ZdRepP.srep_def.
Hypothesis RDIS : ZdRdiStmtU.rdi_apisU.
Hypothesis RDI_PSW : ZdHzPswU.RDI_PARAMS_SWITCH14.
Hypothesis GSN_PP : ZdParamsP.gsn_stmtP.    

 
Local Ltac lift_sideP row :=
  first [ exact row | exact RDIS
        | intros F fc; exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Ck.CkLibP.ck_libP (fx := PropExec.mkFP F fc))
        | idtac ].

Theorem zd_lib3DP_of : @ZdStmt2DP.zd_lib2DP rc ZdRepP.srep_def ZtRepP.trep.
Proof.
   
  constructor.
  - exact (ZdDeflTopP.deflate_stmtP_of SAFEP3 DRGP3 DFACTS6xp3 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdRdiDeflU.rdi_deflate_ok ZdRdiProjP.byx_P).
  - eapply (ZdParamsP.deflateParams_stmtP_ok ZtRepP.trep);
      first [ exact (ZdDeflBlockP.zd_block_ofP SAFEP3 DRGP3 DFACTS6xp3 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdRdiDeflU.rdi_deflate_ok ZdRdiProjP.byx_P)
            | exact RDI_PSW | exact GSN_PP | exact ZdRdiProjP.byx_P ].
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdLiftP.deflateTune_stmtP_r11; lift_sideP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdDeqSmallU.deq_tune_ok.
  - exact SETDICT.
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdLiftP.deflateGetDictionary_stmtP_r11; lift_sideP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdDeqSmallU.deq_getdict_ok.
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdLiftP.deflateReset_stmtP_r11; lift_sideP ZdLib2DP.deq_reset14_okP.
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdLiftP.deflateResetKeep_stmtP_r11; lift_sideP ZdLib2DP.deq_resetkeep14_okP.
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdLiftP.deflateSetHeader_stmtP_r11; lift_sideP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdDeqSmallU.deq_setheader_ok.
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdLiftP.deflatePrime_stmtP_r11; lift_sideP ZdLib2DP.deq_prime14_okP.
  - exact COPY.
Qed.
End Lib3DP.
