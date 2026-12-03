(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RF_malloc_spec RF_free_spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZtGzU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZtRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Ck Require CkLibDU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require HookRawUProof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZdStmtDU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRepU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdInit2U. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdLiftU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdBoundU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqSmallU.

Theorem zd_libDU_ok : forall rc : runConstT, @ZdStmtDU.zd_libDU rc ZdRepU.srep_def ZtRepU.trep.
Proof.
  intros rc. constructor.
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdInit2U.init2_ok.
    + intros F fc. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Ck.CkLibDU.ck_libDU_all _).
    + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.HookRawUProof.zalloc_hook_denied_ok;
        first [ exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_malloc_spec.rmalloc_spec
              | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_free_spec.rfree_spec_proof ].
    + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.HookRawUProof.zalloc_hook_granted_ok;
        first [ exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_malloc_spec.rmalloc_spec
              | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_free_spec.rfree_spec_proof ].
    + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.HookRawUProof.zfree_hook_raw_ok;
        first [ exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_malloc_spec.rmalloc_spec
              | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_free_spec.rfree_spec_proof ].
  - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdLiftU.deflatePending_stmtU_r11.
    exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdDeqSmallU.deq_pend14_ok.
  - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdLiftU.deflateBound_lift.
    + exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdDeqSmallU.deq_bound_ok.
    + exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdBoundU.deflateBound_stmtU0_holds _
               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtGzU.trep_gz_r2_ok).
Qed.
