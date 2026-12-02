(*              (Part D, the deflate top,           ): ZdStmtDU.zd_libDU for the concrete srep_def / trep, the top's ZD_U,
   CLOSED. Its three fields are proved files; this is wiring only:
   - init2: ZdInit2U.init2_ok over CkLibDU's checks and HookRawUProof's hooks (malloc / free specs, as the top's ZI_U);
   - pending: ZdLiftU.deflatePending_stmtU_r11 with ZdDeqSmallU.deq_pend_ok;
   - bound: ZdLiftU.deflateBound_lift (ZdDeqSmallU.deq_bound_ok) of ZdBoundU.deflateBound_stmtU0_holds at ZtRepU.trep,
     whose header law is unit-d's ZtGzU.trep_gz_r2_ok. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RF_malloc_spec RF_free_spec.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZtGzU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZtRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Ck Require CkLibDU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require HookRawUProof.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZdStmtDU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdRepU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdInit2U. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdLiftU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdBoundU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd Require ZdDeqSmallU.

Theorem zd_libDU_ok : forall rc : runConstT, @ZdStmtDU.zd_libDU rc ZdRepU.srep_def ZtRepU.trep.
Proof.
  intros rc. constructor.
  - eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdInit2U.init2_ok.
    + intros F fc. exact (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Ck.CkLibDU.ck_libDU_all _).
    + eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi.HookRawUProof.zalloc_hook_denied_ok;
        first [ exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.RF_malloc_spec.rmalloc_spec
              | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.RF_free_spec.rfree_spec_proof ].
    + eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi.HookRawUProof.zalloc_hook_granted_ok;
        first [ exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.RF_malloc_spec.rmalloc_spec
              | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.RF_free_spec.rfree_spec_proof ].
    + eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi.HookRawUProof.zfree_hook_raw_ok;
        first [ exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.RF_malloc_spec.rmalloc_spec
              | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.RF_free_spec.rfree_spec_proof ].
  - apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdLiftU.deflatePending_stmtU_r11.
    exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd.ZdDeqSmallU.deq_pend14_ok.
  - apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdLiftU.deflateBound_lift.
    + exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd.ZdDeqSmallU.deq_bound_ok.
    + exact (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdBoundU.deflateBound_stmtU0_holds _
               OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZtGzU.trep_gz_r2_ok).
Qed.
