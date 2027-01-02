(*              (Part D, the RANK split, P side,           ): the P twin of                 ZdStmt2DP.zd_lib2DP as
   ZdLib2DP's decomposition with the run widened by        's two P runs, RANK (      , deflate_run6pge_rank_P6) and the
   front's Z_OK return (      , DeflFront6p.deflate_run6pge_front_P6): SAFEP3 = (SAFEP \/ SAFER) \/ SAFEF, DRGP3 the
   pge_or of ZdLib2DP's DRGP and the two runs. DFACTS6xp3 is dfacts_stmtP SAFEP3; the other two premises are
   ZdLib2DP's. NEW.
   r17 (          , the RDI text): as ZdLib3DU r17 (rdi_deflate_ok / byx_P; RDIS and RDI_PSW premises). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZtRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Ck Require CkLibP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require CalleeKits6p DeflEarly6p DeflRank6p DeflFront6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqSmallU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiStmtU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRdiDeflU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZdStmt2DP. (*    , multi-statement line missed by r39rewrite (             ): was D17b.DP.Zd *) From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdRepP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdLiftP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdParamsP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdDeflTopP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdDeflBlockP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdDeqResetP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdLib2DP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdRdiProjP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdParamsP ZdRdiProjP.   (* r17g: gsn_stmtP, byx_P *)
Open Scope Z_scope.

(** the run's SAFE: ZdLib2DP's (the instance or an early return),        's RANK / FINISH-with-input class, or the
    front's Z_OK return *)
Definition SAFEP3 (gzh : gz_header) (ds : deflate_state) (f : Z) : Prop :=
  (ZdLib2DP.SAFEP gzh ds f \/ DeflRank6p.SAFER gzh ds f) \/ DeflFront6p.SAFEF gzh ds f.

Definition DRGP3 : forall fx : asan_ubsan_agrees.PropExec.FPState, @DeflEarly6p.deflate_run6pge fx CalleeKits6p.ROM6p SAFEP3 :=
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
Hypothesis GSN_PP : ZdParamsP.gsn_stmtP.   (* r17g: the guard's fact (       's ZdParams rider) *)

(** DC14-P: the six lifts' side goals (the row, the RDI rows, the checksum library), one field at a time *)
Local Ltac lift_sideP row :=
  first [ exact row | exact RDIS
        | intros F fc; exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Ck.CkLibP.ck_libP (fx := asan_ubsan_agrees.PropExec.mkFP F fc))
        | idtac ].

Theorem zd_lib3DP_of : @ZdStmt2DP.zd_lib2DP rc ZdRepP.srep_def ZtRepP.trep.
Proof.
  (* DC14-P (       ): field by field, ZdLib2DP's 1.4 rows (ZdLib2DP's note) *)
  constructor.
  - exact (ZdDeflTopP.deflate_stmtP_of SAFEP3 DRGP3 DFACTS6xp3 ZdRdiDeflU.rdi_deflate_ok ZdRdiProjP.byx_P).
  - eapply (ZdParamsP.deflateParams_stmtP_ok ZtRepP.trep);
      first [ exact (ZdDeflBlockP.zd_block_ofP SAFEP3 DRGP3 DFACTS6xp3 ZdRdiDeflU.rdi_deflate_ok ZdRdiProjP.byx_P)
            | exact RDI_PSW | exact GSN_PP | exact ZdRdiProjP.byx_P ].
  - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdLiftP.deflateTune_stmtP_r11; lift_sideP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdDeqSmallU.deq_tune_ok.
  - exact SETDICT.
  - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdLiftP.deflateGetDictionary_stmtP_r11; lift_sideP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdDeqSmallU.deq_getdict_ok.
  - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdLiftP.deflateReset_stmtP_r11; lift_sideP ZdLib2DP.deq_reset14_okP.
  - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdLiftP.deflateResetKeep_stmtP_r11; lift_sideP ZdLib2DP.deq_resetkeep14_okP.
  - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdLiftP.deflateSetHeader_stmtP_r11; lift_sideP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdDeqSmallU.deq_setheader_ok.
  - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdLiftP.deflatePrime_stmtP_r11; lift_sideP ZdLib2DP.deq_prime14_okP.
  - exact COPY.
Qed.
End Lib3DP.
