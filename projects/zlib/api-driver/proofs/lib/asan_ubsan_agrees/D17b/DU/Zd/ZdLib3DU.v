(*              (Part D, the RANK split,           ): ZdStmt2DU.zd_lib2DU as ZdLib2DU's decomposition with the run
   widened by        's two runs, RANK (      , DeflRank6u.deflate_run6uge_rank_U6) and the front's Z_OK return (      ,
   DeflFront6u.deflate_run6uge_front_U6): SAFEU3 = (SAFEU \/ SAFER) \/ SAFEF, DRGU3 the uge_or of ZdLib2DU's DRGU and
   the two runs. DFACTS6x3 is dfacts_stmt SAFEU3: a call of the RANK / FINISH-with-input class discharges SAFER
   (ZdDeflRankU), a call the entry flush stops at GZIP_STATE with a record SAFEF (ZdDeflFrontU), every other call SAFEU
   as before, so neither class is a premise of DFACTS. The other three premises are ZdLib2DU's. NEW.
   r17 (          , the RDI text): as ZdLib2DU r17: rdi_deflate_ok / byx_U into deflate and the inner flush, the RDIS /
   RDI_PSW premises for the lifts and deflateParams' switch. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require ZtRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Ck Require CkLibDU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require CalleeKits6u DeflEarly6u DeflRank6u DeflFront6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require ZdStmt2DU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRepU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdLiftU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqSmallU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeqResetU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdParamsU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflTopU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflBlockU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdLib2DU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiStmtU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRdiDeflU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRdiProjU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdParamsU ZdRdiProjU.   (* r17g: gsn_stmtU, byx_U *)
Open Scope Z_scope.

(** the run's SAFE: ZdLib2DU's (the instance or an early return),        's RANK / FINISH-with-input class, or the
    front's Z_OK return *)
Definition SAFEU3 (gzh : gz_header) (ds : deflate_state) (f : Z) : Prop :=
  (ZdLib2DU.SAFEU gzh ds f \/ DeflRank6u.SAFER gzh ds f) \/ DeflFront6u.SAFEF gzh ds f.

Definition DRGU3 : forall fx : asan_ubsan_agrees.PropExec.FPState, @DeflEarly6u.deflate_run6uge fx CalleeKits6u.ROM6u SAFEU3 :=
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
Hypothesis GSN_PU : ZdParamsU.gsn_stmtU.   (* r17g: the guard's fact (       's ZdParams rider) *)

(* DC14 (                       , if ruled): field by field, as ZdLib2DU's zd_lib2DU_of; the reset / resetkeep / prime
   rows are ZdRows14U's (the 1.4 rows; the three lines s2's twin holds). A failing `exact` of a 1.3.1 model row against
   ZdLiftU's 1.4 row unfolds both model functions past the build cap. *)
Local Ltac lift_side3 row :=
  first [ exact row | exact RDIS
        | intros F fc; exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Ck.CkLibDU.ck_libDU_all _) ].

Theorem zd_lib3DU_of : @ZdStmt2DU.zd_lib2DU rc ZdRepU.srep_def ZtRepU.trep.
Proof.
  constructor.
  - exact (ZdDeflTopU.deflate_stmtU_of SAFEU3 DRGU3 DFACTS6x3 ZdRdiDeflU.rdi_deflate_ok ZdRdiProjU.byx_U).
  - eapply (ZdParamsU.deflateParams_stmtU_ok ZtRepU.trep);
      first [ exact (ZdDeflBlockU.zd_block_of SAFEU3 DRGU3 DFACTS6x3 ZdRdiDeflU.rdi_deflate_ok ZdRdiProjU.byx_U)
            | exact (ZdLib2DU.bs_room_of BS_ROOM_SD) | exact RDI_PSW | exact GSN_PU | exact ZdRdiProjU.byx_U ].
  - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdLiftU.deflateTune_stmtU_r11;
      lift_side3 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdDeqSmallU.deq_tune_ok.
  - exact SETDICT.
  - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdLiftU.deflateGetDictionary_stmtU_r11;
      lift_side3 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdDeqSmallU.deq_getdict_ok.
  - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdLiftU.deflateReset_stmtU_r11;
      lift_side3 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRows14U.deq_reset14_ok.
  - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdLiftU.deflateResetKeep_stmtU_r11;
      lift_side3 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRows14U.deq_resetkeep14_ok.
  - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdLiftU.deflateSetHeader_stmtU_r11;
      lift_side3 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdDeqSmallU.deq_setheader_ok.
  - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdLiftU.deflatePrime_stmtU_r11;
      lift_side3 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRows14U.deq_prime14_ok.
  - exact COPY.
Qed.
End Lib3DU.
