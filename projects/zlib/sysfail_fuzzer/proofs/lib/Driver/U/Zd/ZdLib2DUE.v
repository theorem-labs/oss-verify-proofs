(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZtRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Ck Require CkLibDU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require DSLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require DeflInst6x DeflInst6xE CalleeKits6u Defl6xApi Defl6xApiE DeflEarly6u DeflEarly6uE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateHdrpDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZdStmt2DU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRepU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdTwinU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdLiftU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqSmallU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdDeqResetU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdParamsU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeflGzU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdDeflTopU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdDeflBlockU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRows14U.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require AdlerModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdSetDictU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdCopyClosedU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiStmtU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRdiDeflU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRdiProjU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiSdStmtU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdParamsU ZdRdiProjU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require Import ZdLib2DU.    
Open Scope Z_scope.

 
Definition DRG6xE : forall fx : Model.PropExec.FPState, @Defl6xApiE.deflate_run6ugE fx CalleeKits6u.ROM6u DeflInst6xE.SAFEG6xE :=
  fun fx => @DeflInst6xE.deflate_run6ug_U6E fx ZdDeflGzU.deflate_core_g_null.

 
Lemma ug_ugeE : forall (fx : Model.PropExec.FPState) ROM S, @Defl6xApiE.deflate_run6ugE fx ROM S -> @DeflEarly6uE.deflate_run6ugeE fx ROM S.
Proof.
  intros fx ROM S H mem S0 p zp ds flush ra sp regs gzh E N C ZH IC DP IN _ _ RET ZR RO HD HS R10 R11 R2 R1.
  exact (H mem S0 p zp ds flush ra sp regs gzh E N C ZH IC DP IN RET ZR RO HD HS R10 R11 R2 R1).
Qed.

Lemma uge_orE : forall (fx : Model.PropExec.FPState) ROM S1 S2,
  @DeflEarly6uE.deflate_run6ugeE fx ROM S1 -> @DeflEarly6uE.deflate_run6ugeE fx ROM S2 ->
  @DeflEarly6uE.deflate_run6ugeE fx ROM (fun gzh ds f => S1 gzh ds f \/ S2 gzh ds f).
Proof.
  intros fx ROM S1 S2 H1 H2 mem S0 p zp ds flush ra sp regs gzh E N C ZH IC DP IN M1 M2 RET ZR RO HD [HS|HS] R10 R11 R2 R1.
  - exact (H1 mem S0 p zp ds flush ra sp regs gzh E N C ZH IC DP IN M1 M2 RET ZR RO HD HS R10 R11 R2 R1).
  - exact (H2 mem S0 p zp ds flush ra sp regs gzh E N C ZH IC DP IN M1 M2 RET ZR RO HD HS R10 R11 R2 R1).
Qed.

 
Definition SAFEUE (gzh : gz_header) (ds : deflate_state) (f : Z) : Prop :=
  DeflInst6xE.SAFEG6xE gzh ds f \/ DeflEarly6u.SAFEE gzh ds f.

Definition DRGUE : forall fx : Model.PropExec.FPState, @DeflEarly6uE.deflate_run6ugeE fx CalleeKits6u.ROM6u SAFEUE :=
  fun fx => uge_orE fx CalleeKits6u.ROM6u _ _ (ug_ugeE fx _ _ (DRG6xE fx)) (@DeflEarly6uE.deflate_run6uge_U6E fx).
