(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import GzHeader DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require CalleeKits6u DeflEarly6uE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdLib3DU ZdLib3DUE ZdSafeIncUE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdC1U ZdRdiProjU ZdRdiBsU ZdPblSmallZcU ZdRdiDeflU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdParamsNiStmtU ZdParamsNiZcU ZdBlockNiZcU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zc Require ZcRep0U.
Import ListNotations.
Open Scope Z_scope.

Module OP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.
Module CK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.CalleeKits6u.
Module EE := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflEarly6uE.
Module L3 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdLib3DU.
Module L3E := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdLib3DUE.
Module SI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdSafeIncUE.
Module C1 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdC1U.
Module RP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdRdiProjU.
Module RB := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdRdiBsU.
Module PB := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdPblSmallZcU.
Module RD := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdRdiDeflU.
Module NS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdParamsNiStmtU.
Module NZ := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdParamsNiZcU.
Module BN := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdBlockNiZcU.
Module ZR0 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zc.ZcRep0U.

#[local] Abbreviation mem := (word -> option byte).

 
Definition TREP0U (m : mem) (t : DslZlibS.zt) (LA : list block) (HA : Z -> option Z) : Prop :=
  DslZlibS.zt_heads t = [] /\ (forall k a, 0 < k -> HA k = Some a -> False).

 
Lemma uge_monoE : forall (fx : OP.FPState) ROM (S1 S2 : gz_header -> deflate_state -> Z -> Prop),
  (forall gzh ds f, S1 gzh ds f -> S2 gzh ds f) ->
  @EE.deflate_run6ugeE fx ROM S2 -> @EE.deflate_run6ugeE fx ROM S1.
Proof.
  intros fx ROM S1 S2 INC H m0 S0 p zp ds flush ra sp regs gzh E N C ZH IC DP IN M1 M2 RET ZR RO HD HS R10 R11 R2 R1.
  exact (H m0 S0 p zp ds flush ra sp regs gzh E N C ZH IC DP IN M1 M2 RET ZR RO HD (INC _ _ _ HS) R10 R11 R2 R1).
Qed.

 
Definition DRGU3N : forall fx : OP.FPState, @EE.deflate_run6ugeE fx CK.ROM6u L3.SAFEU3 :=
  fun fx => uge_monoE fx CK.ROM6u L3.SAFEU3 L3E.SAFEU3E SI.zsu_safeu3_inc (L3E.DRGU3E fx).

 
Theorem dpt_ni_zcU_closed : forall {rc : runConstT} (ni : Z),
  @NS.deflateParams_stmtU_ni rc ZR0.srep_def_zc0 TREP0U ni.
Proof.
  intros rc ni.
  exact (@NZ.deflateParams_stmtU_ni_zc0 rc TREP0U (fun m t LA HA H => proj1 H) ni
           (@BN.zd_block_niU rc L3.SAFEU3 DRGU3N
              (@C1.dfacts0_zc RP.mi0_zc RB.bslibv0_zc PB.pbl_small0_ZcU)
              RD.rdi_deflate_ok TREP0U ni)).
Qed.
