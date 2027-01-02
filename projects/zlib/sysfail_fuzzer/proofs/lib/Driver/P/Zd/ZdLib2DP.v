(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.StreamDeflate Require PumpPlain.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Update Require AdjustPlain.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Params Require ParametersPlain.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateSetDictionary Require StoreDictionaryPlain.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateDictionary Require ReadDictionaryPlain.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateReset Require RestartPlain.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateCopy Require LibraryPlain.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZtRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require DSLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require CalleeKits6p Defl6xApip DeflEarly6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateHdrpDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeflGzU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiStmtU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdRdiDeflU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZdStmt2DP.   From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdRepP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdParamsP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdDeflBlockP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdSafe0bP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdDeflInstP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdCopyClosedP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdRdiProjP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require AdlerModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require TreeModel Api14 Deflate.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiSdStmtU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdParamsP ZdRdiProjP.    
Open Scope Z_scope.

 
Definition DRG6pB : forall fx : Model.PropExec.FPState, @Defl6xApip.deflate_run6pg fx CalleeKits6p.ROM6p ZdSafe0bP.SAFEG6pB :=
  fun fx => @ZdDeflInstP.deflate_run6pg_PB fx ZdDeflGzU.deflate_core_g_null.

 
Lemma pg_pge : forall (fx : Model.PropExec.FPState) ROM S, @Defl6xApip.deflate_run6pg fx ROM S -> @DeflEarly6p.deflate_run6pge fx ROM S.
Proof.
  intros fx ROM S H mem S0 p zp ds flush ra sp regs gzh E N C ZH IC DP IN _ _ RET ZR RO HD HS R10 R11 R2 R1.
  exact (H mem S0 p zp ds flush ra sp regs gzh E N C ZH IC DP IN RET ZR RO HD HS R10 R11 R2 R1).
Qed.

Lemma pge_or : forall (fx : Model.PropExec.FPState) ROM S1 S2,
  @DeflEarly6p.deflate_run6pge fx ROM S1 -> @DeflEarly6p.deflate_run6pge fx ROM S2 ->
  @DeflEarly6p.deflate_run6pge fx ROM (fun gzh ds f => S1 gzh ds f \/ S2 gzh ds f).
Proof.
  intros fx ROM S1 S2 H1 H2 mem S0 p zp ds flush ra sp regs gzh E N C ZH IC DP IN M1 M2 RET ZR RO HD [HS|HS] R10 R11 R2 R1.
  - exact (H1 mem S0 p zp ds flush ra sp regs gzh E N C ZH IC DP IN M1 M2 RET ZR RO HD HS R10 R11 R2 R1).
  - exact (H2 mem S0 p zp ds flush ra sp regs gzh E N C ZH IC DP IN M1 M2 RET ZR RO HD HS R10 R11 R2 R1).
Qed.

 
Definition SAFEP (gzh : gz_header) (ds : deflate_state) (f : Z) : Prop :=
  ZdSafe0bP.SAFEG6pB gzh ds f \/ DeflEarly6p.SAFEE gzh ds f.

Definition DRGP : forall fx : Model.PropExec.FPState, @DeflEarly6p.deflate_run6pge fx CalleeKits6p.ROM6p SAFEP :=
  fun fx => pge_or fx CalleeKits6p.ROM6p _ _ (pg_pge fx _ _ (DRG6pB fx)) (@DeflEarly6p.deflate_run6pge_P6 fx).

 
Definition dfacts_stmtP (SAFEG : gz_header -> deflate_state -> Z -> Prop) : Prop :=
  forall (m : word -> option byte) (L : N -> option block) (HA : Z -> option Z) (LA : list block) (t : DslZlibS.zt)
    (pv : Z) (z : zstrm) (ds ds' : deflate_state) (S : Z) (p : DSLayout.ds_ptrs) (gh : Z) (inb : list Z) (out_cap flush : Z),
  ZdRepP.srep_def m L HA pv z ds -> ZdDeqU.DEQs ds ds' -> ZdRepP.srep_at m L HA pv z ds' S p gh -> ZtRepP.trep m t LA HA ->
  Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 -> 0 <= out_cap < 2^31 -> Z_NO_FLUSH <= flush <= Z_TREES ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.dslp_deflate_bad (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) ds (zlength inb) out_cap flush = false ->
  DeflateHdrpDef.HDRP (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) ds ->
  (ds_gzhead ds <> 0 ->
     (forall l, gzh_name (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) = Some l -> In 0 l)
     /\ (forall l, gzh_comment (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) = Some l -> In 0 l)
     /\ (forall l, gzh_extra (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) = Some l ->
           Z.land (gzh_extra_len (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds))) 65535 <= zlength l)) ->
  exists ds'' : deflate_state, ZdDeqU.DEQs ds ds'' /\ ZdRepP.srep_at m L HA pv z ds'' S p gh
    /\ ZdDeflTopP.dfacts SAFEG (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) ds ds'' gh (mkZCall inb out_cap z) flush.



Definition deq_reset14_okP := RestartPlain.deq_reset14_okP.
Definition deq_resetkeep14_okP := RestartPlain.deq_resetkeep14_okP.

Definition deq_prime14_okP := AdjustPlain.deq_prime14_okP.

Section Lib2DP.
Context {rc : runConstT}.
Hypothesis DFACTS6xp : dfacts_stmtP SAFEP.
Hypothesis SETDICT : ZdStmt2DP.deflateSetDictionary_stmtP ZdRepP.srep_def.
Hypothesis COPY : @ZdStmt2DP.deflateCopy_stmtP rc ZdRepP.srep_def.
 
Hypothesis RDIS : ZdRdiStmtU.rdi_apisU.
Hypothesis RDI_PSW : ZdHzPswU.RDI_PARAMS_SWITCH14.
Hypothesis GSN_PP : ZdParamsP.gsn_stmtP.    

 
Theorem zd_lib2DP_of : @ZdStmt2DP.zd_lib2DP rc ZdRepP.srep_def ZtRepP.trep.
Proof.
  constructor.
  - exact (PumpPlain.lower SAFEP DRGP DFACTS6xp OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdRdiDeflU.rdi_deflate_ok ZdRdiProjP.byx_P).
  - eapply ParametersPlain.lower;
      first [ exact (ZdDeflBlockP.zd_block_ofP SAFEP DRGP DFACTS6xp OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdRdiDeflU.rdi_deflate_ok ZdRdiProjP.byx_P)
            | exact RDI_PSW | exact GSN_PP | exact ZdRdiProjP.byx_P ].
  - exact (AdjustPlain.tune RDIS).
  - exact SETDICT.
  - exact ReadDictionaryPlain.lower.
  - exact (RestartPlain.reset RDIS).
  - exact (RestartPlain.keep RDIS).
  - exact (AdjustPlain.header RDIS).
  - exact (AdjustPlain.prime RDIS).
  - exact COPY.
Qed.
End Lib2DP.

 
Section Lib2DPok.
Context {rc : runConstT}.
Hypothesis DFACTS6xp : dfacts_stmtP SAFEP.
Hypothesis SETDICT : ZdStmt2DP.deflateSetDictionary_stmtP ZdRepP.srep_def.
Hypothesis RDIS : ZdRdiStmtU.rdi_apisU.
Hypothesis RDI_PSW : ZdHzPswU.RDI_PARAMS_SWITCH14.
Hypothesis GSN_PP : ZdParamsP.gsn_stmtP.    
Hypothesis DEQ_DC14 : ZdCopyClosedP.DEQ_DC14_row.    
Hypothesis RDI_DC14 : ZdCopyClosedP.RDI_DC14_row.
Hypothesis PH_DEQ : ZdCopyClosedP.PH_DEQ_row.

Theorem zd_lib2DP_ok : @ZdStmt2DP.zd_lib2DP rc ZdRepP.srep_def ZtRepP.trep.
Proof.
  eapply zd_lib2DP_of;
    first [ exact DFACTS6xp | exact SETDICT | exact (@LibraryPlain.copy rc DEQ_DC14 RDI_DC14 PH_DEQ) | exact RDIS | exact RDI_PSW | exact GSN_PP | exact ZdRdiProjP.byx_P ].
Qed.
End Lib2DPok.

 
Section Lib2DPok2.
Context {rc : runConstT}.
Hypothesis DFACTS6xp : dfacts_stmtP SAFEP.
Hypothesis ADLER_SD : forall (m : word -> option byte) L HA pv z ds, ZdRepP.srep_def m L HA pv z ds ->
  ds_wrap ds = 1 -> AdlerModel.adler_canon (zs_adler z).
Hypothesis RDIS : ZdRdiStmtU.rdi_apisU.
Hypothesis RDI_PSW : ZdHzPswU.RDI_PARAMS_SWITCH14.
Hypothesis GSN_PP : ZdParamsP.gsn_stmtP.    
Hypothesis RDI_SD : ZdRdiSdStmtU.RDI_SETDICT.    
Hypothesis DEQ_DC14 : ZdCopyClosedP.DEQ_DC14_row.    
Hypothesis RDI_DC14 : ZdCopyClosedP.RDI_DC14_row.
Hypothesis PH_DEQ : ZdCopyClosedP.PH_DEQ_row.

Theorem zd_lib2DP_ok2 : @ZdStmt2DP.zd_lib2DP rc ZdRepP.srep_def ZtRepP.trep.
Proof.
  eapply zd_lib2DP_ok;
    first [ exact DFACTS6xp | exact (StoreDictionaryPlain.lower ADLER_SD RDI_SD) | exact RDIS | exact RDI_PSW | exact GSN_PP | exact ZdRdiProjP.byx_P
          | exact DEQ_DC14 | exact RDI_DC14 | exact PH_DEQ ].
Qed.
End Lib2DPok2.
