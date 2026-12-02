(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZtRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Ck Require CkLibDU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require DSLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require DeflInst6x CalleeKits6u Defl6xApi DeflEarly6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateHdrpDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZdStmt2DU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRepU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdTwinU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdLiftU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqSmallU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdDeqResetU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdParamsU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeflGzU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdDeflTopU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdDeflBlockU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRows14U.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require AdlerModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdSetDictU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdCopyClosedU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiStmtU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRdiDeflU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRdiProjU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiSdStmtU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdParamsU ZdRdiProjU.    
Open Scope Z_scope.

 
Definition DRG6x : forall fx : PropExec.FPState, @Defl6xApi.deflate_run6ug fx CalleeKits6u.ROM6u DeflInst6x.SAFEG6x :=
  fun fx => @DeflInst6x.deflate_run6ug_U6 fx ZdDeflGzU.deflate_core_g_null.

 
Lemma ug_uge : forall (fx : PropExec.FPState) ROM S, @Defl6xApi.deflate_run6ug fx ROM S -> @DeflEarly6u.deflate_run6uge fx ROM S.
Proof.
  intros fx ROM S H mem S0 p zp ds flush ra sp regs gzh E N C ZH IC DP IN _ _ RET ZR RO HD HS R10 R11 R2 R1.
  exact (H mem S0 p zp ds flush ra sp regs gzh E N C ZH IC DP IN RET ZR RO HD HS R10 R11 R2 R1).
Qed.

Lemma uge_or : forall (fx : PropExec.FPState) ROM S1 S2,
  @DeflEarly6u.deflate_run6uge fx ROM S1 -> @DeflEarly6u.deflate_run6uge fx ROM S2 ->
  @DeflEarly6u.deflate_run6uge fx ROM (fun gzh ds f => S1 gzh ds f \/ S2 gzh ds f).
Proof.
  intros fx ROM S1 S2 H1 H2 mem S0 p zp ds flush ra sp regs gzh E N C ZH IC DP IN M1 M2 RET ZR RO HD [HS|HS] R10 R11 R2 R1.
  - exact (H1 mem S0 p zp ds flush ra sp regs gzh E N C ZH IC DP IN M1 M2 RET ZR RO HD HS R10 R11 R2 R1).
  - exact (H2 mem S0 p zp ds flush ra sp regs gzh E N C ZH IC DP IN M1 M2 RET ZR RO HD HS R10 R11 R2 R1).
Qed.

 
Definition SAFEU (gzh : gz_header) (ds : deflate_state) (f : Z) : Prop :=
  DeflInst6x.SAFEG6x gzh ds f \/ DeflEarly6u.SAFEE gzh ds f.

Definition DRGU : forall fx : PropExec.FPState, @DeflEarly6u.deflate_run6uge fx CalleeKits6u.ROM6u SAFEU :=
  fun fx => uge_or fx CalleeKits6u.ROM6u _ _ (ug_uge fx _ _ (DRG6x fx)) (@DeflEarly6u.deflate_run6uge_U6 fx).

 
Definition dfacts_stmt (SAFEG : gz_header -> deflate_state -> Z -> Prop) : Prop :=
  forall (m : word -> option byte) (L : N -> option block) (HA : Z -> option Z) (LA : list block) (t : DslZlibS.zt)
    (pv : Z) (z : zstrm) (ds ds' : deflate_state) (S : Z) (p : DSLayout.ds_ptrs) (gh : Z) (inb : list Z) (out_cap flush : Z),
  ZdRepU.srep_def m L HA pv z ds -> ZdDeqU.DEQs ds ds' -> ZdRepU.srep_at m L HA pv z ds' S p gh -> ZtRepU.trep m t LA HA ->
  Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 -> 0 <= out_cap < 2^31 -> Z_NO_FLUSH <= flush <= Z_TREES ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.dslp_deflate_bad (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) ds (zlength inb) out_cap flush = false ->
  DeflateHdrpDef.HDRP (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) ds ->
  (ds_gzhead ds <> 0 ->
     (forall l, gzh_name (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) = Some l -> In 0 l)
     /\ (forall l, gzh_comment (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) = Some l -> In 0 l)
     /\ (forall l, gzh_extra (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) = Some l ->
           Z.land (gzh_extra_len (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds))) 65535 <= zlength l)) ->
  exists ds'' : deflate_state, ZdDeqU.DEQs ds ds'' /\ ZdRepU.srep_at m L HA pv z ds'' S p gh
    /\ ZdDeflTopU.dfacts SAFEG (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) ds ds'' gh (mkZCall inb out_cap z) flush.



Lemma bs_room_of : (forall (m : word -> option byte) L HA pv z ds, ZdRepU.srep_def m L HA pv z ds ->
                      ds_strstart ds - ds_block_start ds <= 2^61) ->
  forall (m : word -> option byte) L HA pv z ds, ZdRepU.srep_def m L HA pv z ds ->
    ds_strstart ds - ds_block_start ds + ds_lookahead ds < 2^63.
Proof.
  intros SD m L HA pv z ds SR. pose proof (SD m L HA pv z ds SR) as B.
  destruct SR as (ds' & DQ & (S & p & gh & SA) & _ & _ & _).
  destruct SA as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & IV).
  destruct IV as (_ & _ & _ & _ & _ & _ & _ & LA & _).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdTwinU.DEQs_f ds ds' DQ) as F.
  do 21 (destruct F as (_ & F)). destruct F as (EL & _). lia.
Qed.

Section Lib2DU.
Context {rc : runConstT}.
Hypothesis DFACTS6x : dfacts_stmt SAFEU.
Hypothesis BS_ROOM_SD : forall (m : word -> option byte) L HA pv z ds, ZdRepU.srep_def m L HA pv z ds ->
  ds_strstart ds - ds_block_start ds <= 2^61.
Hypothesis SETDICT : ZdStmt2DU.deflateSetDictionary_stmtU ZdRepU.srep_def.
Hypothesis COPY : @ZdStmt2DU.deflateCopy_stmtU rc ZdRepU.srep_def.
 
Hypothesis RDIS : ZdRdiStmtU.rdi_apisU.
Hypothesis RDI_PSW : ZdHzPswU.RDI_PARAMS_SWITCH14.
Hypothesis GSN_PU : ZdParamsU.gsn_stmtU.    



Local Ltac lift_side row :=
  first [ exact row | exact RDIS
        | intros F fc; exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Ck.CkLibDU.ck_libDU_all _) ].

Theorem zd_lib2DU_of : @ZdStmt2DU.zd_lib2DU rc ZdRepU.srep_def ZtRepU.trep.
Proof.
  constructor.
  - exact (ZdDeflTopU.deflate_stmtU_of SAFEU DRGU DFACTS6x ZdRdiDeflU.rdi_deflate_ok ZdRdiProjU.byx_U).
  - eapply (ZdParamsU.deflateParams_stmtU_ok ZtRepU.trep);
      first [ exact (ZdDeflBlockU.zd_block_of SAFEU DRGU DFACTS6x ZdRdiDeflU.rdi_deflate_ok ZdRdiProjU.byx_U)
            | exact (bs_room_of BS_ROOM_SD) | exact RDI_PSW | exact GSN_PU | exact ZdRdiProjU.byx_U ].
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdLiftU.deflateTune_stmtU_r11;
      lift_side OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdDeqSmallU.deq_tune_ok.
  - exact SETDICT.
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdLiftU.deflateGetDictionary_stmtU_r11;
      lift_side OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdDeqSmallU.deq_getdict_ok.
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdLiftU.deflateReset_stmtU_r11;
      lift_side OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdRows14U.deq_reset14_ok.
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdLiftU.deflateResetKeep_stmtU_r11;
      lift_side OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdRows14U.deq_resetkeep14_ok.
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdLiftU.deflateSetHeader_stmtU_r11;
      lift_side OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdDeqSmallU.deq_setheader_ok.
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdLiftU.deflatePrime_stmtU_r11;
      lift_side OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdRows14U.deq_prime14_ok.
  - exact COPY.
Qed.
End Lib2DU.

 
Section Lib2DUok.
Context {rc : runConstT}.
Hypothesis DFACTS6x : dfacts_stmt SAFEU.
Hypothesis BS_ROOM_SD : forall (m : word -> option byte) L HA pv z ds, ZdRepU.srep_def m L HA pv z ds ->
  ds_strstart ds - ds_block_start ds <= 2^61.
Hypothesis ADLER_SD : forall (m : word -> option byte) L HA pv z ds, ZdRepU.srep_def m L HA pv z ds ->
  ds_wrap ds = 1 -> AdlerModel.adler_canon (zs_adler z).
Hypothesis RDIS : ZdRdiStmtU.rdi_apisU.
Hypothesis RDI_PSW : ZdHzPswU.RDI_PARAMS_SWITCH14.
Hypothesis GSN_PU : ZdParamsU.gsn_stmtU.    
Hypothesis RDI_SD : ZdRdiSdStmtU.RDI_SETDICT.    
Hypothesis DEQ_DC14 : ZdCopyClosedU.DEQ_DC14_row.    
Hypothesis RDI_DC14 : ZdCopyClosedU.RDI_DC14_row.
Hypothesis PH_DEQ : ZdCopyClosedU.PH_DEQ_row.

Theorem zd_lib2DU_ok : @ZdStmt2DU.zd_lib2DU rc ZdRepU.srep_def ZtRepU.trep.
Proof.
  eapply zd_lib2DU_of;
    first [ exact DFACTS6x | exact BS_ROOM_SD | exact (ZdSetDictU.deflateSetDictionary_stmtU_ok BS_ROOM_SD ADLER_SD RDI_SD)
          | exact (ZdCopyClosedU.copy_closed rc DEQ_DC14 RDI_DC14 PH_DEQ) | exact RDIS | exact RDI_PSW | exact GSN_PU
          | exact ZdRdiProjU.byx_U ].
Qed.
End Lib2DUok.
