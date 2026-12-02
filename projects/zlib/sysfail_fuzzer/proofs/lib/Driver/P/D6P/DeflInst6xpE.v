(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel
  RefFlushPend1 RefDeflateHdr1 RefDeflateHdr2 RefDeflateHdr3 RefDeflateHdr5 RefDeflateTrl1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require RefFlushBlk11.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import TrStored6p Memset6_runp Segs6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import Callee6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require Import CalleeKits6_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import TreesRod6p TreesApi6p DeflBlkApi6p DeflSlow6_1pE DeflSlow6_2pE DeflSlow6_6pE DeflKit6pE Defl6ApipE Defl6_1pE Defl6_2pE Defl6_3pE Defl6_4pE Defl6_5pE Defl6_5bpE Defl6_6pE Defl6_MpE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import DeflBlkApi6pE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require CalleeKits6p TrFlushBits6p TrAlign6p DeflSlow6_MpE DeflSlow6_11pE TFB6_14p DeflStored6p_1E DeflStored6p_BE Defl6p_callsE Defl6xApipE Defl6x_TpE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.D6U Require Defl6x_T0.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

 
Definition STS6xp (ds : deflate_state) (f : Z) : Prop := DWF ds /\ DeflStored6p_BE.stored_safe6p ds f.
Definition SLS6xp (ds : deflate_state) (f : Z) : Prop := DWF ds /\ DeflSlow6_MpE.slow_safe6p RefFlushBlk11.fb_safe ds f.

 
Definition SAFEG6xp := Defl6x_TpE.SAFEGxp STS6xp (fun _ _ => False) SLS6xp (fun _ _ => False) (fun _ _ => False).

 
Lemma lz_arm6p_stored : forall RM SAFE, DeflStored6p_BE.deflate_stored_run6p RM SAFE ->
  Defl6p_callsE.lz_arm6p RM AddrPS.f_deflate_stored deflate_stored SAFE.
Proof.
  intros RM SAFE H. exists DeflStored6p_1E.DSTORED_FRAME6p.
  split; [unfold DeflStored6p_1E.DSTORED_FRAME6p, DEFL_K6p, DEFL_FR6p; lia | exact H].
Qed.

 
Lemma a6p_none : forall RM entry g, Defl6p_callsE.lz_arm6p RM entry g (fun _ _ => False).
Proof.
  intros RM entry g. exists DSLOW_FRAME6. split; [unfold DSLOW_FRAME6, DEFL_K6p, DEFL_FR6p; lia|].
  unfold lz_contract6p. intros mem S p zp ds flush ra sp regs _ _ _ _ HS. exact (False_ind _ HS).
Qed.

 
Theorem deflate_run6pg_P6 : Defl6x_T0.CORE_NULL -> Defl6xApipE.deflate_run6pg CalleeKits6p.ROM6p SAFEG6xp.
Proof.
  intros NULLG.
  exact (Defl6x_TpE.deflate_run6p_okgx NULLG CalleeKits6p.ROM6p STS6xp (fun _ _ => False) SLS6xp (fun _ _ => False)
           (fun _ _ => False) CalleeKits6p.memcpy_run6p_ok TrFlushBits6p.tr_flush_bits_run6p_ok
           (lz_arm6p_stored CalleeKits6p.ROM6p STS6xp
              (DeflStored6p_BE.deflate_stored_run6p_ok CalleeKits6p.ROM6p CalleeKits6p.memcpy_run6p_ok
                 TrFlushBits6p.tr_flush_bits_run6p_ok CalleeKits6p.adler32_run6p_ok CalleeKits6p.rom_local6p_ok))
           (a6p_none _ _ _)
           (Defl6p_callsE.lz_arm6p_slow CalleeKits6p.ROM6p SLS6xp
              (DeflSlow6_11pE.deflate_slow_run6p_ok CalleeKits6p.ROM6p RefFlushBlk11.fb_safe CalleeKits6p.memcpy_run6p_ok
                 memset_run6p_ok CalleeKits6p.adler32_run6p_ok TrFlushBits6p.tr_flush_bits_run6p_ok
                 TFB6_14p.tr_flush_block_run6p_ok CalleeKits6p.rom_local6p_ok))
           (a6p_none _ _ _) (a6p_none _ _ _)
           CalleeKits6p.rom_local6p_ok memset_run6p_ok tr_stored_block_run6p_ok TrAlign6p.tr_align_run6p_ok).
Qed.
End FXG.
