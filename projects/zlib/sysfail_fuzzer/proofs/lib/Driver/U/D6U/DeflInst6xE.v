(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Segs6u DS6u Callee6u CalleeKits6u Memset6u_run TreesRod6u TreesApi6u TrApi6u DeflBlkApi6u FillWin6uA DeflSlow6u_9 DeflSlow6u_9E TrSmall6u TrStored6u TFB6uSafe TFB6uSafeE Defl6uApi Defl6u_5.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout RomRead TreesRod FillWinMem TreeMem DeflM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel DeflFastModel DeflSlowModel
  DeflateInvHash DeflateInvKeep OverlayFBS DeflRoom RefFlushBlk11 RefFlushPend1 RefDeflFastOk RefDeflSlowOk
  RefDeflateRel RefDeflateEnd1 RefDeflateHdrKit RefDeflateHdr1 RefDeflateHdr2 RefDeflateHdr3 RefDeflateHdr4 RefDeflateHdr5 RefDeflateTrl1 RefDeflatePost
  DeflateInv DeflInvTally DeflInvBits DeflInvTfb DeflInvLm DeflInvStep DeflInvFbo DeflInvFw DeflInvFast DeflInvSlow DeflInvSlow2 DeflInvCore DeflInvMain DeflInvWk FB6
  BoundArith HarnessKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require Import DeflSlow6_1_free DeflSlow6_M_free DeflSlow6_Bridge_free Defl6_M_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6U Require Import RbWrap6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Defl6u_calls Defl6u_callsE Defl6xApi Defl6xApiE Defl6x_T0 Defl6x_T Defl6x_TE TrAlign6u DeflFast6u_S DeflFast6u_7 DeflFast6u_7E DeflFast6u_8 DeflFast6u_8E DeflHuff6u_M DeflHuff6u_3 DeflHuff6u_3E DeflRle6u_M DeflRle6u_5 DeflRle6u_5E DeflStored6u_1 DeflStored6u_B DeflStored6u_BE.
Import ListNotations.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import DeflInst6x.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

 
Definition STS6xE (ds : deflate_state) (f : Z) : Prop := DWF ds /\ DeflStored6u_BE.stored_safe6uE ds f.

 
Definition SAFEG6xE := Defl6x_TE.SAFEGxE STS6xE FAS6x SLS6x HUS6x RLS6x.

 
Lemma lz_arm6u_storedE : forall RM SAFE, DeflStored6u_BE.deflate_stored_run6uE RM SAFE ->
  Defl6u_callsE.lz_arm6uE RM AddrUS.f_deflate_stored deflate_stored SAFE.
Proof.
  intros RM SAFE H. exists DeflStored6u_1.DSTORED_FRAME6u.
  split; [unfold DeflStored6u_1.DSTORED_FRAME6u, DEFL_K6u, DEFL_FR6u; lia | exact H].
Qed.

 
Theorem deflate_run6ug_U6E : Defl6x_T0.CORE_NULL -> Defl6xApiE.deflate_run6ugE ROM6u SAFEG6xE.
Proof.
  intros NULLG.
  exact (Defl6x_TE.deflate_run6u_okgxE NULLG ROM6u STS6xE FAS6x SLS6x HUS6x RLS6x
           memcpy_run6u_ok tr_flush_bits_run6u_ok adler32_null_run6u_ok
           (lz_arm6u_storedE ROM6u STS6xE
              (DeflStored6u_BE.deflate_stored_run6u_okE ROM6u memcpy_run6u_ok tr_flush_bits_run6u_ok adler32_run6u_ok
                 rom_local6u_ok))
           (DeflFast6u_8E.lz_arm6u_fastE ROM6u FAS6x
              (DeflFast6u_7E.deflate_fast_run6u_okE ROM6u FB6 memcpy_run6u_ok memset_run6u_ok adler32_run6u_ok
                 tr_flush_bits_run6u_ok tr_flush_block_run6u_FB6E rom_local6u_ok))
           (Defl6u_callsE.lz_arm6u_slowE ROM6u SLS6x
              (deflate_slow_run6u_okE ROM6u FB6 memcpy_run6u_ok memset_run6u_ok adler32_run6u_ok tr_flush_bits_run6u_ok
                 tr_flush_block_run6u_FB6E rom_local6u_ok))
           (Defl6u_callsE.lz_arm6u_huffE ROM6u HUS6x
              (DeflHuff6u_3E.deflate_huff_run6u_okE ROM6u FB6 memcpy_run6u_ok memset_run6u_ok adler32_run6u_ok
                 tr_flush_bits_run6u_ok tr_flush_block_run6u_FB6E rom_local6u_ok))
           (Defl6u_callsE.lz_arm6u_rleE ROM6u RLS6x
              (DeflRle6u_5E.deflate_rle_run6u_okE ROM6u FB6 memcpy_run6u_ok memset_run6u_ok adler32_run6u_ok
                 tr_flush_bits_run6u_ok tr_flush_block_run6u_FB6E rom_local6u_ok))
           rom_local6u_ok memset_run6u_ok tr_stored_block_run6u_ok TrAlign6u.tr_align_run6u_ok).
Qed.
End FXG.
