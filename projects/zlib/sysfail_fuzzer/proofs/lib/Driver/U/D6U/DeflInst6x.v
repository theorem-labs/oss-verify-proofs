(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Segs6u DS6u Callee6u CalleeKits6u Memset6u_run TreesRod6u TreesApi6u TrApi6u DeflBlkApi6u FillWin6uA DeflSlow6u_9 TrSmall6u TrStored6u TFB6uSafe Defl6uApi Defl6u_5.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout RomRead TreesRod FillWinMem TreeMem DeflM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel DeflFastModel DeflSlowModel
  DeflateInvHash DeflateInvKeep OverlayFBS DeflRoom RefFlushBlk11 RefFlushPend1 RefDeflFastOk RefDeflSlowOk
  RefDeflateRel RefDeflateEnd1 RefDeflateHdrKit RefDeflateHdr1 RefDeflateHdr2 RefDeflateHdr3 RefDeflateHdr4 RefDeflateHdr5 RefDeflateTrl1 RefDeflatePost
  DeflateInv DeflInvTally DeflInvBits DeflInvTfb DeflInvLm DeflInvStep DeflInvFbo DeflInvFw DeflInvFast DeflInvSlow DeflInvSlow2 DeflInvCore DeflInvMain DeflInvWk FB6
  BoundArith HarnessKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require Import DeflSlow6_1_free DeflSlow6_M_free DeflSlow6_Bridge_free Defl6_M_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6U Require Import RbWrap6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Defl6u_calls Defl6xApi Defl6x_T0 Defl6x_T TrAlign6u DeflFast6u_S DeflFast6u_7 DeflFast6u_8 DeflHuff6u_M DeflHuff6u_3 DeflRle6u_M DeflRle6u_5 DeflStored6u_1 DeflStored6u_B.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

 
Definition STS6x (ds : deflate_state) (f : Z) : Prop := DWF ds /\ DeflStored6u_B.stored_safe6u ds f.
Definition FAS6x (ds : deflate_state) (f : Z) : Prop := DWF ds /\ DeflFast6u_S.fast_safe6u FB6 ds f.
Definition SLS6x (ds : deflate_state) (f : Z) : Prop := DWF ds /\ slow_safe6u FB6 ds f.
Definition HUS6x (ds : deflate_state) (f : Z) : Prop := DWF ds /\ DeflHuff6u_M.huff_safe6u FB6 ds f.
Definition RLS6x (ds : deflate_state) (f : Z) : Prop := DWF ds /\ DeflRle6u_M.rle_safe6u FB6 ds f.

 
Definition SAFEG6x := Defl6x_T.SAFEGx STS6x FAS6x SLS6x HUS6x RLS6x.

 
Lemma lz_arm6u_stored : forall RM SAFE, DeflStored6u_B.deflate_stored_run6u RM SAFE ->
  Defl6u_calls.lz_arm6u RM AddrUS.f_deflate_stored deflate_stored SAFE.
Proof.
  intros RM SAFE H. exists DeflStored6u_1.DSTORED_FRAME6u.
  split; [unfold DeflStored6u_1.DSTORED_FRAME6u, DEFL_K6u, DEFL_FR6u; lia | exact H].
Qed.

 
Theorem deflate_run6ug_U6 : Defl6x_T0.CORE_NULL -> Defl6xApi.deflate_run6ug ROM6u SAFEG6x.
Proof.
  intros NULLG.
  exact (Defl6x_T.deflate_run6u_okgx NULLG ROM6u STS6x FAS6x SLS6x HUS6x RLS6x
           memcpy_run6u_ok tr_flush_bits_run6u_ok adler32_null_run6u_ok
           (lz_arm6u_stored ROM6u STS6x
              (DeflStored6u_B.deflate_stored_run6u_ok ROM6u memcpy_run6u_ok tr_flush_bits_run6u_ok adler32_run6u_ok
                 rom_local6u_ok))
           (DeflFast6u_8.lz_arm6u_fast ROM6u FAS6x
              (DeflFast6u_7.deflate_fast_run6u_ok ROM6u FB6 memcpy_run6u_ok memset_run6u_ok adler32_run6u_ok
                 tr_flush_bits_run6u_ok tr_flush_block_run6u_FB6 rom_local6u_ok))
           (Defl6u_calls.lz_arm6u_slow ROM6u SLS6x
              (deflate_slow_run6u_ok ROM6u FB6 memcpy_run6u_ok memset_run6u_ok adler32_run6u_ok tr_flush_bits_run6u_ok
                 tr_flush_block_run6u_FB6 rom_local6u_ok))
           (Defl6u_calls.lz_arm6u_huff ROM6u HUS6x
              (DeflHuff6u_3.deflate_huff_run6u_ok ROM6u FB6 memcpy_run6u_ok memset_run6u_ok adler32_run6u_ok
                 tr_flush_bits_run6u_ok tr_flush_block_run6u_FB6 rom_local6u_ok))
           (Defl6u_calls.lz_arm6u_rle ROM6u RLS6x
              (DeflRle6u_5.deflate_rle_run6u_ok ROM6u FB6 memcpy_run6u_ok memset_run6u_ok adler32_run6u_ok
                 tr_flush_bits_run6u_ok tr_flush_block_run6u_FB6 rom_local6u_ok))
           rom_local6u_ok memset_run6u_ok tr_stored_block_run6u_ok TrAlign6u.tr_align_run6u_ok).
Qed.
End FXG.
