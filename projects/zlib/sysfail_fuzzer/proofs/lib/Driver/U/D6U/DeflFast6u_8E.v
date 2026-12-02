(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free DeflSlow6_3_free DeflSlow6_4_free DeflSlow6_5_free DeflSlow6_5b_free DeflSlow6_6_free DeflSlow6_7_free DeflSlow6_M_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Segs6u DS6u Callee6u TreesRod6u TreesApi6u TrApi6u Lmatch6u_run FillWin6uA FillWin6uD DeflBlkApi6u DeflKit6u FlushPend6u DeflCall6u Defl6uApi Defl6u_calls Defl6u_callsE DeflFast6u_M DeflFast6u_ME DeflFast6u_S DeflFast6u_7 DeflFast6u_7E.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import DeflFast6u_8.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Lemma lz_arm6u_fastE : forall RM SAFE, deflate_fast_run6uE RM SAFE -> lz_arm6uE RM AddrUS.f_deflate_fast deflate_fast SAFE.
Proof. intros RM SAFE H. exists DFAST_FRAME6u. split; [unfold DFAST_FRAME6u, DEFL_K6u, DEFL_FR6u; lia | exact H]. Qed.

 
Theorem deflate_fast_arm6uE :
  forall (ROM : (word -> option byte) -> Prop) (FBSAFE : deflate_state -> option Z -> Z -> Z -> Prop),
    memcpy_run6u -> memset_run6u -> adler32_run6u ROM -> tr_flush_bits_run6u -> tr_flush_block_run6u FBSAFE ->
    rom_local6u ROM ->
    lz_arm6uE ROM AddrUS.f_deflate_fast deflate_fast (fun ds flush => DWF ds /\ fast_safe6u FBSAFE ds flush).
Proof.
  intros ROM FBSAFE MC MS AD TB TF RL.
  apply lz_arm6u_fastE. exact (deflate_fast_run6u_okE ROM FBSAFE MC MS AD TB TF RL).
Qed.
End FXG.
