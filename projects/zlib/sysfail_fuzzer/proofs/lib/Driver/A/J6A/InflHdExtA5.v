(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState InflateFast InflateArms Inflate
  InflateInv InflateInvC GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21 Require Import Ck6aStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbMem6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflHdSA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflHdFrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflArmT6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflHdComA3. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflHdExtA4.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require InflA_LlLib. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require InflArmN6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require InflGzRecA2. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require InflGzRecA5. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require InflGzRecA6. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require InflGzRecA7. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require InflGzRecA8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U Require InflArmLib6 InflGzHcrc3.
Import ListNotations.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

 
Lemma harm_EXTRA_coreAT_ok : InflGzRecA2.harm_EXTRA_coreAT.
Proof.
  intros v RNG s c r R M hb g T C FP HH0 HC Hm HM HX HF HV H1 PI N4 HR.
  rewrite (InflGzRecA2.dispatch_h_EXTRA' (ca_flush v) s c r g (ca_hd v) Hm).
  pose proof (InflA_LlLib.RGA_of_pinvc v _ PI N4) as RG. InflArmLib6.open_pinv PI.
  assert (Hhd0 : is_head s = 0) by (clear - SR; unfold SRNGq in SR; tauto).
  exact (hext_coreAh v C RNG FP (fa_wsh_in v RNG FP) s c r R M hb g HH0 HC HR Hm T HM HX HF HV H1 RG
           (InflGzHcrc3.hc_sr_check s SR) Hhd0 (hc_sr_length_hA s SR)).
Qed.

 
Theorem harm_EXTRA_simAT : harm_stmtAT EXTRA.
Proof.
  intros v RNG w R M hb g TB C FP HH0 HC Hm HE HP HR. destruct w as [s c r]. cbn [w_s] in Hm.
  destruct HE as (HM & HX & (HF & HV & _ & _) & C488 & C504).
   
  pose proof (InflArmN6a.NPA_of_pinvc _ _ _ _ _ HP) as N4. unfold InflArmN6a.NPA in N4. cbn [w_r] in N4.
  exact (harm_EXTRA_coreAT_ok v RNG s c r R M hb g TB C FP HH0 HC Hm (conj (LMEMAN_of v _ M HM) C488) HX HF HV C504 HP
           N4 HR).
Qed.

 
Theorem harm_EXLEN_simAT : harm_stmtAT EXLEN.
Proof. exact (InflGzRecA5.harm_EXLEN_simAT_of harm_EXTRA_coreAT_ok). Qed.

Theorem harm_OS_simAT : harm_stmtAT OS.
Proof. exact (InflGzRecA6.harm_OS_simAT_of harm_EXTRA_coreAT_ok). Qed.

Theorem harm_TIME_simAT : harm_stmtAT TIME.
Proof. exact (InflGzRecA7.harm_TIME_simAT_of harm_EXTRA_coreAT_ok). Qed.

Theorem harm_FLAGS_simAT : harm_stmtAT FLAGS.
Proof. exact (InflGzRecA8.harm_FLAGS_simAT_of harm_EXTRA_coreAT_ok). Qed.
End FXG.
