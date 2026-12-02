(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState GzBoundS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import SA_tr_J SA_tr_TD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA SASpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Seg Require Import SA_S08_TD.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section TDProof.
Context {rc : runConstT}.

 
Lemma lregsSA_raw : forall F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31,
  lregsSA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31
  = lregs0S (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F) x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31.
Proof. reflexivity. Qed.

Lemma frag_TD_head_proofSA : frag_TD_head_stmtSA.
Proof.
  unfold frag_TD_head_stmtSA. intros. rewrite !lregsSA_raw.
  exact (SA_tr_TD_head RNG (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F) m
           x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31 FR fc).
Qed.

Lemma frag_TD_ohead_proofSA : frag_TD_ohead_stmtSA.
Proof.
  unfold frag_TD_ohead_stmtSA. intros. rewrite !lregsSA_raw.
  exact (SA_tr_TD_ohead RNG (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F) k m
           x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31 FR fc).
Qed.

Lemma frag_TD_itail_proofSA : frag_TD_itail_stmtSA.
Proof.
  unfold frag_TD_itail_stmtSA. intros F SPE RNG k i m x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 FR fc V0 VB IR.
  rewrite !lregsSA_raw. unfold SA_V_SIZE in VB.
  exact (SA_tr_TD_itail RNG (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F) k i m
           x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 FR fc V0 VB IR).
Qed.

Lemma frag_TD_otail_proofSA : frag_TD_otail_stmtSA.
Proof.
  unfold frag_TD_otail_stmtSA. intros F SPE RNG k m x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x21 x28 x29 x30 x31 FR fc KR.
  rewrite !lregsSA_raw.
  exact (SA_tr_TD_otail RNG (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F) k m
           x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x21 x28 x29 x30 x31 FR fc KR).
Qed.

Lemma frag_TD2_tail_proofSA : frag_TD2_tail_stmtSA.
Proof.
  unfold frag_TD2_tail_stmtSA. intros F SPE RNG i m x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x21 x28 x29 x30 x31 FR fc IR.
  rewrite !lregsSA_raw.
  exact (SA_tr_TD2_tail RNG (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F) i m
           x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x21 x28 x29 x30 x31 FR fc IR).
Qed.

Theorem SA_S08_TD_control :
  frag_TD_head_stmtSA /\ frag_TD_ohead_stmtSA /\ frag_TD_itail_stmtSA /\ frag_TD_otail_stmtSA /\ frag_TD2_tail_stmtSA.
Proof.
  exact (conj frag_TD_head_proofSA (conj frag_TD_ohead_proofSA (conj frag_TD_itail_proofSA
           (conj frag_TD_otail_proofSA frag_TD2_tail_proofSA)))).
Qed.
End TDProof.
