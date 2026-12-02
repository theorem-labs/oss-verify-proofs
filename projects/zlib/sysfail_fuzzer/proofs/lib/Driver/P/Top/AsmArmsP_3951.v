(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top Require Import AsmBindP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmStmtS Seg_S_A45 Seg_S_A47.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A39 S_A44 S_A48 S_A49 S_A50 S_A51.
Open Scope Z_scope.

Section ArmsP3951.
  Context {rc : runConstT}.
   
  Hypothesis ARM39 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg.S_A39.S_A39_stmt ZS KD KI KG SD SI SG SF LIBP HPP.
  Hypothesis ARM44 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg.S_A44.S_A44_stmt ZS KD KI KG SD SI SG SF LIBP HPP.
  Hypothesis ARM45 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg_S_A45.S_A45_stmt ZS KD KI KG SD SI SG SF LIBP HPP.
  Hypothesis ARM47 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg_S_A47.S_A47_stmt ZS KD KI KG SD SI SG SF LIBP HPP.
  Hypothesis ARM48 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg.S_A48.S_A48_stmt ZS KD KI KG SD SI SG SF LIBP HPP.
  Hypothesis ARM49 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg.S_A49.S_A49_stmt ZS KD KI KG SD SI SG SF LIBP HPP.
  Hypothesis ARM50 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg.S_A50.S_A50_stmt ZS KD KI KG SD SI SG SF LIBP HPP.
  Hypothesis ARM51 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg.S_A51.S_A51_stmt ZS KD KI KG SD SI SG SF LIBP HPP.

  Lemma arm_39_P : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.arm_stmtSxB ZS KD KI KG SD SI SG SF LIBP HPP 39%N.
  Proof. exact ARM39. Qed.
  Lemma arm_44_P : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.arm_stmtSxB ZS KD KI KG SD SI SG SF LIBP HPP 44%N.
  Proof. exact ARM44. Qed.
  Lemma arm_45_P : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.arm_stmtSxB ZS KD KI KG SD SI SG SF LIBP HPP 45%N.
  Proof. exact ARM45. Qed.
  Lemma arm_47_P : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.arm_stmtSxB ZS KD KI KG SD SI SG SF LIBP HPP 47%N.
  Proof. exact ARM47. Qed.
  Lemma arm_48_P : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.arm_stmtSxB ZS KD KI KG SD SI SG SF LIBP HPP 48%N.
  Proof. exact ARM48. Qed.
  Lemma arm_49_P : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.arm_stmtSxB ZS KD KI KG SD SI SG SF LIBP HPP 49%N.
  Proof. exact ARM49. Qed.
  Lemma arm_50_P : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.arm_stmtSxB ZS KD KI KG SD SI SG SF LIBP HPP 50%N.
  Proof. exact ARM50. Qed.
  Lemma arm_51_P : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.arm_stmtSxB ZS KD KI KG SD SI SG SF LIBP HPP 51%N.
  Proof. exact ARM51. Qed.
End ArmsP3951.
