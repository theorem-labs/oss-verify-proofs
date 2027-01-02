(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top Require Import AsmBindP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmStmtS kill_stmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top Require HaltsNcP AsmComposeP AsmArmsP_48.
Open Scope Z_scope.

 
Lemma arms_closed_P : forall (rc : runConstT) k, (k < 59)%N -> k <> 27%N ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.arm_stmtSxB ZS KD KI KG SD SI SG SF LIBP HPP k.
Proof.
  exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmComposeP.arms_P
           (fun r : runConstT => @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmArmsP_48.arm48_stmt_P r)).
Qed.

 
Lemma arm27_closed_P : forall (rc : runConstT),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.arm_stmtSxB ZS KD KI KG SD SI SG SF LIBP HPP 27%N.
Proof. exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmComposeP.arm27_P. Qed.

 
Lemma kill_closed_P : forall (rc : runConstT), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.kill_stmtS.KILL_S_stmt KD KI KG LIBP HPP.
Proof. exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AsmComposeP.kill_P. Qed.

 
Definition plain_halts_P_stmt : Prop :=
  ltac:(let t := type of OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.HaltsNcP.plain_halts_nc_P in
        lazymatch t with _ -> _ -> _ -> ?C => exact C end).

 
Theorem plain_halts_P : plain_halts_P_stmt.
Proof.
  exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.HaltsNcP.plain_halts_nc_P arms_closed_P arm27_closed_P kill_closed_P).
Qed.
