(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require TFB6u_1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DflA6a_F. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DStA6a_YW. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DSlA6a_Y. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DRlA6a_Y. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DHuA6a_Y. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DFsA6a_Y.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.



Definition CSAFEA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state -> Z -> Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DflA6a_F.strat_safeA
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DStA6a_YW.DSTORED_SAFEA
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DHuA6a_Y.DHUF_SAFEA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.TFB6u_1.FBSAFE6u)
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DRlA6a_Y.DRLE_SAFEA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.TFB6u_1.FBSAFE6u)
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DFsA6a_Y.DFAST_SAFEA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.TFB6u_1.FBSAFE6u)
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DSlA6a_Y.DSLOW_SAFEA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.TFB6u_1.FBSAFE6u).

End FXG.
