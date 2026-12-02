(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import NArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Definition s6p_rom : word -> option byte := seg_rom DPImg.psegs.
End FXG.
Global Strategy 200 [s6p_rom].
