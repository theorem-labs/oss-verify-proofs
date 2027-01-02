(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiStmtHkU HookGUE HookRawUE.

Section BridgesFaE.
  Context {rc : runConstT}.
  Definition zalloc_hook_granted_gE_fa_stmt : Prop :=
    HookRawUE.zalloc_hook_grantedE -> HookGUE.zalloc_hook_granted_gE ZiStmtHkU.HI_FA.
End BridgesFaE.
