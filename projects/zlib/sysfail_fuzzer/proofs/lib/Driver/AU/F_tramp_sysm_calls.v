(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac ITree Nodes Decode SysStep MonadX.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import STRW_tac Startup_kit Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import TrampSysStmt SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import StrwF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Lemma sx32_sx32z : forall a, 0 <= a < 2 ^ 32 -> sx32 (Z_to_bv 64 a) = Z_to_bv 64 (sx32z a).
Proof.
  intros a Ha. apply bv_eq. rewrite (sx32_u32_val a Ha), Z_to_bv_unsigned. unfold sx32z. cbv zeta.
  rewrite (Z.mod_small a (2 ^ 32)) by lia. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2 ^ 64).
  destruct (Z.ltb_spec a (2 ^ 31)).
  - rewrite Z.mod_small by lia. reflexivity.
  - rewrite <- (Z.mod_add (a - 2 ^ 32) 1 (2 ^ 64)) by lia. rewrite Z.mod_small by lia. lia.
Qed.

 
Local Ltac calls_case k c FCk :=
  lstep; lstep; lstep; lstep; lstep; lstep;
  replace (sx32z (sysm_calls _ k)) with (sx32z c)
    by (unfold sysm_calls, NKINDS, nthz;
        match goal with EC : _ = s_calls ?st |- _ => rewrite <- EC end; reflexivity);
  apply evtF_done; unfold sys_post; rewrite <- (sx32_sx32z c FCk); do 15 eexists; split; [reflexivity |];
  split; [apply munch_refl |]; split; [apply wmono_refl |];
  match goal with MI : mem_inv _ _, ST : stk _ _ _ _, SC0 : sys_cells _ _ _ _ |- _ =>
    split; [exact MI |]; split; [exact ST | exact SC0] end.

Theorem tramp_sysm_callsSAU_spec : TrampSysStmtSAU.tramp_sysm_callsSAU_stmt.
Proof.
  unfold TrampSysStmtSAU.tramp_sysm_callsSAU_stmt, TrampSysStmtF.tramp_sysm_calls_stmtF. intros until lo. intros PRE -> HK. intros RIMG.
  destruct PRE as (SC & ST & LO & MI & SEP & TP).
  pose proof (sys_cells_wf _ _ _ _ SC) as WF.
  assert (H0 : 0 <= 0 < NFD) by (unfold NFD; lia).
  pose proof SC as SC0.
  apply (proj1 (sys_cells_slot psegsAUS AddrAUS.d_fabsent m s 0 WF H0)) in SC.
  destruct SC as (_ & _ & _ & _ & CC & _).
  destruct WF as (_ & _ & _ & _ & _ & _ & _ & LC & _ & _ & _ & FC & _).
  unfold entry_ms.
  lstep. lstep. if_cases K; zify_cond K.
  -  
    lstep. lstep.
    replace (sx32z (sysm_calls s kind)) with 0
      by (unfold sysm_calls, NKINDS; replace (kind <? 6) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
    apply evtF_done. unfold sys_post. do 15 eexists. split; [reflexivity |].
    split; [apply munch_refl |]. split; [apply wmono_refl |]. split; [exact MI |]. split; [exact ST | exact SC0].
  -  
    remember (s_calls s) as cl eqn:EC.
    destruct cl as [|c0 [|c1 [|c2 [|c3 [|c4 [|c5 [|c6 l]]]]]]]; cbn [length] in LC; try discriminate.
    cbn [map] in CC.
    match type of CC with rw_cells _ _ ?A _ => let v := eval vm_compute in A in change A with v in CC end.
    apply Forall_inv_tail in FC as FC1. apply Forall_inv_tail in FC1 as FC2. apply Forall_inv_tail in FC2 as FC3.
    apply Forall_inv_tail in FC3 as FC4. apply Forall_inv_tail in FC4 as FC5.
    apply Forall_inv in FC. apply Forall_inv in FC1. apply Forall_inv in FC2. apply Forall_inv in FC3.
    apply Forall_inv in FC4. apply Forall_inv in FC5.
    assert (KC : kind = 0 \/ kind = 1 \/ kind = 2 \/ kind = 3 \/ kind = 4 \/ kind = 5) by lia.
    destruct KC as [-> | [-> | [-> | [-> | [-> | ->]]]]].
    + calls_case 0 c0 FC.
    + calls_case 1 c1 FC1.
    + calls_case 2 c2 FC2.
    + calls_case 3 c3 FC3.
    + calls_case 4 c4 FC4.
    + calls_case 5 c5 FC5.
Qed.
