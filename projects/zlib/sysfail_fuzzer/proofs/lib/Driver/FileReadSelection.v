(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Strings.String.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDS DslZlibS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require Import FileReadModel.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require VmRepA VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hsiteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A29_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A33_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8.
Lemma input hp pay cfg (d:DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) c :
 VmRepA.vm_rel hp pay cfg d c -> VmRepA.vm_wf d ->
 let b:=U_u8.u8_val c (Stdio.to_bytes(DState.d_prog d)) in
 kind30SA (fst (operand30SA d))=b mod 2+1 /\
 snd (operand30SA d)=DState.sd_pc d (U_u8.u8_pc c).
Proof.
 intros rel wf b. pose proof (proj1 (A_hsiteSA.u8_simA hp pay cfg d c rel wf)) as val.
 change (fst (operand30SA d)=b) in val.
 pose proof rel as (_ & _ & cp & _ & fe & _). split;[|exact (SA_A29_proof.choice_state29A d c cp fe)].
 rewrite val. unfold kind30SA.
 pose proof (U_u8.u8_val_range c (Stdio.to_bytes (DState.d_prog d))) as br;fold b in br.
 pose proof (SU_A33_proof.choice_val33 b 2 ltac:(lia)) as eqm.
 pose proof (Z.mod_pos_bound b 2 ltac:(lia)).
 destruct (N.eqb_spec (Z.to_N b mod 2) 0);lia.
Qed.
