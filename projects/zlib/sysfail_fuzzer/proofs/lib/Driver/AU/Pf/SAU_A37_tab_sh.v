(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzCfgArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A37_wdefs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A37_tab_addr.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.



Lemma sa37_tab_shadow : forall (m : word -> option byte) sel, shz psegsAUS m SA37_TAB 84 -> 0 <= sel < 21 ->
  exists ks, mrd psegsAUS m (wa (shadow_of (SA37_TAB + 4 * sel))) = Some (Z_to_bv 8 ks)
    /\ (ks = 0 \/ (1 <= ks <= 7 /\ (SA37_TAB + 4 * sel) mod 8 + 3 < ks)).
Proof.
  intros m sel SZ SR.
  pose proof sa37_tab_lo as T0. pose proof sa37_tab_hi as T1. pose proof sa37_tab_al as T8.
  destruct (shz_read psegsAUS m SA37_TAB 84 (SA37_TAB + 4 * sel + 3) ltac:(lia) ltac:(lia) ltac:(lia) SZ ltac:(lia))
    as (ks & RD & AOK).
  assert (ES : shadow_of (SA37_TAB + 4 * sel + 3) = shadow_of (SA37_TAB + 4 * sel)).
  { unfold shadow_of. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    Z.div_mod_to_equations. lia. }
  rewrite ES in RD. exists ks. split; [exact RD|].
  destruct AOK as [KZ|(K1 & K2)]; [left; exact KZ| right; split; [exact K1|]].
  Z.div_mod_to_equations. lia.
Qed.
