(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzCfgArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A37_wdefs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Lemma tbl37_rangeA : forall sel, 0 <= sel < 21 ->
  0 <= nthN (Z.to_N sel) GzCfgArmsS.GZ_BUFFER_SIZES 0 <= 2^31
  /\ (nthN (Z.to_N sel) GzCfgArmsS.GZ_BUFFER_SIZES 0 <> 2^31 -> nthN (Z.to_N sel) GzCfgArmsS.GZ_BUFFER_SIZES 0 <= 2^31 - 1)
  /\ bv_unsigned (sx32 (Z_to_bv 64 (nthN (Z.to_N sel) GzCfgArmsS.GZ_BUFFER_SIZES 0))) mod 2^32
     = nthN (Z.to_N sel) GzCfgArmsS.GZ_BUFFER_SIZES 0.
Proof.
  intros sel R.
  assert (FB : forallb (fun s => (0 <=? s) && (s <=? 2^31) && ((s =? 2^31) || (s <=? 2^31 - 1))
                                 && (bv_unsigned (sx32 (Z_to_bv 64 s)) mod 2^32 =? s)) GzCfgArmsS.GZ_BUFFER_SIZES = true)
    by (vm_compute; reflexivity).
  assert (L : length GzCfgArmsS.GZ_BUFFER_SIZES = 21%nat) by reflexivity.
  assert (IN : In (nthN (Z.to_N sel) GzCfgArmsS.GZ_BUFFER_SIZES 0) GzCfgArmsS.GZ_BUFFER_SIZES)
    by (rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.nthN_nth; apply nth_In; rewrite L; lia).
  pose proof (proj1 (forallb_forall _ _) FB _ IN) as H. cbv beta in H.
  set (s := nthN (Z.to_N sel) GzCfgArmsS.GZ_BUFFER_SIZES 0) in *. clearbody s.
  apply andb_true_iff in H as [H H4]. apply andb_true_iff in H as [H H3]. apply andb_true_iff in H as [H1 H2].
  apply Z.leb_le in H1. apply Z.leb_le in H2. apply Z.eqb_eq in H4. apply orb_true_iff in H3.
  split; [lia|]. split; [| exact H4].
  intros NE. destruct H3 as [H3|H3]; [apply Z.eqb_eq in H3; contradiction | apply Z.leb_le in H3; exact H3].
Qed.
