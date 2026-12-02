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
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Lemma tbl37_cellA : forall m sel, mem_inv psegsAUS m -> 0 <= sel < 21 ->
  ro_cells psegsAUS m (SA37_TAB + 4 * sel) [C4 (Z_to_bv 64 (nthN (Z.to_N sel) GzCfgArmsS.GZ_BUFFER_SIZES 0))].
Proof.
  intros m sel MI R. unfold SA37_TAB.
  assert (E : sel = 0 \/ sel = 1 \/ sel = 2 \/ sel = 3 \/ sel = 4 \/ sel = 5 \/ sel = 6 \/ sel = 7 \/ sel = 8 \/ sel = 9 \/
              sel = 10 \/ sel = 11 \/ sel = 12 \/ sel = 13 \/ sel = 14 \/ sel = 15 \/ sel = 16 \/ sel = 17 \/ sel = 18 \/
              sel = 19 \/ sel = 20) by lia.
  repeat destruct E as [-> | E]; try (subst sel);
    (split; [cbn; repeat split; try reflexivity; try exact I; try lia
            | cbn [cells_bytes cbytes]; rewrite ?app_nil_r;
              apply ro_bytes_at; [exact MI | lia | vm_compute; congruence | apply ro_bytes_b_sound; vm_compute; reflexivity]]).
Qed.
