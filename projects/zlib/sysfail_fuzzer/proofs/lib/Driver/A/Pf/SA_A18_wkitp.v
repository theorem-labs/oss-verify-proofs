(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import StepF.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Ltac imglit18 H :=
  lazymatch type of H with
  | rng ?R ?lo ?len =>
      let l := eval vm_compute in lo in
      let n := eval vm_compute in len in
      change (rng R l n) in H
  end.
Ltac pool18 m MI off :=
  let w := getreg 11 in
  lazymatch w with
  | Z_to_bv 64 ?e =>
      let A := eval vm_compute in (e + off) in
      let obs := eval vm_compute in (image_bytes psegsAS A 8) in
      lazymatch obs with
      | Some ?bs =>
          let PL := fresh "PL" in
          assert (PL : ro_cells psegsAS m A [CB 8 bs])
            by (apply (ro_cells_image psegsAS m A bs MI);
                [ vm_compute; reflexivity
                | first [lia | vm_compute; discriminate]
                | first [cbn [length Z.of_nat]; lia | vm_compute; discriminate] ])
      | _ => fail "pool18: no image bytes at the pool address"
      end
  | _ => fail "pool18: register 11 is not a Z_to_bv 64 word"
  end.
Ltac wzreg18 n :=
  let w := getreg n in
  lazymatch w with
  | Z_to_bv 64 ?e =>
      first [ is_Zlit e
            | let v := eval vm_compute in e in
              replace (Z_to_bv 64 e) with (Z_to_bv 64 v) by (apply f_equal; vm_compute; reflexivity) ]
  | _ =>
      let v := eval vm_compute in (bv_unsigned w) in
      replace w with (Z_to_bv 64 v) by (apply bv_eq; vm_compute; reflexivity)
  end.
