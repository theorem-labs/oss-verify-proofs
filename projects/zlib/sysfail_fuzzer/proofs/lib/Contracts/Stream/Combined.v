(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA A_irwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Stream Require Export ShadowSite.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Stream Require Backend.
Open Scope Z_scope.

Section Stream.
Context {rc : runConstT}.

Definition backend : Backend.backend site.
Proof.
  refine {| Backend.rom := seg_rom psegsAUS; Backend.registers_at := regs;
    Backend.stream_at := ptr; Backend.state_at := state; Backend.run := (fun s => evtF psegsAUS (range s)) |}.
  intros s pc P Q. apply evtF_mono.
Defined.

Definition stream_at s m :=
  ZiRepA.srep_infA m (owners s) (handles s) (ptr s) (stream s) (state s).

Definition pre stack s :=
  let r := regs s in
  stream_at s (mem r) /\
  A_irwStmt.zi_preA (mem r) (low s) (x2 r) (x1 r) (fc r) stack /\
  A_irwStmt.zi_apartA (owners s) (ptr s) (state s) (low s) (x2 r) /\
  A_irwStmt.zi_fpA (range s) (mem r) (owners s) (ptr s) (state s) (x2 r) stack.

End Stream.
