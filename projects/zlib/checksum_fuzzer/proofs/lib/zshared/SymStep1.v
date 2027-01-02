(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: the shared walks' symbolic step taken one instruction at a time; the decode line as in StepF, from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/LibA/StepF.v (line 607: amo_step), at theorem-labs/oss-verify-proofs@07c9dc0b0c67. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken; 2 comments are reworded. *)
(* SymStep1.v (shared walk): [sstep8_1 CA OK], SymStep2.sstep8 that steps one instruction only.
   sstep8 steps an auipc and the addi to the same register right after it together (SymStep.sstep_pair).  In a walk
   of one build, zstep and [step] (StepF.step) each step one instruction, and a script written for them counts the
   two.  A shared walk redefines StepF.step as this.  [sstep8c CA OK]: sstep8 (with the pairs), with the return
   address after a call written as one offset (ra_norm). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require OffsetPair OffsetLo CodeAt SymStep SharedWalkSteps
  SymAmo.
Import OffsetPair OffsetLo CodeAt SymStep SharedWalkSteps.SymLo SharedWalkSteps.SymFast SymAmo SharedWalkSteps.SymLd.
Import SharedWalkSteps.SymStep2.
Import ListNotations.
Open Scope Z_scope.

(** After a call (an IJ item: jal with a symbol), the return address is [a + k + 4]; the post-conditions write
    [a + (k + 4)] as one literal offset. *)
Ltac ra_norm :=
  repeat match goal with |- context [(?a + ?k + 4)%Z] =>
    is_Zlit k; let k' := eval vm_compute in (k + 4)%Z in
    replace (a + k + 4)%Z with (a + k')%Z by (rewrite <- Z.add_assoc; reflexivity)
  end.

(** SymStep2.sstep8 with ra_norm after a call. *)
Ltac sstep8c CA OK :=
  let HF := fresh "HF" in
  sfetchq CA OK HF;
  lazymatch type of HF with
  | _ = Some (Z_to_bv 32 (jal_word _ _)) => sstep_j CA OK HF; zsimp; ra_norm
  | _ = Some (Z_to_bv 32 (auipc_word _ _)) => first [ sstep_pair CA OK HF | sstep_auipc CA OK HF ]; zsimp
  | _ = Some (Z_to_bv 32 (ilo_word (load_word _ _ _) _)) => sstep_lo_load2 HF; zsimp
  | _ = Some (Z_to_bv 32 (ilo_word (jalr_word _ _) _)) => sstep_lo_jalr HF; zsimp
  | _ = Some (Z_to_bv 32 (ilo_word (addi_word _ _) _)) => sstep_lo_addi2 HF; zsimp
  | _ = Some (Z_to_bv 32 ?wz) =>
      let d := eval vm_compute in (decode_any (Z_to_bv 32 wz)) in
      lazymatch d with
      | Some (Lr _ _ _ _ _, _) => first [ sstep_lr HF | sstep_amo HF ]; zsimp
      | Some (Sc _ _ _ _ _ _, _) => first [ sstep_sc HF | sstep_amo HF ]; zsimp
      | Some (Jal _ _, _) => first [ zsfast; clear HF | sstep_w HF; zsimp ]
      | Some (Jalr _ _ _, _) => first [ zsfast; clear HF | sstep_w HF; zsimp ]
      | Some (Fence _ _ _ _ _, _) => sstep_fence HF
      | _ => first [ zsfast; clear HF | idtac "FALLBACK" wz; sstep_w HF; zsimp ]
      end
  end;
  pcnorm.

Ltac sstep8_1 CA OK :=
  let HF := fresh "HF" in
  sfetchq CA OK HF;
  lazymatch type of HF with
  | _ = Some (Z_to_bv 32 (jal_word _ _)) => sstep_j CA OK HF; zsimp; ra_norm
  | _ = Some (Z_to_bv 32 (auipc_word _ _)) => sstep_auipc CA OK HF; zsimp
  | _ = Some (Z_to_bv 32 (ilo_word (load_word _ _ _) _)) => sstep_lo_load2 HF; zsimp
  | _ = Some (Z_to_bv 32 (ilo_word (jalr_word _ _) _)) => sstep_lo_jalr HF; zsimp
  | _ = Some (Z_to_bv 32 (ilo_word (addi_word _ _) _)) => sstep_lo_addi2 HF; zsimp
  | _ = Some (Z_to_bv 32 ?wz) =>
      let d := eval vm_compute in (decode_any (Z_to_bv 32 wz)) in
      lazymatch d with
      | Some (Lr _ _ _ _ _, _) => first [ sstep_lr HF | sstep_amo HF ]; zsimp
      | Some (Sc _ _ _ _ _ _, _) => first [ sstep_sc HF | sstep_amo HF ]; zsimp
      | Some (Jal _ _, _) => first [ zsfast; clear HF | sstep_w HF; zsimp ]
      | Some (Jalr _ _ _, _) => first [ zsfast; clear HF | sstep_w HF; zsimp ]
      | Some (Fence _ _ _ _ _, _) => sstep_fence HF
      | _ => first [ zsfast; clear HF | idtac "FALLBACK" wz; sstep_w HF; zsimp ]
      end
  end;
  pcnorm.
