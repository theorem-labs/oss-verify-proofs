(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: lr.w and sc.w each stepped by one lemma at a symbolic address; the decode and cell
   lookup lines as in StepF, from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/LibA/StepF.v
   (lines 258, 607, 623: mem_after_store_fast, amo_step, evtF_ecall), at theorem-labs/oss-verify-proofs@07c9dc0b0c67;
   and copied from projects/zlib/checksum_fuzzer/proofs/lib/zshared/SymAmo.v (lines 81-89: amo_cell, renamed amo_cell0);
   amo_cell_off and amo_cell2, which also find a cell fact at a lower literal offset from the same base, written here.
   *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   2 comments are reworded. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/zshared/SymAmoOff.v, SHA-256
   bf89b6bcb933d99cf0e9a89a851ec9d9ad34896185825d7090cc93f7979edc14; only the target's name and the library's path;
   names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/SymAmoOff.v,
   SHA-256 39529dedefd979caaf4db10b9fe9050773e935dc99c94667b430e9a31d2e38d2; with the module paths of this target. *)
(* SymAmoOff.v (shared walk): the cell of an atomic's address at an offset inside a cell fact.
   SymAmo.amo_cell finds the fact at the address [s] itself, or at [A] for [s = A + c].  The second amoadd.d in
   zshared/AlrgPShared.v is at AINSTANCE + 0x2c8, inside the fact [rw_cells segs m (AINSTANCE + 0x2c0)
   [C8 g0; C8 g1]]: [amo_cell2] also takes a fact at [A + c0] with literals c0 < c (cell offset c - c0).  A walk uses
   it by [Local Ltac SymAmo.amo_cell segs m s k_ret ::= amo_cell2 segs m s k_ret]. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineStepsAndNumberGoals.
Import MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
Import StepFAndExecF.StepF.
Import ListNotations.
Open Scope Z_scope.

(* SymAmo.amo_cell's own body (a walk's redefinition of amo_cell replaces it) *)
Ltac amo_cell0 segs m s k_ret :=
  first [ lazymatch goal with H : rw_cells segs m s ?cs |- _ =>
            k_ret s cs O H constr:(eq_sym (Z.add_0_r s)) end
        | lazymatch s with
          | (?A + ?c)%Z => is_Zlit c;
              lazymatch goal with H : rw_cells segs m A ?cs |- _ =>
                let kn := eval vm_compute in (Z.to_nat c) in
                k_ret A cs kn H constr:(@eq_refl Z s) end
          end ].

Ltac amo_cell_off segs m s k_ret :=
  lazymatch s with
  | (?A + ?c)%Z => is_Zlit c;
      match goal with H : rw_cells segs m (A + ?c0)%Z ?cs |- _ =>
        is_Zlit c0;
        let d := eval vm_compute in (c - c0)%Z in
        lazymatch d with
        | Zpos _ =>
            let kn := eval vm_compute in (Z.to_nat d) in
            let Es := constr:(ltac:(change (Z.of_nat kn) with d; Stdlib.micromega.Lia.lia)
                              : s = (A + c0)%Z + Z.of_nat kn) in
            k_ret (A + c0)%Z cs kn H Es
        end
      end
  end.

Ltac amo_cell2 segs m s k_ret := first [ amo_cell0 segs m s k_ret | amo_cell_off segs m s k_ret ].
