(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Step Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallA.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation prefix := AddrAS.a_printf_core_3.

Definition prefix_clean (m : mem) := Shadow.unpoisoned m prefix (prefix + 9).

Definition pin segs loc (m : mem) tp :=
  GzCallA.gz_locale_pinA segs loc m tp /\
  ro_cells segs m (loc+40) [C8 (Z_to_bv 64 0)] /\ prefix_clean m.
