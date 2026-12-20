(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Step Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg GzCallAU.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation prefix := AddrAUS.a_printf_core_3.

Definition prefix_clean (m : mem) := Shadow.unpoisoned m prefix (prefix + 9).

Definition pointer m := rw_cells DAUSImg.psegsAUS m AddrAUS.d__ZN14__interception13real_strerrorE
  [C8 (Z_to_bv 64 AddrAUS.f_strerror)].

Definition pin segs loc (m : mem) tp :=
  GzCallAU.gz_locale_pinA segs loc m tp /\
  (ro_cells segs m (loc+40) [C8 (Z_to_bv 64 0)] /\ pointer m) /\ prefix_clean m.
