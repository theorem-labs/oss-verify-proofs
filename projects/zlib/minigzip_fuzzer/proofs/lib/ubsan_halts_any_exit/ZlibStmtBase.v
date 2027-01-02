(* [comment removed for export] *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import PropExec.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(* [comment removed for export] *)
(* [comment removed for export] *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.
Definition ZCEIL : Z := 0x7fff7f800000.

(* [comment removed for export] *)
(* [comment removed for export] *)(* [comment removed for export] *)Definition sregs (regs : bvmap 5 word) (rs : list reg) : list Z :=
  map (fun r => bv_unsigned (getr regs r)) rs.

(* [comment removed for export] *)
(* [comment removed for export] *)End FXG.
