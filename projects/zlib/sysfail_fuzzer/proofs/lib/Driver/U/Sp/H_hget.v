(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpVm U_u8.    
Import ListNotations.
Open Scope Z_scope.

Fixpoint hget_scan (hs : list (Z * Z * Z)) (t : Z) (c : nat) (kind : Z) : option (Z * Z * Z) :=
  match c with
  | O => None
  | S c' => match nth_error hs (Z.to_nat (t mod 16)) with
            | Some (k, p, n) => if k =? kind then Some (k, p, n) else hget_scan hs (t + 1) c' kind
            | None => None
            end
  end.

Definition hget_res (v : vmc) (payload : list byte) (kind : Z) : option (Z * Z * Z) :=
  hget_scan (mv_h v) (u8_val v payload) 16 kind.

Definition hget_p (r : option (Z * Z * Z)) : Z := match r with Some (_, p, _) => p | None => 0 end.

Definition hget_n (r : option (Z * Z * Z)) (old : word) : word := match r with Some (_, _, n) => Z_to_bv 64 n | None => old end.
