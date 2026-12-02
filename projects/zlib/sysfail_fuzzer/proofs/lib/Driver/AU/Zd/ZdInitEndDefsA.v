(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt.

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_hookStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

 
Definition oids (o : option (N * ablk3)) : list N := match o with Some (i, _) => [i] | None => [] end.
Definition oval (o : option (N * ablk3)) : Z := match o with Some (_, k) => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr k + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.HOOK_HDR_A | None => 0 end.
Definition oslot (bl : list (N * (aptrA * Z))) (LBL : list ablk3) (o : option (N * ablk3)) : Prop :=
  match o with Some (i, k) => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA bl LBL i = Some k | None => True end.

 
Definition ofrees (oP oH oR oW : option (N * ablk3)) (iS : N) : list N := oids oP ++ oids oH ++ oids oR ++ oids oW ++ [iS].
