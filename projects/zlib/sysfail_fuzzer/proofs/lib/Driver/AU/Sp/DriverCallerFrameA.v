(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU SAUSpFrame SAUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpKitSSAU.
Import ListNotations.

Definition at_entry {rc : runConstT} F parent m := exists K SPE slots sv,
  parent = Z_to_bv 64 SPE /\ spctx_okSAU F K SPE /\ sprivSAU F SPE slots sv m /\ unw_okSAU F SPE sv.

Definition at_arm {rc : runConstT} F saves m := exists parent,
  skipn 11 saves = [parent; Z_to_bv 64 SAU_DRET] /\ at_entry F parent m.

Lemma kept {rc : runConstT} AI F parent m m' :
  at_entry F parent m -> presFA AI F (fun _ => False) m m' -> at_entry F parent m'.
Proof.
  intros (K & SPE & slots & sv & eq & ctx & priv & unw) keep.
  exists K, SPE, slots, sv. split; [exact eq|]. split; [exact ctx|]. split; [|exact unw].
  eapply ASpKitSSAU.sprivSAU_presFA; [exact ctx|exact priv|exact keep|intros a []].
Qed.
