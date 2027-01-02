(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate TreesRod6u to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/D6U/TreesRod6u.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
 
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr MemRel RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Export TreesRod.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Segs6u.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

 
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Definition R6u : trod :=
  TROD AddrUS.d__length_code AddrUS.d_extra_lbits AddrUS.d_base_length AddrUS.d__dist_code AddrUS.d_extra_dbits AddrUS.d_base_dist AddrUS.d_static_ltree AddrUS.d_static_dtree AddrUS.d_bl_order AddrUS.d_extra_blbits
       AddrUS.d__dist_code (addr! (AddrUS.d_base_dist + AddrUS.dz_base_dist)) AddrUS.d_static_l_desc.

Lemma trod_ok6u : trod_ok R6u s6u_segs.
Proof.
  unfold trod_ok.
  repeat match goal with |- _ /\ _ => split end;
    try (vm_compute; reflexivity); cbn; lia.
Qed.

 
Definition trees_rod_clear6u (mem : word -> option byte) : Prop := trees_rod_clear R6u mem.
End FXG.
