(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocate TreesRod6a to the zlib scripted driver library. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
 
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr MemRel RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Export TreesRod.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require Import Segs6a.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

 
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Definition R6a : trod :=
  TROD AddrAU.d__length_code AddrAU.d_extra_lbits AddrAU.d_base_length AddrAU.d__dist_code AddrAU.d_extra_dbits AddrAU.d_base_dist AddrAU.d_static_ltree AddrAU.d_static_dtree AddrAU.d_bl_order AddrAU.d_extra_blbits
       AddrAU.d__dist_code (addr! (AddrAU.d_base_dist + AddrAU.dz_base_dist)) AddrAU.d_static_l_desc.



Definition trees_rod_clear6a (mem : word -> option byte) : Prop := trees_rod_clear R6a mem.
End FXG.
