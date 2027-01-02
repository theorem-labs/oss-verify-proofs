(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocate TreesRod6a to the zlib scripted driver library. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
 
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr MemRel RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Export TreesRod.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

 
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Definition R6a : trod :=
  TROD AddrAUS.d__length_code AddrAUS.d_extra_lbits AddrAUS.d_base_length AddrAUS.d__dist_code AddrAUS.d_extra_dbits AddrAUS.d_base_dist AddrAUS.d_static_ltree AddrAUS.d_static_dtree AddrAUS.d_bl_order AddrAUS.d_extra_blbits
       AddrAUS.d__dist_code (addr! (AddrAUS.d_base_dist + AddrAUS.dz_base_dist)) AddrAUS.d_static_l_desc.



Definition trees_rod_clear6a (mem : word -> option byte) : Prop := trees_rod_clear R6a mem.
End FXG.
