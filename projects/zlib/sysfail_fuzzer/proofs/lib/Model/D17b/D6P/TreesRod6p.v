(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
 
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr MemRel RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Export TreesRod.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.D6P Require Import Segs6p.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

 
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Definition R6p : trod :=
  TROD AddrP.d__length_code AddrP.d_extra_lbits AddrP.d_base_length AddrP.d__dist_code AddrP.d_extra_dbits AddrP.d_base_dist AddrP.d_static_ltree AddrP.d_static_dtree AddrP.d_bl_order AddrP.d_extra_blbits
       AddrP.d__dist_code (addr! (AddrP.d_base_dist + AddrP.dz_base_dist)) AddrP.d_static_l_desc.

Lemma trod_ok6p : trod_ok R6p DPImg.psegs.
Proof.
  unfold trod_ok.
  repeat match goal with |- _ /\ _ => split end;
    try (vm_compute; reflexivity); cbn; lia.
Qed.

 
Definition trees_rod_clear6p (mem : word -> option byte) : Prop := trees_rod_clear R6p mem.
End FXG.
