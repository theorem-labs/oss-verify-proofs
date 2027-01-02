(*                   (zlib 1.4): the P twin of flush's 1.4               (                                ) on the dsl plain 1.4 image, by        's route:
   tablify value mode against a table of AddrP names with flush-1.4 values (                    every deflate function of the driver is
   placed in flush's 1.4 image by content) +                  (6 -> 6p names, s6_segs -> DPImg.psegs, DS6 ->           ). The statements and
   proofs are flush's 1.4 ones. *)
                                                  
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table                          md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr MemRel RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Export TreesRod.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(* [comment removed for export] *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Definition R6p : trod :=
  TROD AddrP.d__length_code AddrP.d_extra_lbits AddrP.d_base_length AddrP.d__dist_code AddrP.d_extra_dbits AddrP.d_base_dist AddrP.d_static_ltree AddrP.d_static_dtree AddrP.d_bl_order AddrP.d_extra_blbits
       AddrP.d__dist_code (addr! (AddrP.d_base_dist + AddrP.dz_base_dist)) AddrP.d_static_l_desc.

Lemma trod_ok6p : trod_ok R6p DPImg.psegs.
Proof.
  unfold trod_ok.
  repeat match goal with |- _ /\ _ => split end;
    try (vm_compute; reflexivity); cbn; lia.
Qed.

(* [comment removed for export] *)
Definition trees_rod_clear6p (mem : word -> option byte) : Prop := trees_rod_clear R6p mem.
End FXG.
