(*                          (claim                     ;              closure): r2 port of         D17b/D6A/TreesRod6a.v;
   no address literal to relabel (the trees.c table names are r2 AddrA's); repathed (D6A -> D17b/DUA/Tr2/D6A).
   Definitions only. Module OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.TreesRod6a. *)
(*                    (ASan deflate kit): D6U/TreesRod6u carried to the dsl ASan image (D6A/Segs6a, DUA/AddrA) by
                      a rename of the image; ASan-specific parts are hand edits marked [A]. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
(* tablify: the UBSan twin's names, re-pointed to           by                           *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr MemRel RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Export TreesRod.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(* [comment removed for export] *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Definition R6a : trod :=
  TROD AddrA.d__length_code AddrA.d_extra_lbits AddrA.d_base_length AddrA.d__dist_code AddrA.d_extra_dbits AddrA.d_base_dist AddrA.d_static_ltree AddrA.d_static_dtree AddrA.d_bl_order AddrA.d_extra_blbits
       AddrA.d__dist_code (addr! (AddrA.d_base_dist + AddrA.dz_base_dist)) AddrA.d_static_l_desc.

(* [A] U's trod_ok6u (the tables' bytes, by vm_compute) is NOT carried: on ASan every global has a redzone after it,
   so the U layout (one window from _dist_code to base_dist's end, the three static descriptors as one 96-byte block)
   does not hold, and trod_ok fails there. The trees side states the ASan layout; the deflate kit needs only the
   clear-ROM fact below, which reads no table byte. *)
Definition trees_rod_clear6a (mem : word -> option byte) : Prop := trees_rod_clear R6a mem.
End FXG.
