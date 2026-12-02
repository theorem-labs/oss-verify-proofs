(*                          (claim                     ;              closure): r2 port of         D17b/D6A/TreesApi6a.v;
   no address literal to relabel (AddrA.d_static_l_desc / d_static_d_desc / d_static_bl_desc are r2 AddrA names);
   repathed (D6A -> D17b/DUA/Tr2/D6A). Module OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.TreesApi6a. *)
(*                    (ASan deflate kit): D6U/TreesApi6u's representation names on the dsl ASan image: the deflate
   state's bit-buffer representation BR over s6a_segs with AddrA's static descriptors (unit-d's read,       ). The
   trees.c contracts (build_tree with its fake frame, ...) come with the trees side. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr MemRel DSLayout BitsLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Abbreviation BR6a := (BR s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc).
Abbreviation BRx6a := (BRx s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc).

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* a callee's real-stack frame [sp - K, sp): inside the caller's frame list F, mapped, apart from the state and the
   pending buffer (D6U/TreesApi6u.call_frame) *)
Definition call_frame (F : franges) (mem : word -> option byte) (S PB PBL sp K : Z) : Prop :=
  K <= sp <= 2 ^ 63 /\ sub_franges F (sp - K) K /\ mapped mem (sp - K) K
  /\ (S + dsl_SIZE <= sp - K \/ sp <= S) /\ (PB + PBL <= sp - K \/ sp <= PB).

End FXG.
