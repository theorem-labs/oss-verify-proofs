(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/example_small_fuzzer. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ItableMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require InffastCtx.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.InffastCtx.ISLayout.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import InffastMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import InffastCtx.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import AdlerModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require ZSeqExecP.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.ZSeqExecP.BvAux.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateRel.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateInit1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import InflateFast.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Inflate.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.InflateArms.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import Inflate.

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflate1.
Module RefInflate1 := OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflate1.

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflate2.
Module RefInflate2 := OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflate2.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition pc_inflate_entry : Z := 0x18fe4.
Definition pc_dispatch : Z := 0x190a4.     (* [comment removed for export] *)
Definition pc_leave0 : Z := 0x195e0.       (* [comment removed for export] *)
Definition pc_leave : Z := 0x195e4.        (* [comment removed for export] *)
Definition pc_epilogue : Z := 0x190c8.     (* [comment removed for export] *)
Definition a_jumptab : Z := 0x2e008.       (* [comment removed for export] *)
Definition INF_FRAME : Z := 208.
Definition INF_SCRATCH : Z := 4096.        (* [comment removed for export] *)

(* [comment removed for export] *)
Definition arm_pcs : list Z :=
  [0x19b74; 0x19e90; 0x19b8c; 0x19df8; 0x19e08; 0x19978; 0x19b5c; 0x19b64; 0x19b6c; 0x19100; 0x191f0;
   0x19260; 0x1926c; 0x1a048; 0x19d44; 0x19e28; 0x19f34; 0x198f8; 0x19c7c; 0x193f8; 0x19404; 0x197cc;
   0x19e88; 0x1948c; 0x194a0; 0x1a1bc; 0x1928c; 0x194f8; 0x19e6c; 0x193ac; 0x19e80].
Definition arm_pc (mode : Z) : Z := nth (Z.to_nat (mode - HEAD)) arm_pcs 0x190c4.

(* [comment removed for export] *)
Definition saved_slots : list (Z * Z) := [(1, 200); (8, 192); (9, 184); (20, 160); (21, 152); (22, 144)].
(* [comment removed for export] *)
Definition lazy_regs : list Z := [3; 4; 18; 19; 23; 24; 25; 26; 27].

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition offimg (a n : Z) : Prop := a + n <= 0x10000 \/ 0x36000 <= a.

Lemma offimg_sep : forall a n lo k, offimg a n -> 0x10000 <= lo -> lo + k <= 0x36000 -> sep a n lo k.
Proof. intros a n lo k H H1 H2. unfold offimg in H. unfold sep. lia. Qed.

Section Ctx.

  (* [comment removed for export] *)
  Definition noout_mode (m : Z) : Prop := m = HEAD \/ m = DICTID \/ m = DICT \/ m = MEM \/ m = SYNC.

  (* [comment removed for export] *)
  Definition same_blocks (s s' : inflate_state) : Prop :=
    is_self_blk s' = is_self_blk s /\ is_window_blk s' = is_window_blk s /\ is_wbits s' = is_wbits s.
  Definition stop_pc (stop : istop) : Z := match stop with SLeave => pc_leave | SRet _ => pc_epilogue end.
  (* [comment removed for export] *)
  Definition t2_modes (m : Z) : Prop :=
    m = HEAD \/ m = TYPE \/ m = TYPEDO \/ m = STORED \/ m = COPY_ \/ m = COPY \/ m = LIT
    \/ m = LEN_ \/ m = LEN \/ m = LENEXT \/ m = DIST \/ m = DISTEXT \/ m = MATCH.
End Ctx.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Section Checker.
  Variable arm_ok : Z -> iw -> bool.
  Variable flush : Z.

  Definition okstep (w : iw) : iw + bool :=
    if arm_ok flush w then
      match dispatch ivar_ref flush w with
      | ARun _ w' => inl w'
      | ALeave _ => inr true
      | ARet _ _ => inr true
      end
    else inr false.

  Definition loop_ok (w : iw) : bool :=
    iterZ (64 * (ic_avail_in (w_c w) + ic_avail_out (w_c w) + 64)) okstep (fun _ => false) w.
End Checker.

Section Stmts.
  Variable arm_ok : Z -> iw -> bool.
End Stmts.
