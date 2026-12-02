(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefInflateCtx.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed. *)
(* reloc-zl14g5 b0e7bb5b665409e02f0169bebf563b14 *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ItableMem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ISLayout.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import InffastMem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import InffastCtx.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import AdlerModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import BvAux.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefInflateInit1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefInflateRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import InflateFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import InflateArms.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import Inflate.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition pc_inflate_entry : Z := 0x193ac.
Definition pc_dispatch : Z := 0x194b4.
Definition pc_leave0 : Z := 0x199e4.
Definition pc_leave : Z := 0x199e8.
Definition pc_epilogue : Z := 0x194d8.
Definition a_jumptab : Z := 0x2ea18.
Definition INF_FRAME : Z := 208.
Definition INF_SCRATCH : Z := 4096.

Definition arm_pcs : list Z :=
  [0x19f3c; 0x1a240; 0x19f58; 0x1a1b4; 0x1a1c4; 0x19d7c; 0x19c30; 0x19c38; 0x19c40; 0x19510; 0x19600;
   0x19674; 0x19680; 0x1a3fc; 0x1a100; 0x19efc; 0x1a2e8; 0x19cfc; 0x1a040; 0x197f8; 0x19808; 0x19bd0;
   0x19f5c; 0x19890; 0x198a4; 0x1a570; 0x196a0; 0x198fc; 0x19f40; 0x197ac; 0x19f54].
Definition arm_pc (mode : Z) : Z := nth (Z.to_nat (mode - HEAD)) arm_pcs 0x194d4.

Definition saved_slots : list (Z * Z) := [(1, 200); (8, 192); (9, 184); (20, 160); (21, 152); (22, 144)].

Definition lazy_regs : list Z := [3; 4; 18; 19; 23; 24; 25; 26; 27].

Definition offimg (a n : Z) : Prop := a + n <= 0x10000 \/ 0x36a10 <= a.

Section Ctx.

  Definition noout_mode (m : Z) : Prop := m = HEAD \/ m = DICTID \/ m = DICT \/ m = MEM \/ m = SYNC.

  Definition same_blocks (s s' : inflate_state) : Prop :=
    is_self_blk s' = is_self_blk s /\ is_window_blk s' = is_window_blk s /\ is_wbits s' = is_wbits s.
  Definition stop_pc (stop : istop) : Z := match stop with SLeave => pc_leave | SRet _ => pc_epilogue end.

  Definition t2_modes (m : Z) : Prop :=
    m = HEAD \/ m = TYPE \/ m = TYPEDO \/ m = STORED \/ m = COPY_ \/ m = COPY \/ m = LIT
    \/ m = LEN_ \/ m = LEN \/ m = LENEXT \/ m = DIST \/ m = DISTEXT \/ m = MATCH.
End Ctx.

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
