(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* p2u-port (       ): ZL2W/RtEnvLX.v                                  -> ZL2W/RtEnvLXU.v *)
(** * ZL2W.RtEnvLXU — r2, definitions only: the environment zlib-98kb's harness (round-trip plain 1.3.1 image) runs in,
      for M2's contracts (RtM2UDefs, RtM2UMemDefs: [call_contract] over [env] / [frame] / [client] with the owned list),
      stated over the round-trip image's lx world (W5P/P/Zlib_iface), where the zlib and C-library callees are proved.

    - The model's pointer is [rgptr] = (mallocng's handle, the block's address), the address [raddr] = snd, as gzio's
      GzSt.gptr: an address is not a function of the model state, so the model's malloc picks it and the machine's
      a0 answers the pick.
    - [rt_cl]: the caller's blocks (the fuzzer input's block among them), the stack top B, the canary.
    - [rt_env]: lx_env with the owned list as lx_env's OW (blocks the harness and zlib own) and the caller's blocks as
      its LB; the errno value is free; and the stack floor lo is at or below sp.
    - [rt_frame]: lx_pres over the caller's blocks (the stack above sp, those blocks and the image statics are kept,
      but for the call's client writes X), and the stdout / fd-allocator state unchanged, as lx_post_env.
    - [rt_client]: memory the harness's caller owns and may hand a call: the stack above sp (below B), or a caller
      block.
    r3 (          ,           ,           s1): [rt_client] gains a third case, an EMPTY range in the image's static
    data ([n = 0] and [STATIC_SPLIT <= A < GLOBALS_TOP], the plain image's data bounds as W5P/P/Layout names them).
    For an empty payload the driver passes its static buffer as the input with size 0, and no zero-size client range
    existed.  It is the binary's own non-PIE data segment, not a Linux layout choice.  Every env law stays true: heap
    blocks lie below         or at or above GLOBALS_TOP, the stack floor lo is at or above GLOBALS_TOP, and a write
    to an empty range writes nothing. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Malloc.MallocBlocks.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5U.U.Layout.
Import ListNotations.
Local Open Scope Z_scope.

Definition rgptr : Type := (bptr * Z)%type.
Definition raddr (p : rgptr) : Z := snd p.

(** an owned allocation (pointer, size) as an lx block (handle, address, size) *)
Definition rblk (pn : rgptr * Z) : block := (fst (fst pn), snd (fst pn), snd pn).

Record rt_cl : Type := mkRtCl { rc_lb : list block; rc_b : Z; rc_canary : word }.

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.

Definition rt_env (c : rt_cl) (s : PState) (m : word -> option byte) (O : list (rgptr * Z)) (sp tp : word) (lo : Z)
    : Prop :=
  (exists errv : word, lx_env m s (map rblk O) (rc_lb c) sp tp (rc_b c) lo errv (rc_canary c))
  /\ lo <= bv_unsigned sp.

Definition rt_frame (c : rt_cl) (s s' : PState) (m m' : word -> option byte) (sp : word) (X : list (Z * Z)) : Prop :=
  lx_pres (rc_lb c) (bv_unsigned sp) X m m' /\ ps_so s' = ps_so s /\ ps_fa s' = ps_fa s.

Definition rt_client (c : rt_cl) (s : PState) (sp : word) (A n : Z) : Prop :=
  (bv_unsigned sp <= A /\ A + n <= rc_b c)
  \/ (exists b, In b (rc_lb c) /\ blk_addr b <= A /\ A + n <= blk_addr b + blk_size b)
  \/ (n = 0 /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5U.U.Layout.STATIC_SPLIT <= A
      /\ A < OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5U.U.Layout.GLOBALS_TOP).

End WithCeiling0.
