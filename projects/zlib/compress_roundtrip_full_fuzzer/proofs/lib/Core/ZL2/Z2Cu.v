(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.Z2Cu — the uncompress2 half of       's RT zops: spec/zmodel's Uncompr.uncompress2_m at the harness oracle
      (pc-inflate,           ;        I8). NEW. DRAFT: the cu of Z2Inst.zo2, to be co-signed with            (W7 /
      M2: the binary's uncompress2 walk must answer as this does).

    [z2_cu c n]: uncompress2(dest, &destLen = n, c, &sourceLen = |c|), as the harness calls it (oneshot), run in
    HarnessKit's oracle state [hst] with hz_hooks:
    - the oracle [o0] never refuses an allocation (the harness aborts on a refusal, and forced-only memory refuses
      none), and its fresh bytes are I3Init's zero-junk ones ([jorc []]), so the state block is I3Init.iW's;
    - the allocation counter starts at 5 = IRealS.IB_STATE, so the state block and the window (6 = IB_WINDOW) carry
      the block names zo2's inflate half uses;
    - the answer is (code, the bytes written at dest, the final sourceLen); destLen is the length of those bytes.
    The binary's own allocations hold junk, not zeros: W7 owes that this does not change the answer (Z2Junk's
    argument, for uncompress2's loop). *)

From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.Inflate
  ubsan_halts.ZlibSpec.zmodel.HarnessKit ubsan_halts.ZlibSpec.zmodel.HarnessFacts Core.ZlibSpec.zmodel.Uncompr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzI.IRealS.
Import ListNotations.
Local Open Scope Z_scope.

Definition o0 : horacle := mkHO (fun _ => false) (fun _ => jorc []) (fun _ => iz0).

Definition z2_cu (c : list Z) (n : Z) : Z * list Z * Z :=
  match uncompress2_m ivar_ref hz_hooks n c (zlength c) (mkHS o0 5 [] false) with
  | MRet ((rc, out, _, slen), _) => (rc, out, slen)
  | _ => (Z_STREAM_ERROR, [], 0)
  end.

(** Whether that run allocates the window: its allocation log holds a second malloc (the first is the state). *)
Definition is_malloc (e : hevent) : bool := match e with HEmalloc _ _ => true | _ => false end.
Definition z2_cu_win (c : list Z) (n : Z) : bool :=
  match uncompress2_m ivar_ref hz_hooks n c (zlength c) (mkHS o0 5 [] false) with
  | MRet (_, st) => Nat.leb 2 (length (filter is_malloc (hs_log st)))
  | _ => false
  end.

Definition hello : list Z := [120; 156; 203; 72; 205; 201; 201; 7; 0; 6; 44; 2; 21].
Definition empty6 : list Z := [120; 156; 3; 0; 0; 0; 0; 1].
Eval vm_compute in z2_cu hello 5.
Eval vm_compute in z2_cu hello 4.
Eval vm_compute in z2_cu empty6 0.
(* Both false: a zlib frame decoded whole in one call never asks for a window (inflate.c CHECK resets out to left,
   so inf_leave's out != avail_out test fails), as in zlib. *)
Eval vm_compute in (z2_cu_win hello 5, z2_cu_win empty6 0).
