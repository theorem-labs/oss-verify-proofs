(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** The memory allocator that zlib calls, as a parameter of the proofs.

    zlib allocates and frees through two function pointers in its stream record.  The test program sets them to its own
    functions ([rt_zalloc], [rt_zfree]); where they are null, zlib sets them to its default ones ([zcalloc], [zcfree]).
    A walk of zlib's code sees this choice as numbers only: the two addresses in the stream, what the stream held before
    [deflateInit2_], and two numbers of the one place in inflate that allocates ([updatewindow]).  About the addresses
    it uses three facts: not null, below 2^32, and even (a jump clears the lowest bit).

    A file that proves something for every allocator has [{ALLOC : allocator}] as an implicit argument.  A file that
    needs one allocator says [#[local] Existing Instance harness_allocator.] or [default_allocator] after its load
    lines. *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.MState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zlib_iface
  AsanUbsan.W5B.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
Open Scope Z_scope.

Class allocator : Type := Allocator {
  al_zalloc : Z;   (** entry address of the allocation function *)
  al_zfree : Z;    (** entry address of the release function *)
  al_zalloc_init : Z;   (** what the stream holds before [deflateInit2_]: the address, or 0 for "use the default" *)
  al_zfree_init : Z;
  al_site : Z;          (** the return address on top of the call record of [updatewindow]'s allocation *)
  al_updw_stack : Z;    (** stack bytes below [updatewindow]'s entry, with the allocation function and the runtime *)
  al_zalloc_range : 0 < al_zalloc < 2 ^ 32;
  al_zfree_range : 0 < al_zfree < 2 ^ 32;
  al_zalloc_even : al_zalloc mod 2 = 0;
  al_zfree_even : al_zfree mod 2 = 0;
  al_updw_stack_range : 0x10070 <= al_updw_stack <= 0x10080
}.

(** the names under which the walks speak of the two addresses *)
Definition ZG_ZALLOC {ALLOC : allocator} : Z := al_zalloc.
Definition ZG_ZFREE {ALLOC : allocator} : Z := al_zfree.

(** both addresses are positive and below 2^32 *)
Lemma ZG_ZALLOC_range {ALLOC : allocator} : 0 < ZG_ZALLOC < 2 ^ 32.
Proof. exact al_zalloc_range. Qed.
Lemma ZG_ZFREE_range {ALLOC : allocator} : 0 < ZG_ZFREE < 2 ^ 32.
Proof. exact al_zfree_range. Qed.
(** a jump to an even address goes to this address *)
Lemma al_zalloc_jump {ALLOC : allocator} : ret_pc (Z_to_bv 64 al_zalloc) = Z_to_bv 64 al_zalloc.
Proof. pose proof al_zalloc_range. apply ret_pc_even; [ lia | exact al_zalloc_even ]. Qed.

(** the constants of the program image that the deflate state refers to, at this allocator *)
Definition haG {ALLOC : allocator} : dimg := mkDimg ZA_SEGTOP ZG_ZALLOC ZG_ZFREE ZA_SL_DESC ZA_SD_DESC ZA_SBL_DESC
  ZA_ERRMSG_PTRS.

(** the test program's allocator, and zlib's default one *)
Definition harness_allocator : allocator.
Proof.
  refine (Allocator 0x85454 0x85490
            0x85454 0x85490 0x85474 0x10080 _ _ _ _ _);
    first [ reflexivity | split; reflexivity | vm_compute; split; discriminate ].
Defined.
Definition default_allocator : allocator.
Proof.
  refine (Allocator 0x94fe4 0x94ff4 0 0 ZA_UPDW_RA 0x10070 _ _ _ _ _);
    first [ reflexivity | split; reflexivity | vm_compute; split; discriminate ].
Defined.

(** the numbers above are the addresses that the rest of the library names *)
Lemma harness_addresses : (@al_zalloc harness_allocator, @al_zfree harness_allocator) = (RtImageB.rtb_zalloc_entry,
  RtImageB.rtb_zfree_entry).
Proof. reflexivity. Qed.
Lemma default_addresses : (@al_zalloc default_allocator, @al_zfree default_allocator) = (ZA_ZCALLOC, ZA_ZCFREE).
Proof. reflexivity. Qed.
