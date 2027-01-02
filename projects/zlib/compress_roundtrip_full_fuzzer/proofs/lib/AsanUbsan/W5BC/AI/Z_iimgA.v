(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5BR twin (       ,           ;           s1 (a)):                    RENAME from                   md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* For each allocator (W5BC/ZAllocator.v). *)
(* [N4a]         P4             W5B twin = r9b                                                                                                    (md5                                 ;           ) with W5A -> W5B module paths and RtImageA -> RtImageB; the both lineage had left this text equal to c14 W5A (                    ) *)
(* [N4a]                     c14
  W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Z_iimgA.v (md5
  ), plain inflate tier re-pointed W5P/W5R -> W5N (0) *)
(* w5a-carry (            ): A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Z_iimgA.v,
  source md5                                 , mover md5                                  *)
(* reloc-w5rta 33ab460b887ce0d627040a0da11c5681 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.ZG_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.ZAllocator.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition ZA_LENFIX : Z := (symaddr Symbols.AsanUbsan.s_lenfix).   (* [B14 g-residue 11-11] the 1.4 B image: lenfix's
  bytes are at         (1.3.1 B:        ); the b14 dry relocation had         *)
Definition ZA_DISTFIX : Z := 0x24d00.   (* [B14 g-residue 11-11] distfix at         (1.3.1 B:        ) *)
Definition ZA_ORDER : Z := 0x23c00.
Definition ZA_IMSGS : list Z :=
  [(symaddr (Symbols.AsanUbsan.Sec.s_rodata + 0x13980)); (symaddr (Symbols.AsanUbsan.Sec.s_rodata + 0x139c0)); (symaddr
    (Symbols.AsanUbsan.Sec.s_rodata + 0x13a00)); (symaddr (Symbols.AsanUbsan.Sec.s_rodata + 0x13a40)); (symaddr
    (Symbols.AsanUbsan.Sec.s_rodata + 0x13a80)); (symaddr (Symbols.AsanUbsan.Sec.s_rodata + 0x13ac0)); (symaddr
    (Symbols.AsanUbsan.Sec.s_rodata + 0x13b00)); (symaddr (Symbols.AsanUbsan.Sec.s_rodata + 0x13b40)); (symaddr
    Symbols.AsanUbsan.s__str_9); (symaddr Symbols.AsanUbsan.s__str_10); (symaddr Symbols.AsanUbsan.s__str_11); (symaddr
    Symbols.AsanUbsan.s__str_12); (symaddr Symbols.AsanUbsan.s__str_13);
   (symaddr Symbols.AsanUbsan.s__str_14); (symaddr Symbols.AsanUbsan.s__str_15); (symaddr Symbols.AsanUbsan.s__str_16);
     (symaddr Symbols.AsanUbsan.s__str_17); (symaddr Symbols.AsanUbsan.s__str_18);
     (symaddr (Symbols.AsanUbsan.Sec.s_rodata + 0x14ba0)); (symaddr (Symbols.AsanUbsan.Sec.s_rodata + 0x14b60));
       (symaddr (Symbols.AsanUbsan.Sec.s_rodata + 0x14b20))].

Definition haII {ALLOC : allocator} : iimg := mkIimg ZA_SEGTOP ZG_ZALLOC ZG_ZFREE ZA_LENFIX ZA_DISTFIX ZA_ORDER
  ZA_ERRMSG_PTRS ZA_IMSGS.
