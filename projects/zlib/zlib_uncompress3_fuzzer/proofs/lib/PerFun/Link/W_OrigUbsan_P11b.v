(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 21 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/F_memchr.v at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67: each file's text after its Require lines in a module of the file's name,
   its Requires at the top of this file (only those whose names the kept texts use) and its imports inside its module;
   the definitions no other file uses removed; memchr_spec proved from the shared walk zshared/MemchrPShared.v over
   the footprint that holds every access (zshared/SymPlain.v); addresses written as names of Symbols.Plain, two of
   them as a name plus an offset. *)
(* Modified by Theorem Labs, 2026-12: the text of
   projects/zlib/checksum_fuzzer/proofs/lib/Link/W_Plain_P11b.v, sha256
   da3b1c6b89714db79078ee4a3288d0daebac75575221069c0b4d3e48c5c3ecd2,
   moved to the UBSan build (each address is this build's, as a name of Symbols.Ubsan or as a number; the module paths
   Plain are PlainUT, and PlainU0 for the image); its first comment is new, and the comments that say reloc14 are left
   out; it takes the place of the removed file PlainUT/F_memchr.v. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/Link/W_Ubsan_P11b.v, SHA-256
   08a871464e17217467934bd118f9dbdee258183162601cba621b234d165e11bb; Link/W_Ubsan_P11b.v for the UBSan program without
   the zlib patch: its image, the names and addresses of its functions and data; names of files that are joined now;
   comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/Link/W_OrigUbsan_P11b.v, SHA-256
   23432e5f6305e92cb39dc32f34a39929b2691953e8928eee1bd80ef13ad70e92; with the module paths of this target. *)
(* The text of Link/W_Ubsan_P11b.v
   for the UBSan program without the zlib patch: that program's image, names and addresses. *)
(** The UBSan build's memchr: the walk of zshared/MemchrPShared.v at this build's addresses.
    Link/W_Plain_P11b.v holds the same for the plain build. *)
From Stdlib Require ZArith.
From Stdlib Require NArith.
From Stdlib Require List.
From Stdlib Require Lia.
From Stdlib Require Bool.
From LinuxProcessSemantics.LinuxProcessSem Require BvBase.
From LinuxProcessSemantics.LinuxProcessSem Require RiscvSemantics.
From LinuxProcessSemantics.LinuxProcessSem Require MemImageType.
From LinuxProcessSemantics.LinuxProcessSem Require State.
From LinuxProcessSemantics.LinuxProcessSem Require Run.
From LinuxProcessSemantics.Riscv Require Prelude.
From LinuxProcessSemantics.Riscv Require Instr.
From LinuxProcessSemantics.Riscv Require Decode.
From LinuxProcessSemantics.Riscv Require DecodeC.
From LinuxProcessSemantics.Riscv Require Sem.
From LinuxProcessSemantics.Riscv Require Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Tac.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require StrFun.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.OrigUbsan Require PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require OffsetPairAnd3More MemchrPShared
  SymPlainAnd3More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Symbols.

Module F_memchr.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac
  MemAnd3More.Bytes.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.StrFun.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.OrigUbsan.PImg.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).


Definition memchr_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (a0 a1 a2 : word) (buf : list byte) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1
                 (Z_to_bv 64 (memchr_res (bv_unsigned a0) (bv_unsigned a1 mod 256) (bv_unsigned a2) buf))
                 a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ bytes_at psegs m' (bv_unsigned a0) buf.

Lemma memchr_post_eq : MemchrPShared.memchr_post psegs = memchr_post.
Proof. reflexivity. Qed.

Lemma memchr_code_P : OffsetPairAnd3More.CodeAt.code_ok psegs Symbols.OrigUbsan.s_memchr
  (P9CodeAnd13More.MemchrPSharedCode.memchr_items (Symbols.OrigUbsan.Sec.s_rodata + 0x2f8)%Z
    (Symbols.OrigUbsan.Sec.s_rodata +
    0x2e8)%Z).
Proof. apply OffsetPairAnd3More.CodeAt.code_okb_sound. vm_compute. reflexivity. Qed.

Lemma memchr_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
  t6
    (F : bvmap 5 word) fc (m : word -> option byte) (buf : list byte),
  bytes_at psegs m (bv_unsigned a0) buf ->
  memchr_ok (bv_unsigned a0) (bv_unsigned a1 mod 256) (bv_unsigned a2) buf ->
  mem_inv psegs m ->
  evt psegs (memchr_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 a1 a2 buf m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 Symbols.OrigUbsan.s_memchr) fc None m (seg_rom psegs)).
Proof.
  intros until buf. intros BUF OK MI. rewrite <- memchr_post_eq. apply (StepFAndExecF.ExecF.evtF_evt psegs
    SymPlainAnd3More.SymPlain.allF).
  pose proof (bytes_at_bound _ _ _ _ BUF) as BB.
  exact (MemchrPShared.memchr_spec psegs Symbols.OrigUbsan.Sec.s_rodata Symbols.OrigUbsan.Seg.top
    Symbols.OrigUbsan.s_memchr
    (Symbols.OrigUbsan.Sec.s_rodata + 0x2f8)%Z (Symbols.OrigUbsan.Sec.s_rodata + 0x2e8)%Z
    (proj1 memchr_code_P) (proj2 memchr_code_P) ltac:(vm_compute; reflexivity)
    ltac:(split; apply Z.leb_le; reflexivity) ltac:(vm_compute; reflexivity)
    ltac:(split; apply Z.leb_le; reflexivity) ltac:(split; apply Z.leb_le; reflexivity)
    SymPlainAnd3More.SymPlain.allF ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3
      t4 t5 t6
    F fc m buf BUF OK MI (SymPlainAnd3More.SymPlain.rng_allF _ _ (proj1 BB) (proj2 BB))
    (SymPlainAnd3More.SymPlain.rng_allF Symbols.OrigUbsan.Sec.s_rodata (Symbols.OrigUbsan.Seg.top -
      Symbols.OrigUbsan.Sec.s_rodata)
       ltac:(apply Z.leb_le; reflexivity) ltac:(apply Z.leb_le; reflexivity))).
Qed.
End F_memchr.
