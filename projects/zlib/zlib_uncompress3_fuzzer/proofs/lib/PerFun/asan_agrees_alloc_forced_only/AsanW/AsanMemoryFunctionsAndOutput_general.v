(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: memcpy_spec proved from the shared walk zshared/MemcpyShared.v; the lemmas no
   other file uses removed; lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions after its
   Requires); tlia likewise; Proof using lines that clear unused section variables on 2 section lemmas. Addresses of
   this build written as names of its symbol module, Symbols.Asan; a duplicate tactic deleted (one copy is kept in
   asan_agrees_alloc_forced_only/Common/STRW_tac.v). *)
(* Modified by Theorem Labs, 2026-12: 4 Local redefinitions of tactics from Stdlib's Zify and PreOmega and
   from asan_agrees_alloc_forced_only's Lib/ZifyLit.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: mem_is_zero_spec proved from the shared walk zshared/MizPShared.v; the lemmas no
   other file uses removed; the walk's image range given as arguments (MizPShared); its .rodata data addresses written
   as the build's .rodata section start (Symbols.v) plus an offset; lia's entry points first run ZArithSel's hypothesis
   selection (Local redefinitions after its Requires); tlia likewise; Proof using lines that clear unused section
   variables on 2 section lemmas. Addresses of this build written as names of its symbol module, Symbols.Asan; 3
   duplicate tactics deleted (one copy of each is kept in asan_agrees_alloc_forced_only/AsanW/ShadowTac.v,
   asan_agrees_alloc_forced_only/Lib/Step.v and asan_ubsan_agrees_alloc_forced_only/BothW/F_mem_is_zero.v). *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and from
   asan_agrees_alloc_forced_only's Lib/ZifyLit.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: rip_spec proved from the shared walk zshared/RipPShared.v; the lemmas no other
   file uses removed; the walk's image range and its callees' data addresses given as arguments (RipPShared); its copy
   of zify_lts removed (asan_agrees_alloc_forced_only/AsanW/ShadowTac.v has the same text); its .rodata data addresses
   written as the build's .rodata section start (Symbols.v) plus an offset; lia's entry points first run ZArithSel's
   hypothesis selection (Local redefinitions after its Requires); tlia likewise; Proof using lines that clear unused
   section variables on 2 section lemmas. Addresses of this build written as names of its symbol module, Symbols.Asan,
   with offsets. *)
(* Modified by Theorem Labs, 2026-12: memcpy_i_spec proved from the shared walk zshared/ImcPShared.v; the lemmas no
   other file uses removed; the walk's image range and its callees' data addresses given as arguments (ImcPShared); its
   .rodata data addresses written as the build's .rodata section start (Symbols.v) plus an offset; lia's entry points
   first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); tlia likewise; Proof using lines
   that clear unused section variables on 4 section lemmas. Addresses of this build written as names of its symbol
   module, Symbols.Asan, with offsets. *)
(* Modified by Theorem Labs, 2026-12: memset_i_spec proved from the shared walk zshared/ImsPShared.v; the lemmas no
   other file uses removed; the walk's image range and its callees' data addresses given as arguments (ImsPShared); its
   .rodata data addresses written as the build's .rodata section start (Symbols.v) plus an offset; lia's entry points
   first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); tlia likewise; Proof using lines
   that clear unused section variables on 4 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); tlia likewise; Proof using lines that clear unused section variables on 3 section lemmas;
   addresses written as Symbols names. *)
(* Modified by Theorem Labs, 2026-12: 16 Local redefinitions of tactics from Stdlib's Zify and from
   asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v, Lib/ZifyLit.v and LibA/StepF.v, so its
   proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); tlia likewise; Proof using lines that clear unused section variables on 3 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: 18 Local redefinitions of tactics from Stdlib's Zify and from
   asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v, Lib/ZifyLit.v and LibA/StepF.v, so its
   proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: 7 files joined in one, each now a module with its old name; the Require lines
   stand once at the top; the Import lines name the merged file in front of a module that is in one; a qualified name of
   a module of another merged file starts with that file's name; lines that got too long are broken; 7 comments are
   removed in the modules F_memcpy (1), F_mem_is_zero (1), F_rip (1), I_memcpy (1), I_memset (1), Stdio_kitI (1),
   F_fwritex_gen (1); a new comment says what the modules hold; the proofs are the sources' own; the sources, in the
   order of the modules:
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_memcpy.v,
   sha256 19099532d4766cb833dcdaf6afe530433060a9ebc48a250b64144842f6e50113;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_mem_is_zero.v,
   sha256 6c2dc569703a6df62486ac9b7506461eeed49c9485fc42a51ab8dad2c6cc119b;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_rip.v,
   sha256 d13df8e71f728aab67ba4662b8d0fc53940e6c964f62127b32e67c354b5810ca;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/I_memcpy.v,
   sha256 e4c34ae7302044f4610d3744fd0b437c9ebf9f39b0bce3c562e0f4057209a33d;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/I_memset.v,
   sha256 f942a56ab6796aef5c2d42557d30fe6ecaa4d27f12a6a686c5ef8dc0edcdd299;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/Stdio_kitI.v,
   sha256 4accdebfca489a12c6042a8d929908f3e6ec67e95350a4eaa66e102832ada08f;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_fwritex_gen.v,
   sha256 dd60d34da29241f3d7126b226ee85b566441b24d4854ecb38b1e92d7c4ac6f7c. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AsanMemoryFunctionsAndOutput.v, SHA-256
   7724d7d035aa65b12b158952a45a82f6b37cc2aa5399959cbe529d06348f77d8; items without data of
   asan_agrees_alloc_forced_only/AsanW/AsanMemoryFunctionsAndOutput.v; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AsanMemoryFunctionsAndOutput_general.v,
   SHA-256 50bb1dceedb19169deb5900edaaa7eaa6081f20919f365b763ab436c13b76351; with the module paths of this target. *)
(* 1 module: definitions, lemmas and tactics that hold no data of the program, from AsanMemoryFunctionsAndOutput
   (F_memcpy). *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require StrFun
  STRW_memsetAndRunDraw.

Module F_memcpy.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu StrFun STRW_memsetAndRunDraw.RunDraw.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
Ltac inv_tac_with a0 a1 a2 m src INV :=
    lazymatch goal with
    | |- INV _ _ _ => split; [eassumption | split; [eassumption | split; [ | repeat split; eassumption ]]];
        lazymatch goal with CP : copied _ _ (Z.to_nat ?P) |- copied _ _ (Z.to_nat ?P') =>
          first [ exact CP | replace (Z.to_nat P') with (Z.to_nat P) by lia; exact CP ] end
    end.
End F_memcpy.
