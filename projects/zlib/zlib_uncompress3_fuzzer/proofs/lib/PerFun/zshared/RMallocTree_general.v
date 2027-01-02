(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 36 section lemmas. Addresses of this
   build written as names of its symbol module, Symbols.Plain, with offsets. *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken; 1 comment is removed. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RMallocTree.v, SHA-256
   90dbc8890e0e89480435934ce4870520a9ad855dd027978307bcd5d4a32e2426; items without data of
   asan_agrees_alloc_forced_only/OrigPlain/RMallocTree.v; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: comments reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/RMallocTree_general.v, SHA-256
   cea77524f9ab5d192113326eb23dacb240a073c88811419a84d32c51e62973aa; with the module paths of this target. *)
(* 1 module: definitions, lemmas and tactics that hold no data of the program, from
   OrigPlain.RMallocRepAnd2More.RMallocTree (RMallocTree). *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From stdpp Require gmap.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Malloc Require MallocRep.

Module RMallocTree.
Local Set Keyed Unification.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Ltac riprefixT_with rimplT_from_evt := apply (rimplT_from_evt _ _).
Import MallocRep.
(* The auxv [StackLayout.auxv_entries] lays, as mallocng's [__malloc_init]
   scan sees it: the keys are literal, the values other than AT_RANDOM's are
   [vs], and the CONFIG_RSEQ pair is there when [r] (the launch's [la_rseq])
   says so. *)
Definition rauxv_list (vs : list Z) (r : bool) (rnd : Z) : list word :=
  map wz ([33; nth 0 vs 0; 40; nth 1 vs 0; 41; nth 2 vs 0; 42; nth 3 vs 0; 43; nth 4 vs 0;
           44; nth 5 vs 0; 45; nth 6 vs 0; 46; nth 7 vs 0; 47; nth 8 vs 0; 51; nth 9 vs 0;
           16; nth 10 vs 0; 6; nth 11 vs 0; 17; nth 12 vs 0; 3; nth 13 vs 0; 4; nth 14 vs 0;
           5; nth 15 vs 0; 7; nth 16 vs 0; 8; nth 17 vs 0; 9; nth 18 vs 0; 11; nth 19 vs 0;
           12; nth 20 vs 0; 13; nth 21 vs 0; 14; nth 22 vs 0; 23; nth 23 vs 0; 25; rnd;
           31; nth 24 vs 0]
          ++ (if r then [27; 28; 28; 32] else []) ++ [0; 0]).
End RMallocTree.
