(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires). *)
(* Modified by Theorem Labs, 2026-12: in this library, its Require sentence loads AS/CatSim.v in place of CatSim.v,
   which is deleted; each AS/ file differs from the deleted file of the same name only in a comment and, for CatSim and
   ExitSim, in loading the AS/ files of this group; lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); a duplicate tactic that no file uses deleted (one copy stays in
   asan_agrees_alloc_forced_only/AS/RefMemcpyLib.v). *)
(* Modified by Theorem Labs, 2026-12: 2 files joined in one, each now a module with its old name; the Require lines,
   which name the merged files now, stand once at the top; the Import lines name the merged file in front of a module
   that is in one; lines that got too long are broken; a new comment says what the modules hold; the proofs are the
   sources' own; the sources, in the order of the modules:
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Frame.v,
   sha256 b307e9502dc8817e63f3811f5127afbaddaa90c2280d20914432bdd401086f40;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/RefMemcpyLib.v,
   sha256 3e57ec1d09f8a214d4861008229f3ef8da546d140f2a92bb7cafa674600fe955. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/WalkBasics.v, SHA-256
   8feabc3b7e802b9584521d4dbb581cf69cef6427f534579db5f4e2106a093a99 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/ZlibStmtBase.v, SHA-256
   ee3ad81874cf70da8869950013168ea49c2605ab54057904b842296fd9d24b8b; 2 files joined in one, each a module with its old
   name; the items that hold data of asan_agrees_alloc_forced_only/WalkBasics.v; the library's path; comments added or
   reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/WalkBasics_dataAndZlibStmtBase.v,
   SHA-256 a165d01e6c1884d4a05eef488dca888c367a0dee0a0c1a8838e10c7335b638ef; one module of it, as a file of its own; one
   definition that nothing uses left out; items that other files hold now left out; loads and names of other files
   brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/ZlibStmtBase.v, SHA-256
   e52b2a6591f6ad10c3a9d11474d01737cd7f476db6cb77d88424c55babc70382; with the module paths of this target. *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only Require Import PropExec.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition S_ENTRY : list reg := [22; 23; 24; 25; 26; 27]%bv.
Definition S_ALL   : list reg := [8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv.
Definition sregs (regs : bvmap 5 word) (rs : list reg) : list Z :=
  map (fun r => bv_unsigned (getr regs r)) rs.

Definition ZWINV : Type := Z -> Z -> Z -> Z -> Z -> list Z -> list Z -> (word -> option byte) -> Prop.
