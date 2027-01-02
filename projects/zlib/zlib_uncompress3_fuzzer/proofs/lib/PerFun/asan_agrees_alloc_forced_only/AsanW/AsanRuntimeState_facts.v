(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: ADepotIface named from its one definition in lib/A/Prog/AGen.v. Addresses of this
   build written as names of its symbol module, Symbols.Asan. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); tlia likewise; Proof using lines that clear unused section variables on 30 section lemmas.
   Addresses of this build written as names of its symbol module, Symbols.Asan; 3 duplicate definitions deleted (one
   copy of each is kept in asan_agrees_alloc_forced_only/Lib/Bytes.v and asan_agrees_alloc_forced_only/Lib/RunConst.v);
   52 definitions and lemmas that only the ck/ copies used moved to ck/C7.v. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); tlia likewise; Proof using lines that clear unused section variables on 7 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: 4 Local redefinitions of tactics from Stdlib's Zify and PreOmega and
   from asan_agrees_alloc_forced_only's Lib/ZifyLit.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: ARI_STRIDE, aregion, afreearr, aregion_info moved to
   lib/asan_agrees_alloc_forced_only/AsanW/KitCore.v (a file that loads no image, for the walks for any image), into its
   module ARep, which this file Exports. Addresses of this build written as names of its symbol module, Symbols.Asan,
   with offsets; 2 duplicate definitions deleted (one copy of each is kept in
   asan_agrees_alloc_forced_only/Spec/AsanCtrl.v and asan_agrees_alloc_forced_only/Spec/AsanEmbed.v). *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); tlia likewise; Proof using lines that clear unused section variables on 11 section lemmas.
   Addresses of this build written as names of its symbol module, Symbols.Asan, with offsets. This change also deletes
   one conjunct from the definition fake_untouched (a range that no proof needs); 2 duplicate definitions deleted (one
   copy of each is kept in asan_agrees_alloc_forced_only/Spec/AsanCtrl.v and
   asan_agrees_alloc_forced_only/Spec/AsanEmbed.v); 15 definitions and lemmas that only the ck/ copies used moved to
   ck/C7.v. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); tlia likewise; Proof using lines that clear unused section variables on 16 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: 5 Local redefinitions of tactics from Stdlib's Zify, PreOmega and Lia and
   from asan_agrees_alloc_forced_only's Lib/ZifyLit.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: get_cls_put_cls_eq, shlen_div, shad_div, length_removelast moved to
   lib/asan_agrees_alloc_forced_only/AsanW/KitCore.v (a file that loads no image, for the walks for any image), into its
   module ARepFrame, which this file Exports; lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); tlia likewise; Proof using lines that clear unused section variables on 53 section
   lemmas. Addresses of this build written as names of its symbol module, Symbols.Asan, with offsets. *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and from
   asan_agrees_alloc_forced_only's Lib/ZifyLit.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: a duplicate definition deleted (one copy is kept in
   asan_agrees_alloc_forced_only/Spec/AsanCtrl.v); 19 definitions and lemmas that only the ck/ copies used moved to
   ck/C7.v; its Require of AQConst, which leaves, dropped. *)
(* Modified by Theorem Labs, 2026-12: 8 files joined in one, each now a module with its old name; the Require lines,
   which name the merged files now, stand once at the top; the Import lines name the merged file in front of a module
   that is in one; lines that got too long are broken; 5 comments are removed in the modules ADepot_iface (1), ADepot
   (1), ARep (1), AHeapP (1), ARepFrame (1); a new comment says what the modules hold; the proofs are the sources' own;
   the sources, in the order of the modules:
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ADepot_iface.v,
   sha256 de35b7886900c706ea8b234a4e6e5a63ff4d4b36e408dd2b58b44f6c989ff898;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ADepot.v,
   sha256 cca7f3c2b9c231cc2a0e2121be29470d301324998a7cd377534d804b6113d710;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ALayout.v,
   sha256 9e2cbbe65a5a1a6187f3630ae1366eefa8e55c14ac50209e517d6fffe8f38bde;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ARep.v,
   sha256 de0ef79c34c5dcca609171e193abbe5ee5f3e04de1b63388584459bfa44ce33a;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AHeapP.v,
   sha256 454be4e54521cba592aada1e40ddf9f6b059b20093891c1601dfba3c8aa0143d;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ARepKit.v,
   sha256 0ba14bd9463518c0906c8c77337c69ce3c65850891988540489a7c6bc056dbf9;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ARepFrame.v,
   sha256 14e7b1d60fce811816905d3c9a2b833ee82eeb722abdd5609d45ee8b3d7af882;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ARepQ.v,
   sha256 356121fd5048c3755320dcc82d0ef593a610bf3f62aff6ee18a24cade924d18e. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AsanRuntimeState.v, SHA-256
   53d1300ee26847470d8902a0dce6d1e6beb05526a99eb5a489f7b95ee9002d14 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AHeapP.v, SHA-256
   eabb7c59fa30700733ad3b7a63139f63eb2456a8b12bf979d58c4bb6e38cfb02; items without data of
   asan_agrees_alloc_forced_only/AsanW/AsanRuntimeState.v; names of files that are joined now; comments added or
   reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AsanRuntimeState_facts.v,
   SHA-256 84d6b383becda93351958777b70180f34fb7a77643f7153d5f178c71229f9095; with the module paths of this target. *)
(* 1 module: statements about the program's image that state no address, word or byte of it, from AsanRuntimeState
   (ARepFrame). *)
From Ltac2 Require Ltac2.
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool Sorting.Permutation.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu.
From stdpp Require gmap.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Cells
  MachineStepsAndNumberGoals Tac.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require AImg ABase
  AFreeModelAnd4More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.

Module ARepFrame.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu Cells MachineStepsAndNumberGoals.Step asan_agrees_alloc_forced_only.Lib.Tac
  AsanW.AImg AsanW.ABase AFreeModelAnd4More.KitCells.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Import ZArithSel.
Lemma cb_app : forall m A n1 bs1 n2 bs2,
  rw_cells asegs m A [CB n1 bs1] -> rw_cells asegs m (A + Z.of_nat n1) [CB n2 bs2] ->
  rw_cells asegs m A [CB (n1 + n2) (bs1 ++ bs2)].
Proof using . ltac2:(PinC.pin_clear [@m; @MU; @WM]).
  intros m A n1 bs1 n2 bs2 H1 H2.
  assert (H : rw_cells asegs m A ([CB n1 bs1] ++ [CB n2 bs2])).
  { apply rw_cells_app. split; [exact H1|]. cbn [cells_size csize]. rewrite Nat.add_0_r. exact H2. }
  pose proof (rw_cells_merge asegs m A [] ([CB n1 bs1] ++ [CB n2 bs2]) []) as M.
  rewrite !app_nil_r in M. cbn [app] in M, H. specialize (M H). cbn [cells_size cells_bytes csize cbytes app] in M.
  rewrite app_nil_r, Nat.add_0_r in M. exact M.
Qed.
End ARepFrame.
