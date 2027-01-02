(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 6 section lemmas; its Require lines now
   load Link/W_Plain_0a.v (module W_Plain_0a.RF_get_meta) in the place of the file that held that text before; the
   addresses that have Symbols names are written as those names. *)
(* Modified by Theorem Labs, 2026-12: 17 Local redefinitions of tactics from Stdlib's Zify and from
   asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v and LibA/StepF.v, so its proofs run the
   same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 3 section lemmas; its Require lines now
   load Link/W_Plain_0a.v (module W_Plain_0a.RF_get_meta) in the place of the file that held that text before; the
   addresses that have Symbols names are written as those names. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 2 section lemmas; its Require lines now
   load Link/W_Plain_0a.v (module W_Plain_0a.RF_get_meta) in the place of the file that held that text before; the
   addresses that have Symbols names are written as those names. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 8 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 10 section lemmas; its Require lines
   now load Link/W_Plain_0a.v (module W_Plain_0a.RF_get_meta) and Link/W_Plain_1d.v (module W_Plain_1d.RF_ntf_F) in the
   place of the files that held those texts before; the addresses that have Symbols names are written as those names. *)
(* Modified by Theorem Labs, 2026-12: 15 Local redefinitions of tactics from Stdlib's Zify and from
   asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v and LibA/StepF.v, so its proofs run the
   same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: 5 files joined in one, each now a module with its old name; the Require lines,
   which name the merged files now, stand once at the top; the Import lines name the merged file in front of a module
   that is in one; a qualified name of a module of another merged file starts with that file's name; lines that got too
   long are broken; 5 comments are removed in the modules RF_free_A (1), RF_free_B (1), RF_ntf_G (1), RF_ntf_H (1),
   RF_ntf (1); a new comment says what the modules hold; the proofs are the sources' own; the sources, in the order of
   the modules:
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_free_A.v,
   sha256 12e416684ab1c27936c5ab8c461b47f5323d2e80546785a923112f2b8ce4f486;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_free_B.v,
   sha256 b487e0c845fe988fb7e344614380525be4ad0a5d3235f918da64358787872db5;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_ntf_G.v,
   sha256 2b09f4675b5a32be39ebe50456d2ebaee31a961768490b6a2267b9df2b7331e0;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_ntf_H.v,
   sha256 4e95b9852378a89711ad997871f889ed5cecb30d40082db9fe62bb2e6463a0dc;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_ntf.v,
   sha256 cc91543849203307aac47627e31b8565a0b529635848a3a36fdcd640965407e8. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/PlainNontrivialFreeAndFree.v, SHA-256
   77a59bb5fc4345964a867dbbd5522ff30e91a5d7820024ea43942df55605cc90; items without data of
   asan_agrees_alloc_forced_only/OrigPlain/PlainNontrivialFreeAndFree.v; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: with text from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/P10_generalAnd4More.v, SHA-256
   81e75ff66a255694478054b2c98dedfa1d926f5cea9a228f72df2149aae89758; loads and names of other files brought up to date.
   *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/PlainNontrivialFreeAndFree_general.v, SHA-256
   8f1d358674930787ccb178d192d339e57b0c0017f1ef9ddcf815746a07f681ed; with the module paths of this target. *)
(* 2 modules: definitions, lemmas and tactics that hold no data of the program, from
   OrigPlain.PlainNontrivialFreeAndFree (RF_free_A, RF_ntf_H). *)
From Ltac2 Require Ltac2.
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From stdpp Require gmap.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Plain Require RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Malloc Require F_malloc_free
  MallocKit_B3And4More F_ntf_HAnd2More MallocRep.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require MallocAnd3More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require MemAnd3More
  LiaTuning
  MachineSteps_MStateAndPropExec ZifyLit.

Module RF_free_A.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu MachineSteps_MStateAndPropExec.MState ZifyLit
  asan_agrees_alloc_forced_only.Lib.LiaTuning MemAnd3More.Mem MallocAnd3More.Malloc Plain.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Ltac ulia := unfold UNIT, IB in *; lia.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Import MallocKit_B3And4More.MallocKit_B3 MallocRep.
Lemma zx32_wz x : 0 <= x < 2^32 -> zx32 (wz x) = wz x.
Proof using . ltac2:(PinC.pin_clear []). intros. unfold zx32, wz. rewrite unsigned_lit by lia. rewrite Z.mod_small by
  lia. reflexivity. Qed.
Lemma meta_word_pg mr : mw_ok mr -> meta_word mr - meta_word mr mod 4096 = 4096 * m_maplen mr.
Proof using . ltac2:(PinC.pin_clear []).
  intros (LI & FB & SCR & ML). unfold meta_word.
  replace (m_last_idx mr + 32 * m_freeable mr + 64 * m_sizeclass mr + 4096 * m_maplen mr)
    with ((m_last_idx mr + 32 * m_freeable mr + 64 * m_sizeclass mr) + m_maplen mr * 4096) by lia.
  rewrite Z.mod_add, Z.mod_small by lia. lia.
Qed.
End RF_free_A.

Module RF_ntf_H.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu MemAnd3More.Exec ZifyLit asan_agrees_alloc_forced_only.Lib.LiaTuning F_malloc_free
    F_ntf_HAnd2More.F_ntf_H
  MallocKit_B3And4More.MallocKit_B3 MallocAnd3More.Malloc Plain.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Import MallocRep.
Lemma meta_word_mod32 mr : mw_ok mr -> meta_word mr mod 32 = m_last_idx mr.
Proof using . ltac2:(PinC.pin_clear [@m1]).
  intros MW. pose proof MW as (LI & FB & SCR & ML). unfold meta_word.
  replace (m_last_idx mr + 32 * m_freeable mr + 64 * m_sizeclass mr + 4096 * m_maplen mr)
    with (m_last_idx mr + (m_freeable mr + 2 * m_sizeclass mr + 128 * m_maplen mr) * 32) by lia.
  rewrite Z.mod_add by lia. apply Z.mod_small. lia.
Qed.
Ltac rpost_common MU WM MI ST FR MR m1 junk :=
  apply evt_done; exists m1, junk; split; [| exact (conj MU (conj WM (conj MI (conj ST (conj FR MR)))))].
Section ENTRY.
Variables (st : mstate) (g : aptr) (i lo : Z).
Local Notation mr := (get_meta_rec st g).
Local Notation mask := (Z.lor (m_freed mr) (m_avail mr)).
Local Notation maskw := (Z.lor (sxv (m_freed mr)) (sxv (m_avail mr))).
Hypothesis EH : entry_hyps st g i.
Lemma rmaskw_zero : maskw = 0 <-> mask = 0.
Proof using st g i EH. ltac2:(PinC.pin_clear [@st; @g; @i; @EH; @m1]). apply lor_sxv_zero; [apply (eh_freed _ _ _ EH) |
  apply (eh_avail _ _ _ EH)]. Qed.
Lemma rmaskw_range : 0 <= maskw < 2^64.
Proof using st g. ltac2:(PinC.pin_clear [@st; @g; @m1]). apply lor_range64; apply sxv_range. Qed.
End ENTRY.
End RF_ntf_H.
