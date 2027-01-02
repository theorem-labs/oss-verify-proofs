(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/bndiv/proofs/lib/B/RT_malpre.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed; 7 of its 42 lines of code are new or changed and 6 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/RT_malpre.v of this fuzz target, with its module paths changed. *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* reloc_lits: moved to the unpatched link (gzio5a) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Mem Frame Cells Step Arr ImageA Exec RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import R_sizeclass. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import R_cache_defs R_prim_defs R_thread R_m2s R_leaves R_tlsgetaddr R_fs_defs R_unwind_defs R_asan_defs R_asan_malloc RT_state RT_rep RT_facts0 RT_sep RT_facts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section MalPre.
Variables (Σ : rtsA) (m : mem) (sp : word) (lo : Z).
Hypothesis HA : ART_A Σ m.
Hypothesis CALL : call_ok RTA Σ m sp lo.
#[local] Notation L := (lay Σ).

Lemma mp_cells :
  rw_cells bsegs m 0xc8a50 [C8 (Z_to_bv 64 0x161820)] /\ rw_cells bsegs m g_GOT_common_flags [C8 (Z_to_bv 64 g_common_flags)]
  /\ rw_cells bsegs m i_max_user [C8 (Z_to_bv 64 (2^40))] /\ rw_cells bsegs m i_min_rz [C2 (Z_to_bv 64 16); C2 (Z_to_bv 64 2048)]
  /\ rw_cells bsegs m g_asan_inited [C1 (Z_to_bv 8 1)] /\ rw_cells bsegs m g_malloc_context_size_cell [C4 (Z_to_bv 64 30)]
  /\ rw_cells bsegs m g_rss_limit_exceeded [C1 (Z_to_bv 8 0)] /\ rw_cells bsegs m 0x161820 [C8 (Z_to_bv 64 4096)]
  /\ rw_cells bsegs m (g_common_flags + 34) [C1 (Z_to_bv 8 1)]
  /\ thread_cells (l_TCX L) (l_T L) m /\ stack_cells (l_T L) (l_top L) (l_top L - 0x800000) m
  /\ rw_cells bsegs m (l_T L + 3168) [C1 (Z_to_bv 8 0)].
Proof.
  pose proof (ART_consts Σ m HA) as C. unfold consts_rep in C.
  try unfold inst_cells in C. try unfold mm_gcells in C. try unfold client_consts in C. try unfold icells_rep in C.
  pose proof (ART_fs Σ m HA) as FS. unfold fs_rep in FS. cbv zeta in FS.
  destruct FS as (_ & _ & _ & _ & _ & (dtvbeg & _ & TGA) & _). unfold tga_cells in TGA.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  repeat (first [ assumption | split ]).
Qed.

Lemma mp_layout : 0 < l_TCX L /\ l_TCX L + 0xa0 <= lo /\ l_T L + 4096 <= lo /\ (l_TCX L + 0xa0 <= l_T L \/ l_T L + 4096 <= l_TCX L)
  /\ kHighShadowEnd + 8 <= lo /\ 0 <= l_top L - 0x800000 < l_top L /\ 4096 <= l_top L <= 2 ^ 63
  /\ (l_T L + 4096 <= 0x10000 \/ 0x627000 <= l_T L).
Proof.
  destruct CALL as (_ & LOW & _ & _ & _). cbn [rt_sp0 RTA] in LOW. unfold rtA_sp0 in LOW.
  pose proof (geo_layout Σ m HA) as HL. unfold layout_ok in HL.
  destruct HL as ((W1 & W2) & X3 & (T1 & T2) & T3 & _ & _ & _ & _ & (G1 & G2 & G3 & G4 & G5) & (H1 & H2 & H3 & H4 & H5) & _ & _ & _ & _ & _
                  & _ & _ & _ & _ & _ & Ha & _).
  unfold l_ACEIL, STACK_WIN, sp_window_lo, sp_window_hi, kHighShadowEnd, K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi, SEGTOP_A in *.
  unfold apart in Ha. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
  destruct G5 as [G5|G5]; [left | right]; lia.
Qed.

End MalPre.
