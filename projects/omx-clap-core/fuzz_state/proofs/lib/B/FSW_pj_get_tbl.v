(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: the table pattern of proofs/omx-clap-core/fuzz_state/lib/A/AB1k.v (RELOC's port of
   proofs/cgif/cgif_file_fuzzer/lib/A/AB1k.v), as in lane CRT's FSW_crt_tbl.v and the reader lane's lib/A/FSW_pj_get_tbl.v,
   for pj_get's text range in image B. *)
(* Modified by Theorem Labs, 2026-12: 1 comment reworded. *)
(* fs program part, READER lane (a Theorem Labs lane), IMAGE B (fs.asan-ubsan): the decode table of pj_get's own text, for the
   walk's symbolic runs (lib/B/FSW_K.v fsw_run_AJU / fsw_run_to_AJU / the tok runs take `table_ok tfibsegs tbl`). The
   range is lib/B/YB1w.v's names: tfib_A_pj_get = 0x83894 .. tfib_E_pj_get = 0x83a54, 448 bytes. build_table steps
   pc + 4 (common/Reusable/YP02.v), so the count is in 32-bit words: 112. MEASURED on the pinned fs.asan-ubsan
   (internal path): pj_get has 112 instructions, every one 4 bytes (objdump
   word widths), so it has no compressed instruction and every instruction it executes is a table entry. Its calls leave
   the range (strcmp 0x83980, the __asan_report_* arms); the walk runs each segment up to its call, and the call step
   takes over there. rule 24: no function proved (a decode table). *)
From OSSVerify.Proofs.omx_clap_core.fuzz_state.lib.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.omx_clap_core.fuzz_state.lib.Reusable Require Import YK11 YK0h YK0i YK14 YK1a YK1e.
From OSSVerify.Proofs.omx_clap_core.fuzz_state.lib.Reusable Require Import YP02.
From OSSVerify.Proofs.omx_clap_core.fuzz_state.lib.B Require Import YB1v YB1w.
Unset Lia Cache. Unset Nia Cache.
Import ListNotations.
Open Scope Z_scope.

Definition pj_get_text_start : Z := tfib_A_pj_get.
Definition pj_get_text_count : nat := Z.to_nat ((tfib_E_pj_get - tfib_A_pj_get) / 4).
(* the range is a whole number of words, so the table covers it exactly *)
Lemma pj_get_text_exact : Z.of_nat pj_get_text_count * 4 = tfib_E_pj_get - tfib_A_pj_get.
Proof. vm_compute. reflexivity. Qed.

Definition pj_get_tbl : ctable := Eval vm_compute in (build_table tfibsegs pj_get_text_start pj_get_text_count TEmpty).
Lemma pj_get_tbl_eq : pj_get_tbl = build_table tfibsegs pj_get_text_start pj_get_text_count TEmpty.
Proof. vm_cast_no_check (eq_refl pj_get_tbl). Qed.
Lemma pj_get_tbl_ok : table_ok tfibsegs pj_get_tbl.
Proof. rewrite pj_get_tbl_eq. apply build_table_ok0. cbv. discriminate. Qed.
