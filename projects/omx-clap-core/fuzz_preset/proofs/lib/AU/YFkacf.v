(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10-31: from proofs/plugin-hostd/fuzz_reply/lib/B/YFkacf.v (file sha256 33110e3c410f) onto omx-clap-core/fuzz_preset's ASan+UBSan image B' (fuzz_preset.asan-ubsan, pin d663f82d7f48, twin c90d4fa54d43); module paths changed; reply's image-instance names mapped to preset's B' instance (AGif2reply / AImg_reply -> AGif2cgif / AImg_cgif) and its row names to preset's (Reply* -> Preset*, *reply -> *preset); its 5 image numerals moved by symbol from fuzz_reply.asan-ubsan (pin 10ffb5f9202a) to B' (port_addr_check 3d2eee813cce predictions; object addresses written in decimal by the same symbol map), and 0 addresses named in comments; comment references to people and refs dropped; no other numeral changed. *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-10: from proofs/cgif/cgif_file_fuzzer/lib/YFkacf.v (cf refill round 3; file sha256 99335ab14aca) onto plugin-hostd/fuzz_reply's asan image (unstripped fuzz_reply.asan, sha256 d751b179ea49; pin 42c58610e125); module paths changed; its 5 image addresses moved by function pairs the comparison kit cmpkit 86da41d3ef68 calls the same code (strictcmp3 65688e94214a, by funcpair_reply 6963bc4a94fc on the cgif twin ce511d541cda; 5 port_addr_check e55e1b52a8a0 MAPS predictions, each code one re-derived by the pair, each data one a pc-relative target of both paired functions; 0 code pcs the tool read as sizes, by the pair); no other numeral changed. *)
(* Modified by Theorem Labs, 2026-11: internal commit ids in comments replaced by public commits or removed. *)
(* Theorem Labs, 2026-10-30 (a Theorem Labs lane, lane W, cf refill re-base, B3 half; base): YFkacf, the cf twin of YFka.v (this tree's copy, = c5).
   A hand port of YFka.v (its mechanical part scripted outside the tree): imports YFkpcf / YFhmcf / YFhncf and the B3 cf twins; RI+68 is the junk
   atom rJEX = 55 of YFkpcf with value jex (0 <= jex < 2 ^ 8), so the B3 atoms are 56..69; the text is otherwise YFka.v verbatim.
   EVENT-FREE: no st_nev, EV_A, EV_MAX, EV_BIG, mtr_ok, aregime, refill_reg, qloosem or non-cf abudget.
   rule 24: no function proved (kind: re-base of the proved refill walk onto the cf instance). *)
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require Import YK11 YK0h YK0i YK14 YK1b YK1a YK15 YK18 YK0s YO0d.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require Import YP0m YP0e YP09 YP02 YP0l YP0k YP06 YP03 YP04 YP0g YP01 YP0i YP0j.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require Import YN3v YI04 YK04 YA0i YA0n YA0o YA0p YA0q.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require Import YG00 YG0f YG0d.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require Import YB1v YB1q YF0m YF0x YFl0.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require Import YFhy YFhz. From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.AU Require Import YFkpcf YFk6cf YFk8cf YFhmcf.
Import ListNotations. Open Scope Z_scope.
Definition REG0U3 : smem := replAt 35 headc0 REG0R3.
Definition SS0U3 : sstate := mkSS 0x37494 REGS0R REG0U3 None FR3.
Lemma REG0U3_len : length REG0U3 = 41%nat. Proof. reflexivity. Qed.
Lemma REG0R3_35 : nth_error REG0R3 35 = Some (YP09.mkRegion (Some rP) 0 16 0 16
[YP09.mkChunk 0 (CVal 4 (SLit 0)); YP09.mkChunk 4 (CVal 4 (SOff rMAX 0)); YP09.mkChunk 8 (CVal 8 (SOff rCSZ 0))]).
Proof. vm_compute. reflexivity. Qed.
Definition R3_U1 : sstate := Eval vm_compute in runto 0x374f0 SS0U3.
Lemma R3_U1_35 : nth_error (ss_mem R3_U1) 35 = Some headc0. Proof. vm_compute. reflexivity. Qed.
Definition R3_U2 : sstate := Eval vm_compute in mkSS (ss_pc R3_U1) (ss_regs R3_U1) (replAt 35 headcnt (ss_mem R3_U1) ++ TBLS0) (ss_resv R3_U1) (ss_facts R3_U1).
Lemma R3_U2_eq : R3_U2 = mkSS (ss_pc R3_U1) (ss_regs R3_U1) (replAt 35 headcnt (ss_mem R3_U1) ++ TBLS0) (ss_resv R3_U1) (ss_facts R3_U1).
Proof. vm_compute. reflexivity. Qed.
Definition R3_U3 : sstate := Eval vm_compute in runto 0x3758c R3_U2.
Lemma R3_U3_split : ss_mem R3_U3 = firstn 41 (ss_mem R3_U3) ++ TBLSF. Proof. vm_compute. reflexivity. Qed.
Lemma R3_U3_35 : nth_error (firstn 41 (ss_mem R3_U3)) 35 = Some headcnt. Proof. vm_compute. reflexivity. Qed.
Lemma R3_U3_ext : map ext3 (dropAt 35 (firstn 41 (ss_mem R3_U3))) = map ext3 (dropAt 35 REG0R3). Proof. vm_compute. reflexivity. Qed.
Definition R3_U4 : sstate := Eval vm_compute in mkSS (ss_pc R3_U3) (ss_regs R3_U3) (replAt 35 headcJ (firstn 41 (ss_mem R3_U3))) (ss_resv R3_U3) (ss_facts R3_U3).
Lemma R3_U4_eq : R3_U4 = mkSS (ss_pc R3_U3) (ss_regs R3_U3) (replAt 35 headcJ (firstn 41 (ss_mem R3_U3))) (ss_resv R3_U3) (ss_facts R3_U3).
Proof. vm_compute. reflexivity. Qed.
Lemma R3_U4_mem : ss_mem R3_U4 = insAt 35 headcJ (dropAt 35 (firstn 41 (ss_mem R3_U3))). Proof. vm_compute. reflexivity. Qed.
Definition R3_U5 : sstate := Eval vm_compute in runto 0x374b4 R3_U4.
Lemma R3_UJ : noconds (forget R3_U5 hJ0 CLOB_INIT) = R3_J. Proof. vm_compute. reflexivity. Qed.
Lemma R3_U1_ext : map ext3 (dropAt 35 (ss_mem R3_U1)) = map ext3 (dropAt 35 REG0R3). Proof. vm_compute. reflexivity. Qed.
Lemma R3_U1_len : length (ss_mem R3_U1) = 41%nat. Proof. vm_compute. reflexivity. Qed.
Lemma R3_U2_mem : ss_mem R3_U2 = replAt 35 headcnt (ss_mem R3_U1) ++ TBLS0. Proof. vm_compute. reflexivity. Qed.
Lemma R3_U3_35' : nth_error (ss_mem R3_U3) 35 = Some headcnt. Proof. vm_compute. reflexivity. Qed.
Lemma R3_U3_len : length (firstn 41 (ss_mem R3_U3)) = 41%nat. Proof. vm_compute. reflexivity. Qed.
Lemma R3_U5_eq : runto 0x374b4 (mkSS (ss_pc R3_U3) (ss_regs R3_U3) (insAt 35 headcJ (dropAt 35 (firstn 41 (ss_mem R3_U3)))) (ss_resv R3_U3) (ss_facts R3_U3)) = R3_U5.
Proof. vm_compute. reflexivity. Qed.
Lemma R3_J_0 : exists cs, nth_error (ss_mem R3_J) 0 = Some (YP09.mkRegion (Some 2%nat) (- 1024) 0 (- 1024) 0 cs). Proof. eexists. vm_compute. reflexivity. Qed.
Lemma R3_J_35 : nth_error (ss_mem R3_J) 35 = Some (YP09.mkRegion (Some rP) 0 16 0 16
[YP09.mkChunk 0 (CVal 4 (SLit 0)); YP09.mkChunk 4 (CVal 4 (SOff rMAX 0)); YP09.mkChunk 8 (CVal 8 (SOff rCSZ 0))]).
Proof. vm_compute. reflexivity. Qed.
