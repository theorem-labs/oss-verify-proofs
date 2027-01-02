(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (valid_entry's new fifth conjunct, the launch check, is destructed, and halts_src2 is proved over the run's segment list, run_segments, with the vDSO pair, through RomStable.run_init). *)
(* Modified by KAI-YUE, 2026-12: made from projects/cgif/cgif_rgb_fuzzer/proofs/lib/YZ03.v at commit theorem-labs/oss-verify-proofs@a8cc535bbc1c: halts_src2 restated for libtasn1's plain build as halts_plain_may_fail, over B.TopP's realizes fact in place of YZ02's; module paths changed; the run_init side condition is proved by reflexivity alone; the comment in the proof is left out. *)
From Stdlib Require Import NArith ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From OSSVerify.libtasn1.asn1_get_length_der_fuzzer.images Require Import Plain.
From OSSVerify.Proofs.libtasn1.asn1_get_length_der_fuzzer.lib.C Require Import YK15 YN05 YN0b YH04 YP07 RomStable.
From OSSVerify.Proofs.libtasn1.asn1_get_length_der_fuzzer.lib.B Require Import HaltsSafe HaltsSpec TopP.
Unset Lia Cache. Unset Nia Cache.
#[local] Existing Instance YK11.fx0.

Theorem halts_plain_may_fail :
  halts_allowed_T_scfg may_fail_cfg AnyExit.codes
    (mkImage Plain.M.loaded_segments Plain.M.init_pc Plain.M.phdrs).
Proof.
  intros [sp brk mb rnd] inp Hen Hinp.
  pose proof (valid_input_va_size _ Hinp) as Hsv48.
  rewrite (valid_entry_sv48 _ _ _ Hsv48) in Hen.
  destruct Hen as [Hsp [Hbrk [Hmb [Hfit Hlau]]]].
  unfold must_exit_in_scfg. cbv zeta.
  apply (halts_of_realizes (run_segments src2segs inp sp mb) byte_codes _ _ sp brk mb rnd source_alloc_limit inp (SPEC inp)).
  - apply run_init; [reflexivity |].
    apply tasn1_plain_realizes; try assumption. apply SRC_LIM_MIN_le_source.
  - apply SPEC_tsafe.
Qed.
