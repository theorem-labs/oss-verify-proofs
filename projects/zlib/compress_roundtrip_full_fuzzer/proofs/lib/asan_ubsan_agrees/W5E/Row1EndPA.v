(** * W5E.Row1EndPA — the B twin of unit-d's                the combined round-trip row on FUZZ alone (       ,
                ;           s2,        (a)).  NEW.  No Module alias.
    W5E/Row1EndA.row1_end with its PLAIN premise discharged by the SHARED source proof ZL2W/RtPlainRow.plain_row_source
    (the same text, at the same md5, as the ASan row and the UBSan row        read). PLAIN is stated with
    RtPlainTopB.Tdef, plain_row_source with RtPlainTop.Tdef: the two are convertible (      tdef1), so it is an exact. *)

From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.FO Require Import FOCore RzCfg.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_state.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.A5EndA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.Row1EndA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainRow.

(** the source side, PROVED (shared): W5E/Row1EndA's PLAIN premise *)
Theorem plain_row_source_proved : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.Row1EndA.plain_row_source_stmt.
Proof. exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtPlainRow.plain_row_source. Qed.

Section Row1P.
Variable addr : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr -> Z.
Hypothesis FUZZ : forall (CE : Ceiling) (AR : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.AsanRes)
  (LAY : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_state.layoutA),
  @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.A5EndA.fuzz_slot CE AR LAY addr
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.cstkA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.hstkA
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.fcstkA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.fsstkA.

(** THE COMBINED ROUND-TRIP ROW at alloc_forced_cfg, on FUZZ alone *)
Theorem row1_end_p : strong_universal_error_free_T_scfg_budgets alloc_forced_cfg
  SanitizerBudgets.lim_source SanitizerBudgets.lim_target OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.Row1EndA.src_img
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.Row1EndA.tgt_img.
Proof using addr FUZZ. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.Row1EndA.row1_end addr FUZZ plain_row_source_proved). Qed.
End Row1P.
