(** * W5D.Row1EndPA (unit-d,           ;           s1: row 1 on FUZZ alone). NEW.
    W5D/Row1EndA.row1_end (      's step 3) with its PLAIN premise discharged by step 1's proof,
    ZL2W/RtPlainRow.plain_row_source (unit-d's G1 ZL2W/RtPlainG1 + wiring,       's G2 ZL2W/RtPlainSinvRt), so that
    graded row 1 (render-98kb-rw Proof.v l.203-210, at alloc_forced_cfg = Proof.v's SpuriousCfgM.cfg by conversion)
    rests on FUZZ alone. A new file: Row1EndA and A5EndA do not move. *)

From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.FO Require Import FOCore RzCfg.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_state.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.A5EndA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtStkA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.Row1EndA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainRow.
(* kitfix4 alias stage: Module A5E := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.A5EndA expanded *)
(* kitfix4 alias stage: Module RSK := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtStkA expanded *)
(* kitfix4 alias stage: Module RMS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec expanded *)
(* kitfix4 alias stage: Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA expanded *)
(* kitfix4 alias stage: Module RTS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_state expanded *)
(* kitfix4 alias stage: Module R1E := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.Row1EndA expanded *)
(* kitfix4 alias stage: Module RPR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainRow expanded *)

(** step 1, PROVED: Row1EndA's PLAIN premise *)
Theorem plain_row_source_proved : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.Row1EndA.plain_row_source_stmt.
Proof. exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtPlainRow.plain_row_source. Qed.

Section Row1P.
Variable addr : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr -> Z.
Hypothesis FUZZ : forall (CE : Ceiling) (AR : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.AsanRes) (LAY : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_state.layoutA),
  @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.A5EndA.fuzz_slot CE AR LAY addr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtStkA.cstkA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtStkA.hstkA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtStkA.fcstkA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtStkA.fsstkA.

(** ROW 1 at alloc_forced_cfg, on FUZZ alone *)
Theorem row1_end_p : strong_universal_error_free_T_scfg_budgets alloc_forced_cfg
  SanitizerBudgets.lim_source SanitizerBudgets.lim_target OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.Row1EndA.src_img OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.Row1EndA.tgt_img.
Proof using addr FUZZ. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.Row1EndA.row1_end addr FUZZ plain_row_source_proved). Qed.
End Row1P.
