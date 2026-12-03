(** * ZL2W.RtURowInst (unit-d,           ;           s4: the 1.3.1 UBSan round-trip row, text U3).  NEW.
    [ubsan_rt_row_of_instance]: THE ROW (ZL2W/RtURow.ubsan_rt_row) with its two Section hypotheses discharged:
    - ZTOPU by RtTopUProof.ztopu_of_instance;
    - PPICK (G2 at U) by pc-inflate's ZL2W/RtUSinvRt.u_ppick_rt.
    So the row rests on the SAME m3u instance premise as        's graded halts row
    (ZL2W/RtRowUOfInst.halts_ubsan_row_of_instance, word for word), and on nothing else. *)

From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType State Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P Require Import Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtTopUStmt RtStkInstU RtCuSpec RtTopUProof RtUSinvRt RtURow RtHalts14U.

Theorem ubsan_rt_row_of_instance :
  (forall (CE : Ceiling) (RN : RunRnd),
     @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtTopUStmt.m3u_inst_stmt CE RN
       OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtCuSpec.cu_spec
       OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtCuSpec.u2win_spec
       OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtStkInstU.cstk_instU
       OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtStkInstU.hstk_instU
       OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtStkInstU.fcstk_instU) ->
  strong_universal_error_free_T_scfg_budgets alloc_forced_cfg
    Equivalence.ShippedBudgets.lim_source Equivalence.ShippedBudgets.lim_target
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtURow.src_img OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtURow.tgt_img_u.
Proof.
  intros M3.
  apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtURow.ubsan_rt_row.
  - (*          RtWireU's premise over RtMainUStmt.rmain_stmtU, by conversion (as RtHalts14U.ztopuI) *)
    intros CE RN fuel. pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtTopUProof.ztopu_of_instance M3 CE RN fuel) as H. exact H.
  - exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtUSinvRt.u_ppick_rt.
Qed.

(**         (lps 7706): THE ROW with no premise, at RtHalts14U's m3 instance (the halts row's own) *)
Theorem ubsan_rt_row14 :
  strong_universal_error_free_T_scfg_budgets alloc_forced_cfg
    Equivalence.ShippedBudgets.lim_source Equivalence.ShippedBudgets.lim_target
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtURow.src_img OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtURow.tgt_img_u.
Proof. exact (ubsan_rt_row_of_instance OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtHalts14U.m3_instU). Qed.
