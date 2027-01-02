(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ITree Nodes.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad Stdio Prog.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.MallocU Require Import RMalloc_iface RMalloc_ifaceP RCalloc_iface RF_malloc_spec RF_free_spec.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.U Require Import Stdio_iface Printf_stdio_iface Printf_closed Zlib_iface Drv_kit Z_cbound
  Zc_iface Zc_compress2 Zc_uncompress2 Zc_uncompress Zc_fuzz.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_Zh_closed () := "I99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1U:Zlib_iface5zreps00C99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1U8Zc_iface8zlib_okCC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit7MallocU=RCalloc_iface<rcalloc_stmtC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1U<Zc_compress2?compress2_proofC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit7MallocU>RMalloc_ifacePARHEAP_frame_proofC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit7MallocU>RMalloc_ifacePGRHEAP_block_range_proofC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit7MallocU>RMalloc_ifacePHRHEAP_blocks_nodup_proofC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit7MallocU>RMalloc_ifacePKRHEAP_blocks_disjoint_proofC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1U8Zc_iface?rcompress2_stmtC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1U>Zc_uncompress2Auncompress2_proofC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1U8Zc_ifaceAruncompress2_stmtC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1U=Zc_uncompress@uncompress_proofC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1U8Zc_iface@runcompress_stmtC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1U7Zc_fuzz7fz_mainC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1U8Z_cboundCcompressBound_proofC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit7MallocU>RF_malloc_spec<rmalloc_specC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit7MallocU<RF_free_spec@rfree_spec_proof".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
(* the proof's own hypotheses (R, ZOK, CALLOC, C2, U2, UNC) by [eassumption], the closed library facts by name *)
Local Ltac zh_premise :=
  first [ eassumption | exact compressBound_proof | exact rmalloc_spec | exact rfree_spec_proof | exact RHEAP_frame_proof
        | exact RHEAP_block_range_proof | exact RHEAP_blocks_nodup_proof | exact RHEAP_blocks_disjoint_proof
        | (match goal with |- ?G => idtac "DBG-GOAL:" G end; fail) ].

Theorem rfuzz_one_of_zlib : forall R : zreps, zlib_okC R -> rcalloc_stmt -> rfuzz_oneC_stmt.
Proof.
  ltac2:(KReplay.run1 (kr_t_Zh_closed ()) [] "p%1p'2g0000g001Fp,4CE__p,4RN__f0O3g002[p,4CE__p,4RN__O2g004?p,4CE__p,4RN__f2f1g005_p,4CE__p,4RN__O2S10g007Ip,4CE__p,4RN__O2S11g0099p,4CE__p,4RN__O2S12g00:jp,4CE__p,4RN__O2S13O8g00<^p,4CE__p,4RN__O2g00>:p,4CE__p,4RN__f3f2Q10Q11Q12Q13O8g00?^p,4CE__p,4RN__O2g00A<p,4CE__p,4RN__f0Q10Q11O5g00B^p,4CE__p,4RN__O2g00D;p,4CE__p,4RN__g00ENf3g00Fnp,4CE__p,4RN__O2g00HSp,4CE__p,4RN__O2f2f0Q10Q11Q12Q13O<i203UNCpB2120i212U2pB2121i222C2pB2122i236CALLOCpB0123i243ZOKpB0124i251RpB0125o").
Qed.
End WithCeiling0.
