(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5U.U.Zc_zrdR - unit-d's W5 M2-callees (a) additions to plain W5P/P/Zc_zrd (level -1 = Z_DEFAULT_COMPRESSION
    read as 6), verbatim, over live W5U/U/Zc_zrd.                                    (erratum
    ubsan-compress-erratum-1741).  NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Prelim ubsan_halts.Spec.ZApi
  ubsan_halts.Spec.ZInst ubsan_halts.Spec.ZApiC ubsan_halts.Spec.ZHarnessC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Malloc.MallocBlocks
  ubsan_halts.Malloc.Malloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_zrd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zg_defl_path2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zg_defl_pathi2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zg_zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Deflate ubsan_halts.Z.DeflateSafe ubsan_halts.Z.RefDeflateRel
  ubsan_halts.Z.RefDeflSafeI1 ubsan_halts.Z.RefDeflSafeI2 ubsan_halts.Z.RefDeflSafeI4 ubsan_halts.Z.BoundFw
  ubsan_halts.Z.BoundCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateTaintRel
  ubsan_halts.Z.ZApiInst ubsan_halts.Z.ZTaint ubsan_halts.Z.HarnessSmall ubsan_halts.Z.HarnessCompress
  ubsan_halts.Z.ZApiInstC ubsan_halts.Z.ZTaintC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateState
  ubsan_halts.Z.Inflate ubsan_halts.Z.RefZApi ubsan_halts.Z.RefInflateRel ubsan_halts.Z.RefInflateSafeD
  ubsan_halts.Z.RefInflateSafeS2 ubsan_halts.Z.RefInflateEqS ubsan_halts.Z.RefInflateEqB ubsan_halts.Z.RefInflateEqU
  ubsan_halts.Z.InflateCall ubsan_halts.Z.ZTaintI ubsan_halts.Z.InflateCallsC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Export ubsan_halts.W5U.Z.ZLoopFactsC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zc_zrd.
Local Notation usegs := RtImageU.rtu_psegs.
Import ListNotations.
Open Scope Z_scope.

Section WithCeiling0. Context {CE__ : Ceiling}.

Lemma deflateInit2_m_dflt : forall (St : Type) h z mt wb ml st,
  @deflateInit2_m St h z (-1) mt wb ml st = @deflateInit2_m St h z 6 mt wb ml st.
Proof. intros. reflexivity. Qed.

Lemma zdc_init_dflt : zdc_init (-1) = zdc_init 6.
Proof. unfold zdc_init, dsC, dzC, dinitC, dinitC_run. rewrite deflateInit2_m_dflt. reflexivity. Qed.

Definition dflt_lv (lv : Z) : Z := if Z.eqb lv (-1) then 6 else lv.

Lemma dflt_lv_range : forall lv, -1 <= lv <= 9 -> 0 <= dflt_lv lv <= 9.
Proof. intros lv H. unfold dflt_lv. destruct (Z.eqb_spec lv (-1)); lia. Qed.

Lemma zdc_init_dflt_lv : forall lv, zdc_init lv = zdc_init (dflt_lv lv).
Proof. intros lv. unfold dflt_lv. destruct (Z.eqb_spec lv (-1)) as [->|_]; [exact zdc_init_dflt| reflexivity]. Qed.

End WithCeiling0.
