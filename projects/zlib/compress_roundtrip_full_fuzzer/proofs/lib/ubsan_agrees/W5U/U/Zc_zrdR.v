(** * W5U.U.Zc_zrdR - unit-d's W5 M2-callees (a) additions to plain W5P/P/Zc_zrd (level -1 = Z_DEFAULT_COMPRESSION
    read as 6), verbatim, over live W5U/U/Zc_zrd.                                    (erratum
    ubsan-compress-erratum-1741).  NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec Require Prelim ZApi ZInst ZApiC ZHarnessC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P Require Import Rnd Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_zrd.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zg_defl_path2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zg_defl_pathi2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zg_zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface DeflateState Deflate DeflateSafe RefDeflateRel RefDeflSafeI1 RefDeflSafeI2 RefDeflSafeI4 BoundFw BoundCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import DeflateTaintRel ZApiInst ZTaint HarnessSmall HarnessCompress ZApiInstC ZTaintC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import InflateState Inflate RefZApi RefInflateRel RefInflateSafeD RefInflateSafeS2 RefInflateEqS RefInflateEqB RefInflateEqU InflateCall ZTaintI InflateCallsC.
Require Export OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.Z.ZLoopFactsC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zc_zrd.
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
