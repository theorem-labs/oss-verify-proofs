From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
From OSSVerify.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer Require Statements.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition Require Import ZERO12VTop ZERO12VVerdictAssembly.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import ZERO12VNetStart.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Zero12vData Require
  BpcsFirstVerdict
  BpcsLaterVerdict
  BpcsTailFirstVerdict
  BpcsTailLaterVerdict
  CatalogueData
  DimsFirstVerdict
  DimsLaterVerdict
  DimsTailFirstVerdict
  DimsTailLaterVerdict
  EmptyFirst
  EmptyLater
  HL0Verdict
  HL1Verdict
  HL2Verdict
  HT0Verdict
  HT1Verdict
  HT2Verdict
  PositiveFirstVerdict
  PositiveLaterVerdict
  ShortBodyVerdict
  SmallFirstVerdict
  SmallLaterVerdict
  TailFirstVerdict
  TailLaterVerdict
  ZB00Verdict
  ZB01Verdict
  ZB02Verdict
  ZB10Verdict
  ZB11Verdict
  ZB12Verdict
  ZB20Verdict
  ZB21Verdict
  ZB22Verdict
  ZB30Verdict
  ZB31Verdict
  ZB32Verdict
  ZF0Verdict
  ZF1Verdict
  ZF2Verdict
  ZF3Verdict
  ZL0Verdict
  ZL1Verdict
  ZL2Verdict
  ZL3Verdict.

Theorem zero12v_top : Statements.plain_halts /\
  (forall image : NativeRunImage, @zero12v_contract_exact_on image RIa BdA (fun _ => True)).
Proof.
  exact (zero12v_top_of_verdicts CatalogueData.catalogue_data
    PositiveFirstVerdict.checked_entry
    PositiveLaterVerdict.checked_entry
    HL0Verdict.checked_body
    HL1Verdict.checked_body
    HL2Verdict.checked_body
    SmallFirstVerdict.checked_small_first
    SmallLaterVerdict.checked_small_later
    ShortBodyVerdict.checked_body
    EmptyFirst.empty_first_verdict
    EmptyLater.empty_later_verdict
    DimsFirstVerdict.checked_entry
    DimsLaterVerdict.checked_entry
    DimsTailFirstVerdict.checked_entry
    DimsTailLaterVerdict.checked_entry
    BpcsFirstVerdict.checked_entry
    BpcsLaterVerdict.checked_entry
    BpcsTailFirstVerdict.checked_entry
    BpcsTailLaterVerdict.checked_entry
    TailFirstVerdict.checked_entry
    TailLaterVerdict.checked_entry
    HT0Verdict.checked_body
    HT1Verdict.checked_body
    HT2Verdict.checked_body
    ZF0Verdict.checked_entry
    ZF1Verdict.checked_entry
    ZF2Verdict.checked_entry
    ZF3Verdict.checked_entry
    ZL0Verdict.checked_entry
    ZL1Verdict.checked_entry
    ZL2Verdict.checked_entry
    ZL3Verdict.checked_entry
    ZB00Verdict.checked_body
    ZB01Verdict.checked_body
    ZB02Verdict.checked_body
    ZB10Verdict.checked_body
    ZB11Verdict.checked_body
    ZB12Verdict.checked_body
    ZB20Verdict.checked_body
    ZB21Verdict.checked_body
    ZB22Verdict.checked_body
    ZB30Verdict.checked_body
    ZB31Verdict.checked_body
    ZB32Verdict.checked_body).
Qed.
Print Assumptions zero12v_top.
