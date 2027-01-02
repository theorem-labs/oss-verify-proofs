From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition Require Import ZERO12VVerdictDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.Z12Data Require
  Z12DEmFirst
  Z12DEmLater.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Zero12vData Require
  BpcsFirstData
  BpcsLaterData
  BpcsTailFirstData
  BpcsTailLaterData
  DimsFirstData
  DimsLaterData
  DimsTailFirstData
  DimsTailLaterData
  HL0Data
  HL0Nest
  HL1Data
  HL1Nest
  HL2Data
  HL2Nest
  HT0Data
  HT0Nest
  HT1Data
  HT1Nest
  HT2Data
  HT2Nest
  PositiveFirstData
  PositiveLaterData
  ShortBodyData
  SmallFirstData
  SmallLaterData
  TailFirstData
  TailLaterData
  ZB00Data
  ZB01Data
  ZB02Data
  ZB10Data
  ZB11Data
  ZB12Data
  ZB20Data
  ZB21Data
  ZB22Data
  ZB30Data
  ZB31Data
  ZB32Data
  ZF0Data
  ZF1Data
  ZF2Data
  ZF3Data
  ZL0Data
  ZL1Data
  ZL2Data
  ZL3Data.

Definition catalogue_data : Z12Data := {|
  POS_FIRST := PositiveFirstData.Z12PH_first;
  POS_LATER := PositiveLaterData.Z12PH_later;
  POS_P0 := HL0Data.CK_P;
  POS_P1 := HL1Data.CK_P;
  POS_P2 := HL2Data.CK_P;
  POS_G0 := HL0Data.CK_G;
  POS_G1 := HL1Data.CK_G;
  POS_G2 := HL2Data.CK_G;
  HL0_NEST := HL0Nest.CK_NEST;
  HL1_NEST := HL1Nest.CK_NEST;
  HL2_NEST := HL2Nest.CK_NEST;
  SM_FIRST := SmallFirstData.SM_FIRST;
  SM_LATER := SmallLaterData.SM_LATER;
  SM_BODY := ShortBodyData.SM_BODY;
  SM_Q := SmallFirstData.SM_Q;
  SM_GQ := SmallFirstData.SM_GQ;
  EM_FIRST := Z12DEmFirst.EM_FIRST;
  EM_LATER := Z12DEmLater.EM_LATER;
  DIMS_FIRST := DimsFirstData.COpenDims_first;
  DIMS_LATER := DimsLaterData.COpenDims_later;
  DIMST_FIRST := DimsTailFirstData.COpenDims_tail_first;
  DIMST_LATER := DimsTailLaterData.COpenDims_tail_later;
  BPCS_FIRST := BpcsFirstData.COpenBpcs_first;
  BPCS_LATER := BpcsLaterData.COpenBpcs_later;
  BPCST_FIRST := BpcsTailFirstData.COpenBpcs_tail_first;
  BPCST_LATER := BpcsTailLaterData.COpenBpcs_tail_later;
  TAIL_FIRST := TailFirstData.Z12PTH_first;
  TAIL_LATER := TailLaterData.Z12PTH_later;
  TAIL_P0 := HT0Data.CK_P;
  TAIL_P1 := HT1Data.CK_P;
  TAIL_P2 := HT2Data.CK_P;
  TAIL_G0 := HT0Data.CK_G;
  TAIL_G1 := HT1Data.CK_G;
  TAIL_G2 := HT2Data.CK_G;
  HT0_NEST := HT0Nest.CK_NEST;
  HT1_NEST := HT1Nest.CK_NEST;
  HT2_NEST := HT2Nest.CK_NEST;
  ZF0 := ZF0Data.ZF0;
  ZF1 := ZF1Data.ZF1;
  ZF2 := ZF2Data.ZF2;
  ZF3 := ZF3Data.ZF3;
  ZL0 := ZL0Data.ZL0;
  ZL1 := ZL1Data.ZL1;
  ZL2 := ZL2Data.ZL2;
  ZL3 := ZL3Data.ZL3;
  ZP00 := ZF0Data.ZP00;
  ZP01 := ZF0Data.ZP01;
  ZP02 := ZF0Data.ZP02;
  ZP10 := ZF1Data.ZP10;
  ZP11 := ZF1Data.ZP11;
  ZP12 := ZF1Data.ZP12;
  ZP20 := ZF2Data.ZP20;
  ZP21 := ZF2Data.ZP21;
  ZP22 := ZF2Data.ZP22;
  ZP30 := ZF3Data.ZP30;
  ZP31 := ZF3Data.ZP31;
  ZP32 := ZF3Data.ZP32;
  ZG00 := ZF0Data.ZG00;
  ZG01 := ZF0Data.ZG01;
  ZG02 := ZF0Data.ZG02;
  ZG10 := ZF1Data.ZG10;
  ZG11 := ZF1Data.ZG11;
  ZG12 := ZF1Data.ZG12;
  ZG20 := ZF2Data.ZG20;
  ZG21 := ZF2Data.ZG21;
  ZG22 := ZF2Data.ZG22;
  ZG30 := ZF3Data.ZG30;
  ZG31 := ZF3Data.ZG31;
  ZG32 := ZF3Data.ZG32;
  ZB00 := ZB00Data.CZeroedInlineBody;
  ZB01 := ZB01Data.CZeroedInlineBody;
  ZB02 := ZB02Data.CZeroedInlineBody;
  ZB10 := ZB10Data.CZeroedInlineBody;
  ZB11 := ZB11Data.CZeroedInlineBody;
  ZB12 := ZB12Data.CZeroedInlineBody;
  ZB20 := ZB20Data.CZeroedInlineBody;
  ZB21 := ZB21Data.CZeroedInlineBody;
  ZB22 := ZB22Data.CZeroedInlineBody;
  ZB30 := ZB30Data.CZeroedInlineBody;
  ZB31 := ZB31Data.CZeroedInlineBody;
  ZB32 := ZB32Data.CZeroedInlineBody
|}.
