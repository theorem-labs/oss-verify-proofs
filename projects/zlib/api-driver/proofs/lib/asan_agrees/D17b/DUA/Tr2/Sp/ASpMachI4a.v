From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require ZArmsModel.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface GzHeader DeflateState InflateState Deflate.
Import -(notations) ZIface GzHeader DeflateState InflateState Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require GlobRelroHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_wdsiteS A_wdsiteA A_wisiteS A_wisiteA A_kcurS A_kcurA
  A_hputLS A_hputLA A_rsiteSo A_rsiteAo A_nsiteS A_nsite A_notemsgS A_notemsgA A_nsiteSo A_nsiteo A_ksiteC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_refileIS A_refileIA A_refileIF A_refileIG A_refileS A_refileA
  A_rsiteS A_rsiteA NsitePendA ArmLawsHQA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_kcurDS A_kcurDA A_refileIH A_msgbA A4_zerrA A_refileOS A_refileOA A_refileIPS A_refileIP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require A_dbStmt A_dbA ZdParamsStmtA ZdParamsA14 ZdStmt2A ZdPrimeA5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_ighStmt A_ighA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require MsgA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Callee6a Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZApiMisc.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require ZcStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflInstWA.

From Stdlib Require ZArith.
From Stdlib Require NArith.
From Stdlib Require List.
From Stdlib Require Lia.
From Stdlib Require Bool.
From LinuxProcessSemantics.LinuxProcessSem Require BvBase.
From LinuxProcessSemantics.LinuxProcessSem Require RiscvSemantics.
From LinuxProcessSemantics.LinuxProcessSem Require MemImageType.
From LinuxProcessSemantics.LinuxProcessSem Require State.
From LinuxProcessSemantics.LinuxProcessSem Require Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AInstanceF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require SmFk6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require AsanCalleeFk6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require FrameShA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require FrameShAI.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require FrameRelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.I6AF Require Itab6aF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require IbMcF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6AF Require IfSpecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6AF Require IffspecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflCtx6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflArmT6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflA_G4Sa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflA_LenWa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Callee6iaF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflLoop6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflLoopT6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflLoopTH6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflGzHdA15.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflGzExtA5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflGzExtA4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflGzNamA5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflGzComA5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflGzHcrcA4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflG1DiA4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflG1TdA6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflG1ChA7.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflG1LnA2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflG1BdA1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflA_StA2a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflA_CpA2a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflA_LenA6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflA_LxA1a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflA_DiA4a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflA_DeA1a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflA_MtA2a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflA_LitA1a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflA_MemA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflA_TabR3a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflA_LlR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflA_ClR11a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require ZcHpA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require ZcHpmfA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ASpMachI.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require InflateInvW.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require InflateInvCall.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require HarnessFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require InfcLoop.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require InfcCall.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6U Require InflCallC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require SmOcc6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require AsanCalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_updwinF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_uwFromWinF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Ck6aProofF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Ck6aNcF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require AsanLawsAI.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ADslRanges.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require AsanCalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflInstWA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require ZcStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require ZcHkStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require ZcHkStmtIA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require ZcC2MainA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require ZcU2MainA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require ZcDEndA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require ZcIInitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require ZcInfTopA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require ZcIEndA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdInitTopZcA2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdDeflW4TopA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdDeflW4A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require GlobShzTopA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require GlobShzItabA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require GlobShzImgA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ASpMachFkI.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zc Require ZcU2StuckOk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zc Require ZcU2FactsU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zc Require ZcU2TotU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zc Require ZcU2DtOkU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zc Require ZcU2CarInitU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Zi Require A_infwMsgA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require ZcHookA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require ZcUwGDBA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require ZcInfRStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require ZcInfSStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require ZcInfWStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require ZcInfRtopFA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require ZcInfStopFA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require ZcInfWJFA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require ZcCloseI.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA GlobShzTopA ASpMachI HookCiInstA A_ksiteL GlobShzImgA GlobShzImg2A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflInstWA.

From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require ZArmsModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
From Stdlib Require ZArith.
From Stdlib Require NArith.
From Stdlib Require List.
From Stdlib Require Lia.
From Stdlib Require Bool.
From LinuxProcessSemantics.LinuxProcessSem Require BvBase.
From LinuxProcessSemantics.LinuxProcessSem Require RiscvSemantics.
From LinuxProcessSemantics.LinuxProcessSem Require MemImageType.
From LinuxProcessSemantics.LinuxProcessSem Require State.
From LinuxProcessSemantics.LinuxProcessSem Require Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Tac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Image.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require ZBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Walk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AInstanceF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ADslRanges.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AMallocTailI.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require StdioFilesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require LibRepFullA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require FrameFlagA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require FrameRelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdKillA6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiKillA2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_igdF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require SmOcc6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require AsanCalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require HnrEnvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require HnrEnvAI.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require GlobShzTopA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require RelroCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ASpMach.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ASpMachI.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_serRawA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_serNoneA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_serInfA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_serDefA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_serWinTopA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_killXS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ExitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require UnregA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A4_zerrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_stdioExitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ErrMsgsTopA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdPendingA2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require A_dbA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdGetDictA2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_pureA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_igdwA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require SmAny6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require VmRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require DslZlibDA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require LibRepANoWin13.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require MsgsTopTopA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require AsanLawsAI.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpMachI3.

From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
From Stdlib Require ZArith.
From Stdlib Require NArith.
From Stdlib Require List.
From Stdlib Require Lia.
From Stdlib Require Bool.
From LinuxProcessSemantics.LinuxProcessSem Require BvBase.
From LinuxProcessSemantics.LinuxProcessSem Require RiscvSemantics.
From LinuxProcessSemantics.LinuxProcessSem Require MemImageType.
From LinuxProcessSemantics.LinuxProcessSem Require State.
From LinuxProcessSemantics.LinuxProcessSem Require Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Tac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Image.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require ZBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Walk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require StdioFilesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ADslRanges.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ARep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AFake_arep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AHeapP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AInstance.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AInstanceM.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AInstanceF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require FrameFlagA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require FrameShA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameFreeOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require SfOcc6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require RelroLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require GlobShzTopA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ASpMachOf.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ASpMachI.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites Require AsanLawsA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require AsanLawsAI.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ASpMachI3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require VmRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require DslZlibDA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require LuNewHeadA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require LibRepFullA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_refileIA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require HookCiInstA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_hputLA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_wdsiteA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_wisiteA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_rsiteA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_notemsgA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_stageA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_nsiteo.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_nsite.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_refileA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_hputLP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_pureA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdPendingA2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require AsanCalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_nsiteS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_nsiteSo.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_wisiteS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_wdsiteS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_stageSo.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_refileIS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_notemsgS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_hputLS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_rsiteS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_refileS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZtLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiPureStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdStmt2A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CalleeI6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtMemsetA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require GlobRelroHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtMemsetArtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CalleeSnp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CalleeSnp6aP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CalleeFw6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require AsanFwrite6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_rsiteSo.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_rsiteAo.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require GlobInstA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_i2wStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_i2wA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require A_d2wStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdInitTopA2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZtRepLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZtWinPfA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_kcurS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_kcurA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_refileIG.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_refileIF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_refileIH.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_refileIP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_refileIPS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_refileOS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_refileOA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_ksiteS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_ksiteA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require GlobShzImgA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require GlobShzImg2A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require NsitePendA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ArmLawsHQA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_msgbA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A4_gbslA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_ksiteC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ZKillPendA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdKillA6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiKillA2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZtLawsPfA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdReset2A4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdSetHeaderA3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdPrimeA5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdGetDictA2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdReadPfA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdParamsA14.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdParamsStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require A_dbStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require A_dbA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_isyncStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_isyncA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_ighStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_ighA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_ibiwStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_ibiwA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_ibewStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_ibewA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_i1wStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_i1wA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_iprwStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_iprwA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_irwStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_irwPureA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_irwA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require ZdRdiPostU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd Require ZdRdiRkU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd Require ZdRdiPostTPU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require ZdRdiSdU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd Require ZdRows14U.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_igdwStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_igdwA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_ir2wA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_icL2A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiBackStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_isdA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdTuneA3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdSetDictA14.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdResetA7.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRead17A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_kcurDS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_kcurDA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_copyCS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require SmOcc6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require AsanCalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require FrameRelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdSetDictA15.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdParamsA9.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdDeflW4A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdDeflW4TopGA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdParamsAv0I.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require ZdHzPswU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflInstWA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtFrameFk6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require SmFk6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_killXS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A1_versA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_ksiteL.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_hgetS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_hgsiteA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ASpMachFkI.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_mnPenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require PenvZkI.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require F_syscalls.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Stdio_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AMallocTailI.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require BudConcA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require UnregA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require BlkConcA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require ZcStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require ZcC2MainA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require ZcU2MainA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zc Require ZcU2StuckOk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zc Require ZcU2FactsU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zc Require ZcU2TotU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zc Require ZcU2DtOkU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zc Require ZcU2CarInitU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpMachTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require A_A00 A_A01 A_A02 A_A03 A_A04 A_A05 A_A06 A_A07 A_A08 A_A09.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require A_A00_proof A_A01_proof A_A02_proof A_A03_proof A_A04_proof A_A05_proof A_A06_proof A_A07_proof A_A08_proof A_A09_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ArmBudA2 BudConcA BlkConcA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA ZArmsD ZArmsGen DslZlibD DslZlibDA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
#[local] Abbreviation GSZ := GlobShzTopA.glob_shzTopA.

Section MachI4.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  #[local] Abbreviation ZSA := (z_stepD_all (amallocD RESV) afreeD psa_so set_so_psa).
  #[local] Abbreviation ZKDA := (zkillD_def (amallocD RESV) afreeD).
  #[local] Abbreviation ZKIA := (zkillD_inf (amallocD RESV) afreeD).
  #[local] Abbreviation AI := (@ASpMachI.AI_I rc).

  Local Ltac closeS0 := solve [discJ].
  Lemma NOTE_I : A_nsiteS.note_siteA_stmt LIB LibRepA.hpA AI GSZ.
  Proof using rc RESV.
    eapply A_nsite.note_siteA.
    1: closeS0.
    1: closeS0.
    1: closeS0.
    1: closeS0.
    1: closeS0.
    1: closeS0.
    1: closeS0.
    1: closeS0.
    1: closeS0.
    1: closeS0.
    1: closeS0.
    1: closeS0.
    1: closeS0.
    1: closeS0.
    1: closeS0.
    1: closeS0.
    1: closeS0.
    1: closeS0.
  Qed.
  Lemma NSITEOP_I : forall o pv n nb, A_nsiteSo.note_siteAo_stmt
      (A_hputLS.librepPendA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA o pv n nb) LibRepA.hpA AI GSZ.
  Proof using rc RESV.
    intros. eapply A_nsiteo.note_siteAo.
    1: closeS0.
    1: closeS0.
    1: closeS0.
    1: closeS0.
    1: closeS0.
    1: closeS0.
    1: closeS0.
    1: closeS0.
    1: closeS0.
    1: closeS0.
    1: closeS0.
    1: closeS0.
    1: closeS0.
    1: closeS0.
    1: closeS0.
    1: closeS0.
    1: closeS0.
    1: closeS0.
  Qed.
  Lemma KEEPCH_I : forall HA, A_ksiteC.keep_siteC_stmt RESV
      (LibRepA.librepAH ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA HA) LibRepA.hpA AI GSZ.
  Proof using rc RESV.
    intros HA. eapply A_ksiteC.keep_siteC.
    1: closeS0.
    1: closeS0.
    1: closeS0.
    1: closeS0.
    1: closeS0.
    1: closeS0.
    1: closeS0.
    1: closeS0.
    1: closeS0.
    1: closeS0.
    1: closeS0.
    1: closeS0.
    1: closeS0.
    1: closeS0.
    1: closeS0.
    1: closeS0.
    1: closeS0.
    1: closeS0.
    1: closeS0.
    1: closeS0.
    1: closeS0.
    1: closeS0.
    1: closeS0.
    1: closeS0.
    1: closeS0.
  Qed.
  Lemma RSITEO_I : A_rsiteSo.report_siteAo_stmt LIB LibRepA.hpA AI GSZ.
  Proof using rc RESV.
    eapply A_rsiteAo.report_siteAo.
    1: closeS0.
    1: closeS0.
    1: closeS0.
    1: closeS0.
    1: closeS0.
  Qed.
  Lemma HPUT_I : A_hputLS.hput_siteLA_stmt ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA LibRepA.hpA AI GSZ
      ZKDA ZKIA.
  Proof using rc RESV.
    eapply A_hputLA.hput_siteLA.
    1: closeS0.
    1: closeS0.
    1: closeS0.
    1: closeS0.
    1: closeS0.
    1: closeS0.
    1: closeS0.
    1: closeS0.
    1: closeS0.
    1: closeS0.
  Qed.
  Local Ltac closeS1 := solve [ first [ exact NOTE_I | exact NSITEOP_I | exact KEEPCH_I | exact RSITEO_I | exact HPUT_I
                                      | discJ ] ].
  Lemma NMSG_I : A_notemsgS.note_msg_siteAo_stmt LIB LibRepA.hpA AI GSZ.
  Proof using rc RESV.
    eapply A_notemsgA.note_msg_siteAo.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
  Qed.
  Lemma WDSITE_I : A_wdsiteS.want_def_siteA_stmt RESV LIB LibRepA.hpA AI GSZ.
  Proof using rc RESV.
    eapply A_wdsiteA.want_def_siteA.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
  Qed.
  Lemma WISITE_I : A_wisiteS.want_inf_siteA_stmt RESV LIB LibRepA.hpA AI GSZ.
  Proof using rc RESV.
    eapply A_wisiteA.want_inf_siteA.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
  Qed.
  Lemma KCUR_I : A_kcurS.keep_cur_infA_stmt RESV LIB LibRepA.hpA AI GSZ.
  Proof using rc RESV.
    eapply A_kcurA.keep_cur_infA.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
  Qed.
  Lemma RFS_I : A_refileIS.refile_infSA_stmt ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA LibRepA.hpA AI GSZ.
  Proof using rc RESV.
    eapply A_refileIA.refile_infSA.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
  Qed.
  Lemma RFF_I : A_refileIS.refile_infFA_stmt ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA LibRepA.hpA AI GSZ.
  Proof using rc RESV.
    eapply A_refileIF.refile_infFA.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
  Qed.
  Lemma RFG_I : A_refileIS.refile_infGA_stmt ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA LibRepA.hpA AI GSZ.
  Proof using rc RESV.
    eapply A_refileIG.refile_infGA.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
  Qed.
  Lemma RSITE_I : A_rsiteS.report_siteA_stmt LIB LibRepA.hpA AI GSZ.
  Proof using rc RESV.
    eapply A_rsiteA.report_siteA.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
  Qed.
  Lemma RFD_I : A_refileS.refile_defA_stmt ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA LibRepA.hpA AI GSZ.
  Proof using rc RESV.
    eapply A_refileA.refile_defA.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
  Qed.
  Lemma NSITEP_I : forall o pv n nb, A_nsiteS.note_siteA_stmt
      (A_hputLS.librepPendA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA o pv n nb) LibRepA.hpA AI GSZ.
  Proof using rc RESV.
    eapply NsitePendA.nsite_pendA.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
  Qed.
  Lemma NSITEH_I : forall HA, A_nsiteS.note_siteA_stmt
      (LibRepA.librepAH ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA HA) LibRepA.hpA AI GSZ.
  Proof using rc RESV.
    eapply ArmLawsHQA.NSITE_H_I.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
    1: closeS1.
  Qed.

  Local Ltac bkI :=
    first [ solve [eapply (BudConcA.bud_keep_ndA RESV ZArmsModel.ZSD ZArmsModel.ZSI); reflexivity]
          | solve [eapply (BudConcA.bud_keep_dfA RESV ZArmsModel.ZSD ZArmsModel.ZSI); reflexivity]
          | solve [eapply (BlkConcA.blk_keep_ndA RESV ZArmsModel.ZSD ZArmsModel.ZSI); reflexivity]
          | solve [eapply (BlkConcA.blk_keep_dfA RESV ZArmsModel.ZSD ZArmsModel.ZSI); reflexivity]
          | exact (BudConcA.bud_keep_13A RESV ZArmsModel.ZSD ZArmsModel.ZSI)
          | exact (BlkConcA.blk_keep_13A RESV ZArmsModel.ZSD ZArmsModel.ZSI)
          | exact (BudConcA.bud_keep_pushA RESV ZArmsModel.ZSD ZArmsModel.ZSI)
          | exact (BlkConcA.blk_keep_pushA RESV ZArmsModel.ZSD ZArmsModel.ZSI)
          | exact (BlkConcA.blk_keep_setdictA RESV ZArmsModel.ZSD ZArmsModel.ZSI)
          | exact (BudConcA.bud_keep_paramsA RESV ZArmsModel.ZSD ZArmsModel.ZSI)
          | exact (BlkConcA.blk_keep_paramsA RESV ZArmsModel.ZSD ZArmsModel.ZSI)
          | exact (fun d s B HB DI _ BD => BudConcA.bud_keep_dfA RESV ZArmsModel.ZSD ZArmsModel.ZSI 6%N eq_refl d s B HB DI I BD) ].

  Local Ltac hdI t := lazymatch t with ?f _ => hdI f | _ => t end.
  Local Ltac hdG c := lazymatch goal with |- ?g => let h := hdI g in constr_eq_nounivs h c end.
  Local Ltac isP := lazymatch goal with |- forall _, _ => idtac end.
  Local Ltac closeI :=
    first [ reflexivity | exact (KD_I RESV) | exact (KI_I RESV) | bkI
          | (hdG (@OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_refileOS.refile_def_outA_stmt);
             solve [ eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_refileOA.refile_def_outA; discJ ])
          | exact NOTE_I | exact NSITEOP_I | exact KEEPCH_I | exact RSITEO_I | exact HPUT_I | exact NMSG_I
          | exact WDSITE_I | exact WISITE_I | exact KCUR_I
          | (hdG (@OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_refileIS.refile_infSA_stmt); exact RFS_I)
          | (hdG (@OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_refileIS.refile_infFA_stmt); exact RFF_I)
          | (hdG (@OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_refileIS.refile_infGA_stmt); exact RFG_I)
          | (hdG (@OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_rsiteS.report_siteA_stmt); exact RSITE_I)
          | (hdG (@OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_refileS.refile_defA_stmt); exact RFD_I)
          | (isP; exact NSITEP_I)
          | (isP; exact NSITEH_I)
          | solve [ eapply A_ksiteL.keep_siteA_of_C; first [ exact (ASpMachI.KEEPC_I RESV) | discJ ] ]
          | exact HookCiInstA.hook_ciA_drv
          | exact (fun (m : mem) (G : GSZ m) => G)
          | solve [ eapply GlobRelroHeapA.rtsl_heapA; discJ ]
          | solve [ let m := fresh in let P := fresh in let n := fresh in let G := fresh in let I := fresh in
                    intros m P n G I; apply (GlobShzImg2A.gs_strTopA m P n G);
                    unfold A_A00_proof.ZSTRS0 in I; cbn [In] in I; destruct I as [E|[]]; rewrite <- E;
                    vm_compute; left; reflexivity ]
          | discJ ].

  Lemma NOTEO_I : A_nsiteSo.note_siteAo_stmt LIB LibRepA.hpA AI GSZ.
  Proof using rc RESV.
    eapply A_nsiteo.note_siteAo.
    1: closeI.
    1: closeI.
    1: closeI.
    1: closeI.
    1: closeI.
    1: closeI.
    1: closeI.
    1: closeI.
    1: closeI.
    1: closeI.
    1: closeI.
    1: closeI.
    1: closeI.
    1: closeI.
    1: closeI.
    1: closeI.
    1: closeI.
    1: closeI.
  Qed.
  Lemma KCURD_I : A_kcurDS.keep_cur_defA_stmt RESV LIB LibRepA.hpA AI GSZ.
  Proof using rc RESV.
    eapply A_kcurDA.keep_cur_defA.
    1: closeI.
    1: closeI.
    1: closeI.
    1: closeI.
    1: closeI.
    1: closeI.
    1: closeI.
    1: closeI.
    1: closeI.
    1: closeI.
    1: closeI.
    1: closeI.
  Qed.
  Lemma DBOUND_I : A_dbStmt.deflateBound_stmtA.
  Proof using rc RESV.
    eapply A_dbA.deflateBound_okA.
  Qed.
  Lemma PARAMS_I : ZdParamsStmtA.deflateParams_stmtA AI.
  Proof using rc RESV.
    eapply ZdParamsA14.deflateParams_stmtA_ok.
    1: closeI.
    1: closeI.
    1: closeI.
    1: closeI.
  Qed.
  Lemma PRIME_I : ZdStmt2A.deflatePrime_stmtA.
  Proof using rc RESV.
    eapply ZdPrimeA5.deflatePrime_stmtA_ok.
    1: closeI.
    1: closeI.
    1: closeI.
  Qed.
  Lemma RFH_I : A_refileIS.refile_infHA_stmt ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA LibRepA.hpA AI GSZ.
  Proof using rc RESV.
    eapply A_refileIH.refile_infHA.
    1: closeI.
    1: closeI.
    1: closeI.
    1: closeI.
    1: closeI.
    1: closeI.
    1: closeI.
    1: closeI.
    1: closeI.
    1: closeI.
    1: closeI.
    1: closeI.
    1: closeI.
    1: closeI.
  Qed.
  Lemma ZIGH_I : A_ighStmt.inflateGetHeader_stmtA AI.
  Proof using rc RESV.
    eapply A_ighA.igh_okA.
  Qed.
  Lemma RFO_I : A_refileOS.refile_def_outA_stmt ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA LibRepA.hpA AI GSZ.
  Proof using rc RESV.
    eapply A_refileOA.refile_def_outA.
    1: closeI.
    1: closeI.
    1: closeI.
    1: closeI.
    1: closeI.
    1: closeI.
    1: closeI.
    1: closeI.
    1: closeI.
    1: closeI.
    1: closeI.
    1: closeI.
    1: closeI.
    1: closeI.
  Qed.
  Lemma RFP_I : A_refileIPS.refile_infPA_stmt ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA LibRepA.hpA AI GSZ.
  Proof using rc RESV.
    eapply A_refileIP.refile_infPA.
    1: closeI.
    1: closeI.
    1: closeI.
    1: closeI.
    1: closeI.
    1: closeI.
    1: closeI.
    1: closeI.
    1: closeI.
    1: closeI.
    1: closeI.
    1: closeI.
    1: closeI.
  Qed.

  Lemma MSGB_I : forall m msg p, mem_inv psegs m -> 10 <= msg <= 27 ->
    In p (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A.MsgA.msgA_addrs msg) ->
    0 < p /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ShadowA.shz psegs m p (zlength (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZApiMisc.zmsg msg) + 1) ->
              OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win m p (zlength (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZApiMisc.zmsg msg) + 1) ->
              OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_notemsgS.msg_strA m p (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZApiMisc.zmsg msg)).
  Proof using rc RESV. exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_msgbA.msgb_A. Qed.
  Lemma ZERRA_I : forall (m : mem) err p, mem_inv psegs m -> GSZ m -> -6 <= err <= 2 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs (fun _ => None)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.AddrA.d_z_errmsg + 8 * (2 - err)) 8 p ->
    0 < p mod 2^64 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_notemsgS.msg_strA m (p mod 2^64)
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZApiMisc.zmsg (MSG_ERR err)).
  Proof using rc RESV. exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A4_zerrA.zerr_topA. Qed.

  Local Ltac closeIc :=
    first [ (hdG (@OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_nsiteSo.note_siteAo_stmt); exact NOTEO_I)
          | (hdG (@OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_kcurDS.keep_cur_defA_stmt); exact KCURD_I)
          | (hdG (@OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.A_dbStmt.deflateBound_stmtA); exact DBOUND_I)
          | (hdG (@OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdParamsStmtA.deflateParams_stmtA); exact PARAMS_I)
          | (hdG (@OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmt2A.deflatePrime_stmtA); exact PRIME_I)
          | (hdG (@OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_refileIS.refile_infHA_stmt); exact RFH_I)
          | (hdG (@OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_ighStmt.inflateGetHeader_stmtA); exact ZIGH_I)
          | (isP; exact MSGB_I)
          | (isP; exact ZERRA_I)
          | (hdG (@OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_refileOS.refile_def_outA_stmt); exact RFO_I)
          | (hdG (@OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_refileIPS.refile_infPA_stmt); exact RFP_I)
          | closeI ].
  Local Ltac closeA := first [ solve [closeIc] | lia ].

  Lemma arm0_I : A_A00.A_A00_stmt RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI AI GSZ EKA.
  Proof using rc RESV.
    eapply A_A00_proof.A_A00_proof_lemma.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
  Qed.
  Lemma arm1_I : A_A01.A_A01_stmt RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI AI GSZ EKA.
  Proof using rc RESV.
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc.ZcCloseI.ZCL_I rc RESV) as ZCL.
    eapply A_A01_proof.A_A01_proof with (INF_IMG := GlobShzTopA.glob_shzTopA).
    1: first [ exact ZCL | closeA ].
    1: first [ exact ZCL | closeA ].
    1: first [ exact ZCL | closeA ].
    1: first [ exact ZCL | closeA ].
    1: first [ exact ZCL | closeA ].
    1: first [ exact ZCL | closeA ].
    1: first [ exact ZCL | closeA ].
    1: first [ exact ZCL | closeA ].
    1: first [ exact ZCL | closeA ].
    1: first [ exact ZCL | closeA ].
    1: first [ exact ZCL | closeA ].
    1: first [ exact ZCL | closeA ].
    1: first [ exact ZCL | closeA ].
    1: first [ exact ZCL | closeA ].
  Qed.
  Lemma arm2_I : A_A02.A_A02_stmt RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI AI GSZ EKA.
  Proof using rc RESV.
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc.ZcCloseI.ZCL_I rc RESV) as ZCL.
    eapply A_A02_proof.A_A02_proof with (INF_IMG := GlobShzTopA.glob_shzTopA).
    1: first [ exact ZCL | closeA ].
    1: first [ exact ZCL | closeA ].
    1: first [ exact ZCL | closeA ].
    1: first [ exact ZCL | closeA ].
    1: first [ exact ZCL | closeA ].
    1: first [ exact ZCL | closeA ].
    1: first [ exact ZCL | closeA ].
    1: first [ exact ZCL | closeA ].
    1: first [ exact ZCL | closeA ].
    1: first [ exact ZCL | closeA ].
    1: first [ exact ZCL | closeA ].
    1: first [ exact ZCL | closeA ].
    1: first [ exact ZCL | closeA ].
  Qed.
  Lemma arm3_I : A_A03.A_A03_stmt RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI AI GSZ EKA.
  Proof using rc RESV.
    eapply A_A03_proof.A_A03_proof.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
  Qed.
  Lemma arm4_I : A_A04.A_A04_stmt RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI AI GSZ EKA.
  Proof using rc RESV.
    eapply A_A04_proof.A_A04_proof.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
  Qed.
  Lemma arm5_I : A_A05.A_A05_stmt RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI AI GSZ EKA.
  Proof using rc RESV.
    eapply A_A05_proof.A_A05_proof.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
  Qed.
  Lemma arm6_I : A_A06.A_A06_stmt RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI AI GSZ EKA.
  Proof using rc RESV.
    eapply A_A06_proof.A_A06_proof.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
  Qed.
  Lemma arm7_I : A_A07.A_A07_stmt RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI AI GSZ EKA.
  Proof using rc RESV.
    eapply A_A07_proof.A_A07_proof.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
  Qed.
  Lemma arm8_I : A_A08.A_A08_stmt RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI AI GSZ EKA.
  Proof using rc RESV.
    eapply A_A08_proof.A_A08_proof.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
  Qed.
  Lemma arm9_I : A_A09.A_A09_stmt RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI AI GSZ EKA.
  Proof using rc RESV.
    eapply A_A09_proof.A_A09_proof.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
  Qed.
End MachI4.
