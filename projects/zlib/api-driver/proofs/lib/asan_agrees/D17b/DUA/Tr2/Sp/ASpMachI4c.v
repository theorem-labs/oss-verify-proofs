From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Crc Require Asan.
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Adler Require Asan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require ZArmsModel.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface GzHeader DeflateState InflateState Deflate InflateCarTabs.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA A_icL2A A_icwStmt A_icStmt A_infwStmt ZiBackStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ZIBA Require IbTopA IbTabsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require SmOcc6a AsanCalleeFk6a FrameHeapA SmFk6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.I6AF Require Itab6aF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites Require CkCallA_r2 CkCallA_r2_proof.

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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AInstanceF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require SmOcc6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require AsanCalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require FrameFlagA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require FrameShA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require FrameRelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require FrameShAI.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require AsanLawsAI.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Ck6aProofF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Ck6aNcF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require InfcLoop.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require InfcCall.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require InflatePad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflCtx6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflArmT6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_updwinF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_uwFromWinF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwAll.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Zi Require A_infwMsgA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwDispI.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwAllI.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require MutI.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AU21e.CkA Require CrcA_z CrcA_comb CrcA_gen CrcA_cop AdlA_closed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require FrameRelA AsanLawsAI.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA GlobShzTopA ASpMachI HookCiInstA A_ksiteL GlobShzImgA GlobShzImg2A GlobShzItabA.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ASpMachI4a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require A_A19 A_A20 A_A21 A_A22 A_A23 A_A24 A_A25 A_A26 A_A27.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require A_A19_proof A_A20_proof A_A21_proof A_A22_proof A_A23_proof A_A24_proof A_A25_proof A_A26_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ArmBudA2 BudConcA BlkConcA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA ZArmsD ZArmsGen DslZlibD DslZlibDA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_ASpMachI4c () := KReplay.lz_vm "#$TMC<9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b3DUA3Tr22Zi:A_infwAllI?inflate_all_okI!t+mStmt=!t+'stmtA!t&c5AsanW:AInstanceF5AI_of!s}t8AHI_free!v'dPf;A_A20_proo!s20C9!t%T7DslSpec8ZArmsGen;z_stepD_allI!svU3DUA6ModelA7PStateA00!tfV4!tc$AsanCtrl4aptrC!t\`8amallocD!sma6afree!skcpsa_so!ska:set_so_psa!xf^6!xf$D:zkillD_def!ssminfC:!{SY!sx':!sx$!ug$3ZSD!suq!#4FdSp8ASpMachI4AI_!swg;GlobShzTopA<glob_s!s3%!t&f9!t{'33EKAK47Corelib4Init5Logic2eq01!#3N^DslMonad2MDI8!smXZlib2zt00!sf^4zobj00I!uY+7Numbers7BinNums1Z!#4EW!#6,4op_inf_push!xlts_frame!xlj!zi+8aci_I_eq!xp:x01I!s@19Datatypes4prod!vw/!s`-3and00C46Stdlib5Lists4List2In!#<?h=AMalloc_iface3aciC5!t=&6ZArith6BinInt1Z2leC!u<;3fstK!y2?2!sD=8positive!sKI1!sKG3!u<<3add!u==sndK!wpA1K!wp<1!#@rs<AI_of_DRV_CI!ys9or02I!#4#:!ym92or!s@:5False00!t9<1!v<=list!x0/!sF8!vAlDslRanges>drv_img_r!s5$!|v=bool00!y-=lebK!scA1!sc<6leb_leC;!uSa8ArmStmtA9A_DSLC_LO!sytHI!syc5RTlsA8RERRNO_!#6Gf;RelroCellsA?got_std_lawA_ok!t,r<stdc!t&+:!t&]5DAImg:RAUXV_CELL!twf:!#A2'a8WISITE!#A8g8A_stageA<!s,$_siteAo!t#f7LibRepA7libre!#<BeZd6ZdRepA9srep_def!szfi6Zi!sz,infA!{hc6ZtRepA5t!uk$!ssi4tf!#?{g!wZ'3h!sue3D6A=AsanCalleeF6aE!sQ$memcpy_run6aF!}Zi!u,'9ll!#C&$!vvd;!sx%FullA;!z_%!s2$!#D#n5lawsI!uun6ll_vmA!vorkinds!s{o;ll_hp_none!tzsbyte!tzh;HookCiInstA<hook_ciA_drv!#7Op5RFP!#7Lg<!#Kp%Img2A;gs_fl20TopAI45stdpp9bitvector;definitions2bv!#C6-!#HI3N!#DM3!#@e+6option00!w5g!u5,A=gs_infimgTo!#5wd7ShadowA4shz0!#=Id5psegs!tck3shz!v\c5AUB218Ck6aStmt<ck_tabs_!uf$!#;Ed!#fh,<INF_LENFIX!#C?e!#gk0INF_DIST!t&v;INF_ORDER!#EEh!zi-9gs_ck!#Ugi!}y+tab!}y$itab!t&j!#3y,7NOTEO!#3{g!#EH-RSI!s}v6NMSG!s{tKCUR!s{tMSGB!#bQhMsgsTopTopA9msgs_t!#5^e:AsanLawsAI>frame_hb_!#pj$!t$m?!t$%geo!t%i8BudConcA<bud_keep_nd!v%d8Blk!s|&lk!s|,!x$c!#rg%2!#rg,2!#rgl>!#c`%sync_r2!|usO!#P<gZi8A_isyncA9!s,$_ok!#Jfg7SmOcc6aDstack_!#sB$_occ6a_0!x~c9FrameRelA@fake_release_A!#X<d!|&0ake_flag_!#zqg2Zi6A_irwA9irw_cur_!#8xq5RFF!y'f!{~&3!{~-3!#{gm!{~&copy!wtdZtRep!wu$8trepA_fp!szn;!sz%arena!wpf8A_hputLP?PEND_INTRO_A_ok!#RZn>rep_lawsA_full!zsed:Zd!v/'?!#ZF'!#Td$!{yf:Zi!t+1in!t++!x8t!u'iSp:ArmLawsHQA5LVM!}&e!#Yq=set!#Yqo!#9<-HPUT!#E/sNSITEP!s}yH_I!#OyU8ZlibSpec6zmodel>I!$4p$CarTabs9carw_tabs!{6f9A_ic!#L5%COPY_STK_AI!#p6@!#O^c!#p6$5ABase8AFREE_PC!#>\icStmt:A_IC_RA_ZF!s}f7A_icL2A9icopy_okAI!#{<&9micromega:ZM!s1';!#q7$!t;$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula05!sh6=Ring!t]+7!sQ'!#}C+!su35eKind!xe=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!#|\>1Z!sg8!t:13Op203K!umA1!vT<8B!tz&C!x}@CZ!sT$Checker_sound!sXA=!sX0C!y9<4f!w|?:comparison!#{{3!sL92!sLH3C!#|o66eq_!t\5!sB%4Tru!#}O:!sB%1!sz89False_ind!$'~=t!#Nnc!#y|&:A_TRF_SIZE!#|x<sub!t?l;ARM_STACK_A!$/o69incl_cons!tAl9ATRACES!#ICd!#7k-:AMALLOC_PC!u>7:!u>$nil_l!#Iej4!#Ie,4!#Ietback!#90ibiwAD!$KK%BackInit!#Gn$!$CWULib3Mem7mem_in!#mDf9GlobInstA:vers_glob!#cNnTopA:gs_!#bK&=!#BEmc6!s-%5ZI!#^Zf!wv&ewA@!wv-End!#RXg!w/,;ibtab!w0&!#UXl7heapfkI".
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

  Lemma CKCALL_I : CkCallA_r2.ck_callA_r2.
  Proof using rc.
    exact (CkCallA_r2_proof.CkCallA_r2_proof
             (conj Contracts.Crc.Asan.crc32_z_A (conj CrcA_z.crc32_z_null_proofA (conj Contracts.Crc.Asan.crc32_A
             (conj CrcA_z.crc32_null_proofA (conj CrcA_comb.crc32_combine_proofA (conj CrcA_gen.crc32_combine_gen_proofA
             (conj CrcA_cop.crc32_combine_op_proofA (conj AdlA_closed.adler32_z_A (conj AdlA_closed.adler32_z_null_A
             (conj Contracts.Adler.Asan.adler32_A (conj AdlA_closed.adler32_null_A AdlA_closed.adler32_combine_A)))))))))))).
  Qed.

  Lemma ZIB_I : ZiBackStmtA.inflateBack_stmtA AI.
  Proof using rc.
    exact (IbTopA.inflateBack_okA AI SmOcc6a.stack_malloc_occ6a_0 FrameRelA.fake_release_AHI AsanLawsAI.fake_flagI
             (fun fx => @AsanCalleeFk6a.asan_memcpy_run6aFk_ok fx)
             (IbTabsA.tab_stmt_okA AI
                (fun fx => Itab6aF.itable_run6aF_ok (fx := fx) (AMalloc_iface.AHEAP AI) (AMalloc_iface.aci AI)
                             (FrameHeapA.aheap_frame_of_AI AI) SmFk6a.stack_malloc_run6aPFk_2 FrameRelA.fake_release_AHI
                             AsanCalleeFk6a.asan_memset_run6aFk_ok)
                AsanLawsAI.fake_flagI)).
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
          | exact (ASpMachI4a.NOTE_I RESV) | exact (ASpMachI4a.NSITEOP_I RESV) | exact (ASpMachI4a.KEEPCH_I RESV)
          | exact (ASpMachI4a.RSITEO_I RESV) | exact (ASpMachI4a.HPUT_I RESV) | exact (ASpMachI4a.NMSG_I RESV)
          | exact (ASpMachI4a.WDSITE_I RESV) | exact (ASpMachI4a.WISITE_I RESV) | exact (ASpMachI4a.KCUR_I RESV)
          | (hdG (@OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_refileIS.refile_infSA_stmt); exact (ASpMachI4a.RFS_I RESV))
          | (hdG (@OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_refileIS.refile_infFA_stmt); exact (ASpMachI4a.RFF_I RESV))
          | (hdG (@OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_refileIS.refile_infGA_stmt); exact (ASpMachI4a.RFG_I RESV))
          | (hdG (@OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_rsiteS.report_siteA_stmt); exact (ASpMachI4a.RSITE_I RESV))
          | (hdG (@OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_refileS.refile_defA_stmt); exact (ASpMachI4a.RFD_I RESV))
          | (isP; exact (ASpMachI4a.NSITEP_I RESV))
          | (isP; exact (ASpMachI4a.NSITEH_I RESV))
          | (hdG (@OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_nsiteSo.note_siteAo_stmt); exact (ASpMachI4a.NOTEO_I RESV))
          | (hdG (@OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_kcurDS.keep_cur_defA_stmt); exact (ASpMachI4a.KCURD_I RESV))
          | (hdG (@OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.A_dbStmt.deflateBound_stmtA); exact (ASpMachI4a.DBOUND_I RESV))
          | (hdG (@OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdParamsStmtA.deflateParams_stmtA); exact (ASpMachI4a.PARAMS_I RESV))
          | (hdG (@OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmt2A.deflatePrime_stmtA); exact (ASpMachI4a.PRIME_I RESV))
          | (hdG (@OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_refileIS.refile_infHA_stmt); exact (ASpMachI4a.RFH_I RESV))
          | (hdG (@OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_ighStmt.inflateGetHeader_stmtA); exact (ASpMachI4a.ZIGH_I RESV))
          | (isP; exact (ASpMachI4a.MSGB_I RESV))
          | (isP; exact (ASpMachI4a.ZERRA_I RESV))
          | (hdG (@OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_refileOS.refile_def_outA_stmt); exact (ASpMachI4a.RFO_I RESV))
          | (hdG (@OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_refileIPS.refile_infPA_stmt); exact (ASpMachI4a.RFP_I RESV))
          | solve [ eapply A_ksiteL.keep_siteA_of_C; first [ exact (ASpMachI.KEEPC_I RESV) | discJ ] ]
          | exact HookCiInstA.hook_ciA_drv
          | exact GlobShzItabA.gs_itabTopA
          | exact GlobShzImg2A.gs_fl20TopA
          | solve [ let m := fresh in let G := fresh in intros m G;
                    destruct (GlobShzImgA.gs_infimgTopA m G) as (L1 & L2 & L3 & _); exact (conj L1 (conj L2 L3)) ]
          | (hdG (@OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.ZiBackStmtA.inflateBack_stmtA); exact ZIB_I)
          | (hdG (@OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.CkCallA_r2.ck_callA_r2); exact CKCALL_I)
          | exact (A_icL2A.icopy_okA AI RESV)
          | exact InflateCarTabs.carw_tabs
          | discJ ].
  Local Ltac closeA := first [ solve [closeI] | lia ].

  Lemma arm19_I : A_A19.A_A19_stmt RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI AI GSZ EKA.
  Proof using rc RESV.
    eapply A_A19_proof.A_A19_proof.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
  Qed.
  Lemma arm20_I : A_A20.A_A20_stmt RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI AI GSZ EKA.
  Proof using rc RESV.
    ltac2:(KReplay.run1z (kr_t_ASpMachI4c ()) [] "#$BQp%1p%2p%3p%4p'2g0000p,2rcp,4RESVO2g001N!s9$g002j!s0'4AS1!sP%O1O2!sT'3g005[!sg/g0076g008FS11g009NS12g00:T!t51S13g00;[S14!s|&g00<`S15g00=eS16O6g00>nQ11Q12Q13Q!sP+O4g00@;!s@;AHS17g00BWS18g00CfS19!t3,E7S1:g00FSg00GdS1;g00H>!st%g00IEg00JEg00KGS1<O5g00Ke!t;6Q15Q16O6!vR$M5!s<$Q!t8/NQ!te'3S1=g00OfS1>g00P@Q1<Q1<O2S1?Q1?g00P`S1@g00Q;S1AQ1?f0g00QR!s{2O2S1BO3S1CQ!sT$RjS1Dg00SFS1E!sz%f0O3S1Fg00ScS1Gg00TAS1HQ!s%-g00TfS1IQ!s%<!sO%!s/%Ig00UKS1JO1O1S1KO1S1LO1S1MO1S1NO1!s$'S1O!s3,!s=/PO2Q!tu$V0S1QQ1PQ1G!t^-!t5&!s%$J!sZ'R!si-2S1Sg00VMS1T!u[/UO2O2O2i202ivpB0120g00VjS1V!sM%!t61H!uZ4!t~:W!s^4!sd2!s>5!v&$X!sq5Y!s73ZO4S1[g00WJS1\Q!xZ$Q1[Q1BO3Q1@Q1DQ!x8'Q1[O3Q!v\&Q1SQ!ut'!s?$O2O2S1]g00WeS1^!y?&!}Y'Q!t2$YCS1_g00Y]S1`!t7$!v7;!s%G!xo&aO1S1b!s2%cO1S1dO1S1e!uW'fO1S1gO1S1h!un/i!tARR!vW1!s$3S1jO4S1k!v%$g00Z7S1lQ!u[?!y|/H!s21!s+%N!t47m!s5/!ye7!sG0O4S1n!ta$S1oQ!t_,[!s:&pQ!tsB!td+!yN2!uA7!uD>XO1S1q!sc'S1r!st1O!t{+s!yz&!tdG!s2/!sw4S1tO!tv'IQ!s3%O4S1u!t/TI!uA1IQ!u?%S1v!tB5w!s1'!su-IQ!s=,O4S1x!tPNI!s84!tC2S1y!s3,!w[4!sB-O4S1z!tHK!v~5!tf8!s/+!}?&{O1S1|!to1!s$5S1}O!w`-!s3$O4S1~!tlN!w]2!wu8!s%%!t]D!s$'S20!~p=!t;2!s>2!s5+K!so%!t2>2!s733O4S24!uqH!w;'22O1S25!sn16!yU6!sJ37O4S28!{gW!s/2!us/IQ!uf1S29!s,%:!s8,;!s,%<!sL/=!uS3!sE1>O4S2?!zoP!t5%!s$,!#4RBIQ!tr/@!sc1O4S2A!tMQ@O1S2B!sk/S2C!w]7!sJ2DO4S2E!{dT!uA29O1S2F!s~/G!t5/O1S2H!v04!|D7!sk'S2I!sg1!s;%JO4S2K!#;,'QS2L!#A+$!s$3S2MO2S2NO2Q1_Q1oQ2Ng00ZnS2OQ1pQ2MQ1;!#:'$O2O3O3O3!#?c'g00[HS2P!s4$kQ!s/&n!s/'[!s/'s!s/'u!s/'x!s/'z!s/'~!s/&24!s/'8!s/'?!s/'A!s/'E!s/'Kg00[hQ1?O1!tj%!s$9S2QO3e!u-/\HS2RO3eO4Q1\Q1DQ1W!#Ah/ZO2!xG'@Q1`g00]hS2Sg00^HS2Tf1f0O2g00^eS2UO3Q1Df2f1O2pB1000S2VQ1D!sK%Q1`Q2SQ2T!sG%Q2UO3S2W!sO%Q2WQ1Df3f2!sa'g00_E!s`%f1n20010!s#$12!s-%0i211mpB0121i221n!s1$2S2X!t~&2VpB1121!s+$2S2Yf0!uS%Q1;!tW$UO2S2Z!te+!up+2UO3dO3i231HpB2123Q2XQ!sf%SQ1ZQ!s[0!vB&!s[&!sV%O4Q1]eO4O4S2[Q1>!w4$?!v`$C!#Ez&F!}L:!{l4\!wS&QQ2\!sZ$fO1O2S2]Q!#I6&!#I0$Q2KQ!#G7'2KQ1BO3S2^!#G:22KO3S2_Q!s~'2]!#G=+!sB%`!{t%aQ!#G;42K!|&$!~P%k!sV$!~a-n!sg&b!#C@/!s:%c!s:-s!s:&d!s:-u!s:&e!s:-x!s:&f!s:-z!s:&g!s:-~!s:&h!s:,24!s:&i!s:-8!s:&j!s:-?!s:&k!s:-A!s:&l!s:-E!s:&m!s:-K!s:&nQ2LO2S2oO2S2pO2S2qO2S2rO2S2sO2S2tO2S2uO2S2vO2S2wO2S2xO2S2yO2S2z!#3x$2bQ2z!s/$cQ2y!s/$dQ2x!s/$eQ2w!s/$fQ2v!s/$gQ2u!s/$hQ2t!s/$iQ2s!s/$jQ2r!s/$kQ2q!s/$lQ2p!s/$mQ2oQ2OQ!u%$!#4~%2K!#4~&!s$9!yh,!#3C-2KQ!#3>%S2{!#3A%2H!yl/2JO2!|G+!sA$!|G0!sS'!|G0!sV,]Q2J!sV1!sx'!|w22a!|w&|!|w;g00_eS2}!#SK&a8S2~!|K44!|K-4!#P\724O3Q!sm&Q2~!|E-4!#P\%30!|B74!|B14!|B34O3S31!|B1!s:$2!|B1!s:$3!|B1!s:$4!|B1!s:$5!|B1!s:$6!|B1!s:$7!|B1!s:$8!|B1!u#02?!s73A!s73E!s73K!vY&!#<g,S39O2S3:O2S3;O2S3<O2S3=O2S3>O2S3?O2S3@!|#%31Q3@!s/$2Q3?!s/$3Q3>!s/$4Q3=!s/$5Q3<!s/$6Q3;!s/$7Q3:Q2OQ38Q39!{R'4!{R7!xe,!{H04Q!#;`020!xl/23!{E/0Q2}!zm1!sS&!{E:~Q23!sV1!sx'!{E230!{E$!{B>bKS3A!#8r'3AQ1GQ1aO1O2S3B!{M48!{M-8!{M98O3Q!sx'3B!{M-8!{M'C!{M78!{M18!{M38O3S3D!{M1!s:$E!{M1!s:$F!{M1!s:$G!{M1!s:$H!{M1!s:$I!{M1!s:$J!{M1!s:$K!{M1!s:$L!{P18!{P38!{P38!{P38!{P0S3MO2S3NO2S3OO2S3PO2S3QO2S3RO2S3SO2S3TO2S3U!{S&DQ3U!s/$EQ3T!s/$FQ3S!s/$GQ3R!s/$HQ3Q!s/$IQ3P!s/$JQ3O!s/$KQ3N!{\$LQ3!#F0&28!#808!xv,!{^08!{^36!x}/27!{^/6Q3A!{-1!sS&!{^9!sf$!sV0!sx+!{^3C!{^$g00cZg00e9!{h>fUS3V!{h,V!{h$bO1S3WO2S3X!{k4E!{k-E!{k9EO3Q!s{'3X!{k-E!{k'Y!{k7E!{k1E!{k3EO3S3Z!{k1!s:$[!{k1!s:$\!{k1!s:$]!{k1!s:$^!{k1!s:$_!{k1!s:$`!{k1!s:$a!{k1!s:$b!{k1!s:$c!{n1!s:$d!{q1!s:$e!{t1E!{t&S3fO2S3gO2S3hO2S3iO2S3jO2S3kO2S3lO2S3mO2S3nO2S3oO2S3pO2S3q!{}&ZQ3q!s/$[Q3p!s/$\Q3o!s/$]Q3n!s/$^Q3m!s/$_Q3l!s/$`Q3k!s/$aQ3j!s/$bQ3i!s/$cQ3h!s/$dQ3g!|@$eQ3f!|@'E!#AJ>!yQ,!|F0E!|F3C!yX/2D!|F/CQ3V!|F1!sS&!|F:XQ2D!|F1!sx'!|F3Y!#8~?Q2=!#Jm+=Q!|/%r!|/4?!|/-?!|/9?O3!ss+3r!|/-?!|/'s!|/7?!|/1?!|/3?O3S3t!|/1!s:$u!|/1!s:$v!|/1!s:$w!|/1!s:$x!|/1!s:$y!|/1!s:$z!|/1!s:${!|/1!s:$|!|/1!s:$}!|/1?!#8w2?!#8w2?!#8w,S3~O2S40O2S41O2S42O2S43O2S44O2S45O2S46O2S47O2S48!{{&tQ48!s/$uQ47!s/$vQ46!s/$wQ45!s/$xQ44!s/$yQ43!s/$zQ4!se%{Q41!s/$|Q40!{i$}Q3~!{i'?!{i;!y/,!{e0?!{e3=!y6/2>!{e/=!s%$!{e/!sS&!{e:rQ2>!{e1!sx'!{e3s!{eBH!{e+!#T,7!#\P$!#\86!sV$!#y8$49!#T%8!#Ss'2_!t7+49Q!#SW%4:Q!#M@/!sG-!#M@2H!#M@3H!v:<!sf$!sV0!sx+!v:24:!v:A1i!v:?!s%8!vO%L!vL5!vX4h!vX%;!vX31k!#3q+1k!#wl8kO3!tk+4;!#wl,k!#3q%4<!#3q51kQ2O!~@'k!sl&!#3q,!s72[!s73s!s73u!s73x!s73z!s73~!s7224!s738!s73?!s73A!s73E!s73K!s7%!#c_:O2O2!#cB&kO2!}w+1k!}w01k!}w21i!w<0j!zc-!sA$!#^F0!sS&!zc:;Q1j!zc1!sx'!zc3<!#C~&gb!x8$!$/~-i!$'M$g00jRg00keg00m9g00nMg00oZO4g010fS4=!$'x+Q1:g0125g013]g0152S4>Q4=g016JS4?O3g017\Q!s;$Q!s6&8n!s61:C!s61;Z!s6-Q1=Q2[Q2|O>g01<of0g01>K!u431?_g01A;S4@g01A^S4AQ1dO1O1g01B<Q4@Q4AQ!#~W$O1!#dE%1:f0!sG%^!#dt&@g01D;S4Bg01EHS4Cf1!#4z9!s+2!s5/aO1S4DO1S4EO1S4F!}t=S4G!t,$gO1S4HO4Q1@Q4BQ!tEG!#3#&!t,AI!sm$eO1S4J!t,$g01FPS4K!t2?!s%2!s>$4E!t5=O1S4L!sr'IQ4D!s;'M!yJ$G\S4Nf1O1!|<'!uZ'2Q4GQ!um12Q4IQ!ty&Q!tt%2Q4LQ4MO4Q4Nf2!sl%!sW,3g01I8S4O!so23g01JSS4P!st%!sq%3g01KoS4Q!sv$O2O2f0!sV&4!tZ55!tZ55!tZ/5!tZ36!sW56!sW/6O1!sU/7Q!u+47Q!u#17Q!tz78!t659!t6/9!t6+!sB$:!sB/:O1!t=,;!tP5;!tP2;!tP3!s<$<!sy/=O1Q1\!sf&>!vf5>!t}'S4R!sf&>!sf'S4SO2f9!sf$RQ4Sf5f1O4O4i242_HpB0124i252L3!s2$5!}^%!#np'1012!#ny%i262H1!sL$6i272L!#;K$7!sX=!sR'82L!s^%8!sR'11!t+591apB2129i2:2H!sc%:!s+$3g01MIg01Nbg01P>!#4J3QT!s94Rk!s94T@!s94UU!s94Vjg01XC!#<~1!sA$Y]!s<7[8!sj/Q17Q18Q4A!~M'{!}b'TQ2ZO6g01\N!sW7!sE%OYi2;4INFW!v&$;o").
Qed.
  Lemma arm21_I : A_A21.A_A21_stmt RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI AI GSZ EKA.
  Proof using rc RESV.
    eapply A_A21_proof.A_A21_proof.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
  Qed.
  Lemma arm22_I : A_A22.A_A22_stmt RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI AI GSZ EKA.
  Proof using rc RESV.
    ltac2:(KReplay.run1z (kr_t_ASpMachI4c ()) [] "#$4Qp%1p%2p%3p%4p'2g01]dp,2rcp,4RESVg0076g008FS10g009NS11g00:T!sL/O2S12g00;[S13!s?$O1g00<`S14g00=eS15O6g00>nQ10Q11Q12Q!sP+O4g00@;!s@;AHS16g00BWS17g00CfS18!t3,E7S19g00FSg00GdS1:g00H>!st%g00IEg00JEg00KGS1;O5g01_?!t;6Q14Q15O6O2g00M5!s<$Q!t8/NQ!te'3S1<g00OfS1=g00P@Q1;Q1;O2S1>Q1>g00P`S1?g00Q;S1@Q1>f0g00QR!s{2O2S1AO3S1BQ!sT$RjS1Cg00SFS1D!sz%f0O3S1Eg00ScS1Fg00TAS1GQ!s%-g00TfS1HQ!s%<!sO%!s/%Hg00UKS1IO1O1S1JO1S1KO1S1LO1S1MO1!s$'S1N!s3,!s=/OO2Q!tu$V0S1PQ1OQ1F!t^-!t5&!s%$I!sZ'Q!si-2S1Rg00VMS1S!u[/TO2O2O2i202ivpB0120g00VjS1U!sM%!t61G!uZ4!t~:V!s^4!sd2!s>5!v&$W!sq5X!s73YO4S1Zg00WJS1[Q!xZ$Q1ZQ1AO3Q1?Q1CQ!x8'Q1ZO3Q!v\&Q1RQ!ut'!s?$O2O2S1\g00WeS1]!y7$g004AS1^!z_+Zg00YCS1_g00Y]S1`!t<$!v<;!s%G!xt&aO1S1b!s2%c!uV/d!s,%e!s:/f!t8R!xj/!s$6S1gO4S1h!u}$g00Z7S1iQ!uR?!yx/G!s21!s+%M!t47j!s5/!ya7!sG0O4S1k!ta$S1lQ!t_,Z!s:&mQ!tsB!td+!yJ2!uA7!uD>WO1S1n!sc'S1o!st1O!t{+p!yv&!tdG!s2/!sw4S1qO!tv'HQ!s3%O4S1r!t/TH!uA1HQ!u?%S1s!tB5t!s1'!su-HQ!s=,O4S1u!tPNH!s84!tC2S1v!s3,!w[4!sB-O4S1w!tHK!v~5!tf8!s/+!#5w'xO1S1y!tq1!s$3S1zO!w`-!s3$O4S1{!tlN!w]2!wu8!s%%x!t[A!s$,S1|!~p=!t;2!s>2!s5+J!so%}!t2=~!s7220O4S21!uqH!w;+~O1S22!sn13!yU6!sJ34O4S25!{gW!s/2!us/HQ!uf1S26!s,%7!s8,8!s,%9!sL/:!uS3!sE1;O4S2<!zoP!t5%!s$,!#4RBHQ!tr/=!sc1O4S2>!tMQ=O1S2?!sk/S2@!w]7!sJ2AO4S2B!{dT!uA26O1S2C!s~/D!t5/O1S2E!v04!|D7!sk'S2F!sg1!s;%GO4S2H!#;,'QS2I!#A$$!s$3S2JO2S2KO2Q1_Q1lQ2Kg00ZnS2LQ1mQ2JQ1:!#:'$O2O3O3O3!#?_'g00[HS2M!s4$hQ!s/&k!s/'Z!s/'p!s/'r!s/'u!s/'w!s/'{!s/&21!s/'5!s/'<!s/'>!s/'B!s/'Hg00[hQ1>O1!tj%!s$9S2NO3e!u-/\HS2OO3eO4Q1[Q1CQ1V!#Ad/YO2!xG'?Q1`g00]hS2Pg00^HS2Qf1f0O2g00^eS2RO3Q1Cf2f1O2pB1000S2SQ1C!sK%Q1`Q2PQ2Q!sG%Q2RO3S2T!sO%Q2TQ1Cf3f2!sa'g00_E!s`%f1n20010!s#$12!s-%0i211mpB0121i221n!s1$2S2!zG'2SpB1121!s+$2S2Vf0!uS%Q1:!tW$RO2S2W!te+!up+2RO3dO3i231HpB2123Q2UQ!sf%RQ1YQ!s[0!vB&!s[&!sV%O4Q1\eO4O4S2XQ1=!w4$>!v`$B!#Ev&E!}L:!{l4Y!wS&PQ2Y!sZ$dO1O2S2ZQ!#I2&!#I+$Q2HQ!#G3'2HQ1AO3S2[!#G622HO3S2\Q!s~'2Z!#G9+!sB%]!{t%^Q!#G7%Q!#G2+2H!|&$!~P%h!sV$!~a-k!sg&_!#C@/!s:%`!s:-p!s:&a!s:-r!s:&b!s:-u!s:&c!s:-w!s:&d!s:-{!s:&e!s:,21!s:&f!s:-5!s:&g!s:-<!s:&h!s:->!s:&i!s:-B!s:&j!s:-H!s:&kQ2IO2S2lO2S2mO2S2nO2S2oO2S2pO2S2qO2S2rO2S2sO2S2tO2S2uO2S2vO2S2w!#3x$2_Q2w!s/$`Q2v!s/$aQ2u!s/$bQ2t!s/$cQ2s!s/$dQ2r!s/$eQ2q!s/$fQ2p!s/$gQ2o!s/$hQ2n!s/$iQ2m!s/$jQ2lQ2LQ!u%$!#4~%2H!#4~&!s$9!yh,!#3C-2HQ!#3>%S2x!#3A%2E!yl/2GO2!|G+!sA$!|G0!sS'!|G0!sV,ZQ2G!sV1!sx'!|w22^!|w&y!|w;g00_eS2z!#SG&a8S2{!|K41!|K-1!#PX721O3Q!sm&Q2{!|E-1!#PX%2|!|B71!|B11!|B31O3S2}!|B1!s:$~!|B11O3S30!|B1!s:$1!|B1!s:$2!|B1!s:$3!|B1!s:$4!|B1!s:$5!|B1!u#02<!s73>!s73B!s73H!vY&!#<g,S36O2S37O2S38O2S39O2S3:O2S3;O2S3<O2S3=!|#&}Q3=!s/$~Q3<Q1_Q30Q3;!s/$1Q3:!s/$2Q39!s/$3Q38!s/$4Q37Q2LQ35Q36!{R'1!{R7!xe,!{H01Q!#;`1|!xl/20!{E-!sA$!#8f0!sS&!{E:{Q20!{E1!sx'!{E3|!{E$!{B>bKS3>!#8r'3>Q1FQ1aO1O2S3?!{M45!{M-5!{M95O3Q!sx'3?!{M-5!{M&3@!{M75!{M15!{M35O3S3A!{M1!s:$B!{M1!s:$C!{M1!s:$D!{M1!s:$E!{M1!s:$F!{M1!s:$G!{M1!s:$H!{M1!s:$I!{P15!{P35!{P35!{P35!{P0S3JO2S3KO2S3LO2S3MO2S3NO2S3OO2S3PO2S3QO2S3R!{S%3AQ3R!s/$BQ3Q!s/$CQ3P!s/$DQ3O!s/$EQ3N!s/$FQ3M!s/$GQ3L!s/$HQ3K!{\$IQ3!#F0&25!#808!xv,!{^05!{^22!x}024!#7}-3Q3>!{-1!sS&!{^9!sf$!sV0!sx+!{^23@!{^$g00cZg00e9!{h>fUS3S!{h,S!{h$bO1S3TO2S3U!{k4B!{k-B!{k9BO3Q!s{'3U!{k-B!{k'V!{k7B!{k1B!{k3BO3S3W!{k1!s:$X!{k1!s:$Y!{k1!s:$Z!{k1!s:$[!{k1!s:$\!{k1!s:$]!{k1!s:$^!{k1!s:$_!{k1!s:$`!{n1!s:$a!{q1!s:$b!{t1B!{t&S3cO2S3dO2S3eO2S3fO2S3gO2S3hO2S3iO2S3jO2S3kO2S3lO2S3mO2S3n!{}&WQ3n!s/$XQ3m!s/$YQ3l!s/$ZQ3k!s/$[Q3j!s/$\Q3i!s/$]Q3h!s/$^Q3g!s/$_Q3f!s/$`Q3e!s/$aQ3d!|@$bQ3c!|@'B!#AJ>!yQ,!|F0B!|F3@!yX/2A!|F/@Q3S!|F1!sS&!|F:UQ2A!|F1!sx'!|F3V!#8~?Q2:!#Jm+:Q!|/%o!|/4<!|/-<!|/9<O3!ss+3o!|/-<!|/'p!|/7<!|/1<!|/3<O3S3q!|/1!s:$r!|/1!s:$s!|/1!s:$t!|/1!s:$u!|/1!s:$v!|/1!s:$w!|/1!s:$x!|/1!s:$y!|/1!s:$z!|/1<!#8w2<!#8w2<!#8w,S3{O2S3|O2S3}O2S3~O2S40O2S41O2S42O2S43O2S44O2S45!{{&qQ45!s/$rQ44!s/$sQ43!s/$tQ4!sJ%uQ41!s/$vQ40!s/$wQ3~!s/$xQ3}!s/$yQ3|!{i$zQ3{!{i'<!{i;!y/,!{e0<!{e3:!y6/2;!{e/:!s%$!{e/!sS&!{e:oQ2;!{e1!sx'!{e3p!{eBE!{e+!#T,7!#\P$!#\86!sV$!#y4$46!#T%8!#Ss'2\!t7+46Q!#SW%47Q!#M@/!sG-!#M@2E!#M@3E!v:<!sf$!sV0!sx+!v:247!v:A1f!v:?!s%8!vO%K!vL5!vX4e!vX%8!vX31h!#3q+1h!#wh8hO3!tk+48!#wh,h!#3q%49!#3q51hQ2L!~@'h!sl&!#3q,!s72Z!s73p!s73r!s73u!s73w!s73{!s7221!s735!s73<!s73>!s73B!s73H!s7%!#c_:O2O2!#cB&hO2!}w+1h!}w01h!#L^2f!w<0g!#L^-fQ1f!#L^0!sS&!zc:8Q1g!zc1!sx'!zc39!#C~%1<og00gb!x=$!$-p'g00i9!#}=&jRg00keg00m9g00nMg00oZ!sc$0fS4:!$'y+Q19g0125g013]g0152S4;Q4:g016JS4<O3g017\Q!s;$Q!s6&8n!s61:C!s61;Z!s6-Q1<Q2XQ2yO>g01`R!u,31Rk!s94ag!zr&!tu'!$1u'1c=!s9&g01d^!s2,f9!{M2!so$gT!so9O3O7g01hh!tI4UU!s94Vjg01[8!s>/Q16Q17g01A^Q1yO1S4=Q2WO6g01\N!sO5Q!sE&OQo").
Qed.
  Lemma arm23_I : A_A23.A_A23_stmt RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI AI GSZ EKA.
  Proof using rc RESV.
    ltac2:(KReplay.run1z (kr_t_ASpMachI4c ()) [] "#%0_p%1p%2p%3p%4p%5p%6p'2g01j<p,2rcp,4RESVg0076g008FS10g009NS11g00:T!sL/O2S12g00;[S13!s?$O1g00<`S14g00=eS15O6g00>nQ10Q11Q12Q!sP+O4g00@;!s@;AHS16g00BWS17g00CfS18!t3,E7g00FSg00GdS19g00H>!sq%g00IEg00JEg00KGS1:O5g01kW!t86Q14Q15O6O2g01lgg01n;g01oRg00keg00m9g00nMg00oZg020nO5g022Ig023gg025Eg026\g013]g0152S1;g010fS1<g016JS1=O3g017\Q1;Q1<Q!s6%0M5!tQ$Q!uJ/NQ!uw'3g00OfS1>g00P@Q1:Q1:O2S1?Q1?g00P`S1@g00Q;S1AQ1?f0g00QR!sx2O2S1BO3S1CQ!sT$RjS1Dg00SFS1E!sz%f0O3S1Fg00_eS1GO2Q!sH$a8S1Hg00VMS1I!sP/JO2O2O2i202ivpB0120g00VjS1K!sM%g00ScS1Lg00TAS1MQ!s%1g00TfS1NQ!s%&!s=%!s//!s%5Mg00UKS1OO1O1S1PO1S1QO1S1RO1S1SO1!s$ES1TQ1LQ!t]4!tC1!s>8!s82!tS&UO1S1VO1S1W!s7%X!tE9Y!s73ZO4S1[g00WJS1\Q!x+$Q1[Q1BO3Q1@Q1DQ!wb'Q1[O3Q!w[&Q1HQ!wQ'!s?$O2O2S1]g00WeS1^!xa$g004AS1_!{C+[g00YCS1`g00Y]S1a!t<$!wq&!v0=!s%>!uv&bO1S1cO1S1dO1S1e!uY/f!s,%g!s:/h!t;UN!w6/iO1S1jO1S1k!s{,lO1!s$5S1mO4S1n!vC$g00Z7S1oQ!up?N!t=-M!s21N!sM1!xd$pO1S1qO1S1rO1S1s!tO5t!s5/!uo4NQ!sG1O4S1u!t|$S1vQ!tzB!|22!|A5!tb$w!tV%x!s,%yO1!s$5S1z!wY:!{u>!ul${!sq5|!s73}O4S1~!uK%20!uKL!sn2!wm7!wp>{O1S2!tS,22!st1!s$&4S23!tg&4!tgI!s2-!sz5S25O!ty'NQ!s3%O4S26!t2&7!t2O!xF42!t0$8O1S29!tH5:!s1'!sx-NQ!s=,O4S2;!tV&<!wKL!s81!tF3S2=!s3,!wg3!sB/O4S2>!tK&?!tKF!w241!ti8Q!tU'@!tf1!s$/S2AO!wZ-A!t]'B!t]&C!t]-[!s:&DQ!#3+JYO1S2E!t>1F!vj6!sJ3GO4S2H!#7{%!y&P!v0>NQ1WO1S2IO1S2J!t;,K!s,%L!s8,M!s,%N!ta/O!x/4!sE0PO4S2Q!u$K!sg%M!sg,O!}yFNQ!tr/R!sc1O4S2S!tMQRO1S2T!sk/S2U!wc7!sJ2VO4S2W!t:N!y$/!uA+KO1S2!#>H,S2!#>>22Z!v04!~\5NQ!sk'S2[!sg1!s;%\O4S2]!#;$'QS2^!#Bv$O2O2S2_O2S2`O2S2aO2S2bO2S2cO2S2dO2S2eO2S2fO2Q1`Q1vQ2fQ1`Q20Q2e!s/$4Q2d!s/$7Q2c!s/$<Q2b!s/$?Q2a!s/$CQ2`g00ZnS2gQ2DQ2_Q19!|]%O2O3!s$3!#@t'g00[HS2h!s4$nQ!s/&u!s/'~!s/&23!s/'6!s/';!s/'>!s/'B!s\'[!s8'H!s/'Q!s/'S!s/'W!s/']g00[hS2iQ1?O1!ty5!s$,S2jO3e!u1/\HS2kO3eO4Q1\Q1DQ1T!#B|/ZO2!yF'@Q1ag00]hS2lg00^HS2mf1f0O2g00^eS2nO3Q1Df2f1O2pB1000S2oQ1D!sK%Q1aQ2lQ2m!sG%Q2nO3S2p!sO%Q2pQ1Df3f2!sa'g00_E!s`%f1n20010!s#$12!s-%0i211mpB0121i221n!s1$2S2q!t~&2opB1121!s+$2S2rf0!uS%Q19!tW$nO2S2s!te+!up+2nO3dO3i231HpB2123Q2qQ!sf%HQ1ZQ!s[0!vB&!s[&!sV%O4Q1]eO4O4Q1>!w1$?!v]$C!#G3&Fg00bKS2t!#Kb&V0S2uQ2t!|W$bO1O2S2vQ!#K`&!#KZ$Q2HQ!#H+'2H!#H+72HO3Q!s}&Q2v!#H++2H!#H+%2wQ!#H#%Q!#Gz+2H!|G$!#3#$n!sl%!#38+u!s7$S2x!s:-~!s:&y!s:,23!s:&z!s:-6!s:&{!s:-;!s:&|!s:->!s:&}!s:-B!s:&~!#:y/!s:$3!#B^,2H!s:&1!s:-Q!u;22S!s73W!s73]!v\&!#3}'S3!s'$3O2S34O2S35O2S36O2S37O2S38O2S39O2S3:!#4$$2xQ3:!s/$yQ39!s/$zQ38!s/${Q37!s/$|Q36!s/$}Q35!s/$~Q34Q1`Q30Q33Q2gQ31Q32!#4+%2H!#4+6!#4-'2HQ!~2/2HQ!~,12F!x}/2!{F$!{3&!sA$!{30!sS'!{30!sV,vQ2G!sV1!sx'!{c22w!{c$g00cZg00e9!{m>fUS3;!to&uQ3;!{h$cO1S3<O2S3=!{k4W!{k-W!{k9WO3Q!s{'3=!{k-W!{k&3>!{k7W!{k1W!{k3WO3S3?!{k1!s:$@!{k1!s:$A!{k1!s:$B!{k1!s:$C!{k1!s:$D!{k1!s:$E!{k1!s:$F!{k1!s:$G!{k1!s:$H!{n1!s:$I!{q1!s:$J!{t1W!{t&S3KO2S3LO2S3MO2S3NO2S3OO2S3PO2S3QO2S3RO2S3SO2S3TO2S3UO2S3V!{}%3?Q3V!s/$@Q3U!s/$AQ3T!s/$BQ3S!s/$CQ3R!s/$DQ3Q!s/$EQ3P!s/$FQ3O!s/$GQ3N!s/$HQ3M!s/$IQ3L!|@$JQ3K!|@'W!|@9!|F1W!|F1W!|F3U!yX/2V!|F/UQ3;!{n1!sS&!|F9!sf$!sV0!sx+!|F23>!#9'?!#J}9!s%+!#Rr83W!|l,W!#C/3j!sJ%XO1S3!#C^$2S3Z!}'31~!}',1~!#Zv8~O3Q!t:'3Z!#Zv,~!}''[!}'61~!}'0!sl$!}'/1~O3S3\!}'0!s:%]!}'0!s_126!s73;!s73>!s73B!tK3[!sH3H!s73Q!s73S!s73W!s73]!s7%!#FZ-!s$/S3!|~$_!|G&\Q3_!{E$]Q3^!#Ee&~!{E'!wW,!#C]/~!{121z!w^0}!{1-!sA$!#@^0!sS&!{1:ZQ1}!{11!sx'!{13[!{1V!#Jx33`!zz,`!sZ$f!z`%a!#8e3]!#8e,]!z`$S3b!#8h3]O3S3cQ!s~'3a!#8k,!sB$d!wL%e!#8n6]!#8n0]!#8n2!sg$f!zi0!s:%g!zi0!s:%h!zl0!s:%i!zo0!s:%j!zr0!s:%k!zu0!s:%l!zx0!s:%m!z{0!s:%n!z~0!s:%o!{%0!s:%p!{+0!s:%q!{/0!s:%r!#8q%sO2S3tO2S3uO2S3vO2S3wO2S3xO2S3yO2S3zO2S3{O2S3|O2S3}O2S3~!{P&fQ3!~h$3gQ3}!s/$hQ3|!s/$iQ3{!s/$jQ3z!s/$kQ3y!s/$lQ3x!s/$mQ3w!s/$nQ3v!s/$oQ3u!s/$pQ3t!s/$qQ3s!|[$rQ2!|['2]!#8z>!#8|+]!#8|0]!|q'S40!#9#&Z!yl/2\!#9#-ZQ3`!#9#0!sS&!|t:aQ2\!|t1!sx'!|t3e!|tA2O!|N+2OQ3<O2S41!|I4Q!|I-Q!#B08QO3!ss+41!|C-Q!#8'%42!|@7Q!|@1Q!|@3QO3S43!|@1!s:$4!|@1!s:$5!|@1!s:$6!|@1!s:$7!|@1!s:$8!|@1!s:$9!|@1!s:$:!|@1!s:$;!|@1!s:$<!|@1Q!#8C1!s72]!v_&!#8C%S4=O2S4>O2S4?O2S4@O2S4AO2S4BO2S4CO2S4DO2S4EO2S4F!|1%43Q4F!s/$4Q4E!s/$5Q4D!s/$6Q4C!s/$7Q4B!s/$8Q4A!s/$9Q4@!s/$:Q4?!s/$;Q4>Q2gQ4<Q4=!{n'Q!{n;!y/,!{h0Q!#Af2O!y6/2P!{e/O!s%$!{e/!sS&!{e9!sf$!sV0!sx+!{e242!{eBZ!{e+!#Aq;MQ!#\}6!sV$eO1S4GO2S4H!#9e8!#9W'3c!t:+4HQ!#9;%4IQ!~|/!sG-!~|32Z!~|32Z!v==H!~|3!sx+!v=3I!#<rAh!v=?!s%8!vR%pO1S4J!#=@/4K!va8gO1S4LO2S4M!#E&3n!#E&,n!#E&8nO3!tt+4M!#E&,n!#3}&N!#E&6nQ2g!~8'n!sl&!#3},!s72~!s7223!s736!s73;!s73>!s73B!t43[!sH3H!s73Q!s73S!s73W!s73]!s7%!#D|:O2O!#VE&1nO2!~'+1n!#D`0n!#D`2h!w<0m!#D`-hQ1h!#D`0!sS&!zl:MQ1m!zl1!sx'!zl3N!#V3%1<og0280g00gb!xB$!$0h'g029X!s94:m!s94<D!s94=[!{L'!#|m$4Og02?7S4PQ2hg02@PS4QQ1:O1Q2hQ1:g02A0S4R!s4+BEQ2i!sG$O3O3S4SQ2iQ!sY&O1S4TO3g02C\!zM&!$-/&!tR'3Q2ig02E1S4UO1Q4QQ4UO1g02E]!si$g02F;!s0+Yg02G=S4V!s8'GhS4Wg02HGS4XQ4Xg02HgS4Yg02IGS4ZQ!sQ&Q4WQ!sG$Q!sB%kS4[!u6%JVS4\!s1%K9S4]!v4$KWS4^Q!s>$Q4OO2S4_O4g02L>S4`O7Q!t#9Q!sz$Q4_Q!sc,GO2O4Q4`O7O7g02L^!s_,Y!t9$M@f0f2!xz+g02N2f0f2!xz'g02N^!sq$]f1O3O4i244__ff!y9$4i258__varmap!s8$5i265__wit!s5$6!#3D%4]!u?$!s1$O!te%2f0i277__arith!sT$7!{Q$ag02O=S4!s-$cS4bQ4bO3Q1aQ4aQ4bg02PIS4cO3S4dQ2^i281xpB1128Q19!sJ%O2Q4df0Q4dg02Po!s;%!s+$ap-0f0Q2^g02QK!se$91cn011290003!#i=&:1epB012:g02QgQ4cf0O6!s]%RCQ2^f0O2!|4%i2;3Heq!s3$;!sZ$8O4Q1@g02Rb!uo$P!#7x'4Pg02S>!w@$TRg02ToQ4L!~r%dg02VD!zz'Q4SQ4Tg02VbS4e!#C8%!{q3X5S4f!s4%!#8~B!#sC,!s>3bO1S4gO1S4hO1S4iO1S4j!#98&k!#982!#9>,!sh%RO1S4lO1S4mO1O2!}E1nQ4S!#5s'!u50Q!}{'!u0=N!u64N!s;1PO1S4oO1S4pO1S4q!u%%rO1S4s!u-9O1S4t!#Yf3!s+$!so%uO1S4vO1S4wO1S4!$-W$4y!uP5z!uP$S4{!uSN!u;8!#x'-NQ!wE%|O1S4}!u9;O1S4~!s}34p!s?$50!sJ&!t}151!t}%52!t}D!t%51NQ1V!t+%3!tR+!t-24!t-&5!t-W!s/%iO1S56O1S57!ub-!t628!t6&9!u>ZN!#i>$5!$-9+1S5;!t65<!t6&=!t6Q!wW/g!t'%>!uC=?!t3&@!yZT!s//!z|%!#bF%S5A!t>-!s9&B!{X34h!tc=C!tc&D!tcD!s~0!uj%u!tA'E!t%7F!t%&G!~oT!uc1!s/%!~B=!se-X!u[9H!tX&I!tXQ!tR4!s2,NQ4w!t^;O!$<L5!{K?J!tl&K!tl9f!y-=NQ!y70!t;'!#3R?5L!sm$l!tV5M!#7d=!tS-!sg&!t8$28!uI9N!sqU1NQ3!#bZ+!sv2O!svX!v8+56!uq%P!u~/Q!t33R!t3R5;!ty7S!slI!#:6/NQ!#3>$S5T!sy7U!syI!uq6M!y:4!s2'4v!t?%VO1!s$;!{&04JO1S5!$Js$5XO1O2S5Y!|F@!tA2!s%'!$;g>O1S5!$4733!$L1-2S5[!uh:M!s2?4m!t0,\!tG7!sr$s!wB1S5]O3!wI%^!wIF!v-/5ZQ5QO2S5_Q!sk,`!skO!u^9!uU2!yR%!uG<4j!uG3a!tZ'b!tZP_Q!s`,c!s`>!#:bC!u6/!s>$5E!u37!u9,1MQ!}m&!{{2d!tUS!tX2!|215T!tU=S5e!z$32!#Yp-!tg2f!tgI!s{51MQ!#BP,!t$6g!t$V!s%%w!s{=h!s{X5X!sv;i!svO4K!sg5j!yvY!ys5!s/$4r!vp0!s$0!vE1!$ZO%S5k!tb5l!tbe!s5-!#K-$!tbD!sj'4lO1S5m!sL-2S5n!{I=M!sg1!tP2NQ1d!so'S5oO!tV:S5p!tY35!#P+-2S5q!vB/O3S5r!vDF!u/+5q!vVC!u//MQ!ty=!se,!vC+!#5J/s!tn't!#=wIp!vq@MQ!#Jm-!s$-2S5u!yM1v!#6cFuQ!tp%S5w!tnV!tk44|!ti9x!ti1y!tiGx!ti+z!tiY!tl5q!tl6!tn${!tn1|!tnG{!tn+}!xIYx!tP/~!tP060!tPG~!tP'61!x'd!#B<$!v626!#48063!t5F62!td+4!tdO5A!tA%5!tA16!tAG5!tA+7!wQY!s%$!#\o12S68!tZ19!tZG8!tZ+:!w[\!#41,!#Y['!ti2;!ti1<!tiG;!ti+=!#4;c!#I252S6>!td1?!tdG>!td+@!~F\!~L'2I!td7A!td1B!tdGA!td+C!x5g1NQ1!#cf82S6D!tn1E!tnGD!tn+!#X8$!#rb?!s$[S6GO2S6HO2S6IO2S6JO2S6KO2S6LO2S6MO2S6NO2S6OO2S6P!$$7%{Q6PQ1`Q52Q6O!s/$5Q6N!s/$9Q6M!s/$=Q6L!s/$@Q6K!s/$DQ6J!s/$GQ6I!s/$IQ6HQ2gQ5KQ6GQ19!v'+4S!$$<>!sL,Q2h!s4,n!s40z!s4/51!s404!s408!s40<!s40?!s40C!s40F!s40H!s40J!s40M!s40N!s40O!s40R!s40!uV05U!s40^!s40`!s40b!s40c!s40d!s40f!s40g!s40h!s40i!s40j!s40l!s40r!s40t!s40v!s40w!s40y!s40!x-1|!s40}!s4/60!s40!xX063!s40!xf066!s407!s409!s40:!s40!y806=!s40!yF06@!s40B!s40!yb06E!s40FQ4T!{e9!s$we!|b24eO3eg02YL!s<,eO2O6g01[8!#|e-Q16Q17g01A^!#qr$6QQ2s!sO$\N!sO5Q!sE&O_o").
Qed.
  Lemma arm24_I : A_A24.A_A24_stmt RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI AI GSZ EKA.
  Proof using rc RESV.
    ltac2:(KReplay.run1z (kr_t_ASpMachI4c ()) [] "#$5>p%1p%2p%3p%4p'2g02Ykp,2rcp,4RESVg0076g008FS10g009NS11g00:T!sL/O2S12g00;[S13!s?$O1g00<`S14g00=eS15O6g00>nQ10Q11Q12Q!sP+O4g00@;!s@;AHS16g00BWS17g00CfS18!t3,E7S19g00GdS1:g00H>!so%g00IEg00JEg00KGS1;O5g02[F!t66Q14Q15O6O2g00M5!s<$Q!t3/NQ!t`'3S1<g00OfS1=g00P@Q1;Q1;O2S1>Q1>g00P`S1?g00Q;S1@Q1>f0g00QR!s{2O2S1AO3S1BQ!sT$RjS1Cg00SFS1D!sz%f0O3S1Eg00ScS1Fg00TAS1GQ!s%-g00TfS1HQ!s%<!sO%!s/%Hg00UKS1IO1O1S1JO1S1KO1S1LO1S1MO1!s$'S1N!s3,!s=/OO2Q!tu$V0S1PQ1OQ1F!t^-!t5&!s%$I!sZ'Q!si-2S1Rg00VMS1S!u[/TO2O2O2i202ivpB0120g00VjS1U!sM%!t61G!uZ4!t~:V!s^4!sd2!s>5!v&$W!sq5X!s73YO4S1Zg00WJS1[Q!xZ$Q1ZQ1AO3Q1?Q1CQ!x8'Q1ZO3Q!v\&Q1RQ!ut'!s?$O2O2S1\g00WeS1]!y7$g004AS1^!z_+Zg00YCS1_g00Y]S1`!t<$!v<;!s%G!xt&aO1S1b!s2%cO1S1d!uY,e!s,%f!um/g!t;RQ!vV1!s$3S1hO4S1i!v$$g00Z7S1jQ!uU?!y{/G!s21!s+%M!t47k!s5/!yd7!sG0O4S1l!ta$S1mQ!t_,Z!s:&nQ!tsB!td+!yM2!uA7!uD>WO1S1o!sc'S1p!st1O!t{+q!yy&!tdG!s2/!sw4S1rO!tv'HQ!s3%O4S1s!t/TH!uA1HQ!u?%S1t!tB5u!s1'!su-HQ!s=,O4S1v!tPNH!s84!tC2S1w!s3,!w[4!sB-O4S1x!tHK!v~5!tf8!s/+!#5z'y!tl1!s$5S1zO!w]-!s3$O4S1{!tiN!wZ2!wr8!s%%!t]D!s$'S1|!~m=!t;2!s>2!s5+J!so%}!t2=~!s7220O4S21!uqH!w8+~O1S22!sn13!yR6!sJ34O4S25!{dW!s/2!us/HQ!uf1S26!s,%7!s8,8!s,%9!sL/:!uS3!sE1;O4S2<!zlP!t5%!s$,!#4OBHQ!tr/=!sc1O4S2>!tMQ=O1S2?!sk/S2@!w]7!sJ2AO4S2B!{dT!uA26O1S2C!s~/D!t5/O1S2E!v04!|D7!sk'S2F!sg1!s;%GO4S2H!#;&'QS2I!#A$$!s$3S2JO2S2KO2Q1_Q1mQ2Kg00ZnS2LQ1nQ2JQ1:!#:$$O2O3O3O3!#?_'g00[HS2M!s4$iQ!s/&l!s/'Z!s/'q!s/'s!s/'v!s/'x!s/'{!s/&21!s/'5!s/'<!s/'>!s/'B!s/'Hg00[hQ1>O1!tj%!s$9S2NO3e!u-/\HS2OO3eO4Q1[Q1CQ1V!#Ad/YO2!xG'?Q1`g00]hS2Pg00^HS2Qf1f0O2g00^eS2RO3Q1Cf2f1O2pB1000S2SQ1C!sK%Q1`Q2PQ2Q!sG%Q2RO3S2T!sO%Q2TQ1Cf3f2!sa'g00_E!s`%f1n20010!s#$12!s-%0i211mpB0121i221n!s1$2S2!zG'2SpB1121!s+$2S2Vf0!uS%Q1:!tW$RO2S2W!te+!up+2RO3dO3i231HpB2123Q2UQ!sf%RQ1YQ!s[0!vB&!s[&!sV%O4Q1\eO4O4S2XQ1=!w4$>!v`$B!#Ev&E!}L:!{l4Y!wS&PQ2Y!sZ$eO1O2S2ZQ!#I2&!#I+$Q2HQ!#G3'2HQ1AO3S2[!#G622HO3S2\Q!s~'2Z!#G9+!sB%]!{t%^Q!#G7%Q!#G2+2H!|&$!~P%i!sV$!~a-l!sg&_!#C=/!s:%`!s:-q!s:&a!s:-s!s:&b!s:-v!s:&c!s:-x!s:&d!s:-{!s:&e!s:,21!s:&f!s:-5!s:&g!s:-<!s:&h!s:->!s:&i!s:-B!s:&j!s:-H!s:&kQ2IO2S2lO2S2mO2S2nO2S2oO2S2pO2S2qO2S2rO2S2sO2S2tO2S2uO2S2vO2S2w!#3x$2_Q2w!s/$`Q2v!s/$aQ2u!s/$bQ2t!s/$cQ2s!s/$dQ2r!s/$eQ2q!s/$fQ2p!s/$gQ2o!s/$hQ2n!s/$iQ2m!s/$jQ2lQ2LQ!u%$!#4~%2H!#4~&!s$9!yh,!#3C-2HQ!#3>%S2x!#3A%2E!yl/2GO2!|G+!sA$!|G0!sS'!|G0!sV,ZQ2G!sV1!sx'!|w22^!|w&yg00i9!#O%&jRg00keg00m9g00nMg00oZO4g010fS2z!#Ue+Q19g0125g013]g0152S2{Q2zg016JS2|O3g017\Q!s;$Q!s6&8n!s61:C!s61;Z!s6-Q1<Q2XQ2yO>g0280g02\V!#W;1!#Zm&3g01`!#WX$!#[$'g01<og01A;S2}g01A^S2~Q!#P<$g01B<Q2}Q2~Q!#PZ$O1!#6z%30g02^6g01EHf0O2S31Q19f!s[$2_9f2f1g02`Qf2!sD%2O3i242H1pB0124i252H0!s2$5!s+$3!#4x:g00_eS33!#WH&a8S34!#4L31!#4L,1!#TY721O3Q!sm&Q34!#4F,1!#TY%35!#4C61!#4C01!#4C21O3S36!#4C0!s:$7!#4C0!s:$8!#4C0!s:$9!#4C0!s:$:!#4C0!s:$;!#4C0!s:$<!#4C0!s:$=!#4C0!u#02<!s73>!s73B!s73H!s7%!#@h-S3>O2S3?O2S3@O2S3AO2S3BO2S3CO2S3DO2S3E!#4$$36Q3E!s/$7Q3D!s/$8Q3C!s/$9Q3B!s/$:Q3A!s/$;Q3@!s/$<Q3?Q2LQ3=Q3>!#3S&1!#3S6!xe,!#3I/1Q!#?a1|!xl/20!#3F,!sA$!#<g0!sS&!#3F8!sf$!sV0!sx+!#3F135eO4O4!{B>bKS3F!#<s'3FQ1FQ1aO1O2S3G!{M45!{M-5!{M95O3Q!sx'3G!{M-5!{M'H!{M75!{M15!{M35O3S3I!{M1!s:$J!{M1!s:$K!{M1!s:$L!{M1!s:$M!{M1!s:$N!{M1!s:$O!{M1!s:$P!{M1!s:$Q!{P15!{P35!{P35!{P35!{P0S3RO2S3SO2S3TO2S3UO2S3VO2S3WO2S3XO2S3YO2S3Z!{S&IQ3Z!s/$JQ3Y!s/$KQ3X!s/$LQ3W!s/$MQ3V!s/$NQ3U!s/$OQ3T!s/$PQ3S!{\$QQ3R!{\'5!#<18!xv,!{^05!{^22!x}024!#;~-3Q3F!#;N0!sS&!{^:GQ24!{^1!sx'!{^3H!{^$g00cZg00e9!{h>fUS3[!{h,[!{h$bO1S3\O2S3]!{k4B!{k-B!{k9BO3Q!s{'3]!{k-B!{k'!#EW7B!{k1B!{k3BO3S3!#EW1!s:$!#EW1!s:$!#EW1!s:$!#EW1!s:$!#EW1!s:$!#EW1!s:$!#EW1!s:$!#EW1!s:$!#EW1!s:$!#EW1!s:$!#EW1!s:$!#EW1B!{t&S3kO2S3lO2S3mO2S3nO2S3oO2S3pO2S3qO2S3rO2S3sO2S3tO2S3uO2S3v!{}&_Q3v!s/$`Q3u!s/$aQ3t!s/$bQ3s!s/$cQ3r!s/$dQ3q!s/$eQ3p!s/$fQ3o!s/$gQ3n!s/$hQ3m!s/$iQ3l!|@$jQ3k!|@'B!#EK>!yQ,!|F0B!|F3@!yX/2A!|F/@Q3[!|F1!sS&!|F:]Q2A!|F1!sx'!|F3^!#8~?Q2:!#Nn+:Q!|/%w!|/4<!|/-<!|/9<O3!ss+3w!|/-<!|/'x!|/7<!|/1<!|/3<O3S3y!|/1!s:$z!|/1!s:${!|/1!s:$|!|/1!s:$}!|/1!s:$~!|/1<O3S40!|/1!s:$1!|/1!s:$2!|/1!s:$!#8w1<!#8w2<!#8w2<!#8w,S44O2S45O2S46O2S47O2S48O2S49O2S4:O2S4;O2S4<O2S4=!{{&yQ4=!s/$zQ4!vw$3{Q4;!s/$|Q4:!s/$}Q49!s/$~Q48Q1_Q40Q47!s/$1Q46!s/$2Q45Q2LQ43Q44!{i'<!{i;!y/,!{e0<!{e3:!y6/2;!{e/:!s%$!{e/!sS&!{e:wQ2;!{e1!sx'!{e3x!{eBE!{e+!#X-7!#`Q$!#`96!sV$!#}5$4>!#X&8!#Wt'2\!t7+4>Q!#WX%4?Q!#QA/!sG-!#QA2E!#QA3E!v:<!sf$!sV0!sx+!v:24?!v:A1g!v:?!s%8!vO%K!vL5!vX4f!vX%@!vX31i!#3q+1i!#{i8iO3!tk+4@!#{i,i!#3q%4A!#3q51iQ2L!~@'i!sl&!#3q,!s72Z!s73q!s73s!s73v!s73x!s73{!s7221!s735!s73<!s73>!s73B!s73H!s7%!#g`:O2O2!#gC&iO2!}w+1i!}w01i!#L^2g!w<0h!#L^-gQ1g!#L^0!sS&!zc:@Q1h!zc1!sx'!zc3A!#C~%2akg02cF!#W/:Q30Q!#V0-dbf2f1Q32O3!#Uw$!#Uq-g02f;!sh&g00FSg01[8!#Wm-Q16Q17Q2~Q1}O1S4BQ2WO6g01\N!sM6!sE&ORo").
Qed.
  Lemma arm25_I : A_A25.A_A25_stmt RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI AI GSZ EKA.
  Proof using rc RESV.
    eapply A_A25_proof.A_A25_proof.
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
  Lemma arm26_I : A_A26.A_A26_stmt RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI AI GSZ EKA.
  Proof using rc RESV.
    eapply A_A26_proof.A_A26_proof.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
  Qed.

  Lemma arm27_I : A_A27.A_A27_stmt RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI AI GSZ EKA.
  Proof using rc RESV.
    exact (@OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.MutI.MUT27_I rc RESV ZArmsModel.ZSD ZArmsModel.ZSI EKA).
  Qed.
End MachI4.
