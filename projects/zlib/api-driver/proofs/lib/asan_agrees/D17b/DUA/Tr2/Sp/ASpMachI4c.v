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
             (conj CrcA_z.crc32_z_proofA (conj CrcA_z.crc32_z_null_proofA (conj CrcA_z.crc32_proofA
             (conj CrcA_z.crc32_null_proofA (conj CrcA_comb.crc32_combine_proofA (conj CrcA_gen.crc32_combine_gen_proofA
             (conj CrcA_cop.crc32_combine_op_proofA (conj AdlA_closed.adler32_z_A (conj AdlA_closed.adler32_z_null_A
             (conj AdlA_closed.adler32_A (conj AdlA_closed.adler32_null_A AdlA_closed.adler32_combine_A)))))))))))).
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
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_infwAllI.inflate_all_okI rc RESV) as INFW.
    eapply A_A20_proof.A_A20_proof.
    1: first [ exact INFW | closeA ].
    1: first [ exact INFW | closeA ].
    1: first [ exact INFW | closeA ].
    1: first [ exact INFW | closeA ].
    1: first [ exact INFW | closeA ].
    1: first [ exact INFW | closeA ].
    1: first [ exact INFW | closeA ].
    1: first [ exact INFW | closeA ].
    1: first [ exact INFW | closeA ].
    1: first [ exact INFW | closeA ].
    1: first [ exact INFW | closeA ].
    1: first [ exact INFW | closeA ].
    1: first [ exact INFW | closeA ].
    1: first [ exact INFW | closeA ].
    1: first [ exact INFW | closeA ].
    1: first [ exact INFW | closeA ].
    1: first [ exact INFW | closeA ].
    1: first [ exact INFW | closeA ].
    1: first [ exact INFW | closeA ].
    1: first [ exact INFW | closeA ].
    1: first [ exact INFW | closeA ].
    1: first [ exact INFW | closeA ].
    1: first [ exact INFW | closeA ].
    1: first [ exact INFW | closeA ].
    1: first [ exact INFW | closeA ].
    1: first [ exact INFW | closeA ].
    1: first [ exact INFW | closeA ].
    1: first [ exact INFW | closeA ].
    1: first [ exact INFW | closeA ].
    1: first [ exact INFW | closeA ].
    1: first [ exact INFW | closeA ].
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
    eapply A_A22_proof.A_A22_proof.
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
    1: closeA.
    1: closeA.
  Qed.
  Lemma arm23_I : A_A23.A_A23_stmt RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI AI GSZ EKA.
  Proof using rc RESV.
    eapply A_A23_proof.A_A23_proof with (tkI := 2) (STKI := A_icwStmt.ICOPY_STK_A)
                                        (TRSI := [[ABase.AFREE_PC; A_icStmt.A_IC_RA_ZF]]).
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
  Lemma arm24_I : A_A24.A_A24_stmt RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI AI GSZ EKA.
  Proof using rc RESV.
    eapply A_A24_proof.A_A24_proof.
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
    1: closeA.
    1: closeA.
    1: closeA.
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
