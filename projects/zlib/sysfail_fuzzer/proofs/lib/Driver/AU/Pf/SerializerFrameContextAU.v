(* SPDX-License-Identifier: MIT *)
From Stdlib Require Export ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Export BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Export AddrEval Tac Image ZBridge Walk Arr SysStep RunConst Frame Mem MState Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Export ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Export FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Export DAUSImg ShadowA StackA LayoutA RTlsA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export GzqLeaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Export ser_gz_raw_SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFake_iface.
Abbreviation wz z := (Z_to_bv 64 z).
Abbreviation mem := (word -> option byte).
Abbreviation fb f := (ABase.mkABlock (ABase.ABFake 3) f (AFake_iface.fk_fsize 3)).
