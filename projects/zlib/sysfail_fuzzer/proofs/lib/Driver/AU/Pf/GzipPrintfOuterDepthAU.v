(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzWriteDSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintfInnerSpecAU.
Open Scope Z_scope.
Definition depth:=GzWriteDSAU.GZPRINTF_FRAME_AU+16+Z.max 4096 GzipPrintfInnerSpecAU.depth.
