(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Checksum Require ShadowBytes.
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Checksum Require Import Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Frame Mem MState PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Shadow ExecF.

Definition instance : runtime :=
  Build_runtime Frame.mkR MState.ret_pc PropExec.seg_rom Mem.mem_inv
    Frame.stk Frame.wmono ExecF.rng asan_ubsan_agrees.LibA.Shadow.KHIGH
    (ShadowBytes.monitor asan_ubsan_agrees.LibA.Shadow.gran_ok ExecF.rng)
    (ShadowBytes.below_stack asan_ubsan_agrees.LibA.Shadow.gran_ok ExecF.rng) ExecF.mstepsF.
