(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Checksum Require DirectBytes.
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Checksum Require Import Direct.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec Hoare FuzzMem RefMemcpyLib Frame.

Definition instance : runtime :=
  Build_runtime PropExec.getr Hoare.ret_ok PropExec.rdn FuzzMem.bytes_at
    PropExec.seg_rom
    (DirectBytes.pack PropExec.seg_rom FuzzMem.bytes_at FuzzMem.byte_at
      FuzzMem.bytes_at_S FuzzMem.bytes_at_length FuzzMem.bytes_at_range FuzzMem.byte_at_rdn)
    (DirectBytes.unpack PropExec.seg_rom FuzzMem.bytes_at FuzzMem.byte_at
      FuzzMem.bytes_at_S FuzzMem.bytes_at_length FuzzMem.byte_at_rdn)
    RefMemcpyLib.keeps_cs Frame.frame_mod FuzzMem.bytes_at_length
    (fun m n base k H x E => proj1 H x (conj E I)).
