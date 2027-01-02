(*                      (   , claim                       ;           's (A)        /       ): r2 port of        
   D17b/AU21e/CkA/CkAImg.v (replay count 0) to D17b/DUA/Tr2/AU21e/CkA/CkAImg.v for the r2 ASan pin          
      , ONE copy: the 11-15 text's lines 16-120 (asegs, a_init_pc, a_phdrs, the a_*_lo / a_*_hi bounds, asan_reserved,
   reservedZ_asan, segments_reserved_asan, reserved_top_asan, a_seg_flags, a_find_segment_1, a_ro_addr, ref_find_segment_none,
   ref_ro_addr_false, ref_memory_read_none, ref_wview_overlay, ref_seg_rom_none, ref_mrd_overlay, rng_aimg) are the SAME names
   as the r2 vocabulary's D17b/DUA/Tr2/AsanW/AImg (same material Tgt_checksum_fuzzer_dsl_asan, r2 bounds), so they are NOT
   restated: this file Exports AImg and keeps only its own part, the checksum functions' entry pcs (               AddrA
   names kept, r2 has every one).
   DROPPED (          's YES       , row in                          ): ACK_FUZZ, the 11-15 checksum fuzzer's entry; the r2
   api-driver pin has no fuzzer entry (readelf: 0 LLVMFuzzerTestOneInput). (              had also mis-read its
   sec_text_lo offset as a function address; fixed in the tool        ) *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import PropExec MState Mem Image.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Export AImg.   (* asegs .. rng_aimg: the one copy *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(** the entry pcs of the checksum functions on the r2 ASan pin *)
Definition ACK_CRC32Z    : Z := AddrA.f_crc32_z.
Definition ACK_CRC32     : Z := AddrA.f_crc32.
Definition ACK_COMBINE   : Z := AddrA.f_crc32_combine.
Definition ACK_GEN       : Z := AddrA.f_crc32_combine_gen.
Definition ACK_OP        : Z := AddrA.f_crc32_combine_op.
Definition ACK_ADLER32Z  : Z := AddrA.f_adler32_z.
Definition ACK_ADLER32   : Z := AddrA.f_adler32.
Definition ACK_ADLCOMB   : Z := AddrA.f_adler32_combine.
(** the runtime entries the checksum walks reach on a failed check *)
Definition ACK_REPORT_LOAD1 : Z := AddrA.f___asan_report_load1.
Definition ACK_REPORT_LOAD4 : Z := AddrA.f___asan_report_load4.
Definition ACK_ASSERT_FAIL  : Z := AddrA.f___assert_fail.
