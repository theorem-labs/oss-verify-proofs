(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtImageB — the round-trip harness's ASan + UBSan ("both") image for the walks of the harness's own code
      (G-W;           ,           ).  A walk of this image says [Notation psegs := RtImageB.rtb_psegs].  UBSan's
      checks trap with [unimp]; ASan's checks read the shadow at (a >> 3) + SHB, SHB read through the GOT cell
      [rtb_got_shadow] from [rtb_shadow_dyn] (kit: RtKitA / RtKitA2).
                        (the B foundation,           s3): at 1.4.  The image is the 1.4 combined one
      (                     , zlib-99kb's Tgt_compress_roundtrip_full_fuzzer_both).  The harness code is the 1.3.1
      code moved by +0x5c (                 img-asanubsan131.dis vs img-asanubsan14.dis over         ..        :
      1926 instructions equal, 580 differ only in a branch target, 24 only in an auipc-relative offset).  So every
      entry below is its 1.3.1 value + 0x5c, as are malloc and free.  The GOT cell of the shadow offset is        
      (rt_u8's auipc a1,0x3c / ld a1,-1424(a1) at        ); the image's 8 bytes there are        . *)

From Stdlib Require Import ZArith NArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  AsanUbsan.World.Tgt_compress_roundtrip_full_fuzzer_both.

Definition rtb_psegs : list Segment := Tgt_compress_roundtrip_full_fuzzer_both.M.loaded_segments.

(** The harness's functions in this image (1.3.1:                                   , then + 0x5c; rt_zfree is the
    copy right after rt_zalloc). *)
Definition rtb_zalloc_entry := 0x85454%Z.
Definition rtb_zfree_entry := 0x85490%Z.
Definition rtb_xmalloc_entry := 0x85498%Z.
Definition rtb_u8_entry := 0x854c8%Z.
Definition rtb_take_entry := 0x8559c%Z.
Definition rtb_settings_decode_entry := 0x85678%Z.
Definition rtb_piece_entry := 0x85a80%Z.
Definition rtb_entry_entry := 0x85b14%Z.
Definition rtb_run_init_entry := 0x86c9c%Z.
Definition rtb_deflate_step_entry := 0x86f94%Z.
Definition rtb_stream_done_entry := 0x8762c%Z.
Definition rtb_run_end_entry := 0x87748%Z.
Definition rtb_inflate_call_entry := 0x877fc%Z.
Definition rtb_module_ctor_entry := 0x87d64%Z.
Definition rtb_module_dtor_entry := 0x87d9c%Z.

(** Callees outside the harness, and the shadow offset's cells, in this image. *)
Definition rtb_malloc := 0x578f4%Z.
Definition rtb_free := 0x578f0%Z.
Definition rtb_got_shadow := 0xc1230%Z.
Definition rtb_shadow_dyn := 0xca178%Z.
