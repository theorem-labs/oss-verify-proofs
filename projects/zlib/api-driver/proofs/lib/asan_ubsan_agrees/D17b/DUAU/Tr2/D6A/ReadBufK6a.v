(*            (shared C5               , rules                ):                               ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths and short qualifiers only. Image values: see the RETARGET notes below (none yet = the 11-15
   values). *)
(*                         (          's piece                             ): read_buf's stack numbers on the dsl
   BOTH image, by themselves, so that a caller's budget (Both/D6A/FillWin6aA.FW_STK, the deflate_stored kit) names them
   without standing on read_buf's contract text (Both/D6A/ReadBufB6a, which names them too).
   - RB_FR6A: read_buf's frame (AddrAU.f_read_buf = <11-15 addr> `add sp,sp,-80`, both-patched.dis e786d02d l.107623);
   - RB_STK6A: the stack window a call of read_buf uses below its caller's sp: the frame and __asan_memcpy's window
     below it (Callee6a.AM_STK). adler32's 176 bytes and crc32's 144 below the frame lie inside it.
   Definitions only. *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a.
Local Open Scope Z_scope.

Definition RB_FR6A : Z := 80.
Definition RB_STK6A : Z := RB_FR6A + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK.
