(*              (          , C' gate): split into ZdInitRawHzU0 .. ZdInitRawHzU3 at segment boundaries (the 240 s
   cap); this file re-exports them, every old name a Notation for its part's. The original header:
           (C2, deflateInit2_ at a hook kind;          ): ZdInitRawU's layer A segments generic in the hook kind: the
   z_stream's two hook pointers za / zf and the bytes deflateInit2_ never stores (j0: offsets 0 .. 64 but msg, j1: 88 ..
   112) are parameters, so one walk serves dsl.c's fresh stream (fa hooks, zeros) and compress2's (zcalloc / zcfree
   installed by segment 0's branch, junk). The segments after the hook checks (0b, 1 .. 5, the failure tail) with
   ZdInitRawU's bodies (                ); the hook-free pieces (di_frame, di_x .. di_ok, di_pieces, the arithmetic
   lemmas, init2_ret, init2_seg1_null, init2_seg6) are ZdInitRawU's own. Segment 0 (the entry and the hook checks) is
   per hook kind: ZdInitRawU's for fa, ZdInitRawZcU's install branch for zc. NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require Export ZdInitRawHzU0 ZdInitRawHzU1 ZdInitRawHzU2 ZdInitRawHzU3.

Notation zs_msg0_hz := ZdInitRawHzU0.zs_msg0_hz (only parsing).
Notation zs_st_hz := ZdInitRawHzU0.zs_st_hz (only parsing).
Notation zs_fail_hz := ZdInitRawHzU0.zs_fail_hz (only parsing).
Notation init2_seg0b_hz := ZdInitRawHzU0.init2_seg0b_hz (only parsing).
Notation init2_seg1b_hz := ZdInitRawHzU0.init2_seg1b_hz (only parsing).
Notation init2_seg2_hz := ZdInitRawHzU1.init2_seg2_hz (only parsing).
Notation init2_seg3_hz := ZdInitRawHzU1.init2_seg3_hz (only parsing).
Notation init2_seg4_hz := ZdInitRawHzU2.init2_seg4_hz (only parsing).
Notation init2_fail_hz := ZdInitRawHzU2.init2_fail_hz (only parsing).
Notation init2_seg5_hz := ZdInitRawHzU3.init2_seg5_hz (only parsing).
