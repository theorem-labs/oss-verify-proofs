(*              (          , C' gate): split into ZdInitRawU0 .. ZdInitRawU4 at segment boundaries (the 240 s
   cap); this file re-exports them, every old name a Notation for its part's. The original header:
                (Part D,           ): deflateInit2_ on the {02, 13, 14} UBSan image, LAYER A (                    ):
   the body of deflateInit2_ as raw walks, segment by segment, each ending in a continuation at the next call (the five
   zalloc calls through strm->zalloc, deflateEnd, the tail jump to deflateReset). Memory and registers only; the model
   (Deflate.deflateInit2_m under zliftD) is layer C. Addresses through AddrU only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Export ZdInitRawU0 ZdInitRawU1 ZdInitRawU2 ZdInitRawU3 ZdInitRawU4.

Notation swrap_id32 := ZdInitRawU0.swrap_id32 (only parsing).
Notation negw_small := ZdInitRawU0.negw_small (only parsing).
Notation zs_fresh := ZdInitRawU0.zs_fresh (only parsing).
Notation zs_msg0 := ZdInitRawU0.zs_msg0 (only parsing).
Notation di_frame := ZdInitRawU0.di_frame (only parsing).
Notation init2_seg0b := ZdInitRawU0.init2_seg0b (only parsing).
Notation di_ok_facts := ZdInitRawU0.di_ok_facts (only parsing).
Notation init2_seg0 := ZdInitRawU0.init2_seg0 (only parsing).
Notation init2_ret := ZdInitRawU0.init2_ret (only parsing).
Notation di_pieces := ZdInitRawU0.di_pieces (only parsing).
Notation firstn_add' := ZdInitRawU0.firstn_add' (only parsing).
Notation sl_cat := ZdInitRawU0.sl_cat (only parsing).
Notation di_pieces_split := ZdInitRawU0.di_pieces_split (only parsing).
Notation zs_st := ZdInitRawU1.zs_st (only parsing).
Notation di_x := ZdInitRawU1.di_x (only parsing).
Notation di_s1 := ZdInitRawU1.di_s1 (only parsing).
Notation sllw_1 := ZdInitRawU1.sllw_1 (only parsing).
Notation sllw_128 := ZdInitRawU1.sllw_128 (only parsing).
Notation hshift_val := ZdInitRawU1.hshift_val (only parsing).
Notation init2_seg1_null := ZdInitRawU1.init2_seg1_null (only parsing).
(* zlib 1.4 (                 ): segment 1 is the pair around 1.4's memset of the fresh block (ZdInitRawU1) *)
Notation zb14 := ZdInitRawU1.zb14 (only parsing).
Notation init2_seg1a := ZdInitRawU1.init2_seg1a (only parsing).
Notation init2_seg1b := ZdInitRawU1.init2_seg1b (only parsing).
Notation di_s2 := ZdInitRawU2.di_s2 (only parsing).
Notation di_s3 := ZdInitRawU2.di_s3 (only parsing).
Notation di_s4 := ZdInitRawU2.di_s4 (only parsing).
Notation sllw_64 := ZdInitRawU2.sllw_64 (only parsing).
Notation sx32_small := ZdInitRawU2.sx32_small (only parsing).
Notation shl1_range := ZdInitRawU2.shl1_range (only parsing).
Notation init2_seg2 := ZdInitRawU2.init2_seg2 (only parsing).
Notation init2_seg3 := ZdInitRawU2.init2_seg3 (only parsing).
Notation init2_seg4 := ZdInitRawU3.init2_seg4 (only parsing).
Notation zx32_lbs := ZdInitRawU3.zx32_lbs (only parsing).
Notation pbs_val := ZdInitRawU3.pbs_val (only parsing).
Notation lbs_range := ZdInitRawU3.lbs_range (only parsing).
Notation symend_val := ZdInitRawU3.symend_val (only parsing).
Notation di_s5 := ZdInitRawU4.di_s5 (only parsing).
Notation di_ok := ZdInitRawU4.di_ok (only parsing).
Notation zs_fail := ZdInitRawU4.zs_fail (only parsing).
Notation init2_fail := ZdInitRawU4.init2_fail (only parsing).
Notation init2_seg5 := ZdInitRawU4.init2_seg5 (only parsing).
Notation init2_seg6 := ZdInitRawU4.init2_seg6 (only parsing).
