(* ZIB_A, arm group LEN (g-residue,           ): IbA_LenFast2a's lf_pre_b in its own file (at 1.3.1 the leg with
   whave < wsize: whave = wsize - left stored before the call).
   zlib 1.4 (unit-d           ): that leg is gone. inflateBack no longer updates whave before inflate_fast
   (spec/zmodel/InfBack.v l.204: "at 1.4: [RESTORE(); inflate_fast(strm, wsize); LOAD();], the whave update gone";
   J6BP/IbA_LenFast1p.lf_s keeps whave), and the 1.4 code has no whave / wsize compare between LEN's entry + 0x14d4
   and `jal inflate_fast` (+ 0x15ac). So both cases of the old split are IbA_LenFast2a.lf_pre_a; lf_pre_b is kept
   as its name only (no text outside J6BA / ZIBA cites it). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_LenFast2a.

Definition lf_pre_b := @lf_pre_a.
