(** * W5H.U.Z_defl_ifaceGw — the deflate walks' contracts at every deflateInit2 geometry AND at wrap 2, on the
      UBSan round-trip image (                  , the W5H twin of plain                     ).

    The four statements are the token 3-way merge (                    , proposal                          ) of plain
    W5R/P/Z_defl_ifaceG -> W5G/P/Z_defl_ifaceGw onto mmap-port's U pkg-w5v-r1b Z_defl_ifaceG: the `ds_wrap d <> 2`
    premises are gone (plain W5G's change); the rest is the U interface.  They shadow pkg Z_defl_ifaceG's four
    statements of the same names for every W5H G text that imports this file after it.  The stack constants
    (Z_STORED_STACK, Z_FILLWIN_STACKG, Z_SLOW_STACK, Z_FAST_STACK) are the U ones: at wrap 2 read_buf calls the U
    crc32_z (       , a leaf with a 112-byte frame), under the adler32_z path's 128, so the U depths do not grow.
    NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_defl_iface2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zg_fast_fe.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_trees_ifaceG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_ifaceG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5H.U.Zg_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5H.U.Zg_defl_iface2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface DeflateState DeflateLz DeflateBlk Deflate DeflateSafe Trees FillWinModel SendModel RefDeflFast6 RefDeflSlow6 RefDeflStored7 RefDeflSafeS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Local Notation psegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(** pkg Z_defl_ifaceG's [fill_window_stmtgG] at wrap 2. *)
Definition fill_window_stmtgG : Prop := forall (L : dlay) (WS HS LB : Z) (d : deflate_state) (inp : list Z) (nout lo : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  DREPG m L d -> dszG d WS HS LB -> din m L inp -> din_tie inp d -> mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) ->
  lo <= bv_unsigned sp - Z_FILLWIN_STACKG -> bv_unsigned sp mod 16 = 0 -> dlay_belowG L WS HS LB lo (bv_unsigned sp) ->
  dio_sepG L WS HS LB (zlength inp) nout lo -> fw_wf WS HS d -> cs_avail_in (ds_strm d) < 2^31 ->
  - 2 ^ 62 <= ds_block_start d < 2 ^ 62 -> a0 = wz (dl_As L) ->
  evt psegs (fill_window_postG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L WS HS LB d inp lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz Z_FILL_WINDOW) fc None m (seg_rom psegs)).

(** pkg Z_defl_ifaceG's [deflate_slow_stmtgG] at wrap 2. *)
Definition deflate_slow_stmtgG : Prop := forall (L : dlay) (WS HS LB : Z) (d : deflate_state) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  DREPG m L d -> dszG d WS HS LB -> din m L inp -> din_tie inp d -> dout m L rest0 (ds_strm d) -> mem_inv psegs m -> relro_clean m ->
  stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - Z_SLOW_STACK -> bv_unsigned sp mod 16 = 0 ->
  dlay_belowG L WS HS LB lo (bv_unsigned sp) -> dio_sepG L WS HS LB (zlength inp) (Z.of_nat (length rest0)) lo ->
  slow_safe d flush -> 0 <= flush <= 5 ->
  - 2 <= ds_wrap d <= 2 ->  (*                   (          s4): as deflate_fast_stmtgG below; ASan W5G/P Z_defl_ifaceGw l.61 *)
  cs_avail_in (ds_strm d) < 2^31 -> 0 <= cs_avail_out (ds_strm d) < 2^31 ->
  (length (cs_out_rev (ds_strm (fst (deflate_slow d flush)))) <= length rest0)%nat ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_iface.sbs_ok (lz_fuel d) d flush ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_iface.slow_fe d flush ->
  a0 = wz (dl_As L) -> a1 = wz flush ->
  evt psegs (deflate_slow_postG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L WS HS LB d flush inp rest0 lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz Z_DEFLATE_SLOW) fc None m (seg_rom psegs)).

(** pkg Z_defl_ifaceG's [deflate_fast_stmtgG] at wrap 2. *)
Definition deflate_fast_stmtgG : Prop := forall (L : dlay) (WS HS LB : Z) (d : deflate_state) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  DREPG m L d -> dszG d WS HS LB -> din m L inp -> din_tie inp d -> dout m L rest0 (ds_strm d) -> mem_inv psegs m -> relro_clean m ->
  stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - Z_FAST_STACK -> bv_unsigned sp mod 16 = 0 ->
  dlay_belowG L WS HS LB lo (bv_unsigned sp) -> dio_sepG L WS HS LB (zlength inp) (Z.of_nat (length rest0)) lo ->
  fast_safe d flush -> 0 <= flush <= 5 ->
  - 2 <= ds_wrap d <= 2 ->  (*                   (          s4): 1.4's FLUSH_BLOCK finish test reads wrap; the range only, as ASan W5G/P Z_defl_ifaceGw l.80 (mmap-port fb14) *)
  cs_avail_in (ds_strm d) < 2^31 -> 0 <= cs_avail_out (ds_strm d) < 2^31 ->
  (length (cs_out_rev (ds_strm (fst (deflate_fast d flush)))) <= length rest0)%nat ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zg_fast_fe.fbs_ok (lz_fuel d) d flush ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zg_fast_fe.fast_fe d flush ->
  a0 = wz (dl_As L) -> a1 = wz flush ->
  evt psegs (deflate_fast_postG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L WS HS LB d flush inp rest0 lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz Z_DEFLATE_FAST) fc None m (seg_rom psegs)).

(** pkg Z_defl_ifaceG's [deflate_stored_stmtG] at wrap 2 (the pending buffer is [4 * LB] bytes). *)
Definition deflate_stored_stmtG : Prop := forall (L : dlay) (WS HS LB : Z) (d : deflate_state) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  DREPG m L d -> dszG d WS HS LB -> din m L inp -> din_tie inp d -> dout m L rest0 (ds_strm d) -> mem_inv psegs m ->
  stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - Z_STORED_STACK -> bv_unsigned sp mod 16 = 0 ->
  dlay_belowG L WS HS LB lo (bv_unsigned sp) -> dio_sepG L WS HS LB (zlength inp) (Z.of_nat (length rest0)) lo ->
  st_entry d -> 0 <= flush <= 5 -> ds_pending_buf_size d = 4 * LB -> cs_avail_in (ds_strm d) < 2^31 ->
  0 <= cs_avail_out (ds_strm d) < 2^31 -> (length (cs_out_rev (ds_strm (fst (deflate_stored d flush)))) <= length rest0)%nat ->
  a0 = wz (dl_As L) -> a1 = wz flush ->
  evt psegs (deflate_stored_postG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L WS HS LB d flush inp rest0 lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz Z_DEFLATE_STORED) fc None m (seg_rom psegs)).
