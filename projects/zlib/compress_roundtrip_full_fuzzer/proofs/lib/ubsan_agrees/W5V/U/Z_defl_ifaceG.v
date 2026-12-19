(* W5V U statements (mmap-port           ,                             ):        's W5U -> W5V statement edits carried to the G forms (block_start range for fill_window; sbs_ok / slow_fe for deflate_slow; fbs_ok / fast_fe for deflate_fast; 48 bytes of stack for _tr_stored_block). *)
(* W5V (mmap-port           , the UBSan bridge): from W5R/P/Z_defl_ifaceG.v md5                                  by                             (module paths W5R.P -> W5V.U, W5P.P -> W5U.U, W5P.MallocP -> W5U.MallocU; the round-trip image -> RtImageU). *)
(** * W5R.P.Z_defl_ifaceG — the deflate walks' contracts at every deflateInit2 geometry (mmap-port,           ;
      geometry pin, kit gap: the FROZEN statements        's geometry units prove; beside Z_defl_iface /
      Zg_defl_iface / Zg_defl_iface2, whose statements are unchanged)

    Each [*_stmtG] is the old statement with: the sizes [WS HS LB] quantified after the layout; [DREP m L d]
    replaced by [DREPG m L d -> dszG d WS HS LB]; [dlay_below] / [dio_sep] by their G forms; [fw_wf 32768 32768] by
    [fw_wf WS HS]; the pins [ds_w_size d = 32768], [ds_hash_size d = 32768], [ds_lit_bufsize d = 16384] dropped
    (they are [dszG]); 65536-byte pending buffers as [4 * LB].  Each [*_postG] is the old post with the footprint's
    window / prev / head / pending blocks at [2 * WS] / [2 * WS] / [2 * HS] / [4 * LB] and [DREPG] + [dszG] at the
    end state.  deflate_in's statements wait on the path files (the [ds_w_bits = 15] pins).  NEW. *)

(* Modified by Theorem Labs, 2026-12. Share the stream return and frame rules. *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Contracts.Stream Require ReturnFrame.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface DeflateState DeflateLz DeflateBlk Deflate DeflateSafe Trees FillWinModel SendModel RefDeflFast6 RefDeflSlow6 RefDeflStored7 RefDeflSafeS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Local Notation psegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).

(* ------------------------------------------------------------------------- *)
(* fill_window                                                               *)
(* ------------------------------------------------------------------------- *)

Definition fill_window_postG (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (L : dlay) (WS HS LB : Z) (d : deflate_state) (inp : list Z) (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ ReturnFrame.post
       (ReturnFrame.direct outside munch (fun _ _ _ H => H)
         [(lo, bv_unsigned sp); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + DS_SIZE); (dl_Aw L, dl_Aw L + 2 * WS);
              (dl_Ap L, dl_Ap L + 2 * WS); (dl_Ah L, dl_Ah L + 2 * HS)] m m'
         (wmono psegs m m') (mem_inv psegs m'))
       (stk psegs m' lo (bv_unsigned sp) /\
        ReturnFrame.window (DREPG m' L) (Some (dszG (fill_window d) WS HS LB /\ din m' L inp)) (fill_window d)).

(** Z_defl_iface's [fill_window_stmt] (avail_in at most 1, insert 0). *)
Definition fill_window_stmtG : Prop :=
  forall (L : dlay) (WS HS LB : Z) (d : deflate_state) (inp : list Z) (nout lo : Z)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
  DREPG m L d -> dszG d WS HS LB -> din m L inp -> din_tie inp d -> mem_inv psegs m ->
  stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - Z_FILLWIN_STACK -> bv_unsigned sp mod 16 = 0 ->
  dlay_belowG L WS HS LB lo (bv_unsigned sp) -> dio_sepG L WS HS LB (zlength inp) nout lo ->
  fw_wf WS HS d -> ds_insert d = 0 -> ds_wrap d <> 2 -> cs_avail_in (ds_strm d) <= 1 ->
  - 2 ^ 62 <= ds_block_start d < 2 ^ 62 ->
  a0 = wz (dl_As L) ->
  evt psegs (fill_window_postG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L WS HS LB d inp lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_FILL_WINDOW) fc None m (seg_rom psegs)).

(** Zg_defl_iface's [fill_window_stmtg] (the general one the fill_window walk proves). *)
Definition fill_window_stmtgG : Prop :=
  forall (L : dlay) (WS HS LB : Z) (d : deflate_state) (inp : list Z) (nout lo : Z)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
  DREPG m L d -> dszG d WS HS LB -> din m L inp -> din_tie inp d -> mem_inv psegs m ->
  stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - Z_FILLWIN_STACKG -> bv_unsigned sp mod 16 = 0 ->
  dlay_belowG L WS HS LB lo (bv_unsigned sp) -> dio_sepG L WS HS LB (zlength inp) nout lo ->
  fw_wf WS HS d -> ds_wrap d <> 2 -> cs_avail_in (ds_strm d) < 2^31 ->
  - 2 ^ 62 <= ds_block_start d < 2 ^ 62 ->
  a0 = wz (dl_As L) ->
  evt psegs (fill_window_postG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L WS HS LB d inp lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_FILL_WINDOW) fc None m (seg_rom psegs)).

(* ------------------------------------------------------------------------- *)
(* deflate_slow / deflate_fast / deflate_stored                              *)
(* ------------------------------------------------------------------------- *)

Definition deflate_slow_postG (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (L : dlay) (WS HS LB : Z) (d : deflate_state) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (ReturnFrame.status bs_code (deflate_slow d flush)) a1 a2 a3 a4 a5 a6 a7
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ ReturnFrame.post
       (ReturnFrame.direct outside munch (fun _ _ _ H => H)
         [(lo, bv_unsigned sp); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + DS_SIZE); (dl_Aw L, dl_Aw L + 2 * WS);
              (dl_Ap L, dl_Ap L + 2 * WS); (dl_Ah L, dl_Ah L + 2 * HS); (dl_Ab L, dl_Ab L + 4 * LB);
              (dl_NO L, dl_NO L + Z.of_nat (length rest0))] m m'
         (wmono psegs m m') (mem_inv psegs m'))
       (stk psegs m' lo (bv_unsigned sp) /\
        ReturnFrame.block (DREPG m' L)
          (fun next => dszG next WS HS LB /\ din m' L inp /\ dout m' L rest0 (ds_strm next))
          None (deflate_slow d flush)).

(** Z_defl_iface's [deflate_slow_stmt]. *)
Definition deflate_slow_stmtG : Prop :=
  forall (L : dlay) (WS HS LB : Z) (d : deflate_state) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
  DREPG m L d -> dszG d WS HS LB -> din m L inp -> din_tie inp d -> dout m L rest0 (ds_strm d) -> mem_inv psegs m ->
  relro_clean m ->
  stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - Z_SLOW_STACK -> bv_unsigned sp mod 16 = 0 ->
  dlay_belowG L WS HS LB lo (bv_unsigned sp) -> dio_sepG L WS HS LB (zlength inp) (Z.of_nat (length rest0)) lo ->
  slow_safe d flush -> (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
  ds_insert d = 0 -> ds_wrap d <> 2 ->
  cs_avail_in (ds_strm d) <= 1 -> 0 <= cs_avail_out (ds_strm d) < 2^31 ->
  (length (cs_out_rev (ds_strm (fst (deflate_slow d flush)))) <= length rest0)%nat ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_iface.sbs_ok (lz_fuel d) d flush -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_iface.slow_fe d flush ->
  a0 = wz (dl_As L) -> a1 = wz flush ->
  evt psegs (deflate_slow_postG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L WS HS LB d flush inp rest0 lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_DEFLATE_SLOW) fc None m (seg_rom psegs)).

(** Zg_defl_iface's [deflate_slow_stmtg]. *)
Definition deflate_slow_stmtgG : Prop :=
  forall (L : dlay) (WS HS LB : Z) (d : deflate_state) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
  DREPG m L d -> dszG d WS HS LB -> din m L inp -> din_tie inp d -> dout m L rest0 (ds_strm d) -> mem_inv psegs m ->
  relro_clean m ->
  stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - Z_SLOW_STACK -> bv_unsigned sp mod 16 = 0 ->
  dlay_belowG L WS HS LB lo (bv_unsigned sp) -> dio_sepG L WS HS LB (zlength inp) (Z.of_nat (length rest0)) lo ->
  slow_safe d flush -> 0 <= flush <= 5 ->
  - 2 <= ds_wrap d <= 2 ->  (*                   (          s4): as deflate_fast_stmtgG below; ASan W5G/P Z_defl_ifaceGw l.61; right after the flush range, as mmap-port's Hf_stmtG / Rl_stmtG and plain ZL2D6 *)
  ds_wrap d <> 2 ->
  cs_avail_in (ds_strm d) < 2^31 -> 0 <= cs_avail_out (ds_strm d) < 2^31 ->
  (length (cs_out_rev (ds_strm (fst (deflate_slow d flush)))) <= length rest0)%nat ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_iface.sbs_ok (lz_fuel d) d flush -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_iface.slow_fe d flush ->
  a0 = wz (dl_As L) -> a1 = wz flush ->
  evt psegs (deflate_slow_postG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L WS HS LB d flush inp rest0 lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_DEFLATE_SLOW) fc None m (seg_rom psegs)).

Definition deflate_fast_postG (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (L : dlay) (WS HS LB : Z) (d : deflate_state) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (ReturnFrame.status bs_code (deflate_fast d flush)) a1 a2 a3 a4 a5 a6 a7
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ ReturnFrame.post
       (ReturnFrame.direct outside munch (fun _ _ _ H => H)
         [(lo, bv_unsigned sp); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + DS_SIZE); (dl_Aw L, dl_Aw L + 2 * WS);
              (dl_Ap L, dl_Ap L + 2 * WS); (dl_Ah L, dl_Ah L + 2 * HS); (dl_Ab L, dl_Ab L + 4 * LB);
              (dl_NO L, dl_NO L + Z.of_nat (length rest0))] m m'
         (wmono psegs m m') (mem_inv psegs m'))
       (stk psegs m' lo (bv_unsigned sp) /\
        ReturnFrame.block (DREPG m' L)
          (fun next => dszG next WS HS LB /\ din m' L inp /\ dout m' L rest0 (ds_strm next))
          None (deflate_fast d flush)).

(** Zg_defl_iface2's [deflate_fast_stmtg]. *)
Definition deflate_fast_stmtgG : Prop :=
  forall (L : dlay) (WS HS LB : Z) (d : deflate_state) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
  DREPG m L d -> dszG d WS HS LB -> din m L inp -> din_tie inp d -> dout m L rest0 (ds_strm d) -> mem_inv psegs m ->
  relro_clean m ->
  stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - Z_FAST_STACK -> bv_unsigned sp mod 16 = 0 ->
  dlay_belowG L WS HS LB lo (bv_unsigned sp) -> dio_sepG L WS HS LB (zlength inp) (Z.of_nat (length rest0)) lo ->
  fast_safe d flush -> 0 <= flush <= 5 ->
  - 2 <= ds_wrap d <= 2 ->  (*                   (          s4): 1.4's FLUSH_BLOCK finish test reads wrap; the range only, as ASan W5G/P Z_defl_ifaceGw l.80 (mmap-port fb14: no wrap <> 0); right after the flush range, as mmap-port's Hf_stmtG / Rl_stmtG and plain ZL2D6 *)
  ds_wrap d <> 2 ->
  cs_avail_in (ds_strm d) < 2^31 -> 0 <= cs_avail_out (ds_strm d) < 2^31 ->
  (length (cs_out_rev (ds_strm (fst (deflate_fast d flush)))) <= length rest0)%nat ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zg_fast_fe.fbs_ok (lz_fuel d) d flush -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zg_fast_fe.fast_fe d flush ->
  a0 = wz (dl_As L) -> a1 = wz flush ->
  evt psegs (deflate_fast_postG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L WS HS LB d flush inp rest0 lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_DEFLATE_FAST) fc None m (seg_rom psegs)).

Definition deflate_stored_postG (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (L : dlay) (WS HS LB : Z) (d : deflate_state) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (ReturnFrame.status bs_code (deflate_stored d flush)) a1 a2 a3 a4 a5 a6 a7
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ ReturnFrame.post
       (ReturnFrame.direct outside munch (fun _ _ _ H => H)
         [(lo, bv_unsigned sp); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + DS_SIZE); (dl_Aw L, dl_Aw L + 2 * WS);
              (dl_Ap L, dl_Ap L + 2 * WS); (dl_Ah L, dl_Ah L + 2 * HS); (dl_Ab L, dl_Ab L + 4 * LB);
              (dl_NO L, dl_NO L + Z.of_nat (length rest0))] m m'
         (wmono psegs m m') (mem_inv psegs m'))
       (stk psegs m' lo (bv_unsigned sp) /\
        ReturnFrame.block (DREPG m' L)
          (fun next => dszG next WS HS LB /\ din m' L inp /\ dout m' L rest0 (ds_strm next))
          None (deflate_stored d flush)).

(** Zg_defl_iface's [deflate_stored_stmt] (the pending buffer is [4 * LB] bytes). *)
Definition deflate_stored_stmtG : Prop :=
  forall (L : dlay) (WS HS LB : Z) (d : deflate_state) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
  DREPG m L d -> dszG d WS HS LB -> din m L inp -> din_tie inp d -> dout m L rest0 (ds_strm d) -> mem_inv psegs m ->
  stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - Z_STORED_STACK -> bv_unsigned sp mod 16 = 0 ->
  dlay_belowG L WS HS LB lo (bv_unsigned sp) -> dio_sepG L WS HS LB (zlength inp) (Z.of_nat (length rest0)) lo ->
  st_entry d -> 0 <= flush <= 5 ->
  ds_pending_buf_size d = 4 * LB -> ds_wrap d <> 2 ->
  cs_avail_in (ds_strm d) < 2^31 -> 0 <= cs_avail_out (ds_strm d) < 2^31 ->
  (length (cs_out_rev (ds_strm (fst (deflate_stored d flush)))) <= length rest0)%nat ->
  a0 = wz (dl_As L) -> a1 = wz flush ->
  evt psegs (deflate_stored_postG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L WS HS LB d flush inp rest0 lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_DEFLATE_STORED) fc None m (seg_rom psegs)).

(* ------------------------------------------------------------------------- *)
(* _tr_stored_block                                                          *)
(* ------------------------------------------------------------------------- *)

Definition tr_stored_block_postG (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (L : dlay) (WS HS LB : Z) (s : deflate_state) (buf : option Z) (len last : Z) (lo : Z) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ ReturnFrame.post
       (ReturnFrame.direct outside munch (fun _ _ _ H => H)
         [(lo, bv_unsigned sp); (dl_As L, dl_As L + DS_SIZE); (dl_Ab L, dl_Ab L + 4 * LB)] m m'
         (wmono psegs m m') (mem_inv psegs m'))
       (stk psegs m' lo (bv_unsigned sp) /\
        DSTG m' L (tr_stored_block s buf len last) /\ dszG (tr_stored_block s buf len last) WS HS LB).

Definition tr_stored_block_stmtG : Prop :=
  forall (L : dlay) (WS HS LB : Z) (s : deflate_state) (buf : option Z) (len last lo : Z)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
  DSTG m L s -> dszG s WS HS LB -> mem_inv psegs m ->
  stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 48 -> dlay_belowG L WS HS LB lo (bv_unsigned sp) ->
  BINV (4 * LB) s -> ds_pending (tr_stored_block s buf len last) <= 4 * LB -> (len <> 0 -> buf <> None) ->
  fb_buf_okG WS buf len -> 0 <= len < 2^64 -> 0 <= last <= 1 ->
  a0 = wz (dl_As L) -> a1 = wz (tsb_buf_ptr L buf) -> a2 = wz len -> a3 = wz last ->
  evt psegs (tr_stored_block_postG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L WS HS LB s buf len last lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_TR_STORED_BLOCK) fc None m (seg_rom psegs)).
