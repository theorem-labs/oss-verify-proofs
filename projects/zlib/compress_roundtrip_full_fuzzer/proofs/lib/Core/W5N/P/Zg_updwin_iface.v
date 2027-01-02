(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5N (                  , N4: inflate at every window 8..15 and the header window 0): copy of                         md5                                 ; module paths of the copied set moved to W5N (                  ). N4's window edits are marked [N4]. *)
(* W5R at 1.4 (                       ,                         after unit-d's               ): copy of                         md5                                 ; module paths of W5P's Z_drep / Z_irep dependents moved to W5R; Z_ZCALLOC / Z_ZCFREE are the harness's 1.4 rt_zalloc         / rt_zfree        . *)
(* w5-carry r2 (unit-d): P/Zg_updwin_iface.v, source md5                                 , mover md5                                  *)
(* reloc-w5rt 189ee7dd0ef794b5c1436ea0cee0a6f5 *)
(* W5N at 1.4 (pc-inflate           , round B inflate class,                      ): diff3 merge of live W5N (       's N4 edits) with             's 1.4 W5R port over their common W5R base. *)
(* [comment removed for export] *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_updwin_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Z_updwin.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.InflateState ubsan_halts.Z.RefUpdWin1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition updwin_have_stmt : Prop :=
  forall (L : ilay) (s : inflate_state) (c : icall) (src : arr) (put copy E lo : Z) (b : ZProg.blk)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk psegs m lo (bv_unsigned sp) -> izs m L c ->
  isA m L s -> is_window_blk s = Some b -> iwin m L s -> arr_len (is_window s) = (iwsz s) ->
  bytes_at psegs m (E - copy) (map (Z_to_bv 8) (arr_slice src (put - copy) copy)) ->
  8 <= is_wbits s <= 15 -> 0 <= copy < 2^32 ->
  (is_wsize s <> 0 -> is_wsize s = (iwsz s)) -> 0 <= uw_wnext0 s < (iwsz s) -> 0 <= uw_whave0 s <= (iwsz s) ->
  lo <= bv_unsigned sp - 64 -> (symaddr (((Symbols.Plain.Sec.s_bss + Symbols.Plain.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo -> bv_unsigned sp <= il_S L -> il_S L + 112 < 2^63 ->
  0 < il_As L -> il_As L + 7176 <= lo -> 0 < il_Aw L -> il_Aw L + (iwsz s) <= lo -> apart (il_As L) 7176 (il_Aw L) (iwsz s) ->
  0 < E - copy -> E <= lo -> (E <= il_Aw L \/ il_Aw L + (iwsz s) <= E - copy) -> (E <= il_As L \/ il_As L + 7176 <= E - copy) ->
  mem_inv psegs m ->
  evt psegs (updwin_post L (updw_core s src put copy) 0 lo ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
                         [(lo, bv_unsigned sp); (il_As L, il_As L + 168); (il_Aw L, il_Aw L + (iwsz s))] m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (il_S L)) (wz E) (wz copy) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz Z_UPDATEWINDOW) fc None m (seg_rom psegs)).

Definition updwin_ret_block_stmt : Prop :=
  forall (L : ilay) (s : inflate_state) (src : arr) (put copy E lo A : Z) (wb : ZProg.blk) (junk : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (x1 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegs m (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  stk psegs m lo (bv_unsigned sp + -48) ->
  isA m L s -> is_window_blk s = None -> rw_cells psegs m A [CB (Z.to_nat (iwsz s)) junk] ->
  bytes_at psegs m (E - copy) (map (Z_to_bv 8) (arr_slice src (put - copy) copy)) ->
  8 <= is_wbits s <= 15 -> 0 <= copy < 2^32 ->
  (is_wsize s <> 0 -> is_wsize s = (iwsz s)) -> 0 <= uw_wnext0 s < (iwsz s) -> 0 <= uw_whave0 s <= (iwsz s) ->
  lo <= bv_unsigned sp - 64 -> (symaddr (((Symbols.Plain.Sec.s_bss + Symbols.Plain.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo -> bv_unsigned sp < 2^63 ->
  0 < il_As L -> il_As L + 7176 <= lo -> 0 < A -> A + (iwsz s) <= lo -> apart (il_As L) 7176 A (iwsz s) ->
  0 < E - copy -> E <= lo -> (E <= A \/ A + (iwsz s) <= E - copy) -> (E <= il_As L \/ il_As L + 7176 <= E - copy) ->
  mem_inv psegs m ->
  evt psegs (updwin_post (il_setw L A) (updw_core (s_fresh s wb junk) src put copy) 0 lo ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
                         [(lo, bv_unsigned sp); (il_As L, il_As L + 168); (A, A + (iwsz s))] m)
    (MS (mkR x1 (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 (wz E) (wz copy) (wz A) a1 a2 a3 a4 a5 a6 a7 (wz 1) (wz (il_As L)) s4
             s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz PC_UW_RET) fc None m (seg_rom psegs)).
