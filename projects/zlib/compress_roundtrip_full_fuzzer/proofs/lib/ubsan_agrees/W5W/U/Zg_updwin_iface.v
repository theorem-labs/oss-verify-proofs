(*         restore_r1: the       TACTIC text restored over         's conv_large_r1 text; hex and decimal literals moved old ubsan link -> v6 by reloc_map_r3 *)
(* W5W (                  , the UBSan bridge):        's N4 step (W5N/P/Zg_updwin_iface.v md5                                  over W5R/P/Zg_updwin_iface.v) on W5V/U/Zg_updwin_iface.v md5                                 , by declaration blocks: blocks N4 left as they were keep W5V's text (KReplay records); blocks N4 changed are W5N's, renamed to the U trees and marked [N4->U] (                 r2). *)
(* W5V (                  , the UBSan bridge): copy of                         md5                                 ; module paths of W5U's Z_drep / Z_irep dependents moved to W5V; in W5V, Z_ZCALLOC / Z_ZCFREE are the stream's allocator words, the harness's rt_zalloc         / rt_zfree         (             , after unit-d's                     ). *)
(* w5u-carry (       ): U/Zg_updwin_iface.v, source md5                                  *)
(* reloc-w5rtu                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_updwin_pure.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_updwin.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZProg ZIface InflateState RefUpdWin1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_updwin_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImage.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(* [N4->U] definition merged *)
Definition updwin_have_stmt : Prop :=
  forall (L : ilay) (s : inflate_state) (c : icall) (src : arr) (put copy E lo : Z) (b : ZProg.blk)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk usegs m lo (bv_unsigned sp) -> izs m L c ->
  isA m L s -> is_window_blk s = Some b -> iwin m L s -> arr_len (is_window s) = (iwsz s) ->
  bytes_at usegs m (E - copy) (map (Z_to_bv 8) (arr_slice src (put - copy) copy)) ->
  8 <= is_wbits s <= 15 -> 0 <= copy < 2^32 ->
  (is_wsize s <> 0 -> is_wsize s = (iwsz s)) -> 0 <= uw_wnext0 s < (iwsz s) -> 0 <= uw_whave0 s <= (iwsz s) ->
  lo <= bv_unsigned sp - 64 -> 0x40000 <= lo -> bv_unsigned sp <= il_S L -> il_S L + 112 < 2^63 ->
  0 < il_As L -> il_As L + 7176 <= lo -> 0 < il_Aw L -> il_Aw L + (iwsz s) <= lo -> apart (il_As L) 7176 (il_Aw L) (iwsz s) ->
  0 < E - copy -> E <= lo -> (E <= il_Aw L \/ il_Aw L + (iwsz s) <= E - copy) -> (E <= il_As L \/ il_As L + 7176 <= E - copy) ->
  mem_inv usegs m ->
  il_S L mod 8 = 0 -> il_As L mod 16 = 0 ->
  evt usegs (updwin_post L (updw_core s src put copy) 0 lo ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
                         [(lo, bv_unsigned sp); (il_As L, il_As L + 168); (il_Aw L, il_Aw L + (iwsz s))] m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (il_S L)) (wz E) (wz copy) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz Z_UPDATEWINDOW) fc None m (seg_rom usegs)).

(* [N4->U] definition merged *)
Definition updwin_ret_block_stmt : Prop :=
  forall (fj : list byte) (L : ilay) (s : inflate_state) (src : arr) (put copy E lo A : Z) (wb : ZProg.blk) (junk : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (x1 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m (bv_unsigned sp + -64) [CB 8 fj; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  stk usegs m lo (bv_unsigned sp + -64) ->
  isA m L s -> is_window_blk s = None -> rw_cells usegs m A [CB (Z.to_nat (iwsz s)) junk] ->
  bytes_at usegs m (E - copy) (map (Z_to_bv 8) (arr_slice src (put - copy) copy)) ->
  8 <= is_wbits s <= 15 -> 0 <= copy < 2^32 ->
  (is_wsize s <> 0 -> is_wsize s = (iwsz s)) -> 0 <= uw_wnext0 s < (iwsz s) -> 0 <= uw_whave0 s <= (iwsz s) ->
  lo <= bv_unsigned sp - 64 -> 0x40000 <= lo -> bv_unsigned sp < 2^63 ->
  0 < il_As L -> il_As L + 7176 <= lo -> 0 < A -> A + (iwsz s) <= lo -> apart (il_As L) 7176 A (iwsz s) ->
  0 < E - copy -> E <= lo -> (E <= A \/ A + (iwsz s) <= E - copy) -> (E <= il_As L \/ il_As L + 7176 <= E - copy) ->
  mem_inv usegs m ->
  evt usegs (updwin_post (il_setw L A) (updw_core (s_fresh s wb junk) src put copy) 0 lo ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
                         [(lo, bv_unsigned sp); (il_As L, il_As L + 168); (A, A + (iwsz s))] m)
    (MS (mkR x1 (wz (bv_unsigned sp + -64)) gp tp t0 t1 t2 (wz E) (wz copy) (wz A) a1 a2 a3 a4 a5 a6 a7 (wz 1) (wz (il_As L)) s4
             s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz PC_UW_RET) fc None m (seg_rom usegs)).
