(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5V.U.Z_tr_bt18G — U G copy of                   at every deflateInit2 geometry (                  ,                   = mmap-port's           ,                       ; geometry pin, the trees family).  NEW. *)

(*                    GRAFT of        's zlib 1.4 UBSan tactic text zl14lu/v3 U/Z_tr_bt18G.v (example_large's image)
   onto this text's prologue and round-trip addresses (                  ) *)
(* W5V (                  , the UBSan bridge): copy of                    md5                                 ; module paths of W5U's Z_drep / Z_irep dependents moved to W5V; in W5V, Z_ZCALLOC / Z_ZCFREE are the stream's allocator words, the harness's rt_zalloc         / rt_zfree         (             , after unit-d's                     ). *)
(* kreplay_r: registers renamed (v14-ubsan-lay-deflate) *)
(* kreplay_r: registers renamed (v14-ubsan-dry) *)
(* reloc_lits: moved to the unpatched link (v14-ubsan-dry) *)
(* w5u-carry (       ): U/Z_tr_bt18G.v, source md5                                  *)
(* reloc-w5rtu bd9f2c0ad8caf6400a9721c70966ed91 *)
(* kreplay: replayed numerals moved to the unpatched link *)
(* [comment removed for export] *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_tr_bt12.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_tr_bt13.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_tr_bt14.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_tr_rod.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_emit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_ukit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_emitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_tr_bt_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_tr_pqG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_tr_bt_midG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_tr_bt1G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_tr_bt13G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_tr_bt17G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.SendModel ubsan_halts.Z.TreeModel
  ubsan_halts.Z.BuildTreeModel ubsan_halts.Z.GenBitlenModel ubsan_halts.Z.GenCodesModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkMem.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation ONES := 18446744073709551615.

Definition UGB_PRE2G : Z := (symaddr (Symbols.Ubsan.s_build_tree + 0x3fc)%Z).

Definition ugb_pre1_postG (L : dlay) (t : tree_id) (T hm dsc mc : Z) (HP : arr)
    (ra sp gp tp t0 t1 t2 s0 s1 a6 a7 s2 s4 s5 s6 s7 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz T) (wz mc) (wz (sd_max_length t)) (wz (STPG t)) (wz (XPG t)) (wz (sd_extra_base t)) a6 a7
                  s2 (wz (dl_As L + 3008)) s4 s5 s6 s7 (wz (dl_As L + 2976)) (wz (dl_As L + 5300)) (wz (dl_As L + 5912)) s11 t3 t4 t5 t6)
             F (wz UGB_PRE2G) fc None m' (seg_rom usegs)
    /\ munch [(dl_As L + 3008, dl_As L + 5308)] m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ u32arr usegs m' (dl_As L + 3008) (av32 (arr_set HP hm (arr_get HP 1)) 573)
    /\ rw_cells usegs m' (dl_As L + 5300) [C4 (wz 1); C4 (wz hm)].

Lemma ugb_pre1G : forall (L : dlay) (WS HS LB : Z) (t : tree_id) (T hm dsc mc : Z) (HP : arr) (hh : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  u32arr usegs m (dl_As L + 3008) (av32 HP 573) -> rw_cells usegs m (dl_As L + 5300) [C4 (wz 1); C4 (wz (hm + 1))] ->
  rw_cells usegs m dsc [C8 (wz T); C4 (wz mc); CB 4 hh; C8 (wz (SDAG t))] -> rw_cells usegs m (SDAG t) (sd_cellsG t) ->
  rw_cells usegs m (bv_unsigned sp + 16) (ubt_f16G dsc t L T) -> rw_cells usegs m (bv_unsigned sp + 64) [C8 (wz (ONES - (dl_As L + 3008)))] ->
  mem_inv usegs m -> dlayR L WS HS LB ->
  arr_len HP = 573 -> 0 <= hm <= 570 -> 0 <= arr_get HP 1 < 2^31 -> -1 <= mc < 2^31 -> dsc = dl_As L + bt_descG t ->
  dl_As L + 5968 <= bv_unsigned sp -> bv_unsigned sp + 208 < 2^63 ->
  evt usegs (ugb_pre1_postG L t T hm dsc mc HP ra sp gp tp t0 t1 t2 s0 s1 a6 a7 s2 s4 s5 s6 s7 s11 t3 t4 t5 t6 F fc m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz (dl_As L + 3008)) s4 s5 s6 s7 (wz (dl_As L + 2976)) (wz (dl_As L + 5300)) s10 s11 t3 t4 t5 t6)
          F (wz BT_PARTBG) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros HPA GC Gdsc Gsd F16 F64 MI LAY LHP Rhm Rh1 Rmc Edsc SEP RSP.
  pose proof (munch_refl [(dl_As L + 3008, dl_As L + 5308)] m) as MU. pose proof (wmono_refl usegs m) as WM. pose proof LAY as LAY0. lay_openR LAY0.
  assert (Bs : dl_As L + 5968 <= 0x10000 \/ 0x40000 <= dl_As L) by (destruct (lgo_s _ _ _ _ (proj1 LAY)) as (_ & _ & _ & Bs); exact Bs).
  pose proof (bt_desc_rangeG t) as Rdsc. pose proof (SDA_rangeG t) as RSDA. pose proof (SDA_al8G t) as ASDA. pose proof (STP_rangeG t) as RSTP. pose proof (XP_rangeG t) as RXP.
  assert (RE : 0 <= sd_extra_base t <= 257 /\ 19 <= sd_elems t <= 286 /\ 7 <= sd_max_length t <= 15)
    by (destruct t; cbn [sd_extra_base sd_elems sd_max_length]; unfold LITERALS, L_CODES, D_CODES, BL_CODES, MAX_BITS, MAX_BL_BITS; lia).
  pose proof (av32_zlength HP 573 ltac:(lia)) as L32.
  pose proof (u32arr_read usegs m _ (av32 HP 573) 1 _ (wa (dl_As L + 2976 + 36)) HPA (av32_nth HP 573 1 ltac:(lia)) ltac:(lia) ltac:(f_equal; lia)) as RD1.
  unfold BT_PARTBG, sd_cellsG in *.
  zs2. zs2. ustep BT_TRAPG.
  zs2. zs2. zstep. ustep BT_TRAPG.
  zs2. shl_norm. zs2. ustep BT_TRAPG.
  zs2. zs2. zs2. shl_norm. zs2.
  h32_storeG HPA HP 573 (dl_As L + 3008) hm (arr_get HP 1) ltac:(reflexivity).
  uwalk UGB_PRE2G BT_TRAPG.
  apply evt_done. unfold ugb_pre1_postG. eexists.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact HPA| exact GC].
Qed.


(* [comment removed for export] *)
Lemma av16_fill0G : forall BC, arr_len BC = 16 -> av16 (arr_fill BC 0 16 0) 16 = repeat (wz 0) 16.
Proof.
  intros BC LBC. unfold av16. rewrite uzseq_16G. cbn [map]. rewrite !arr_get_fill. unfold arr_inb. rewrite !LBC. cbn. reflexivity.
Qed.
Lemma blc_zero_rangeG : forall BC i, arr_len BC = 16 -> 0 <= i < 16 -> 0 <= arr_get (arr_fill BC 0 16 0) i < 65536.
Proof.
  intros BC i LBC Hi. rewrite arr_get_fill. unfold arr_inb. rewrite LBC.
  replace ((0 <=? i) && (i <? 0 + Z.max 0 16) && ((0 <=? i) && (i <? 16))) with true; [lia|].
  symmetry. rewrite !andb_true_iff, !Z.leb_le, !Z.ltb_lt. lia.
Qed.

(* [comment removed for export] *)
Lemma shl32_shr30G : forall h, 0 <= h < 2^30 -> Z.shiftr (Z.shiftl h 32 mod 18446744073709551616) 30 = 4 * h.
Proof.
  intros h Hh. rewrite Z.shiftl_mul_pow2 by lia. rewrite Z.mod_small by (split; [lia|]; change 18446744073709551616 with (2^32 * 2^32); nia).
  rewrite Z.shiftr_div_pow2 by lia. change (2^32) with (4 * 2^30). rewrite Z.mul_assoc, Z.div_mul by lia. lia.
Qed.

(* [comment removed for export] *)
Definition ugb_pre2_postG (L : dlay) (t : tree_id) (T N hm mc : Z) (FC DL BC : arr) (n1 : Z)
    (ra sp gp tp s0 s1 s2 s4 s5 s6 s7 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t6 m',
    ms' = MS (ugbRG L T (hm + 1) 0 mc (sd_max_length t) (STPG t) (XPG t) (sd_extra_base t) sp ra gp tp s0 s1 s2 s4 s5 s6 s7 (wz (dl_As L + 5300)) s11 t6)
             F (wz GB1_HEADG) fc None m' (seg_rom usegs)
    /\ munch [(T, T + 4 * N); (dl_As L + 2976, dl_As L + 3008)] m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ u8arr usegs m' T (u16s (avct FC (arr_set DL n1 (wrap16 0)) N))
    /\ u8arr usegs m' (dl_As L + 2976) (u16s (av16 (arr_fill BC 0 16 0) 16)).

Lemma ugb_pre2G : forall (L : dlay) (WS HS LB : Z) (t : tree_id) (T N hm mc : Z) (FC DL HP7 BC : arr) (n1 : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a6 a7 s2 s4 s5 s6 s7 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  u8arr usegs m T (u16s (avct FC DL N)) -> u32arr usegs m (dl_As L + 3008) (av32 HP7 573) -> u8arr usegs m (dl_As L + 2976) (u16s (av16 BC 16)) ->
  rw_cells usegs m (dl_As L + 5300) [C4 (wz 1); C4 (wz hm)] ->
  rw_cells usegs m (bv_unsigned sp + 64) [C8 (wz (ONES - (dl_As L + 3008)))] ->
  mem_inv usegs m -> dlayR L WS HS LB ->
  dl_As L + 212 <= T -> T + 4 * N <= dl_As L + 2904 -> N <= 573 -> T mod 4 = 0 -> arr_len FC = N -> arr_len DL = N -> arr_len HP7 = 573 -> arr_len BC = 16 ->
  0 <= hm <= 570 -> n1 = arr_get HP7 hm -> 0 <= n1 < N -> -1 <= mc < 2^31 ->
  dl_As L + 5968 <= bv_unsigned sp -> bv_unsigned sp + 208 < 2^63 ->
  evt usegs (ugb_pre2_postG L t T N hm mc FC DL BC n1 ra sp gp tp s0 s1 s2 s4 s5 s6 s7 s11 F fc m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz T) (wz mc) (wz (sd_max_length t)) (wz (STPG t)) (wz (XPG t)) (wz (sd_extra_base t)) a6 a7
                  s2 (wz (dl_As L + 3008)) s4 s5 s6 s7 (wz (dl_As L + 2976)) (wz (dl_As L + 5300)) (wz (dl_As L + 5912)) s11 t3 t4 t5 t6)
          F (wz UGB_PRE2G) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros ARR HPA BLC GC F64 MI LAY RT1 RT2 RN AT LFC LDL LHP LBC Rhm En1 Rn1 Rmc SEP RSP.
  pose proof (munch_refl [(T, T + 4 * N); (dl_As L + 2976, dl_As L + 3008)] m) as MU. pose proof (wmono_refl usegs m) as WM. pose proof LAY as LAY0. lay_openR LAY0.
  pose proof (STP_rangeG t) as RSTP. pose proof (XP_rangeG t) as RXP.
  assert (RE : 0 <= sd_extra_base t <= 257 /\ 19 <= sd_elems t <= 286 /\ 7 <= sd_max_length t <= 15)
    by (destruct t; cbn [sd_extra_base sd_elems sd_max_length]; unfold LITERALS, L_CODES, D_CODES, BL_CODES, MAX_BITS, MAX_BL_BITS; lia).
  pose proof (av32_zlength HP7 573 ltac:(lia)) as L32. pose proof (avct_zlength FC DL N ltac:(lia)) as LCT.
  (* [comment removed for export] *)
  change (u8arr usegs m (dl_As L + 2976) (u16s (av16 BC 16))) with (u16arr usegs m (dl_As L + 2976) (av16 BC 16)) in BLC.
  apply u16arr_to_cells in BLC. unfold av16 in BLC. rewrite uzseq_16G in BLC. cbn [map c2s] in BLC.
  unfold UGB_PRE2G. do 15 (zstep; zstep; gN).
  zs2. zstep. zstep. ustep BT_TRAPG.
  zs2. shl_norm. zs2. ustep BT_TRAPG. zs2.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    pose proof (u32arr_read usegs mm _ (av32 HP7 573) hm _ (wa (dl_As L + 3008 + 4 * hm)) HPA (av32_nth HP7 573 hm ltac:(lia)) ltac:(lia) ltac:(f_equal; lia)) as RDh;
    rewrite <- En1 in RDh end.
  zs2. zs2. shl_norm. zs2.
  do 11 ustep BT_TRAPG.
  ct_store_dl ARR FC DL N T n1 (wrap16 0) ltac:(reflexivity).
  zs2. zs2. ustep BT_TRAPG. zs2. zstep. br_false.
  zs2. zs2. zs2. zs2. zstep. br_false. zs2. zs2. zs2. zs2. zs2. zs2. zs2. zstep.
  rewrite (zb_lxor_ones T) by lia. rewrite (zb_lxor_ones (dl_As L + 2976)) by lia.
  rewrite (Z.mod_small (hm + 1) 4294967296) by lia. rewrite shl32_shr30G by lia.
  apply evt_done. unfold ugb_pre2_postG, ugbRG, GB1_HEADG. do 2 eexists.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact ARR|].
  change (u8arr usegs ?mq ?A (u16s ?ws)) with (u16arr usegs mq A ws). rewrite av16_fill0G by exact LBC.
  apply u16arr_of_cells. cbn [repeat c2s]. exact BLC.
Qed.


(* [comment removed for export] *)
Definition gb_tailG (t : tree_id) (mc : Z) (R1 : deflate_state * Z) : deflate_state :=
  let (X10, ovf) := R1 in
  if ovf =? 0 then X10
  else gen_bitlen_loop3 (Z.to_nat (sd_max_length t)) (gen_bitlen_loop2 573 X10 (sd_max_length t) ovf) t mc (sd_max_length t) HEAP_SIZE.
Lemma gb_tail_0G : forall t mc X, gb_tailG t mc (X, 0) = X.
Proof. intros. reflexivity. Qed.
Lemma gb_tail_nzG : forall t mc X ovf, ovf <> 0 ->
  gb_tailG t mc (X, ovf) = gen_bitlen_loop3 (Z.to_nat (sd_max_length t)) (gen_bitlen_loop2 573 X (sd_max_length t) ovf) t mc (sd_max_length t) 573.
Proof. intros t mc X ovf H. unfold gb_tailG. rewrite (proj2 (Z.eqb_neq _ _) H). reflexivity. Qed.

(* [comment removed for export] *)
Lemma gen_bitlen_flatG : forall s t FC DL HP HL hm DP BC OL SL mc,
  gen_bitlen (bt_upd s t FC DL HP HL hm DP BC OL SL mc) t
  = gb_tailG t mc (gen_bitlen_loop1 573 (bt_upd s t FC (arr_set DL (arr_get HP hm) (wrap16 0)) HP HL hm DP (arr_fill BC 0 16 0) OL SL mc) t mc
                    (sd_extra_base t) (sd_max_length t) (hm + 1) 0).
Proof.
  intros. unfold gen_bitlen, gb_tailG. rewrite bt_max_code, bt_bl_count, bt_set_bl_count, bt_heap_max, bt_heap_get, bt_set_Len, bt_heap_max.
  change (MAX_BITS + 1) with 16.
  destruct (gen_bitlen_loop1 573 _ t mc _ _ (hm + 1) 0) as [X10 ovf]. reflexivity.
Qed.

(* [comment removed for export] *)
Lemma shl32_shr31G : forall x, 0 <= x < 2^30 -> Z.shiftr (Z.shiftl x 32 mod 18446744073709551616) 31 = x * 2.
Proof.
  intros x Hx. rewrite Z.shiftl_mul_pow2 by lia. rewrite Z.mod_small by (split; [lia|]; change 18446744073709551616 with (2^32 * 2^32); nia).
  rewrite Z.shiftr_div_pow2 by lia. change (2^32) with (2 * 2^31). rewrite Z.mul_assoc, Z.div_mul by lia. lia.
Qed.
Lemma shl32_shr32G : forall x, 0 <= x < 2^30 -> Z.shiftr (Z.shiftl x 32 mod 18446744073709551616) 32 = x.
Proof.
  intros x Hx. rewrite Z.shiftl_mul_pow2 by lia. rewrite Z.mod_small by (split; [lia|]; change 18446744073709551616 with (2^32 * 2^32); nia).
  rewrite Z.shiftr_div_pow2 by lia. apply Z.div_mul. lia.
Qed.
