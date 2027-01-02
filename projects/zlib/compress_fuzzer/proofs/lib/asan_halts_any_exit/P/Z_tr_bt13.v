
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: module paths and numbers changed for zlib/compress_fuzzer. *)
(* Modified by Theorem Labs, 2027-01: 9 lemmas that no proof uses are taken out; files that nothing here uses are no
   longer loaded; comments are brought up to date. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep Z_dkit Z_trees_iface Z_tr_bt_iface Z_tr_kit Z_tr_rod Z_tr_emit Z_tr_scan1 Z_tr_cb3 Z_tr_bt1 Z_tr_bt2 Z_tr_bt12.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface DeflateState Trees SendModel TreeModel BuildTreeModel GenBitlenModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition xbits_view (t : tree_id) (xp : Z) : Prop :=
  forall mm n, mem_inv psegs mm -> sd_extra_base t <= n < sd_elems t ->
    ov_read_bytes psegs mm (wa (xp + (n - sd_extra_base t) * 4)) 4 = Some (le4 (wz (arr_get (sd_extra_bits t) (n - sd_extra_base t))))
    /\ 0 <= arr_get (sd_extra_bits t) (n - sd_extra_base t) < 16.
Definition stree_view_n (t : tree_id) (stp : Z) : Prop :=
  (stp = 0 /\ stree_has t = false)
  \/ (0 < stp < 2^32 /\ stree_has t = true
      /\ forall mm n, mem_inv psegs mm -> 0 <= n < sd_elems t ->
           ov_read_bytes psegs mm (wa (stp + n * 4 + 2)) 2 = Some (le2 (wz (stree_Len t n))) /\ 0 <= stree_Len t n < 16).

Definition gbR (L : dlay) (T h ovf base mc ML stp xp : Z) (ra sp gp tp t0 t1 t2 a6 a7 s6 t3 t4 t5 t6 : word) :=
  mkR ra sp gp tp t0 t1 t2 (wz (dl_As L + 2976)) (wz (dl_As L)) (wz ovf) (wz 2976) (wz 4294967295) (wz (h + 1)) (wz (dl_As L + 3008 + 4 * h)) (wz 573) a6 a7
      (wz T) (wz mc) (wz (dl_As L + 5300)) (wz base) s6 (wz T) (wz mc) (wz ML) (wz stp) (wz xp) t3 t4 t5 t6.

Definition gb1_head_post (L : dlay) (T N h ovf base mc ML stp xp n dlen bits : Z) (FC DL' : arr)
    (ra sp gp tp s6 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists m',
    ms' = MS (gbR L T h ovf base mc ML stp xp ra sp gp tp (wz (T + n * 4)) (wz bits) (wz n) (wz dlen) (wz (n * 4)) s6 t3 t4 t5 t6) F (wz 0x1bfb8) fc None m' (seg_rom psegs)
    /\ munch [(T, T + 4 * N)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ u8arr psegs m' T (u16s (avct FC DL' N)).

Ltac a16_store ARR a n A idx v EQ :=
  let SOK := fresh "SOK" in
  pose proof (u16arr_store_ok psegs _ A (av16 a n) idx (wa (A + 2 * idx)) ARR ltac:(rewrite av16_length; lia) eq_refl) as SOK;
  zstep;
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le2 ?w)) _) =>
      let E := addr_expr a0 in
      let ARR' := fresh "ARRn" in
      pose proof (av16_write m0 A a n idx w v ARR ltac:(lia) ltac:(lia) ltac:(EQ)) as ARR';
      unfold u16arr in ARR';
      replace (A + 2 * idx) with E in ARR' by lia;
      let LN := fresh "L16" in pose proof (av16_zlength (arr_set a idx v) n ltac:(lia)) as LN;
      let LA := fresh "LNB" in pose proof (arr_len_set a idx v) as LA;
      clear ARR; store_done; rename ARR' into ARR
  end.

Definition gb1_cnt_post (L : dlay) (T h ovf base mc ML stp xp n dlen bits xb : Z) (BC' : arr)
    (ra sp gp tp s6 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t3 t4 m',
    ms' = MS (gbR L T h ovf base mc ML stp xp ra sp gp tp (wz (T + n * 4)) (wz bits) (wz xb) (wz dlen) (wz (n * 4)) s6 t3 t4 t5 t6) F (wz 0x1bfec) fc None m' (seg_rom psegs)
    /\ munch [(dl_As L + 2976, dl_As L + 3008)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ u8arr psegs m' (dl_As L + 2976) (u16s (av16 BC' 16)).

Notation Wgl L := [(dl_As L + 5881, dl_As L + 5968)] (only parsing).

Definition gb1_len_post (L : dlay) (s : deflate_state) (T h ovf base mc ML stp xp dlen : Z) (OL' SL' : Z)
    (ra sp gp tp s6 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a7 t3 h0 h1 h2 h3 h4 m',
    ms' = MS (gbR L T h ovf base mc ML stp xp ra sp gp tp t0 t1 t2 (wz dlen) a7 s6 t3 t4 t5 t6) F (wz 0x1bf70) fc None m' (seg_rom psegs)
    /\ munch (Wgl L) m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ rw_cells psegs m' (dl_As L + 5881) (bD_cells L s OL' SL' h0 h1 h2 h3 h4).

Definition gb1_latch_post (L : dlay) (T h ovf' base mc ML stp xp : Z)
    (ra sp gp tp t0 t1 t2 a7 s6 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists a6 pcx m',
    ms' = MS (gbR L T (h + 1) ovf' base mc ML stp xp ra sp gp tp t0 t1 t2 a6 a7 s6 t3 t4 t5 t6) F (wz pcx) fc None m' (seg_rom psegs)
    /\ munch [] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ ((pcx = 0x1bf8c /\ h + 1 < 573) \/ (pcx = 0x1c038 /\ h + 1 = 573)).

Notation Wgb L T N := [(T%Z, (T + 4 * N)%Z); (dl_As L + 2976, dl_As L + 3008); (dl_As L + 5881, dl_As L + 5968)] (only parsing).

Definition gb1_iter_post (L : dlay) (s : deflate_state) (t : tree_id) (T N h ovf mc stp xp : Z) (FC HP : arr) (HL HM : Z) (DP : arr) (f : nat) (R : deflate_state * Z)
    (ra sp gp tp s6 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a6 a7 t3 t4 h0 h1 h2 h3 h4 DL' BC' OL' SL' ovf' pcx m',
    ms' = MS (gbR L T (h + 1) ovf' (sd_extra_base t) mc (sd_max_length t) stp xp ra sp gp tp t0 t1 t2 a6 a7 s6 t3 t4 t5 t6) F (wz pcx) fc None m' (seg_rom psegs)
    /\ munch (Wgb L T N) m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ u8arr psegs m' T (u16s (avct FC DL' N)) /\ u8arr psegs m' (dl_As L + 2976) (u16s (av16 BC' 16))
    /\ rw_cells psegs m' (dl_As L + 5881) (bD_cells L s OL' SL' h0 h1 h2 h3 h4)
    /\ R = gen_bitlen_loop1 f (bt_upd s t FC DL' HP HL HM DP BC' OL' SL' mc) t mc (sd_extra_base t) (sd_max_length t) (h + 1) ovf'
    /\ gb1_ok t mc f (bt_upd s t FC DL' HP HL HM DP BC' OL' SL' mc) (h + 1) ovf'
    /\ arr_len DL' = N /\ arr_len BC' = 16 /\ (forall i, 0 <= i < 16 -> 0 <= arr_get BC' i < 65536) /\ (forall i, 0 <= i < N -> 0 <= arr_get DL' i < 65536) /\ 0 <= OL' < 2^64 /\ 0 <= SL' < 2^64 /\ ovf <= ovf' <= ovf + 1
    /\ ((pcx = 0x1bf8c /\ h + 1 < 573) \/ (pcx = 0x1c038 /\ h + 1 = 573)).

Definition gb1_loop_post (L : dlay) (s : deflate_state) (t : tree_id) (T N mc stp xp : Z) (FC HP : arr) (HL HM : Z) (DP : arr) (R : deflate_state * Z)
    (ra sp gp tp s6 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a6 a7 t3 t4 h0 h1 h2 h3 h4 DL' BC' OL' SL' ovf' m',
    ms' = MS (gbR L T 573 ovf' (sd_extra_base t) mc (sd_max_length t) stp xp ra sp gp tp t0 t1 t2 a6 a7 s6 t3 t4 t5 t6) F (wz 0x1c038) fc None m' (seg_rom psegs)
    /\ munch (Wgb L T N) m0 m' /\ wmono psegs m0 m' /\ mem_inv psegs m'
    /\ u8arr psegs m' T (u16s (avct FC DL' N)) /\ u8arr psegs m' (dl_As L + 2976) (u16s (av16 BC' 16))
    /\ rw_cells psegs m' (dl_As L + 5881) (bD_cells L s OL' SL' h0 h1 h2 h3 h4)
    /\ R = (bt_upd s t FC DL' HP HL HM DP BC' OL' SL' mc, ovf')
    /\ arr_len DL' = N /\ arr_len BC' = 16 /\ (forall i, 0 <= i < 16 -> 0 <= arr_get BC' i < 65536) /\ (forall i, 0 <= i < N -> 0 <= arr_get DL' i < 65536) /\ 0 <= OL' < 2^64 /\ 0 <= SL' < 2^64 /\ 0 <= ovf' <= 573.
