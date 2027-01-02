
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: module paths and numbers changed for zlib/compress_fuzzer. *)
(* Modified by Theorem Labs, 2027-01: the lemma bt_loop1, which no proof uses, is taken out; comments are brought up
   to date. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep Z_dkit Z_trees_iface Z_tr_bt_iface Z_tr_kit Z_tr_rod Z_tr_emit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface DeflateState Trees TreeModel BuildTreeModel RefBuildTree1.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Ltac h32_store ARR a n A idx v EQ :=
  let SOK := fresh "SOK" in
  pose proof (u32arr_store_ok psegs _ A (av32 a n) idx (wa (A + 4 * idx)) ARR ltac:(rewrite av32_length; lia) eq_refl) as SOK;
  zstep;
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le4 ?w)) _) =>
      let E := addr_expr a0 in
      let ARR' := fresh "ARRn" in
      pose proof (av32_write m0 A a n idx w v ARR ltac:(lia) ltac:(lia) ltac:(EQ)) as ARR';
      replace (A + 4 * idx) with E in ARR' by lia;
      let LN := fresh "L32" in pose proof (av32_zlength (arr_set a idx v) n ltac:(lia)) as LN;
      let LA := fresh "LNH" in pose proof (arr_len_set a idx v) as LA;
      clear ARR; store_done; rename ARR' into ARR
  end.

Definition bt1R (L : dlay) (T E n mc dsc stp : Z) (ra sp gp tp t1 t2 s0 a0 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) :=
  mkR ra sp gp tp (wz (T + 4 * E + 2)) t1 t2 s0 (wz (dl_As L)) a0 (wz dsc) (wz stp) (wz 4096) (wz n) (wz (dl_As L + 3008)) (wz (dl_As L + 5308 + n)) (wz (T + 4 * n + 2))
      (wz T) (wz mc) (wz (dl_As L + 5300)) (wz (dl_As L + 2047)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6.

Notation Wbt1 L T N := [(T%Z, (T + 4 * N)%Z); (dl_As L + 3008, dl_As L + 5881)] (only parsing).

Definition bt_loop1_post (L : dlay) (s : deflate_state) (t : tree_id) (T N dsc stp : Z) (FC BC : arr) (HM OL SL MC : Z) (R : deflate_state * Z)
    (ra sp gp tp s0 a0 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists t1 t2 DL' HP' HL' DP' mc' m',
    ms' = MS (bt1R L T (sd_elems t) (sd_elems t) mc' dsc stp ra sp gp tp t1 t2 s0 a0 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz 0x1bae0) fc None m' (seg_rom psegs)
    /\ munch (Wbt1 L T N) m0 m' /\ wmono psegs m0 m' /\ mem_inv psegs m'
    /\ u8arr psegs m' T (u16s (avct FC DL' N)) /\ u32arr psegs m' (dl_As L + 3008) (av32 HP' 573) /\ u8arr psegs m' (dl_As L + 5308) (av8 DP' 573)
    /\ rw_cells psegs m' (dl_As L + 5300) [C4 (wz HL'); C4 (wz HM)]
    /\ R = (bt_upd s t FC DL' HP' HL' HM DP' BC OL SL MC, mc')
    /\ arr_len DL' = N /\ arr_len HP' = 573 /\ arr_len DP' = 573 /\ 0 <= HL' <= sd_elems t /\ -1 <= mc' < sd_elems t.
