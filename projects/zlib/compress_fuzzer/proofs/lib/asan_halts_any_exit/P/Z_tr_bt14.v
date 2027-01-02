
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: module paths and numbers changed for zlib/compress_fuzzer. *)
(* Modified by Theorem Labs, 2027-01: 10 lemmas that no proof uses are taken out; files that nothing here uses are no
   longer loaded; comments are brought up to date. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep Z_dkit Z_trees_iface Z_tr_bt_iface Z_tr_kit Z_tr_rod Z_tr_emit Z_tr_scan1 Z_tr_cb3 Z_tr_bt1 Z_tr_bt2 Z_tr_bt12 Z_tr_bt13.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface DeflateState Trees SendModel TreeModel BuildTreeModel GenBitlenModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition gl2R (L : dlay) (T ovf mc ML : Z) (ra sp gp tp t0 t1 t2 a5 a6 a7 s5 s6 s10 s11 t3 t4 t5 t6 : word) :=
  mkR ra sp gp tp t0 t1 t2 (wz (dl_As L + 2976)) (wz (dl_As L + 2976 + ML * 2)) (wz ovf) (wz 18446744069414584320) (wz (dl_As L + 2976 + ML * 2)) (wz ((ML + 1) * 4294967296)) (wz 2) a5 a6 a7
      (wz T) (wz mc) (wz (dl_As L + 5300)) s5 s6 (wz T) (wz mc) (wz ML) s10 s11 t3 t4 t5 t6.

Definition gl2fR (L : dlay) (T ovf mc ML A0 A6 : Z) (a7 : word) (ra sp gp tp t0 t1 t2 s5 s6 s10 s11 t3 t4 t5 t6 : word) :=
  mkR ra sp gp tp t0 t1 t2 (wz (dl_As L + 2976)) (wz (dl_As L + 2976 + ML * 2)) (wz A0) (wz 18446744069414584320) (wz (dl_As L + 2976 + ML * 2))
      (wz ((ML + 1) * 4294967296)) (wz 2) (wz ovf) (wz A6) a7
      (wz T) (wz mc) (wz (dl_As L + 5300)) s5 s6 (wz T) (wz mc) (wz ML) s10 s11 t3 t4 t5 t6.

Notation Wg2 L := [(dl_As L + 2976, dl_As L + 3008)] (only parsing).

Definition gl2_iter_post (L : dlay) (T ovf mc ML : Z) (BC' : arr)
    (ra sp gp tp t0 t1 t2 s5 s6 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists a5 a6 a7 pcx m',
    ms' = MS (gl2R L T (ovf - 2) mc ML ra sp gp tp t0 t1 t2 a5 a6 a7 s5 s6 s10 s11 t3 t4 t5 t6) F (wz pcx) fc None m' (seg_rom psegs)
    /\ munch (Wg2 L) m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ u8arr psegs m' (dl_As L + 2976) (u16s (av16 BC' 16))
    /\ ((pcx = 0x1c064 /\ 0 < ovf - 2) \/ (pcx = 0x1c0b0 /\ ovf - 2 <= 0)).

Lemma arr_set_range16 : forall (a : arr) i v n, (forall j, 0 <= j < n -> 0 <= arr_get a j < 65536) -> forall j, 0 <= j < n -> 0 <= arr_get (arr_set a i (wrap16 v)) j < 65536.
Proof.
  intros a i v n H j Hj. rewrite arr_get_set. destruct ((i =? j) && arr_inb a i); [apply SendModel.wrap16_range'| apply H; exact Hj].
Qed.

Definition gl2_loop_post (L : dlay) (s : deflate_state) (t : tree_id) (T mc ML : Z) (FC DL HP : arr) (HL HM : Z) (DP : arr) (OL SL : Z) (R : deflate_state)
    (ra sp gp tp t0 t1 t2 s5 s6 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists a5 a6 a7 BC' ovf' m',
    ms' = MS (gl2R L T ovf' mc ML ra sp gp tp t0 t1 t2 a5 a6 a7 s5 s6 s10 s11 t3 t4 t5 t6) F (wz 0x1c0b0) fc None m' (seg_rom psegs)
    /\ munch (Wg2 L) m0 m' /\ wmono psegs m0 m' /\ mem_inv psegs m'
    /\ u8arr psegs m' (dl_As L + 2976) (u16s (av16 BC' 16))
    /\ R = bt_upd s t FC DL HP HL HM DP BC' OL SL mc
    /\ arr_len BC' = 16 /\ (forall i, 0 <= i < 16 -> 0 <= arr_get BC' i < 65536).
