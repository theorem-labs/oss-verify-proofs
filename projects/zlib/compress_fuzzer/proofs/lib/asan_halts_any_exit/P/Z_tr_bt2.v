
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: module paths and numbers changed for zlib/compress_fuzzer. *)
(* Modified by Theorem Labs, 2027-01: 5 lemmas that no proof uses are taken out; comments are brought up to date. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep Z_dkit Z_trees_iface Z_tr_bt_iface Z_tr_kit Z_tr_rod Z_tr_emit Z_tr_bt1.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface DeflateState Trees TreeModel BuildTreeModel RefBuildTree1 RefBuildTree2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition bD_cells (L : dlay) (s : deflate_state) (OL SL : Z) (h0 h1 h2 h3 h4 : list byte) : list cell :=
  [CB 7 h0; C8 (wz (dl_Ab L + ds_lit_bufsize s)); C4 (wz (ds_lit_bufsize s)); C4 (wz (ds_sym_next s)); C4 (wz (ds_sym_end s)); CB 4 h1;
   C8 (wz OL); C8 (wz SL); C4 (wz (ds_matches s)); C4 (wz (ds_insert s)); C2 (wz (ds_bi_buf s)); CB 2 h2; C4 (wz (ds_bi_valid s)); CB 4 h3; C4 (wz 0); C8 (wz (ds_high_water s)); CB 4 h4; C4 (wz 0)].

Definition bt2R (L : dlay) (T HL mc dsc stp : Z) (ra sp gp tp t1 t2 s0 a0 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) :=
  mkR ra sp gp tp (wz mc) t1 t2 s0 (wz (dl_As L)) a0 (wz dsc) (wz stp) (wz 2) (wz HL) (wz (dl_As L + 3008)) (wz (dl_As L + 5308)) (wz 1)
      (wz T) (wz mc) (wz (dl_As L + 5300)) (wz (dl_As L + 2047)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6.

Definition stree_view (t : tree_id) (stp : Z) : Prop :=
  (stp = 0 /\ stree_has t = false)
  \/ (0 < stp < 2^32 /\ stree_has t = true
      /\ forall mm node, mem_inv psegs mm -> 0 <= node < 3 ->
           ov_read_bytes psegs mm (wa (stp + node * 4 + 2)) 2 = Some (le2 (wz (stree_Len t node))) /\ 0 <= stree_Len t node < 16).

Notation Wbt2 L T N := [(T%Z, (T + 4 * N)%Z); (dl_As L + 3008, dl_As L + 5968)] (only parsing).

Definition bt_l2_post (L : dlay) (s : deflate_state) (T N dsc stp : Z) (FC DL HP : arr) (HL HM : Z) (DP : arr) (OL SL mc : Z)
    (ra sp gp tp s0 a0 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t1 t2 h0 h1 h2 h3 h4 pcx m',
    ms' = MS (bt2R L T HL mc dsc stp ra sp gp tp t1 t2 s0 a0 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz pcx) fc None m' (seg_rom psegs)
    /\ munch (Wbt2 L T N) m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ u8arr psegs m' T (u16s (avct FC DL N)) /\ u32arr psegs m' (dl_As L + 3008) (av32 HP 573) /\ u8arr psegs m' (dl_As L + 5308) (av8 DP 573)
    /\ rw_cells psegs m' (dl_As L + 5300) [C4 (wz HL); C4 (wz HM)] /\ rw_cells psegs m' (dl_As L + 5881) (bD_cells L s OL SL h0 h1 h2 h3 h4)
    /\ ((pcx = 0x1c2f8 /\ HL < 2) \/ (pcx = 0x1baec /\ 2 <= HL)).

Ltac l2_close MU WM ARR HPA DPA GC GD :=
  let K3 := fresh "K3" in
  zs2; zs2; zstep; br_cases K3;
  (apply evt_done; unfold bt_l2_post, bt2R, bD_cells; do 9 eexists;
   split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption|]; split; [exact ARR|]; split; [exact HPA|]; split; [exact DPA|];
   split; [exact GC|]; split; [close_cells GD|];
   first [left; split; [reflexivity| lia] | right; split; [reflexivity| lia]]).
