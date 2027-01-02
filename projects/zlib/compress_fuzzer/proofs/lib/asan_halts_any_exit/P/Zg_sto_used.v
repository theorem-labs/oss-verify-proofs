(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: module paths and numbers changed for zlib/compress_fuzzer. *)
(* Modified by Theorem Labs, 2027-01: 7 lemmas that no proof uses are taken out; comments are brought up to date. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.P Require Import InitMem Z_kit Z_dview Z_drep Z_dkit Z_trees_iface Z_defl_iface Z_slow_kit Z_tr_kit Z_fw_slide
     Zg_defl_iface Zg_sto_model Zg_sto_ole Zg_sto_kit Zg_sto_rdo.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk SendModel FillWinModel
     RefDeflStored1 RefDeflStored2 RefDeflStored4 RefDeflStored5 RefDeflStored6 RefDeflStored7 RefDeflStored8 RefDeflStored9 RefDeflSafeS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition Z_STO_HW1 : Z := 0x182a0.
Definition Z_STO_APPEND : Z := 0x181fc.

Lemma strm_set_matches : forall s v, ds_strm (set_matches s v) = ds_strm s. Proof. reflexivity. Qed.
Lemma strm_set_strstart : forall s v, ds_strm (set_strstart s v) = ds_strm s. Proof. reflexivity. Qed.
Lemma strm_set_window : forall s v, ds_strm (set_window s v) = ds_strm s. Proof. reflexivity. Qed.
Lemma win_set_strstart : forall s v, ds_window (set_strstart s v) = ds_window s. Proof. reflexivity. Qed.
Lemma win_set_matches : forall s v, ds_window (set_matches s v) = ds_window s. Proof. reflexivity. Qed.

Lemma sl_fix_dec : forall s,
  sl_fix s = set_insert (set_matches s (if ds_matches s <? 2 then ds_matches s + 1 else ds_matches s))
                        (if ds_strstart s <? ds_insert s then ds_strstart s else ds_insert s).
Proof.
  intros s. unfold sl_fix. destruct (ds_matches s <? 2); dsred; destruct (ds_strstart s <? ds_insert s); destruct s; reflexivity.
Qed.

Ltac join_x9 v pcj :=
  lazymatch goal with
  | |- evt _ _ (MS (TNode (TNode ?A ?x1 (TNode (TNode ?B (Some _) ?C) ?x5 ?D)) None ?E) ?F _ ?fc None ?m ?rom) =>
      eapply (evt_cut psegs (fun ms' => ms' = MS (TNode (TNode A x1 (TNode (TNode B (Some v) C) x5 D)) None E) F (wz pcj) fc None m rom))
  end.

Section USED.
Variables (L : dlay) (flush ai0 : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : sto_ctx L inp rest0 lo r me.

Definition app_st (inp : list Z) (W : deflate_state) (used : Z) : deflate_state :=
  set_block_start (set_insert (set_strstart
    (set_window W (arr_upd (ds_window W) (ds_strstart W) (arr_slice (arr_of_list inp) (cs_next_in (ds_strm W) - used) used)))
    (ds_strstart W + used)) (ins_add (ds_insert W) used (ds_w_size W))) (ds_strstart W + used).

Variables (Q : machine_state -> Prop) (lz : Z) (XL : deflate_state).
Let used := ai0 - cs_avail_in (ds_strm XL).
Hypothesis HVL : so_inv XL.
Hypothesis WS : ds_w_size XL = 32768.
Hypothesis INP : cs_input (ds_strm XL) = arr_of_list inp.
Hypothesis RAI0 : 0 <= ai0 < 2^31.
Hypothesis RAIL : 0 <= cs_avail_in (ds_strm XL) <= ai0.
Hypothesis RUNI : used <= cs_next_in (ds_strm XL).
Hypothesis K : TK11 L flush ai0 lz rest0 lo r F fc me Q Z_STO_LASTT (hw_st (st_wupd XL used)).

End USED.
