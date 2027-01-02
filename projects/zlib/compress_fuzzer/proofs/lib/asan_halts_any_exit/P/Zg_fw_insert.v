(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: module paths and numbers changed for zlib/compress_fuzzer. *)
(* Modified by Theorem Labs, 2027-01: the lemmas le2_sx16 and fw_insloop, which no proof uses, are taken out; comments
   are brought up to date. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.P Require Import InitMem Z_kit Z_dview Z_drep Z_dkit Z_defl_iface Z_slow_model Z_slow_kit Z_tr_kit Z_fw_model Z_fw_kit Zg_fw_model.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface DeflateState DeflateLz FillWinModel LmatchModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition Z_FW_INSL : Z := 0x16a9c.
Definition Z_FW_LOOPT : Z := 0x16b08.

Definition il_h (s : deflate_state) (str : Z) : Z := update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + 2)).
Definition il_next (s : deflate_state) (str : Z) : deflate_state :=
  set_insert (set_head (set_prev (set_ins_h s (il_h s str)) (arr_set (ds_prev s) (Z.land str (ds_w_mask s)) (arr_get (ds_head s) (il_h s str))))
                       (arr_set (ds_head s) (il_h s str) (wrap16 str))) (ds_insert s - 1).

Lemma fill_window_insert_next : forall s str, ds_insert s <> 0 -> 1 <= ds_insert s ->
  fill_window_insert (Z.to_nat (ds_insert s)) s str
  = (if ds_lookahead s + (ds_insert s - 1) <? 3 then il_next s str else fill_window_insert (Z.to_nat (ds_insert (il_next s str))) (il_next s str) (str + 1)).
Proof.
  intros s str Hnz H1. rewrite (fill_window_insert_step (ds_insert s) s str H1).
  replace (ds_insert s =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hnz). cbn [negb]. cbv zeta. unfold il_next, il_h, MIN_MATCH. dsred.
  change (3 - 1) with 2. reflexivity.
Qed.

Lemma fill_window_insert_shape : forall n s str, exists pv hd ih ins,
  fill_window_insert n s str = set_insert (set_head (set_prev (set_ins_h s ih) pv) hd) ins
  /\ arr_len pv = arr_len (ds_prev s) /\ arr_len hd = arr_len (ds_head s).
Proof.
  induction n as [|n IH]; intros s str.
  - exists (ds_prev s), (ds_head s), (ds_ins_h s), (ds_insert s). split; [destruct s; reflexivity| split; reflexivity].
  - cbn [fill_window_insert]. destruct (negb (ds_insert s =? 0)).
    2:{ exists (ds_prev s), (ds_head s), (ds_ins_h s), (ds_insert s). split; [destruct s; reflexivity| split; reflexivity]. }
    cbv zeta. dsred. destruct (_ <? MIN_MATCH).
    + do 4 eexists. split; [reflexivity|]. rewrite !arr_len_set. split; reflexivity.
    + lazymatch goal with |- exists pv hd ih ins, fill_window_insert n ?s4 ?str4 = _ /\ _ =>
        destruct (IH s4 str4) as (pv & hd & ih & ins & E & Lp & Lh); rewrite E; exists pv, hd, ih, ins end.
      revert Lp Lh. dsred. rewrite !arr_len_set. intros Lp Lh. split; [destruct s; reflexivity| split; [exact Lp| exact Lh]].
Qed.

Section INSL.
Variables (L : dlay) (r : sregs) (F : bvmap 5 word) (fc : bv 32).
Variables (hA1 hA2 hA3 hA4 hA5 hD0 hD1 hD2 hD3 hD4 : list byte).
Variables (y1 y9 y18 y19 y21 y22 y24 y25 y26 y27 y28 y29 y30 y31 : word).

Definition il_post (look : Z) (s' : deflate_state) (m : mem) : machine_state -> Prop :=
  fun ms' => exists v5 v6 v7 v11 v12 v13 v14 v15 v16 v17 m',
    ms' = MS (mkR y1 (wz (bv_unsigned (r_sp r) + -112)) (r_gp r) (r_tp r) v5 v6 v7 (wz (dl_As L)) y9 (wz look) v11 v12 v13 v14 v15 v16 v17 y18 y19
                  (wz (dl_As L + 5932)) y21 y22 (wz 2) y24 y25 y26 y27 y28 y29 y30 y31)
             F (wz Z_FW_LOOPT) fc None m' (seg_rom psegs)
    /\ munch [(dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968); (dl_Ap L, dl_Ap L + 65536); (dl_Ah L, dl_Ah L + 65536)] m m'
    /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ rw_cells psegs m' (dl_As L) (dsA_cells L s' hA1 hA2 hA3 hA4 hA5)
    /\ rw_cells psegs m' (dl_As L + 5881) (dsD_cells L s' hD0 hD1 hD2 hD3 hD4)
    /\ u8arr psegs m' (dl_Ap L) (u16s (av16 (ds_prev s') 32768))
    /\ u8arr psegs m' (dl_Ah L) (u16s (av16 (ds_head s') 32768)).

Hypothesis LAY : dlay_ok L.

End INSL.
