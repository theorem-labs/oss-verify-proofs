(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* reloc-zl14g5 6134ea8f4531fde3e2e95088b688f5f1 *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (gzio) *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep Core.P.Z_dkit Core.P.Z_trees_iface Asan.P.Z_tr_bt_iface Core.P.Z_tr_kit Core.P.Z_tr_rod
  Asan.P.Z_tr_emit Asan.P.Z_tr_stored Asan.P.Z_tr_scan3 Asan.P.Z_tr_fbmid Core.P.Z_tr_fbpure Asan.P.Z_tr_fb1
  Asan.P.Z_tr_fb8 Asan.P.Z_tr_fb9.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.SendModel ubsan_halts.Z.BitsModel
  ubsan_halts.Z.BitsModel2 ubsan_halts.Z.FillWinModel ubsan_halts.Z.TrSmallModel ubsan_halts.Z.TreeModel
  ubsan_halts.Z.ScanModel ubsan_halts.Z.GenBitlenModel ubsan_halts.Z.FlushBlockModel ubsan_halts.Z.RefFlushBlk12
  ubsan_halts.Z.RefFlushBlk13.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma tfb_SL_range : forall X, 0 <= tfb_SL X < 2^64.
Proof.
  intros X. unfold tfb_SL. pose proof (wrap64_range (ds_static_len X + 3 + 7)) as R.
  rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia].
Qed.
Lemma tfb_OL_range : forall X, 0 <= tfb_OL X < 2^64.
Proof.
  intros X. unfold tfb_OL. cbv zeta. destruct (_ || _); [apply tfb_SL_range|].
  pose proof (wrap64_range (ds_opt_len X + 3 + 7)) as R.
  rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia].
Qed.
Lemma tfb_branch_eq : forall X6 buf len,
  tfb_branch X6 buf len = (if (wrap64 (len + 4) <=? tfb_OL X6) && is_some buf then 2 else if tfb_SL X6 =? tfb_OL X6 then 0 else 1).
Proof. intros. reflexivity. Qed.

Lemma relro_tfW : forall L lo (sp : word) m0 m, relro_clean m0 -> munch (tfW L lo sp) m0 m -> dlay_ok L -> dlay_below L lo (bv_unsigned sp) -> lo <= bv_unsigned sp -> relro_clean m.
Proof.
  intros L lo sp m0 m RC MU LAY BEL LE. eapply relro_clean_munch; [exact RC| exact MU|].
  pose proof (lo_s _ LAY) as Bs. pose proof (lo_b _ LAY) as Bb. unfold blk_ok in Bs, Bb. unfold dlay_below, dimg_S in BEL. unfold RELRO_LO, RELRO_HI.
  cbn [disjoint_from]. lia.
Qed.


Definition hi_body (PBL : Z) (X0 X1 X2 X3 X4 X5 X6 : deflate_state) (mb d : Z) (buf : option Z) (len last : Z) : Prop :=
  bt_safe X0 TL /\ bt_safe X1 TD
  /\ (0 <= ds_l_max_code X2 /\ ds_l_max_code X2 + 1 < 573) /\ (forall i, 0 <= i <= ds_l_max_code X2 -> 0 <= Len X2 TL i <= 15)
  /\ (forall i, 0 <= i < 573 -> 0 <= arr_get (tree_dl X2 TL) i < 65536)
  /\ (forall i, 0 <= i < 39 -> 0 <= arr_get (ds_bl_tree_fc X2) i < 65536)
  /\ (0 <= ds_d_max_code X3 /\ ds_d_max_code X3 + 1 < 61) /\ (forall i, 0 <= i <= ds_d_max_code X3 -> 0 <= Len X3 TD i <= 15)
  /\ (forall i, 0 <= i < 61 -> 0 <= arr_get (tree_dl X3 TD) i < 65536)
  /\ (forall i, 0 <= i < 39 -> 0 <= arr_get (ds_bl_tree_fc X3) i < 65536)
  /\ bt_safe X4 TB
  /\ ((forall i, 0 <= i < 19 -> 0 <= arr_get (ds_bl_tree_dl X5) i < 16)
      /\ (forall i, 0 <= i < 39 -> 0 <= arr_get (ds_bl_tree_dl X5) i < 65536))
  /\ 0 <= ds_opt_len X5 < 2 ^ 63 /\ 0 <= ds_static_len X5 < 2 ^ 63 /\ 0 <= ds_strategy X5 <= 4
  /\ match d with
     | 0 => RefFlushBlk13.stat_ok PBL last X6
     | 1 => RefFlushBlk12.dyn_ok PBL last X6 mb
     | _ => RefFlushBlk13.sto_ok PBL X6 buf len last
     end.

Section WithBuildTree.



End WithBuildTree.
