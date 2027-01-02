(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.InitMem ubsan_halts.P.Z_kit
  Core.P.Z_dview Core.P.Z_drep Core.P.Z_dkit Core.P.Z_trees_iface Core.P.Z_defl_iface Core.P.Z_slow_kit
  Core.P.Z_tr_kit Core.P.Z_adler32 Core.P.Zg_adler32_iface Core.P.Zg_defl_iface ubsan_halts.P.Zg_sto_model
  Asan.P.Zg_sto_ole Asan.P.Zg_sto_kit Asan.P.Zg_sto_loop Asan.P.Zg_sto_used Asan.P.Zg_sto_fill Asan.P.Zg_sto_read2
  Asan.P.Zg_sto_fin.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.SendModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.RefDeflStored2 ubsan_halts.Z.RefDeflStored4
  ubsan_halts.Z.RefDeflStored5 ubsan_halts.Z.RefDeflStored6 ubsan_halts.Z.RefDeflStored7 ubsan_halts.Z.RefDeflStored8
  ubsan_halts.Z.RefDeflStored9 ubsan_halts.Z.RefDeflSafeS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation OL s := (length (cs_out_rev (ds_strm s))).

Definition sto_s2 (ai0 : Z) (sL : deflate_state) : deflate_state :=
  hw_st (st_wupd sL (ai0 - cs_avail_in (ds_strm sL))).

Definition sto_cond (flush : Z) (s2 : deflate_state) : bool :=
  negb (flush =? Z_NO_FLUSH) && negb (flush =? Z_FINISH) && (cs_avail_in (ds_strm s2) =? 0) && (ds_strstart s2 =? ds_block_start s2).

Definition sto_s4 (s2 : deflate_state) : deflate_state :=
  hw_st (st_fillw (fst (st_slide3 s2 (ds_window_size s2 - ds_strstart s2)))
                  (fmin (snd (st_slide3 s2 (ds_window_size s2 - ds_strstart s2)))
                        (cs_avail_in (ds_strm (fst (st_slide3 s2 (ds_window_size s2 - ds_strstart s2))))))).

Definition sto_tail (flush ai0 : Z) (sL : deflate_state) (last : Z) : deflate_state * block_state :=
  if negb (last =? 0) then (sto_s2 ai0 sL, finish_done)
  else if sto_cond flush (sto_s2 ai0 sL) then (sto_s2 ai0 sL, block_done)
  else st_final (sto_s4 (sto_s2 ai0 sL)) flush.

Lemma tail_fd : forall flush ai0 sL last, last = 1 -> sto_tail flush ai0 sL last = (sto_s2 ai0 sL, finish_done).
Proof. intros flush ai0 sL last ->. reflexivity. Qed.

Lemma tail_bd : forall flush ai0 sL last s2, s2 = sto_s2 ai0 sL -> last = 0 ->
  flush <> Z_NO_FLUSH -> flush <> Z_FINISH -> cs_avail_in (ds_strm s2) = 0 -> ds_strstart s2 = ds_block_start s2 ->
  sto_tail flush ai0 sL last = (s2, block_done).
Proof.
  intros flush ai0 sL last s2 E2 -> NF1 NF2 HAI HSB. unfold sto_tail. change (negb (0 =? 0)) with false. cbv iota.
  rewrite <- E2. unfold sto_cond. rewrite HAI, HSB, Z.eqb_refl, Z.eqb_refl.
  replace (flush =? Z_NO_FLUSH) with false by (symmetry; apply Z.eqb_neq; exact NF1).
  replace (flush =? Z_FINISH) with false by (symmetry; apply Z.eqb_neq; exact NF2).
  reflexivity.
Qed.

Lemma tail_fill : forall flush ai0 sL last s2, s2 = sto_s2 ai0 sL -> last = 0 -> sto_cond flush s2 = false ->
  sto_tail flush ai0 sL last = st_final (sto_s4 s2) flush.
Proof.
  intros flush ai0 sL last s2 E2 -> HC. unfold sto_tail. change (negb (0 =? 0)) with false. cbv iota.
  rewrite <- E2, HC. reflexivity.
Qed.

Lemma wrap_st_wupd : forall s u, ds_wrap (st_wupd s u) = ds_wrap s.
Proof.
  intros s u. unfold st_wupd.
  destruct (negb (u =? 0)); [| reflexivity].
  destruct (ds_w_size s <=? u); [dsred; reflexivity|].
  destruct (ds_window_size s - ds_strstart s <=? u); cbv zeta; dsred; [| reflexivity].
  destruct (ds_matches _ <? 2); dsred; destruct (_ <? ds_insert _); dsred; reflexivity.
Qed.

Lemma wrap_hw_st : forall s, ds_wrap (hw_st s) = ds_wrap s.
Proof. intros s. unfold hw_st. destruct (_ <? _); dsred; reflexivity. Qed.

Lemma wrap_st_slide3 : forall s h, ds_wrap (fst (st_slide3 s h)) = ds_wrap s.
Proof.
  intros s h. unfold st_slide3.
  destruct ((h <? cs_avail_in (ds_strm s)) && (ds_w_size s <=? ds_block_start s)); [| rewrite fst_pr; reflexivity].
  cbv zeta. rewrite fst_pr.
  destruct (ds_matches _ <? 2); dsred; destruct (_ <? ds_insert _); dsred; reflexivity.
Qed.

Lemma ai_hw_fillw : forall s n, 0 <= n <= cs_avail_in (ds_strm s) ->
  cs_avail_in (ds_strm (hw_st (st_fillw s n))) <= cs_avail_in (ds_strm s).
Proof.
  intros s n Hn. destruct (hw_st_facts (st_fillw s n)) as (_ & _ & E & _). rewrite E.
  destruct (Z.eq_dec n 0) as [-> |Hnz]; [rewrite st_fillw_0; lia|].
  rewrite (st_fillw_eq s s n eq_refl ltac:(lia)). unfold st_rbw, rbw_mid. cbv zeta.
  destruct (ds_wrap s =? 1); [| destruct (ds_wrap s =? 2)]; dsred; lia.
Qed.

Lemma ole_tail : forall flush ai0 sL last, (OL sL <= OL (fst (sto_tail flush ai0 sL last)))%nat.
Proof.
  intros flush ai0 sL last. unfold sto_tail.
  destruct (negb (last =? 0)); [rewrite fst_pr; unfold sto_s2; rewrite ole_hw, ole_wupd; lia|].
  destruct (sto_cond flush (sto_s2 ai0 sL)); [rewrite fst_pr; unfold sto_s2; rewrite ole_hw, ole_wupd; lia|].
  eapply Nat.le_trans; [| apply ole_final]. unfold sto_s4, sto_s2. rewrite ole_hw, ole_fillw, ole_slide3, ole_hw, ole_wupd. lia.
Qed.

Lemma deflate_stored_tail : forall X flush, st_entry X -> ds_w_size X = 32768 -> ds_pending_buf_size X = 65536 ->
  deflate_stored X flush
  = sto_tail flush (cs_avail_in (ds_strm X))
      (fst (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm X) + 1)) X flush 32768))
      (snd (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm X) + 1)) X flush 32768)).
Proof.
  intros X flush SE WS PBS. pose proof SE as [HV Hp Hpo Hbb Hpbs Hao]. pose proof (vi_ai _ HV) as Vai. pose proof (vi_ni _ HV) as Vni.
  rewrite deflate_stored_eq. cbv zeta.
  replace (wrap32 (MIN (ds_pending_buf_size X - 5) (ds_w_size X))) with 32768 by (rewrite PBS, WS; reflexivity).
  destruct (loop_TI (Z.to_nat (cs_avail_out (ds_strm X) + 1)) X flush 32768 SE ltac:(rewrite WS; lia) ltac:(lia)) as [_ R]. cbv zeta in R.
  revert R.
  generalize (snd (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm X) + 1)) X flush 32768)) as last.
  generalize (fst (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm X) + 1)) X flush 32768)) as sL.
  intros sL last (HTL & SL & BSL & INL & ANL & AIL & AOL & OLL & Hlast & BVL).
  pose proof HTL as [HVL HpL HpoL HbbL HpbsL HaoL]. pose proof SL as (W1 & W2 & W3 & W4 & _). dsred in W4.
  replace (wrap32 (cs_avail_in (ds_strm X) - cs_avail_in (ds_strm sL))) with (cs_avail_in (ds_strm X) - cs_avail_in (ds_strm sL))
    by (rewrite wrap32_mod; symmetry; apply Z.mod_small; lia).
  unfold sto_tail, sto_s2, sto_cond, sto_s4.
  destruct (wupd_so_inv sL (cs_avail_in (ds_strm X) - cs_avail_in (ds_strm sL)) HVL ltac:(rewrite W4; lia) ltac:(lia)) as (HV1 & B1 & ST1 & WS1).
  destruct (hw_st_so_inv (st_wupd sL (cs_avail_in (ds_strm X) - cs_avail_in (ds_strm sL))) HV1 ltac:(rewrite WS1, W4; lia))
    as (HV2 & B2 & ST2 & STR2 & BS2 & WSZ2 & WS2).
  revert HV2 WS2. generalize (hw_st (st_wupd sL (cs_avail_in (ds_strm X) - cs_avail_in (ds_strm sL)))). intros s2 HV2 WS2.
  pose proof (vi_str _ HV2) as Vstr2. pose proof (vi_bs _ HV2) as Vbs2. pose proof (vi_wsz _ HV2) as Vwsz2.
  replace (wrap32 (ds_window_size s2 - ds_strstart s2)) with (ds_window_size s2 - ds_strstart s2)
    by (rewrite wrap32_mod; symmetry; apply Z.mod_small; rewrite Vwsz2; rewrite WS2, WS1, W4, WS in *; lia).
  reflexivity.
Qed.

Section BODY.
Variables (L : dlay) (flush ai0 : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis HFL : 0 <= flush <= 5.
End BODY.

