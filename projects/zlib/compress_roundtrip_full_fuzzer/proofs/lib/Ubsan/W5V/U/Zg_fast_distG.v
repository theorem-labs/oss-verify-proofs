(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5V.U.Zg_fast_distG — U G copy of                      at every deflateInit2 geometry (                  ,                     mmap-port's porter rules + the U kit map; statement pins dropped).  NEW. *)

(*                   (u5/gfix21): this text = the r11/r12 copy md5          with the KT1FG intros at 1.4 (no y12); it reads       's 1.4 Zg_fast_dist1G (gfix17), Zg_fast_dist2G (gfix16) and Zg_fast_insG (gfix20). *)
(* gp-strip (                  ): live W5V/U/Zg_fast_dist.v md5                                 , record proofs -> DEV STUB (record-base) *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_slow_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_slow_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zg_slow_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zg_fast_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_fast_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_fast_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_fw_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_fast_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_fw_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_slow_frameG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_fast_dist1G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_fast_dist2G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_fast_insG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_emitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.FillWinModel ubsan_halts.Z.RefDeflFast1 ubsan_halts.Z.RefDeflFastM ubsan_halts.Z.RefDeflFast2
  ubsan_halts.Z.RefDeflFast3 ubsan_halts.Z.RefDeflFast6.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section FDIST.
Variables (L : dlay) (WS HS LB : Z) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctxG L WS HS LB inp rest0 lo r me.

Lemma fast_distG : forall (Q : machine_state -> Prop) (X : deflate_state),
  trip_inv X -> 3 <= ds_match_length X -> dist_ok X -> 1 <= ds_lookahead X <= 2 * WS ->
  (snd (st_dist X) = false -> FKG L WS HS LB flush rest0 lo r fj F fc me Q Z_FAST_HEAD (fst (st_dist X))) ->
  (snd (st_dist X) = true -> FKAG L WS HS LB flush rest0 lo r fj F fc me Q (fst (st_dist X))) ->
  FKDG L WS HS LB flush rest0 lo r fj F fc me Q X.
Proof using All.
  intros Q X TI ML DO LA H0 H1.
  pose proof DO as (DOa & DOb & DOc).
  refine (fast_tdist1G L WS HS LB flush inp rest0 lo r fj F fc me CTX Q X TI ML LA _).
  unfold KT1FG. intros y1 y5 y6 y7 y13 y14 y15 y16 y17 y28 y29 y30 y31 m' FIN.
  (*                   (gfix21): the 1.4 KT1FG (u5/gfix17 Zg_fast_dist1G) has 13 register words, no y12. *)
  assert (EW : ds_w_size (tdist1 X) = ds_w_size X) by (unfold tdist1; dsred; reflexivity).
  assert (EH : ds_hash_size (tdist1 X) = ds_hash_size X) by (unfold tdist1; dsred; reflexivity).
  assert (EL : ds_lit_bufsize (tdist1 X) = ds_lit_bufsize X) by (unfold tdist1; dsred; reflexivity).
  assert (RNG : 512 <= ds_w_size X <= 32768 /\ 256 <= ds_hash_size X <= 65536 /\ 128 <= ds_lit_bufsize X <= 32768).
  { destruct FIN as ((_ & DST) & _). pose proof (geoG_ranges _ (stg_geo _ _ _ _ DST)). rewrite EW, EH, EL in H. exact H. }
  set (T := tdist2 (tdist1 X) (d_code (tdist_D X))).
  assert (TML : ds_match_length T = ds_match_length X) by (subst T; unfold tdist2, tdist1; dsred; reflexivity).
  assert (TSS : ds_strstart T = ds_strstart X) by (subst T; unfold tdist2, tdist1; dsred; reflexivity).
  assert (TLA : ds_lookahead T = ds_lookahead X - ds_match_length X) by (subst T; unfold tdist2, tdist1; dsred; reflexivity).
  assert (TSN : ds_sym_next T = ds_sym_next X + 3) by (subst T; unfold tdist2, tdist1; dsred; reflexivity).
  assert (TSE : ds_sym_end T = ds_sym_end X) by (subst T; unfold tdist2, tdist1; dsred; reflexivity).
  assert (ILF : ILIFG WS HS T).
  { pose proof FIN as (_ & (SW & SH & SL) & _). rewrite EW in SW. rewrite EH in SH.
    pose proof (ti_hm _ TI). pose proof (ti_wm _ TI). pose proof (ti_hs _ TI). pose proof (ti_ih _ TI).
    pose proof (ti_str _ TI). pose proof (ti_wb _ TI) as WB. pose proof (ti_hb _ TI) as HB.
    unfold ILIFG. subst T. unfold tdist2, tdist1. dsred. 
    repeat split; try lia.
    all: first [ (destruct (WB j ltac:(lia)); lia) | (destruct (HB j ltac:(lia)); lia) ]. }
  pose proof (ti_ml _ TI).
  pose proof FIN as (_ & (SW0 & _) & _). rewrite EW in SW0.
  pose proof (tally_dist_eq X) as (TDE1 & TDE2). cbv zeta in TDE1. fold T in TDE1.
  assert (S1N : ds_sym_next (tdist1 X) = ds_sym_next X + 3) by (unfold tdist1; dsred; reflexivity).
  assert (S1E : ds_sym_end (tdist1 X) = ds_sym_end X) by (unfold tdist1; dsred; reflexivity).
  pose proof (ti_sn _ TI) as TSNB. pose proof (ti_se _ TI) as TSEB.
  assert (HSN1 : ds_sym_next (tdist1 X) <> ds_sym_end (tdist1 X) -> (st_dist X).2 = false).
  { rewrite TDE2, S1N, S1E. intros Hn; apply Z.eqb_neq; exact Hn. }
  assert (HSN2 : ds_sym_next (tdist1 X) = ds_sym_end (tdist1 X) -> (st_dist X).2 = true).
  { rewrite TDE2, S1N, S1E. intros Hn; apply Z.eqb_eq; exact Hn. }
  eapply (fast_tdist2G L WS HS LB flush inp rest0 lo r fj F fc me CTX).
  - exact FIN.
  - unfold tdist_D in *. pose proof (Z.mod_pos_bound (ds_strstart X - ds_match_start X + -1) (2^16) ltac:(lia)). lia.
  - unfold tdist1. dsred. lia.
  - unfold tdist1. dsred. lia.
  - unfold tdist1. dsred. lia.
  - pose proof (ti_lazy _ TI). unfold tdist1. dsred. lia.
  - unfold tdist1. dsred. pose proof (ti_sn _ TI). lia.
  - unfold tdist1. dsred. pose proof (ti_se _ TI). lia.
  - exact (ti_dfc _ TI).
  - intros Hc. fold T in Hc.
    assert (HF : (st_dist X).1 = st_ins T) by (rewrite TDE1, Hc; reflexivity).
    apply (fast_insbrG L WS HS LB flush inp rest0 lo r fj F fc me CTX Q T (ds_sym_next (tdist1 X)) (ds_sym_end (tdist1 X))).
    + exact ILF.
    + unfold ins_cond in Hc. rewrite TML. lia.
    + rewrite TML, TSS. lia.
    + rewrite S1N. lia.
    + rewrite S1E. lia.
    + intros Hne. rewrite <- HF. apply H0. apply HSN1. exact Hne.
    + intros He. rewrite <- HF. apply H1. apply HSN2. exact He.
  - intros Hc. fold T in Hc.
    assert (HF : (st_dist X).1 = noins_st T) by (rewrite TDE1, Hc, noins_eq; reflexivity).
    apply (fast_noinsG L WS HS LB flush inp rest0 lo r fj F fc me CTX Q T (ds_sym_next (tdist1 X)) (ds_sym_end (tdist1 X))).
    + exact ILF.
    + rewrite TML. lia.
    + rewrite TML, TSS. lia.
    + rewrite S1N. lia.
    + rewrite S1E. lia.
    + intros Hne. rewrite <- HF. apply H0. apply HSN1. exact Hne.
    + intros He. rewrite <- HF. apply H1. apply HSN2. exact He.
Qed.
End FDIST.
