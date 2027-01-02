(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Zg_fast_hash.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67; 143 of its 158 lines of code are new or changed and 129 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/Zg_fastA_stages.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA ZBridge Arr RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_defl_iface Z_slow_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel RefDeflSafeW RefDeflFast1 RefDeflFast2 RefDeflFast3 RefDeflFast6 LmatchModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout RT_iface D_defs D_kit Zlib_iface Zh_kit ZA_kit ZA_env Z_dimgA Z_defl_iface Zg_defl_ifaceA Z_lmatchA2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Z_slowA_defs Zg_defl_iface2A Zg_fastA_defs Zg_fastA_kit Zg_fastA_hash Zg_fastA_lm Zg_fastA_dist1 Zg_fastA_dist2 Zg_fastA_ins Zg_fastA_lit Zg_fastA_dist.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section STG.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo sp_ : Z).
Variables (gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 : word) (me : mem).
Hypothesis FDO : fdfs_only PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis LO : lo + ZA_FAST_STACK <= sp_.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp_ + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp_.
Hypothesis IO : dio_sep haI L (zlength inp) (Z.of_nat (length rest0)) lo sp_.
Hypothesis AL : sp_ mod 16 = 0.
Hypothesis INO : inp = [] \/ in_chunk (rt_live RT Σ0) (dl_NI L) (zlength inp) \/ in_stk RT Σ0 sp_ (dl_NI L) (zlength inp).
Hypothesis ONO : rest0 = [] \/ in_chunk (rt_live RT Σ0) (dl_NO L) (Z.of_nat (length rest0)).

Local Notation FI := (FINVA RT Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me).
Local Notation WI := (WINVF L flush rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0).
Local Notation FKHQ' := (FKHQ RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me).
Local Notation FKMT' := (FKMT RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me).
Local Notation FKDI' := (FKDI RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me).
Local Notation FKLI' := (FKLI RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me).
Local Notation FKA' := (FKA RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me).
Local Notation FKSA' := (FKSA RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me).

Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.

Local Ltac finva_open SINV :=
  pose proof SINV as (SAME & ENV & PRES & WMe & FR & ST & ZS & OUT & ROOM & DIN);
  pose proof (de_live _ _ _ _ _ _ ENV) as LV; pose proof (de_low _ _ _ _ _ _ ENV) as LOW;
  pose proof (FINVA_AM RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me SPH ONO _ _ _ _ _ _ _ _ _ _ _ SINV) as AM;
  pose proof (WINVF_refl RT Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me _ _ _ _ _ _ _ _ _ _ _ SINV) as W0.

Definition edl_post (m : mem) (s' : deflate_state) : machine_state -> Prop :=
  fun ms => exists (F' : bvmap 5 word) (fc' : fcsr0) (m' : mem) (x1 x5 x6 x11 x12 x13 x14 x15 x17 x29 x30 x31 j32 : word) (zq1 zq2 zq3 : list byte) (zqv : word),
    ms = MS (fastRA L sp_ gp (wz TP_A) x1 x5 x6 (SH128r L) (SH112r L) (wz (ds_match_length s')) x11 x12 x13 x14 x15 (wz (dl_As L + 5888)) x17
                   (SH88r L) (SH120r L) (SH140r L) (SH160r L) x29 x30 x31)
            F' (wz (if 3 <=? ds_match_length s' then FA_DIST else FA_LIT)) fc' None m' (seg_rom bsegs)
    /\ WI m s' m' j32 (SH96r L) (SH172r L) zq1 zq2 zq3 zqv.

Lemma edl_post_intro : forall m s', EDL L flush rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 (edl_post m s') m s'.
Proof. intros m s'. unfold EDL. intros. apply evt_done. unfold edl_post. do 20 eexists. split; [reflexivity| eassumption]. Qed.

Lemma stage_hash : forall (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state),
  trip_inv X -> 3 <= ds_lookahead X -> ds_w_size X = 32768 -> ds_hash_size X = 32768 ->
  (let s := ins_str X (ds_strstart X) in let hh := hash_hh X in
   ds_w_size s = 32768 /\ 0 <= ds_strstart s <= 65536 /\ 0 <= ds_match_length s <= 258 /\ 0 <= hh < 65536 /\ (lm_cond s hh = true -> lm_ok s hh)
   /\ 0 <= ds_match_length (st_match s hh) <= 258) ->
  (3 <= ds_match_length (st_match (ins_str X (ds_strstart X)) (hash_hh X)) -> FKDI' T Σc k (st_match (ins_str X (ds_strstart X)) (hash_hh X))) ->
  (ds_match_length (st_match (ins_str X (ds_strstart X)) (hash_hh X)) < 3 -> FKLI' T Σc k (st_match (ins_str X (ds_strstart X)) (hash_hh X))) ->
  FKHQ' T Σc k X.
Proof.
  intros T Σc k X SV LA3 WS HS (WS' & Rss & Rml & Rhh & LMOK & Rml') KD KL.
  unfold FKHQ. intros until c. intros SINV Hc. finva_open SINV.
  pose proof BEL as BEL'. below_openA BEL'. unfold ZA_FAST_STACK, RT_STACK in LO.
  assert (G_LO : lo + 512 <= sp_) by lia.
  set (s' := st_match (ins_str X (ds_strstart X)) (hash_hh X)) in *.
  pose proof (fastA_hash RT AF Σc L flush inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 G_LO LOS SPH LAY BEL IO LV
                (edl_post m s') m X x1 x5 x6 x10 x11 x12 x13 x14 x15 x16 x17 x29 x30 x31 F fc m j32 zp1 zp2 zp3 zresv AM W0 SV LA3 WS HS) as W.
  lazymatch type of W with ?E -> _ => assert (HE : E); [| specialize (W HE)] end.
  { apply (fastA_lmq RT AF Σc L flush inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 G_LO LOS SPH LAY BEL IO LV LOW _ m);
      [exact AM| exact WS'| exact Rss| exact Rml| exact Rhh| exact LMOK|].
    apply edl_post_intro. }
  walk_cps W c Hc Σc MST. intros c1 Hc1. clear Hc.
  destruct (ASTA_unpack RT Σc _ _ c1 Hc1) as (ms1 & (F' & fc' & m1 & y1 & y5 & y6 & y11 & y12 & y13 & y14 & y15 & y17 & y29 & y30 & y31 & i32 & zq1 & zq2 & zq3 & zqv & -> & W1) & Hc1'). clear Hc1.
  pose proof (FINVA_of_WINVF RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me LOS SPH LAY BEL IO ONO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SINV W1) as SINV1.
  destruct (Z.le_gt_cases 3 (ds_match_length s')) as [P3|P3].
  - replace (3 <=? ds_match_length s') with true in Hc1' by (symmetry; apply Z.leb_le; lia).
    eapply (KD P3); [exact SINV1| exact Hc1'].
  - replace (3 <=? ds_match_length s') with false in Hc1' by (symmetry; apply Z.leb_gt; lia).
    eapply (KL P3); [exact SINV1| exact Hc1'].
Qed.

Lemma stage_mtest : forall (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state),
  0 <= ds_match_length X <= 258 ->
  (3 <= ds_match_length X -> FKDI' T Σc k X) ->
  (ds_match_length X < 3 -> FKLI' T Σc k X) ->
  FKMT' T Σc k X.
Proof.
  intros T Σc k X Rml KD KL.
  unfold FKMT. intros until c. intros SINV Hc. finva_open SINV.
  pose proof BEL as BEL'. below_openA BEL'. unfold ZA_FAST_STACK, RT_STACK in LO.
  assert (G_LO : lo + 512 <= sp_) by lia.
  pose proof (fastA_mtest RT AF Σc L flush inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 G_LO LOS SPH LAY BEL IO LV LOW
                (edl_post m X) m X AM Rml (edl_post_intro m X) x1 x5 x6 x10 x11 x12 x13 x14 x15 x16 x17 x29 x30 x31 F fc m j32 zp1 zp2 zp3 zresv W0) as W.
  walk_cps W c Hc Σc MST. intros c1 Hc1. clear Hc.
  destruct (ASTA_unpack RT Σc _ _ c1 Hc1) as (ms1 & (F' & fc' & m1 & y1 & y5 & y6 & y11 & y12 & y13 & y14 & y15 & y17 & y29 & y30 & y31 & i32 & zq1 & zq2 & zq3 & zqv & -> & W1) & Hc1'). clear Hc1.
  pose proof (FINVA_of_WINVF RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me LOS SPH LAY BEL IO ONO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SINV W1) as SINV1.
  destruct (Z.le_gt_cases 3 (ds_match_length X)) as [P3|P3].
  - replace (3 <=? ds_match_length X) with true in Hc1' by (symmetry; apply Z.leb_le; lia).
    eapply (KD P3); [exact SINV1| exact Hc1'].
  - replace (3 <=? ds_match_length X) with false in Hc1' by (symmetry; apply Z.leb_gt; lia).
    eapply (KL P3); [exact SINV1| exact Hc1'].
Qed.

Lemma stage_dist : forall (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state),
  trip_inv X -> 3 <= ds_match_length X -> dist_ok X -> 1 <= ds_lookahead X <= 65536 ->
  ds_w_size X = 32768 -> ds_hash_size X = 32768 -> ds_lit_bufsize X = 16384 ->
  (snd (st_dist X) = false -> FKA' T Σc k FA_HEAD (fst (st_dist X))) ->
  (snd (st_dist X) = true -> FKSA' T Σc k (fst (st_dist X))) ->
  FKDI' T Σc k X.
Proof.
  intros T Σc k X SV ML3 DOK RLA WS HS LBS KH KA.
  unfold FKDI. intros until c. intros SINV Hc. finva_open SINV.
  pose proof BEL as BEL'. below_openA BEL'. unfold ZA_FAST_STACK, RT_STACK in LO.
  assert (G_LO : lo + 512 <= sp_) by lia.
  pose proof (fastA_dist RT AF Σc L flush inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 G_LO LOS SPH LAY BEL IO LV LOW
                m X x1 x5 x6 x11 x12 x13 x14 x15 x17 x29 x30 x31 F fc m j32 zp1 zp2 zp3 zresv AM W0 SV ML3 DOK RLA WS HS LBS) as W.
  walk_cps W c Hc Σc MST. intros c1 Hc1. clear Hc.
  destruct (ASTA_unpack RT Σc _ _ c1 Hc1) as (ms1 & (F' & fc' & m1 & y1 & y5 & y6 & y7 & y8 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y21 & y23 & y24 & y28 & y29 & y30 & y31 & i32 & zq1 & zq2 & zq3 & zqv & W1 & ->) & Hc1'). clear Hc1.
  pose proof (FINVA_of_WINVF RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me LOS SPH LAY BEL IO ONO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SINV W1) as SINV1.
  destruct (snd (st_dist X)) eqn:EB.
  - eapply (KA eq_refl); [exact SINV1| exact Hc1'].
  - eapply (KH eq_refl); [exact SINV1| exact Hc1'].
Qed.

Definition lit_postA (mb : mem) (X : deflate_state) (j32 : word) : machine_state -> Prop :=
  fun ms => exists (F : bvmap 5 word) (fc : fcsr0) (m' : mem) (x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x21 x23 x24 x28 x29 x30 x31 : word) (zp1 zp2 zp3 : list byte) (zresv : word),
    WI mb (tlit1 X) m' j32 (SH96r L) (SH172r L) zp1 zp2 zp3 zresv
    /\ ms = MS (fastRA L sp_ gp (wz TP_A) x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x21 x23 x24 x28 x29 x30 x31)
              F (wz (if ds_sym_next X + 3 =? ds_sym_end X then FA_FBA else FA_HEAD)) fc None m' (seg_rom bsegs).

Lemma stage_lit : forall (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state),
  trip_inv X -> 1 <= ds_lookahead X -> ds_strstart X < 65536 -> ds_w_size X = 32768 -> ds_lit_bufsize X = 16384 ->
  (ds_sym_next X + 3 <> ds_sym_end X -> FKA' T Σc k FA_HEAD (tlit1 X)) ->
  (ds_sym_next X + 3 = ds_sym_end X -> FKSA' T Σc k (tlit1 X)) ->
  FKLI' T Σc k X.
Proof.
  intros T Σc k X SV LA1 SS WS LBS KH KA.
  unfold FKLI. intros until c. intros SINV Hc. finva_open SINV.
  pose proof BEL as BEL'. below_openA BEL'. unfold ZA_FAST_STACK, RT_STACK in LO.
  assert (G_LO : lo + 512 <= sp_) by lia.
  pose proof (fastA_lit RT AF Σc L flush inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 G_LO LOS SPH LAY BEL IO LV LOW
                (lit_postA m X j32) m X x1 x5 x6 x10 x11 x12 x13 x14 x15 x16 x17 x29 x30 x31 F fc m j32 zp1 zp2 zp3 zresv AM W0 SV LA1 SS WS LBS) as W.
  lazymatch type of W with ?E1 -> ?E2 -> _ => assert (HE1 : E1); [| assert (HE2 : E2); [| specialize (W HE1 HE2)]] end.
  { intros NE. unfold EHF. intros. apply evt_done. unfold lit_postA. do 27 eexists. split; [eassumption|].
    replace (ds_sym_next X + 3 =? ds_sym_end X) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity. }
  { intros EQ. unfold EHF. intros. apply evt_done. unfold lit_postA. do 27 eexists. split; [eassumption|].
    replace (ds_sym_next X + 3 =? ds_sym_end X) with true by (symmetry; apply Z.eqb_eq; lia). reflexivity. }
  walk_cps W c Hc Σc MST. intros c1 Hc1. clear Hc.
  destruct (ASTA_unpack RT Σc _ _ c1 Hc1) as (ms1 & (F' & fc' & m1 & y1 & y5 & y6 & y7 & y8 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y21 & y23 & y24 & y28 & y29 & y30 & y31 & zq1 & zq2 & zq3 & zqv & W1 & ->) & Hc1'). clear Hc1.
  pose proof (FINVA_of_WINVF RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me LOS SPH LAY BEL IO ONO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SINV W1) as SINV1.
  destruct (Z.eq_dec (ds_sym_next X + 3) (ds_sym_end X)) as [EQ|NE].
  - replace (ds_sym_next X + 3 =? ds_sym_end X) with true in Hc1' by (symmetry; apply Z.eqb_eq; lia).
    eapply (KA EQ); [exact SINV1| exact Hc1'].
  - replace (ds_sym_next X + 3 =? ds_sym_end X) with false in Hc1' by (symmetry; apply Z.eqb_neq; lia).
    eapply (KH NE); [exact SINV1| exact Hc1'].
Qed.
End STG.
