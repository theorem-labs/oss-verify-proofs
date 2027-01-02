(* SPDX-License-Identifier: MIT *)
(** * Bridge.DEmit.BrTopDefs — helpers for Bridge/DEmit's top: the block driver, the deflate
    entry and the [BrCompressCall] assembly.

    - frames: [dst_rel] survives S5's [set_status] / [set_last_flush] against RT's
      [setD_status] / [setD_lastflush]; [strm_rel] reads the two streams only;
    - the pairs' S5 side conditions from S5's own safety invariant [DC] (RefDeflSafeI1):
      [dc_room] (room in the queue), [dc_bits] (the bit buffer, the queue below the symbol
      area), [fp_ok_of_DC] (BrFlush's integer premises), [st_inv_of_DC] ([DStored]'s level-0
      invariant) and [em_inv_of_DC] (Bridge/DEmit's emission invariant, through S5's
      [RefDeflSafeLF.DC_fb_entry]). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Z Require DeflateState DeflateLz DeflateBlk Deflate
  RefDeflateRel RefDeflSafeG RefDeflSafeI1 RefDeflSafeLF RefDeflSafeFB.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Base Chunk ZBitsOut Trees Deflate.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Bridge Require Import IRelArr IRelDefl S5Fields BrFlush.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Bridge.DEmit Require Import DEmitIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Bridge.DEmit Require DStoredIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Bridge.DMatch Require Import DMatchIface.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_BrTopDefs () := "I99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z<DeflateState5cstrm00I99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z<DeflateState=deflate_state00I;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge5DEmit9BrTopDefs3SI14C0OK00C;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge5DEmit9BrTopDefs3SI12DCI47Corelib4Init5Logic2eq00I47Corelib7Numbers7BinNums1Z00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge8IRelDefl2DS:ds_pendingK47Corelib7Numbers7BinNums1Z01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge8IRelDefl2DS;ds_sym_nextC56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive03C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge8IRelDefl2DS8ds_levelC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z3addC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge8IRelDefl2DS<cs_total_outC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge8IRelDefl2DS<cs_avail_outC56Stdlib6ZArith6BinInt1Z3powK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive01C;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge5DEmit9BrTopDefs3SLF;DC_fb_entryC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge5DEmit9BrTopDefs9dmode_posC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegK47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula05I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes4unit01C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findI47Corelib4Init5Logic3and00I99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z=RefDeflSafeFB8fb_entry00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge5DEmit9BrTopDefs6dc_outC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge8IRelDefl2DS7ds_strmC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z6ZIface7arr_lenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge8IRelDefl2DS>ds_pending_bufC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge5DEmit9DEmitDefs6em_invC56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z<DeflateState;ds_strstartC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z<DeflateState>ds_block_startC56Stdlib6ZArith6BinInt1Z3oppC56Stdlib6ZArith6BinInt1Z3mulC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z<DeflateState9ds_w_sizeC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z<DeflateState<ds_lookaheadC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z<DeflateState9ds_windowC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z6ZIface7arr_getC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z<DeflateState8ds_levelC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z<DeflateState;ds_strategyC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z<DeflateState<cs_data_typeC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z<DeflateState7ds_strmC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z<DeflateState>ds_lit_bufsizeC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z<DeflateState>ds_pending_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z<DeflateState:ds_sym_endC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z<DeflateState:ds_pendingC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z<DeflateState>ds_pending_outC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z<DeflateState;ds_bi_validC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z<DeflateState9ds_bi_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z<DeflateState<cs_total_outC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z<DeflateState<cs_avail_outC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z<DeflateState;ds_sym_nextC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z>DeflateOverlay4nsymC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z>DeflateOverlay7sym_okbC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z>DeflateOverlay9freq_histC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z<DeflateState:ds_opt_lenC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z<DeflateState=ds_static_lenC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z9TreeModel9tree_lensI99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z<DeflateState7tree_id00C99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z<DeflateState7tree_fcC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z<DeflateState7tree_dlC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z<DeflateState8ds_depthC99OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit1Z<DeflateState;ds_bl_countI47Corelib4Init5Logic2ex00K47Corelib4Init5Logic3and01I:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge5DEmit9DEmitDefs7em_core00C;9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge5DEmit9DEmitDefs2DO4nsymC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge8IRelDefl2DS>ds_lit_bufsizeK:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit6Bridge5DEmit9DEmitDefs7em_core01K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes6option02K47Corelib4Init9Datatypes4list02K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega=RingMicromega3Op201K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega7EnvRing5PExpr04".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Module SI1 := OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Z.RefDeflSafeI1.
Module SLF := OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Z.RefDeflSafeLF.
Module SFB := OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Z.RefDeflSafeFB.
Module SG := OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Z.RefDeflSafeG.
Module RRel := OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Z.RefDeflateRel.

(** Split every conjunction on both sides and match the pieces (a hypothesis is tried before
    [split], which would also introduce the binders of a [forall] conjunct). *)
Ltac rel_close :=
  repeat match goal with H : _ /\ _ |- _ => destruct H end;
  repeat first [assumption | reflexivity | split].

Ltac rel_unfold :=
  unfold dst_rel, geom_rel, lz_rel, bw_rel, pend_rel, sym_rel, tree_rel, strm_rel, DS.sym_buf_get in *;
  cbv zeta in *;
  cbn [RD.setD_status RD.setD_lastflush RD.d_cfg RD.d_status RD.d_lastflush RD.d_wrap RD.d_ts RD.d_ls
       RD.d_strm].

(* ------------------------------------------------------------------------- *)
(* 1.  Frames                                                                *)
(* ------------------------------------------------------------------------- *)

(* The two values are separate arguments: S5's and RT's state constants are distinct names. *)
Lemma dst_rel_set_status : forall s t pre_out pre_in v v', v = v' ->
  dst_rel s t pre_out pre_in -> dst_rel (DS.set_status s v) (RD.setD_status v' t) pre_out pre_in.
Proof. intros s t pre_out pre_in v v' <- H. rel_unfold. autorewrite with s5f_status. rel_close. Qed.

Lemma dst_rel_set_last_flush : forall s t pre_out pre_in v v', v = v' ->
  dst_rel s t pre_out pre_in -> dst_rel (DS.set_last_flush s v) (RD.setD_lastflush v' t) pre_out pre_in.
Proof. intros s t pre_out pre_in v v' <- H. rel_unfold. autorewrite with s5f_last_flush. rel_close. Qed.

Lemma mt_inv_set_status : forall t v, mt_inv t -> mt_inv (RD.setD_status v t).
Proof. intros t v H. apply (mt_inv_frame t); first [reflexivity | exact H]. Qed.

Lemma mt_inv_set_lastflush : forall t v, mt_inv t -> mt_inv (RD.setD_lastflush v t).
Proof. intros t v H. apply (mt_inv_frame t); first [reflexivity | exact H]. Qed.

Lemma strm_rel_congr : forall s s' t t' pre_out pre_in,
  DS.ds_strm s' = DS.ds_strm s -> RD.d_strm t' = RD.d_strm t ->
  strm_rel s t pre_out pre_in -> strm_rel s' t' pre_out pre_in.
Proof. intros s s' t t' pre_out pre_in Es Et H. unfold strm_rel in *. cbv zeta in *. rewrite Es, Et. exact H. Qed.

Lemma dst_rel_strm : forall s t pre_out pre_in, dst_rel s t pre_out pre_in -> strm_rel s t pre_out pre_in.
Proof. intros s t pre_out pre_in (_ & _ & _ & _ & _ & H). exact H. Qed.

(** The [geom_rel] conjuncts the top reads. *)
Lemma dst_rel_geom : forall s t pre_out pre_in, dst_rel s t pre_out pre_in ->
  DS.ds_level s = RC.dg_level (RD.d_cfg t) /\ DS.ds_status s = RD.d_status t
  /\ DS.ds_wrap s = RD.d_wrap t /\ DS.ds_last_flush s = RD.d_lastflush t.
Proof. intros s t pre_out pre_in (H & _). unfold geom_rel in H. cbv zeta in H. rel_close. Qed.

(** The stream conjuncts the top reads. *)
Lemma dst_rel_avail : forall s t pre_out pre_in, dst_rel s t pre_out pre_in ->
  RD.zs_availout (RD.d_strm t) = DS.cs_avail_out (DS.ds_strm s)
  /\ Chunk.zlen (RD.zs_in (RD.d_strm t)) = DS.cs_avail_in (DS.ds_strm s).
Proof.
  intros s t pre_out pre_in H. apply dst_rel_strm in H. unfold strm_rel in H. cbv zeta in H.
  destruct H as (_ & Ha & _ & _ & Hin & _ & _ & Hao & _).
  split; [exact Hao|]. rewrite <- Hin.
  pose proof (arr_slice_length (DS.cs_input (DS.ds_strm s)) (DS.cs_next_in (DS.ds_strm s))
                (DS.cs_avail_in (DS.ds_strm s))) as L.
  unfold zlength in L. unfold Chunk.zlen. lia.
Qed.

Lemma dst_rel_symnext : forall s t pre_out pre_in, dst_rel s t pre_out pre_in ->
  DS.ds_sym_next s = RT.ts_symnext (RD.d_ts t).
Proof. intros s t pre_out pre_in (_ & _ & _ & (H & _) & _). exact H. Qed.

Lemma dst_rel_bivalid : forall s t pre_out pre_in, dst_rel s t pre_out pre_in ->
  DS.ds_bi_valid s = ZBitsOut.bw_valid (RT.ts_bw (RD.d_ts t)).
Proof. intros s t pre_out pre_in (_ & _ & (_ & _ & H) & _). exact H. Qed.

(** With an empty S5 queue, RT's pending list is empty. *)
Lemma dst_rel_pending0 : forall s t pre_out pre_in, dst_rel s t pre_out pre_in -> DS.ds_pending s = 0 ->
  ZBitsOut.bw_out (RT.ts_bw (RD.d_ts t)) = [].
Proof.
  intros s t pre_out pre_in (_ & _ & (Hp & _) & _) E. destruct Hp as (_ & _ & _ & Hs).
  rewrite <- Hs, E. reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  The pairs' S5 side conditions from S5's safety invariant              *)
(* ------------------------------------------------------------------------- *)

(** An empty queue starts at 0 and has the whole pending buffer (at least 8192 bytes). *)
Lemma dc_room : forall c0 s k, SI1.DC c0 s -> DS.ds_pending s = 0 -> 0 <= k <= 8192 -> room s k.
Proof.
  intros c0 s k [[D X] _] Hp Hk. pose proof (SG.dwf_sizes s D) as (_ & _ & Sl & _).
  split; [exact (SI1.dx_pout0 _ X Hp)|]. rewrite Hp, (RRel.df_bl _ D). lia.
Qed.

(** The bit buffer and the queue against the symbol area (the live-symbols trailer's premises). *)
Lemma dc_bits : forall c0 s, SI1.DC c0 s -> DS.ds_pending s = 0 ->
  0 <= DS.ds_bi_valid s <= 16 /\ DS.ds_pending s + 10 <= DS.ds_lit_bufsize s.
Proof.
  intros c0 s [[D _] _] Hp. pose proof (SG.dwf_sizes s D) as (_ & _ & Sl & _).
  destruct (RRel.df_bi _ D) as [Hb _]. lia.
Qed.

(** The output counts: [total_out + avail_out] is the call's, which leaves room. *)
Lemma dc_out : forall c0 s,
  SI1.C0OK c0 -> SI1.DC c0 s -> DS.cs_total_out c0 + DS.cs_avail_out c0 + 2 ^ 17 < 2 ^ 64 ->
  0 <= DS.cs_avail_out (DS.ds_strm s) < 2 ^ 32 /\ 0 <= DS.cs_total_out (DS.ds_strm s)
  /\ DS.cs_total_out (DS.ds_strm s) + DS.cs_avail_out (DS.ds_strm s) + arr_len (DS.ds_pending_buf s) < 2 ^ 64
  /\ arr_len (DS.ds_pending_buf s) <= 2 ^ 17.
Proof.
  intros c0 s HC0 HDC Hroom.
  pose proof HDC as [[D _] V]. pose proof (SG.dwf_sizes s D) as (_ & _ & Sl & _).
  pose proof (RRel.df_bl _ D) as Hbl.
  pose proof (SI1.sv_out _ _ V) as Ho. pose proof (SI1.sv_tout _ _ V) as Ht.
  pose proof (SI1.sv_aout _ _ V) as Ha.
  pose proof (SI1.c0_out _ HC0) as E0. pose proof (SI1.c0_tout _ HC0) as T0. pose proof (SI1.c0_aout _ HC0) as A0.
  rewrite E0 in Ho, Ht. unfold SI1.zlen in Ho, Ht. cbn [length Z.of_nat] in Ho, Ht.
  rewrite Z.sub_0_r in Ht. rewrite wrap64_id in Ht by lia.
  lia.
Qed.

Lemma fp_ok_of_DC : forall c0 s,
  SI1.C0OK c0 -> SI1.DC c0 s -> DS.cs_total_out c0 + DS.cs_avail_out c0 + 2 ^ 17 < 2 ^ 64 -> fp_ok s.
Proof.
  intros c0 s HC0 HDC Hroom. destruct (dc_out c0 s HC0 HDC Hroom) as (A & B & C & D).
  unfold fp_ok. lia.
Qed.

(** D13's level-0 invariant at an empty queue with an empty bit buffer. *)
Lemma st_inv_of_DC : forall c0 s,
  SI1.C0OK c0 -> SI1.DC c0 s -> DS.ds_pending s = 0 -> DS.ds_bi_valid s = 0 ->
  DS.cs_total_out c0 + DS.cs_avail_out c0 + 2 ^ 17 < 2 ^ 64 ->
  DStoredIface.st_inv s.
Proof.
  intros c0 s HC0 HDC Hp Hbv Hroom. destruct (dc_out c0 s HC0 HDC Hroom) as (A & B & C & _).
  destruct (dc_room c0 s 0 HDC Hp ltac:(lia)) as [Hpo _].
  unfold DStoredIface.st_inv. split; [exact Hp|]. split; [exact Hpo|]. split; [exact Hbv|].
  split; [exact A|]. split; [exact B | exact C].
Qed.

Lemma dmode_pos : forall s, 1 <= DS.ds_level s -> SI1.dmode s <> 0.
Proof.
  intros s H. unfold SI1.dmode.
  destruct (Z.eqb_spec (DS.ds_level s) 0) as [E|E]; [lia|].
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; discriminate.
Qed.

(** Group D's emission invariant at an empty queue and an empty symbol buffer, levels 1-9. *)
Lemma em_inv_of_DC : forall c0 s,
  SI1.C0OK c0 -> SI1.DC c0 s -> DS.ds_pending s = 0 -> DS.ds_sym_next s = 0 -> 1 <= DS.ds_level s ->
  DS.cs_total_out c0 + DS.cs_avail_out c0 + 2 ^ 17 < 2 ^ 64 ->
  em_inv s.
Proof.
  ltac2:(KReplay.run1 (kr_t_BrTopDefs ()) [] "p%1p%2p%3p'2p'3g0000g001Hg002hf1O1g004Kf2f1O2g005jS10g006DS11g006bf2O1g008AS12O3Q10Q11g008_S13f3O1Q12O3g00:?S14g00:[S15g00;9S16O1g00;^f4O1O2g00=;S17g00=WS18Q18g00>4S19f6O1g00?US1:f6O1O2g00A6S1;Q15g00ASS1<Q16O1O1S1=Q15g00B8S1>Q1<Q1<Q1<Q16O1O1S1?O1S1@O1O1S1AO2S1BO2Q1;Q1=Q15Q1<Q1<Q1<Q1@O1S1CO1S1DO1S1EO1S1FO2S1GO2g00B]f7f6Q12f5f4f3g00DEf6f1O2g00EgS1HQ1=Q1AO2S1IQ17Q12Q1=O2S1JQ14Q12Q1AO2Q17Q12Q1BO2pB1000pB1000S1KQ14Q12Q1=O2S1Lg00FOS1Mg00FkS1NQ1=Q1Af1O3pB0000i202HapB0120S1OQ1LQ1MQ14Q12Q1BO2pB1000pB1120S1PQ1HQ1=Q1FO2S1QQ1JQ14Q12Q1FO2Q17Q12Q1GO2pB1000pB1000S1RQ1LQ1MQ1NQ1=Q1Ff1O3pB0000pB0120S1SQ1LQ1MQ14Q12Q1GO2pB1000pB1120S1Tg00GOS1Ug00GoS1VO1g00H[S1WQ1VO1g00I;S1XQ11O1g00IYS1YQ11O1g00J7S1Zg00J[S1[Q11O1g00KFS1\g00KeS1]Q1]g00LES1^g00LeS1_Q1[Q11O1Q1\Q1]Q1]Q1^g00MIS1`Q11g00N4S1aQ11Q12O2S1bg00NWS1cQ1bO4g00O>S1dO7Q1_Q1[Q11O1Q1\Q1]Q1]Q1^Q1`Q11Q1bQ1cQ1aQ11Q15Q16O1O2S1eO4Q1dO7O7g00O^Q1[Q11O1Q1^O2S1fg00P@f0f2g00Q2g00QLS1gg00QlS1hO2Q10Q1gg00RLf0f2O2Q1hO3dg00S8Q11Q12f1O3O4S1ii214__ffpB2121i228__varmappB2122i235__witpB2123g00SWS1jQ14Q12Q12O2Q14Q12Q15Q16O1O2O2S1kf0i247__arithpB2124i256__sat1pB2125i266__sat2pB2126i276__sat3pB2127i286__sat4pB2128O8g00T2S1lf6Q12O2g00UNf8f7f6f5f1O5Q1jQ1jQ14Q12Q1:g00VmS1mf7O1O1S1nO2Q17Q1nQ1;Q1=Q15Q1DO1S1oO2S1pO2O2Q1jQ14Q12Q19Q1mf7O1O1S1qO2Q1jQ17Q18Q18Q1qQ1nO2g00XIS1rQ11g00Y[S1sf7O1O2S1tO2Q1GO2Q14Q1tQ1BO2O2O2O2Q1jQ1jQ14Q12Q1:Q1mf8O1O1S1uO2Q17Q1uQ1pO2O2Q1jQ14Q12Q19Q1mf8O1O1S1vO2Q1jQ17Q18Q18Q1vQ1uO2Q1rQ11Q1sf8O1O2S1wO2Q1GO2Q14Q1wQ1BO2O2O2g00[>S1xf9O1f0Q1jQ14Q12Q1:Q1mf:O1O1S1yO2Q17Q1yQ1pO2O2Q1jQ14Q12Q19Q1mf;O1O1S1zO2Q1jQ17Q18Q18Q1zQ1:Q1mf;O1O1O2Q1rQ11Q1sf;O1O2S1{O2Q1GO2Q14Q1{Q1BO2O2O2Q1jQ14Q12Q19Q1mf<O1O1S1|O2Q1jQ17Q18Q18Q1|Q1:Q1mf<O1O1O2Q1rQ11Q1sf<O1O2S1}O2Q1GO2Q14Q1}Q1BO2O2Q1xf=O1f0Q14Q12Q19Q1mf>O1O1O2Q1jQ17Q18Q18Q19Q1mf?O1O1Q1:Q1mf?O1O1O2Q1rQ11Q1sf?O1O2S1~O2Q1GO2Q14Q1~Q1BO2O2Q1jQ17Q18Q18Q19Q1mf@O1O1Q1:Q1mf@O1O1O2Q1rQ11Q1sf@O1O2S20O2Q1GO2Q14Q20Q1BO2Q1xfAO1f0Q17Q18Q18Q19Q1mfBO1O1Q1:Q1mfBO1O1O2Q1rQ11Q1sfBO1O2O2Q1GO2Q14Q1rQ11Q1sfCO1O2Q1BO2Q1lfDQ12Q1xfEO1f=Q1kQ1jQ14Q12g00\]S21g00]:S22ffO1g00^VS23ffO1O2S24O2Q17Q24Q1pO2O2Q14g00`5S25Q1;Q1=Q15Q1>Q1>Q1>Q1>Q1>Q16O1O1S26O1O1S27O1O1S28O2S29O1Q23fgO1O2Q1jQ14Q12Q22fhO1O2Q14Q22fhO1g00`RS2:Q1=g00`oS2;fhO1O2O2O2Q1jQ14Q12g00bIS2<fiO1O2Q14Q2<fiO1Q2:Q1=Q2;fiO1O2O2O2Q1jQ14Q15Q1<Q1<Q1EO1O1S2=O1S2>Q2;fjO1O2Q14Q2;fjO1Q15Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q2=O1O1O1S2?O1O1O1O1S2@O1S2AO2O2Q10Q11Q1rQ11g00cfS2BfkO1O2Q2:Q1=Q2;fkO1O2O3Q11Q1jQ14Q12f0O2S2CQ17f0Q2:Q1=Q2;fmO1O2O2O2Q1jQ14Q12g00e@S2DQ11Q2BfnO1f1O3S2EO2Q17Q2EQ2>O2O2pB1000i291jpB1129Q1jQ14Q15Q16O1g00fRS2FfmO1O2Q14Q2FfmO1Q15Q1>Q1?O1O1O2O2Q1jQ14Q12g00gkS2GfnO1O2Q14Q2GfnO1Q15Q1?O1S2HO2O2Q1jQ14Q25Q1;Q1=Q15Q27O1S2IO2S2JO1g00iGg00jdS2KfoO1O1S2LO2Q17Q2LQ2JO2O2Q1jQ14Q15Q2?O1S2Mg00l<S2NfpO1O2Q14Q2NfpO1Q2AO2O2Q10Q11Q1rQ11g00m[S2OfqO1O2Q2:Q2NfqO1Q2HO2O3Q10Q11g00o:frO1Q2:Q21Q2NfrO1Q15Q16O1O2Q15Q1>Q16O1O1S2PO2O3Q10Q11g010UfsO1Q12O3Q10Q11g0120ftO1Q12O3Q1jQ14Q12g013OS2QfuO1O2Q14Q2QfuO1Q15Q26O1O2O2Q1jQ14Q12g014kS2RfvO1O2Q17Q2RfvO1Q1;Q1=Q15Q1CO1S2SO2S2TO2O2Q11Q1jQ2CQ17f0Q1rQ11Q2OfxO1O2O2O2Q1jQ14Q12Q2DQ11Q2OfyO1f1O3S2UO2Q17Q2UQ2>O2O2pB1000i2:1ipB112:Q1jQ14Q12g016ES2VQ2KfxO1O1S2WO2Q17Q2WQ1GO2O2Q1jQ14Q12g017bS2XQ2KfyO1O1S2YO2Q17Q2YQ1pO2O2Q10Q11g019?fzO1Q2:Q2Pg01:[S2ZfzO1O2O3Q1jQ14Q12Q2Zf{O1O2Q14Q2Zf{O1Q21Q2Nf{O1Q15Q16O1O2O2O2Q11Q1jQ2CQ17f0Q2Zf}O1O2O2g01<2f~f1O2pB1000pB1129g01=Lf}O1Q10Q11g01>hf~O1Q12O3Q10Q11g01@Cp+01@O1Q12O3g01Aap+01AO1g01C8S2[Q11Q1jQ14Q12Q2DQ11g01DRp+01Df1O2f0O3S2\O2Q17Q2\Q15Q1<Q2@O1O1S2]O2O2pB112:i2;1tpB112;Q2[Q11Q1jQ14Q12Q2DQ11g01Ejp+01Ef1O2f0O3S2^O2Q17Q2^Q2]O2O2pB112:pB112;Q11Q1jQ14Q12Q2DQ11g01GBp+01EO1f0O3S2_O2Q17Q2_Q2>O2O2pB112:Q11Q1jQ2CQ17f0Q2SO2O2Q1jQ14Q12Q2DQ11g01H[p+01GO1f1O3S2`O2Q17Q2`Q2]O2O2pB1000pB112:g01J7Q11Q11Q10Q11Q2Np+01GO1Q1;Q1=f0O2O3i2<1kpB012<O2g01JQg01Jlp+01GO1Q17g01LNS2ap+01GO1Q21g01MnS2bp+01GO1Q15Q16O1O2O2g01OQp+01GfHfGfFfEf0fDfCfBfAf@f?f>Q1HQ1=Q28O2S2cQ1JQ14Q12Q28O2Q17Q12Q29O2pB1000pB1000S2dQ1LQ1MQ1NQ1=Q28f1O3pB0000pB0120S2eQ1LQ1MQ14Q12Q29O2pB1000pB1120S2fQ1HQ1=Q1oO2S2gQ1JQ14Q12Q1oO2Q17Q12Q1pO2pB1000pB1000S2hQ1LQ1MQ1NQ1=Q1of1O3pB0000pB0120S2iQ1LQ1MQ14Q12Q1pO2pB1000pB1120S2jQ1IQ1KQ1OQ1PQ1QQ1RQ1SQ1TQ1HQ1=Q2SO2S2kQ1JQ14Q12Q2SO2Q17Q12Q2TO2pB1000pB1000S2lQ1LQ1MQ1NQ1=Q2Sf1O3pB0000pB0120S2mQ1LQ1MQ14Q12Q2TO2pB1000pB1120S2nQ1HQ1=Q2IO2S2oQ1JQ14Q12Q2IO2Q17Q12Q2JO2pB1000pB1000S2pQ1LQ1MQ1NQ1=Q2If1O3pB0000pB0120S2qQ1LQ1MQ14Q12Q2JO2pB1000pB1120S2rQ1jQ14Q12Q2XQ2Kp+01SO1O1S2sO2S2tQ17Q2sQ1pO2S2uQ14Q12Q19Q1mp+01TO1O1O2fHQ14Q12Q2XQ2Kp+01UO1O1O2S2vQ17Q2XQ2Kp+01VO1O1Q1pO2S2wQ1jQ14Q12Q2VQ2Kp+01WO1O1S2xO2S2yQ17Q2xQ1GO2S2zQ14Q12Q19Q1mp+01XO1O1O2fMQ14Q12Q2VQ2Kp+01YO1O1O2S2{Q17Q2VQ2Kp+01ZO1O1Q1GO2S2|Q1jQ14Q12Q2Rp+01[O1O2S2}Q17Q2Rp+01[O1Q2TO2S2~Q14Q12Q19Q1mp+01\O1O1O2fSQ14Q12Q2Rp+01]O1O2S30Q17Q2Rp+01^O1Q2TO2S31Q1jQ14Q12Q21Q22p+01_O1Q23p+01_O1O2S32O2S33Q17Q32Q1pO2S34Q14Q12Q19Q1mp+01`O1O1O2fgQ14Q12Q21Q22p+01aO1Q23p+01aO1O2O2S35Q17Q21Q22p+01bO1Q23p+01bO1O2Q1pO2S36Q11Q1UQ1VO1Q1WQ1VO1g01Q3S37Q11f1O2Q1YQ11O1g01QQS38Q1[Q11O1Q1\Q1]Q1]Q1^Q1_Q1[Q11O1Q1\Q1]Q1]Q1^Q1`Q11Q1bQ1cg01R5S39Q11Q16O2S3:O4Q1dO7S3;g01RXS3<Q1]O1Q3;O8Q1fQ1ipB2121pB2122pB2123i2=4__x1pB012=Q11Q2CQ14Q12f1O2pB1000pB112=f0Q19Q1mp+01dO1O1f:O2pB2124i2>2H6pB012>i2?2H5pB012?f1f0O2n2001000000121000000i2@2H4pB012@i2A2H3pB012Af1f0O2n2001000000121000000i2B2H2pB012Bi2C2H1pB012Cf1f0O2n2001000000121000000i2D2H0pB012Di2E1HpB012Ef1f0O2n2001000000121000000pB2127pB2128i2F6__sat5pB212Fi2G6__sat6pB212Gi2H6__sat7pB212Hi2I6__sat8pB212Ii2J6__sat9pB212Ji2K7__sat10pB212Ki2L7__sat11pB212Li2M7__sat12pB212Mi2N7__sat13pB212Ni2O7__sat14pB212Of<fsf;f:f9f8f7f6f5f4f3f2f1OKQ2cQ2dQ2eQ2fQ2gQ2hQ2iQ2jQ1IQ1KQ1OQ1PQ1QQ1RQ1SQ1TQ2kQ2lQ2mQ2nQ2oQ2pQ2qQ2rQ1jQ2tQ2uQ17Q2ap+01TO1Q21Q2bp+01TO1Q15Q16O1O2O2fHQ2vQ2wQ1jQ2yQ2zQ17Q2ap+01XO1Q21Q2bp+01XO1Q15Q16O1O2O2fMQ2{Q2|Q1jQ2}Q2~Q17Q2ap+01\O1Q21Q2bp+01\O1Q15Q16O1O2O2fSQ30Q31Q1jQ33Q34Q17Q2ap+01`O1Q21Q2bp+01`O1Q15Q16O1O2O2fgQ35Q36p-0Q11Q11Q11g01S:Q1Vg01SZg01TFS3=Q11g01ToQ11g01UXQ11g01V9Q16O1O2g01VWS3>Q11g01W@S3?Q3?Q3?g01W_S3@O1O1S3AO1O2O3Q3=Q11g01X>S3BQ11g01XgQ11Q2PO2S3CQ3>Q11Q3AO2O3Q3=Q11Q3>Q11Q3?Q3@O1O2Q3BQ11Q3CQ3>Q11Q3@O2O3O3O3O3g01YPO2Q1UQ1VO1O3Q1WQ1VO1g01Z<S3DQ11Q3DQ11Q37Q11f3O2f2Q1XQ11O1O4f1Q1XQ11O1O4Q1YQ11O1Q38Q1[Q11O1Q1\Q1]Q1]Q1^Q1_Q1[Q11O1Q1\Q1]Q1]Q1^Q1`Q11Q39Q11Q1?O2S3Eg01ZZS3Fg01[AQ11Q1aQ11Q2PO2Q3:O3O4Q1dO7Q3<Q1]O1Q38Q1[Q11O1Q1\Q1]Q1]Q1^Q1ZQ1[Q11O1Q1\Q1]Q1]Q1^Q1_Q1[Q11O1Q1\Q1]Q1]Q1^Q1`Q11Q1aQ11Q2MO2Q1cQ39Q11Q1<Q16O1O2S3GO4Q1dO7g01[dQ1[Q11O1Q1\Q1]Q1]Q1^f5O6O7Q3<Q1]O1Q38Q1[Q11O1Q1\Q1]Q1]Q1^Q1_Q1[Q11O1Q1\Q1]Q1]Q1^Q1`Q11Q3EQ3FQ1bO4Q1dO7Q3<Q1]O1Q1_Q1[Q11O1Q1\Q1]Q1]Q1^Q1`Q11Q3:g01\Hg01\oQ11Q3GQ1eO3O4Q1dO7O8O8O8Q1fQ1ipB2121pB2122pB2123pB012=i2P4__x2pB012Pi2Q4__x3pB012Qi2R4__p1pB012Rp-0Q11Q11Q11Q10Q11f2Q2:Q2Pf0O2O3Q1jQ14Q2Mf2O2f4O2Q10Q11f4Q12O3Q17f3Q21f4Q15Q16O1O2O2pB1000pB1000pB1000pB112=pB112PpB112QpB112Rf0Q14Q2Np+01dO1Q2AO2Q13p+01dO1Q2bp+01dO1Q2ap+01dO1fXfbp+01`O7pB2124pB012>pB012?f1f0O2n2001000000121000000pB012@pB012Af1f0O2n2001000000121000000pB012BpB012Cf1f0O2n2001000000121000000pB012DpB012Ef1f0O2n2001000000121000000pB2127pB2128pB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212NpB212OO4i2S7fe_lbs2pB012Si2T6fe_blcpB012Ti2U8fe_depthpB012Ui2V5fe_dlpB012Vi2W5fe_fcpB012Wi2X5fe_tlpB012Xi2Y:fe_statlenpB012Yi2Z9fe_optlenpB012Zi2[7fe_histpB012[i2\7fe_symspB012\i2]7fe_nsympB012]i2^5fe_snpB012^i2_7fe_aoutpB012_i2`7fe_toutpB012`i2a6fe_pbbpB012ai2b6fe_bibpB012bi2c6fe_bivpB012ci2d7fe_poutpB012di2e:fe_pendingpB012ei2f9fe_symendpB012fi2g6fe_pblpB012gi2h6fe_lbspB012hi2i5fe_dtpB012ii2j;fe_strategypB012ji2k8fe_levelpB012ki2l5fe_wbpB012li2m5fe_wlpB012mi2n5fe_wspB012ni2o7fe_lookpB012oi2p6fe_strpB012pi2q5fe_bspB012qi2r7fe_diffpB012ri2s7fe_lastpB012sfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0OQn20010000001Q112s12r12q12p12o12n12m12l12k12j12i12h12g12f12e12d12c12b12a12`12_12^12]12\12[12Z12Y12X12W12V12U12T12Si2t3_H1pB012ti2u1CpB012uf1f0O2n2001000000121000000pB012Ei2v3_H0pB012vf1f0O2n2011000000121000000pB012Ei2w2_HpB012wf1f0O2n2011000000121000000i2x1apB212xi2y1FpB212yi2z5HroompB012zi2{2HlpB012{i2|3HsnpB012|i2}2HppB012}i2~3HDCpB012~i303HC0pB0130i311spB0131i322c0pB0132o").
Qed.

Print Assumptions em_inv_of_DC.
Print Assumptions st_inv_of_DC.
Print Assumptions dst_rel_set_status.
