(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import Trees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import Deflate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefDeflateRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeI1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeI2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeI4.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeI5b.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeL1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW Require DInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW Require Import DInit2c.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDP Require Import DP_Model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDA Require Br_pat Br_qzd Br_qz Br_dpq DA_ParamsBr E_Inst.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import DeflateTaintRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import DeflateTaintLz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import DeflateTaintBlk.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import DeflateTaintCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import DeflateTaintCore.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import DeflateTaintInit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzEq Require Import DJFlush DJReset GzEqStmt.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition DJR (x1 x2 : deflate_state) : Prop :=
  DQ x1 x2 /\ INV x1 /\ INV x2 /\ Br_qzd.dinvq x1 /\ Br_qzd.dinvq x2.

Lemma DJR_strm x1 x2 : DJR x1 x2 -> ds_strm x1 = ds_strm x2 /\ ds_status x1 = ds_status x2.
Proof.
  intros (D & _). pose proof (DQ_clean _ _ D) as EC.
  split; [apply (clean_eq_fieldT ds_strm _ _ EC) | apply (clean_eq_fieldT ds_status _ _ EC)]; reflexivity.
Qed.

Lemma cs0_avail : 0 <= cs_avail_in OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.cs0 /\ 0 <= cs_avail_out OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.cs0.
Proof. split; cbn; lia. Qed.

Lemma DJR_init G1 G2 lv sg : 0 <= lv <= 9 -> 0 <= sg <= Z_FIXED ->
  DJR (dinitG2_of G1 OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.cs0 lv sg) (dinitG2_of G2 OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.cs0 lv sg).
Proof.
  intros Hlv Hsg. unfold Z_FIXED in Hsg. unfold dinitG2_of. destruct cs0_avail as [Ai Ao].
  split; [apply dFg_DQg|].
  split; [apply dFg_INVg; first [assumption | lia]|].
  split; [apply dFg_INVg; first [assumption | lia]|].
  split; apply Br_qz.dinvq_init; assumption.
Qed.

(** deflate at any avail_out, 0 included (deflateParams' own deflate(Z_BLOCK) may meet a full [out]). *)
Lemma DJR_deflate_ge x1 x2 inb ao flush : DJR x1 x2 -> zlen inb < 2 ^ 31 -> 0 <= ao < 2 ^ 31 -> 0 <= flush <= Z_BLOCK ->
  snd (deflate_core (d_call x1 inb ao) flush) = snd (deflate_core (d_call x2 inb ao) flush)
  /\ ds_strm (fst (deflate_core (d_call x1 inb ao) flush)) = ds_strm (fst (deflate_core (d_call x2 inb ao) flush))
  /\ DJR (fst (deflate_core (d_call x1 inb ao) flush)) (fst (deflate_core (d_call x2 inb ao) flush)).
Proof.
  intros R HL HA Hfl. pose proof R as (D & I1 & I2 & Q1 & Q2).
  destruct (DJR_strm x1 x2 R) as [Es _].
  unfold d_call, OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.call_strm. rewrite <- Es.
  set (zc := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.dcall (ds_strm x1) inb ao).
  change (Z.of_nat (length inb) < 2 ^ 31) in HL.
  assert (Hzc : dcall_wf zc) by (apply E_Inst.dcall_ok; [exact (Br_dpq.dinvq_zok _ Q1)|lia|lia]).
  assert (HL' : zlength (zc_input zc) < 2 ^ 31) by (apply E_Inst.dcall_len; lia).
  assert (HA' : zc_avail_out zc < 2 ^ 31) by (cbn; lia).
  pose proof (Br_dpq.dinvq_core x1 zc flush Q1 Hzc Hfl HL' HA') as (Q1' & _).
  pose proof (Br_dpq.dinvq_core x2 zc flush Q2 Hzc Hfl HL' HA') as (Q2' & _).
  set (c0 := cstrm_of_call zc) in *.
  pose proof (C0OK'_of_call zc Hzc) as HC0. fold c0 in HC0.
  pose proof (proj1 (proj1 Q1)) as DD1. pose proof (proj1 (proj1 Q2)) as DD2.
  assert (G1 : DC c0 (set_strm x1 c0)) by (split; [apply DD_set_strm; exact DD1 | subst c0; apply SV_entry; exact Hzc]).
  assert (G2 : DC c0 (set_strm x2 c0)) by (split; [apply DD_set_strm; exact DD2 | subst c0; apply SV_entry; exact Hzc]).
  assert (HS1 : ST c0 (set_strm x1 c0) (set_strm x1 c0)) by (split; [exact G1|reflexivity]).
  assert (HS2 : ST c0 (set_strm x2 c0) (set_strm x2 c0)) by (split; [exact G2|reflexivity]).
  pose proof (DQ_set_strm x1 x2 c0 D) as Du.
  assert (Ain : 0 <= cs_avail_in c0) by (subst c0; rewrite cstrm_of_call_avail_in; unfold zlength; lia).
  assert (Aout : 0 <= cs_avail_out c0) by (subst c0; rewrite cstrm_of_call_avail_out; cbn; lia).
  pose proof (INV_set_strm x1 c0 Ain Aout I1) as Iu1. pose proof (INV_set_strm x2 c0 Ain Aout I2) as Iu2.
  pose proof (core_rel5 c0 (set_strm x1 c0) (set_strm x2 c0) HC0 eq_refl eq_refl (proj1 (proj1 G1)) (proj1 (proj1 G2))
                flush HS1 HS2 Du Iu1 Iu2 ltac:(unfold Z_BLOCK in Hfl; lia)) as (E & Dq & J1 & J2).
  split; [exact E|].
  split; [apply (clean_eq_fieldT ds_strm _ _ (DQ_clean _ _ Dq)); reflexivity|].
  split; [exact Dq|]. split; [exact J1|]. split; [exact J2|]. split; [exact Q1'|exact Q2'].
Qed.

Lemma DJR_deflate x1 x2 inb ao flush : DJR x1 x2 -> call_ok inb ao -> 0 <= flush <= Z_BLOCK ->
  snd (deflate_core (d_call x1 inb ao) flush) = snd (deflate_core (d_call x2 inb ao) flush)
  /\ ds_strm (fst (deflate_core (d_call x1 inb ao) flush)) = ds_strm (fst (deflate_core (d_call x2 inb ao) flush))
  /\ DJR (fst (deflate_core (d_call x1 inb ao) flush)) (fst (deflate_core (d_call x2 inb ao) flush)).
Proof. intros R [HL HA] Hfl. apply DJR_deflate_ge; [exact R | exact HL | lia | exact Hfl]. Qed.

Lemma DJR_reset x1 x2 : DJR x1 x2 -> DJR (fst (deflateReset x1)) (fst (deflateReset x2)).
Proof.
  intros (D & I1 & I2 & Q1 & Q2).
  pose proof (proj1 (Br_dpq.dinvq_ok _ Q1)) as Hc1. pose proof (proj1 (Br_dpq.dinvq_ok _ Q2)) as Hc2.
  pose proof D as (W & C & B & bnd & ms & pm & R & HW & Hb & HP & HS & HH).
  pose proof (iv_ss x1 I1) as Hss. pose proof (iv_look x1 I1) as Hlk.
  split; [|split; [apply INV_reset; assumption|split; [apply INV_reset; assumption|]]].
  2:{ split; apply Br_dpq.dinvq_reset_q; assumption. }
  exists W, (fun _ => False), B, 0, ms, pm. split; [exact (reset_REL W C B bnd ms pm x1 x2 R I1 Hc1)|].
  unfold deflateReset, deflateResetKeep. rewrite Hc1. cbv beta iota zeta.
  replace (Z.eqb Z_OK Z_OK) with true by reflexivity. cbv beta iota. cbn [fst].
  unfold lm_init, tr_init, init_block, set_Freq, clear_hash. cbv zeta.
  match goal with |- context [match ?e with pair _ _ => _ end] => destruct e as [[[g l] n] c] end.
  unfold WHI, SYMB, HWI in *. dsr.
  repeat (match goal with |- context [if ?b then _ else _] => destruct b end; dsr).
  all: split; [intros i Hi; apply HW; lia|].
  all: split; [intros _; lia|].
  all: split; [intros i Hi; lia|].
  all: split; [intros i Hi; lia|].
  all: right; left; reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* deflateParams                                                             *)
(* ------------------------------------------------------------------------- *)

Lemma rel_set_level W C B bnd ms pm s1 s2 v :
  REL W C B bnd ms pm s1 s2 -> REL W C B bnd ms pm (set_level s1 v) (set_level s2 v).
Proof.
  intros R. pose proof (r_clean _ _ _ _ _ _ _ _ R) as EC. destruct R; constructor;
  [change (set_level (clean s1) v = set_level (clean s2) v); rewrite EC; reflexivity | dsr; assumption ..].
Qed.
Lemma rel_set_max_lazy_match W C B bnd ms pm s1 s2 v :
  REL W C B bnd ms pm s1 s2 -> REL W C B bnd ms pm (set_max_lazy_match s1 v) (set_max_lazy_match s2 v).
Proof.
  intros R. pose proof (r_clean _ _ _ _ _ _ _ _ R) as EC. destruct R; constructor;
  [change (set_max_lazy_match (clean s1) v = set_max_lazy_match (clean s2) v); rewrite EC; reflexivity | dsr; assumption ..].
Qed.
Lemma rel_set_good_match W C B bnd ms pm s1 s2 v :
  REL W C B bnd ms pm s1 s2 -> REL W C B bnd ms pm (set_good_match s1 v) (set_good_match s2 v).
Proof.
  intros R. pose proof (r_clean _ _ _ _ _ _ _ _ R) as EC. destruct R; constructor;
  [change (set_good_match (clean s1) v = set_good_match (clean s2) v); rewrite EC; reflexivity | dsr; assumption ..].
Qed.
Lemma rel_set_nice_match W C B bnd ms pm s1 s2 v :
  REL W C B bnd ms pm s1 s2 -> REL W C B bnd ms pm (set_nice_match s1 v) (set_nice_match s2 v).
Proof.
  intros R. pose proof (r_clean _ _ _ _ _ _ _ _ R) as EC. destruct R; constructor;
  [change (set_nice_match (clean s1) v = set_nice_match (clean s2) v); rewrite EC; reflexivity | dsr; assumption ..].
Qed.
Lemma rel_set_max_chain_length W C B bnd ms pm s1 s2 v :
  REL W C B bnd ms pm s1 s2 -> REL W C B bnd ms pm (set_max_chain_length s1 v) (set_max_chain_length s2 v).
Proof.
  intros R. pose proof (r_clean _ _ _ _ _ _ _ _ R) as EC. destruct R; constructor;
  [change (set_max_chain_length (clean s1) v = set_max_chain_length (clean s2) v); rewrite EC; reflexivity
  | dsr; assumption ..].
Qed.
Lemma rel_set_strategy W C B bnd ms pm s1 s2 v :
  REL W C B bnd ms pm s1 s2 -> REL W C B bnd ms pm (set_strategy s1 v) (set_strategy s2 v).
Proof.
  intros R. pose proof (r_clean _ _ _ _ _ _ _ _ R) as EC. destruct R; constructor;
  [change (set_strategy (clean s1) v = set_strategy (clean s2) v); rewrite EC; reflexivity | dsr; assumption ..].
Qed.

Lemma INV_set_matches s v : INV s -> INV (set_matches s v).
Proof. intros I; destruct I; constructor; dsr; assumption. Qed.
Lemma INV_dq_cfg s L st g lz n c : 0 <= st <= Z_FIXED -> INV s -> INV (Br_dpq.dq_cfg s L st g lz n c).
Proof. intros Hst I. unfold Br_dpq.dq_cfg. destruct I; constructor; dsr; assumption. Qed.
Lemma INV_set_strategy s v : 0 <= v <= Z_FIXED -> INV s -> INV (set_strategy s v).
Proof. intros Hv I. destruct I; constructor; dsr; assumption. Qed.

(** re-bound the chain by a unary chain fact (RefDeflSafeL1's [CHAINW]) *)
Lemma rel_rechain W C B bnd ms pm s1 s2 BH WS :
  REL W C B bnd ms pm s1 s2 -> INV s1 -> CHAINW s1 BH BH WS ->
  REL W (fun p => C p /\ WS p) B BH ms pm s1 s2.
Proof.
  intros R I1 [CH CP]. pose proof (iv_hsize s1 I1) as HS. pose proof (iv_wsize s1 I1) as WSZ. pose proof (iv_wmask s1 I1) as WM.
  rewrite HS in CH. rewrite WSZ in CP. rewrite WM in CH, CP.
  destruct R as [RC RW RH RP [RCH RCP] RB RL RD RBL RMS RPM RG1 RG2 RG3]. constructor; try assumption.
  - eapply aeq_mono; [exact RP|]. intros p [Cp _]. exact Cp.
  - split.
    + intros h Hh. destruct (RCH h Hh) as [Rr [E|[_ Cv]]]; [split; [exact Rr|left; exact E]|].
      destruct (CH h Hh) as [E|[Bv Wv]]; [split; [exact Rr|left; exact E]|].
      split; [exact Rr|right; split; [lia|split; [exact Cv|exact Wv]]].
    + intros p [Cp Wp]. destruct (RCP p Cp) as [Rp [Rr [E|[_ Cv]]]]; [split; [exact Rp|split; [exact Rr|left; exact E]]|].
      destruct (CP p Wp) as [_ [E|[Bv Wv]]]; [split; [exact Rp|split; [exact Rr|left; exact E]]|].
      split; [exact Rp|split; [exact Rr|right; split; [lia|split; [exact Cv|exact Wv]]]].
Qed.

(** the level-0 hash fix-up ([Br_dpq.dpre]) related; the new chain bound comes from [dpre_chain] *)
Lemma REL_dpre W C B bnd ms pm s1 s2 :
  REL W C B bnd ms pm s1 s2 -> INV s1 -> INV s2 -> Br_qzd.dinvq s1 ->
  exists C' bnd', REL W C' B bnd' ms pm (Br_dpq.dpre s1) (Br_dpq.dpre s2)
    /\ ((ds_level s1 <> 0 -> bnd <= ds_strstart s1) -> bnd' <= ds_strstart s1)
    /\ INV (Br_dpq.dpre s1) /\ INV (Br_dpq.dpre s2).
Proof.
  intros R I1 I2 Q1. pose proof (r_clean _ _ _ _ _ _ _ _ R) as EC.
  pose proof Q1 as (((D1 & _) & _) & QZ1).
  assert (El : ds_level s2 = ds_level s1) by (symmetry; apply (clean_eq_fieldT ds_level _ _ EC); intros; reflexivity).
  assert (Em : ds_matches s2 = ds_matches s1) by (symmetry; apply (clean_eq_fieldT ds_matches _ _ EC); intros; reflexivity).
  pose proof (iv_ss s1 I1) as Hss.
  destruct (Z.eq_dec (ds_level s1) 0) as [L0|L0].
  2:{ exists C, bnd. unfold Br_dpq.dpre. rewrite El.
      replace (ds_level s1 =? 0) with false by (symmetry; apply Z.eqb_neq; exact L0). cbn [andb].
      split; [exact R|]. split; [intros H; exact (H L0)|]. split; assumption. }
  destruct (Br_dpq.dpre_chain s1 D1 QZ1 L0) as [WS CW]. revert CW.
  unfold Br_dpq.dpre. rewrite El, Em, L0. change (0 =? 0) with true. cbn [andb].
  destruct (Z.eqb_spec (ds_matches s1) 0) as [M0|M0]; cbn [negb]; intros CW.
  - exists (fun p => C p /\ WS p), (ds_strstart s1 - 1).
    split; [exact (rel_rechain _ _ _ _ _ _ _ _ _ _ R I1 CW)|]. split; [intros _; lia|]. split; assumption.
  - destruct (Z.eqb_spec (ds_matches s1) 1) as [M1|M1].
    + pose proof (rel_set_matches _ _ _ _ _ _ _ _ 0 (slide_hash_rel _ _ _ _ _ _ _ _ R I1 I2)) as R2.
      pose proof (INV_set_matches _ 0 (INV_slide_hash _ I1)) as J1.
      exists (fun p => C p /\ WS p), (ds_strstart s1 - 1).
      split; [exact (rel_rechain _ _ _ _ _ _ _ _ _ _ R2 J1 CW)|]. split; [intros _; lia|].
      split; [exact J1|exact (INV_set_matches _ 0 (INV_slide_hash _ I2))].
    + pose proof (rel_set_matches _ _ _ _ _ _ _ _ 0 (rel_clear_hash _ _ _ _ _ _ _ _ R I1)) as R2.
      exists (fun _ => False), 0. split; [exact R2|]. split; [intros _; lia|].
      split; [exact (INV_set_matches _ 0 (INV_clear_hash _ I1))|exact (INV_set_matches _ 0 (INV_clear_hash _ I2))].
Qed.

Lemma dpre_keep s :
  ds_high_water (Br_dpq.dpre s) = ds_high_water s /\ ds_strstart (Br_dpq.dpre s) = ds_strstart s
  /\ ds_lookahead (Br_dpq.dpre s) = ds_lookahead s /\ ds_pending (Br_dpq.dpre s) = ds_pending s
  /\ ds_pending_out (Br_dpq.dpre s) = ds_pending_out s /\ ds_lit_bufsize (Br_dpq.dpre s) = ds_lit_bufsize s
  /\ ds_sym_next (Br_dpq.dpre s) = ds_sym_next s.
Proof.
  unfold Br_dpq.dpre. destruct (_ && _); [destruct (_ =? 1)|]; unfold slide_hash, clear_hash; dsr; repeat split; reflexivity.
Qed.

(** the level change's setters and the strategy, from the fix-up's relation *)
Lemma DQ_cfg_tail W C B bnd ms pm u1 u2 L st g lz n c :
  REL W C B bnd ms pm u1 u2 -> (forall i, i < WHI u1 -> W i) -> (L <> 0 -> bnd <= ds_strstart u1) ->
  (forall i, ds_pending_out u1 <= i < ds_pending_out u1 + ds_pending u1 -> B i) -> SYMB B u1 ->
  HWI4 L (ds_lookahead u1) (ds_strstart u1) (ds_high_water u1) ->
  DQ (Br_dpq.dq_cfg u1 L st g lz n c) (Br_dpq.dq_cfg u2 L st g lz n c).
Proof.
  intros R HW Hb HP HS HH. exists W, C, B, bnd, ms, pm. unfold Br_dpq.dq_cfg.
  split; [apply rel_set_strategy, rel_set_max_chain_length, rel_set_nice_match, rel_set_good_match,
                rel_set_max_lazy_match, rel_set_level; exact R|].
  unfold WHI, SYMB, HWI in *. dsr. split; [exact HW|]. split; [exact Hb|]. split; [exact HP|]. split; [exact HS|exact HH].
Qed.

Definition DQI (x1 x2 : deflate_state) : Prop := DQ x1 x2 /\ INV x1 /\ INV x2.

(** deflateParams' state change after its flush ([Br_dpq.dp_set]) *)
Lemma DQI_dp_set s1 s2 L st :
  DQ s1 s2 -> INV s1 -> INV s2 -> Br_qzd.dinvq s1 -> 0 <= L <= 9 -> 0 <= st <= Z_FIXED ->
  (ds_level s1 = 0 -> L <> 0 -> ds_lookahead s1 = 0) ->
  DQI (Br_dpq.dp_set s1 L st) (Br_dpq.dp_set s2 L st).
Proof.
  intros D I1 I2 Q1 HL Hst Hlk. pose proof (DQ_clean _ _ D) as EC.
  assert (El : ds_level s2 = ds_level s1) by (symmetry; apply (clean_eq_fieldT ds_level _ _ EC); intros; reflexivity).
  destruct (Z.eq_dec (ds_level s1) L) as [EL|NL].
  - unfold Br_dpq.dp_set. rewrite El. replace (ds_level s1 =? L) with true by (symmetry; apply Z.eqb_eq; exact EL).
    cbn [negb]. split; [|split; apply INV_set_strategy; assumption].
    destruct D as (W & C & B & bnd & ms & pm & R & HW & Hb & HP & HS & HH). exists W, C, B, bnd, ms, pm.
    split; [apply rel_set_strategy; exact R|]. unfold WHI, SYMB, HWI in *. dsr. repeat (split; [assumption|]). exact HH.
  - destruct (configuration_table L) as [[[g lz] n] c] eqn:EC4.
    rewrite (Br_dpq.dp_set_pre s1 L st g lz n c EC4 NL), (Br_dpq.dp_set_pre s2 L st g lz n c EC4 ltac:(rewrite El; exact NL)).
    destruct D as (W & C & B & bnd & ms & pm & R & HW & Hb & HP & HS & HH).
    destruct (REL_dpre _ _ _ _ _ _ s1 s2 R I1 I2 Q1) as (C' & bnd' & R' & Hb' & J1 & J2).
    pose proof (dpre_keep s1) as (Ehw & Ess & Elk & Epd & Epo & Elb & Esn).
    split; [|split; apply INV_dq_cfg; assumption].
    apply (DQ_cfg_tail W C' B bnd' ms pm); [exact R'| | | | |]; unfold WHI, SYMB, HWI, HWI4 in *;
      rewrite ?Ehw, ?Ess, ?Elk, ?Epd, ?Epo, ?Elb, ?Esn.
    + exact HW.
    + intros _. apply Hb'. exact Hb.
    + exact HP.
    + exact HS.
    + destruct (Z.eq_dec (ds_level s1) 0) as [L0|L0].
      * right; left. apply Hlk; [exact L0|]. intros E; apply NL; lia.
      * destruct HH as [X|[X|X]]; [contradiction|right; left; exact X|right; right; exact X].
Qed.

Lemma strm_dp_set s L st : ds_strm (Br_dpq.dp_set s L st) = ds_strm s.
Proof.
  unfold Br_dpq.dp_set. transitivity (ds_strm (if negb (ds_level s =? L) then dparams_set_level s L else s)); [reflexivity|].
  destruct (negb _); [apply DA_ParamsBr.strm_dp_set_level|reflexivity].
Qed.

Lemma DJR_params x1 x2 ao lv sg : DJR x1 x2 -> 0 <= ao < 2 ^ 31 ->
  snd (deflateParams_core (d_call x1 [] ao) lv sg) = snd (deflateParams_core (d_call x2 [] ao) lv sg)
  /\ ds_strm (fst (deflateParams_core (d_call x1 [] ao) lv sg))
     = ds_strm (fst (deflateParams_core (d_call x2 [] ao) lv sg))
  /\ DJR (fst (deflateParams_core (d_call x1 [] ao) lv sg)) (fst (deflateParams_core (d_call x2 [] ao) lv sg)).
Proof.
  intros R HA. pose proof R as (D & I1 & I2 & Q1 & Q2).
  destruct (DJR_strm x1 x2 R) as [Es _].
  pose proof (Br_dpq.dparams_dinvq x1 lv sg ao Q1 ltac:(lia)) as QO1.
  pose proof (Br_dpq.dparams_dinvq x2 lv sg ao Q2 ltac:(lia)) as QO2.
  pose proof (Br_dpq.dpq_x0 x1 ao Q1) as Qy1. pose proof (Br_dpq.dpq_x0 x2 ao Q2) as Qy2.
  change (DA_ParamsBr.dp_x0 x1 ao) with (d_call x1 [] ao) in QO1, Qy1.
  change (DA_ParamsBr.dp_x0 x2 ao) with (d_call x2 [] ao) in QO2, Qy2.
  assert (Dy : DQ (d_call x1 [] ao) (d_call x2 [] ao)) by (unfold d_call; rewrite <- Es; apply DQ_set_strm; exact D).
  assert (Iy1 : INV (d_call x1 [] ao))
    by (apply INV_set_strm; [unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.call_strm; rewrite cstrm_of_call_avail_in; unfold zlength; lia
                            |unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.call_strm; rewrite cstrm_of_call_avail_out; cbn; lia|exact I1]).
  assert (Iy2 : INV (d_call x2 [] ao))
    by (apply INV_set_strm; [unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.call_strm; rewrite cstrm_of_call_avail_in; unfold zlength; lia
                            |unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW.DInstance.call_strm; rewrite cstrm_of_call_avail_out; cbn; lia|exact I2]).
  enough (H : snd (deflateParams_core (d_call x1 [] ao) lv sg) = snd (deflateParams_core (d_call x2 [] ao) lv sg)
              /\ ds_strm (fst (deflateParams_core (d_call x1 [] ao) lv sg))
                 = ds_strm (fst (deflateParams_core (d_call x2 [] ao) lv sg))
              /\ DQI (fst (deflateParams_core (d_call x1 [] ao) lv sg)) (fst (deflateParams_core (d_call x2 [] ao) lv sg))).
  { destruct H as (E & Est & Dq & J1 & J2). split; [exact E|]. split; [exact Est|].
    split; [exact Dq|]. split; [exact J1|]. split; [exact J2|]. split; [exact QO1|exact QO2]. }
  pose proof (DQ_clean _ _ Dy) as ECy.
  pose proof Qy1 as (((Dw1 & Xw1) & _) & QZ1). pose proof Qy2 as (((Dw2 & _) & _) & _).
  pose proof (df_status _ Dw1) as Hcy1. pose proof (df_status _ Dw2) as Hcy2.
  destruct (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDP.DP_Model.dp_valid_dec lv sg) as [[HL HS4]|HV].
  2:{ rewrite (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDP.DP_Model.deflateParams_core_bad _ lv sg Hcy1 HV), (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDP.DP_Model.deflateParams_core_bad _ lv sg Hcy2 HV).
      cbn [fst snd]. split; [reflexivity|]. split; [apply (clean_eq_fieldT ds_strm _ _ ECy); reflexivity|].
      split; [exact Dy|]. split; assumption. }
  rewrite (DA_ParamsBr.dp_core_level (d_call x1 [] ao) lv sg), (DA_ParamsBr.dp_core_level (d_call x2 [] ao) lv sg).
  rewrite (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDP.DP_Model.deflateParams_core_eq _ (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDP.DP_Model.dp_level lv) sg Hcy1 HL HS4).
  rewrite (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDP.DP_Model.deflateParams_core_eq _ (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDP.DP_Model.dp_level lv) sg Hcy2 HL HS4).
  set (L := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDP.DP_Model.dp_level lv) in *.
  assert (Ef : OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDP.DP_Model.dparams_flushes (d_call x2 [] ao) L sg = OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDP.DP_Model.dparams_flushes (d_call x1 [] ao) L sg)
    by (unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDP.DP_Model.dparams_flushes; eqc_goal ECy; reflexivity).
  rewrite Ef. destruct (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDP.DP_Model.dparams_flushes (d_call x1 [] ao) L sg) eqn:EF.
  - pose proof (DJR_deflate_ge x1 x2 [] ao Z_BLOCK R
                  ltac:(change (Z.of_nat (length (@nil Z)) < 2 ^ 31); cbn [length Z.of_nat]; lia) ltac:(lia)
                  ltac:(unfold Z_BLOCK; lia))
      as (E & Est & (Dt & It1 & It2 & Qt1 & _)).
    destruct (deflate_core (d_call x1 [] ao) Z_BLOCK) as [t1 e1].
    destruct (deflate_core (d_call x2 [] ao) Z_BLOCK) as [t2 e2]. cbn [fst snd] in *. subst e2.
    pose proof (DQ_clean _ _ Dt) as ECt.
    destruct (e1 =? Z_STREAM_ERROR).
    { cbn [fst snd]. split; [reflexivity|]. split; [exact Est|]. split; [exact Dt|]. split; assumption. }
    assert (Ec : (negb (cs_avail_in (ds_strm t2) =? 0) || negb (ds_strstart t2 - ds_block_start t2 + ds_lookahead t2 =? 0))
                 = (negb (cs_avail_in (ds_strm t1) =? 0) || negb (ds_strstart t1 - ds_block_start t1 + ds_lookahead t1 =? 0)))
      by (eqc_goal ECt; reflexivity).
    rewrite Ec. clear Ec.
    destruct (negb (cs_avail_in (ds_strm t1) =? 0) || negb (ds_strstart t1 - ds_block_start t1 + ds_lookahead t1 =? 0)) eqn:EB.
    { cbn [fst snd]. split; [reflexivity|]. split; [exact Est|]. split; [exact Dt|]. split; assumption. }
    cbn [fst snd]. split; [reflexivity|].
    change (ds_strm (Br_dpq.dp_set t1 L sg) = ds_strm (Br_dpq.dp_set t2 L sg) /\ DQI (Br_dpq.dp_set t1 L sg) (Br_dpq.dp_set t2 L sg)). rewrite !strm_dp_set.
    split; [exact Est|].
    apply DQI_dp_set; try assumption.
    intros _ _. apply orb_false_iff in EB. destruct EB as [_ EB2]. apply negb_false_iff, Z.eqb_eq in EB2.
    pose proof Qt1 as ((DDt1 & _) & QZt1). exact (proj1 (Br_dpq.SWQ_flush t1 DDt1 QZt1 EB2)).
  - cbn [fst snd]. split; [reflexivity|].
    change (ds_strm (Br_dpq.dp_set (d_call x1 [] ao) L sg) = ds_strm (Br_dpq.dp_set (d_call x2 [] ao) L sg)
            /\ DQI (Br_dpq.dp_set (d_call x1 [] ao) L sg) (Br_dpq.dp_set (d_call x2 [] ao) L sg)).
    rewrite !strm_dp_set. split; [apply (clean_eq_fieldT ds_strm _ _ ECy); reflexivity|].
    apply DQI_dp_set; try assumption.
    intros Hl0 HL0. unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDP.DP_Model.dparams_flushes in EF. apply andb_false_iff in EF. destruct EF as [EF|EF].
    + exfalso. apply orb_false_iff in EF. destruct EF as [_ EF]. apply negb_false_iff, Z.eqb_eq in EF.
      rewrite Hl0 in EF. unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDP.DP_Model.cfunc_id in EF. cbn in EF.
      destruct (Z.eqb_spec L 0); [contradiction|]. destruct (L <=? 3); discriminate EF.
    + apply negb_false_iff, Z.eqb_eq in EF.
      exact (proj1 (Br_dpq.SWQ_fresh _ (conj Dw1 Xw1) QZ1 EF)).
Qed.

(* ------------------------------------------------------------------------- *)
(* THE FRESH-JUNK LEMMA                                                      *)
(* ------------------------------------------------------------------------- *)


