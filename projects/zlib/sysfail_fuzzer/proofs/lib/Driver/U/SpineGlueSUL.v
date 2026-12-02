(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS DslZlibDS.
Import -(notations) DslZlibS.
Import DslZlibDS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep DslPrimD DslRunD KitFacts DslPrimDFacts DslRunDFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec BudDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BlkDef SpinePure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Seg Require Import SegBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SysOkD.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpInv.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation libT := (fun _ : DS => True).
#[local] Abbreviation LIT := (SpinePure.LI libT).

 
Lemma l0_d_eq : forall d : DS, l0_d d = (fst (hdr_d d), sd_budget (sd_nbits (snd (hdr_d d)) 0) (d_budget (snd (hdr_d d)) + 1)).
Proof. intros d. unfold l0_d. destruct (hdr_d d); reflexivity. Qed.
Lemma hdr_d_eq : forall d : DS, hdr_d d = (let '(raw, p, fe) := hdrZ (d_prog d) (d_pc d) in (raw, sd_fe (sd_pc (sd_op_off d (d_pc d)) p) fe)).
Proof. reflexivity. Qed.

 
Lemma l0_factsSU : forall nb (d : DS), LIT nb d -> loop_live d = true ->
  let raw := fst (l0_d d) in let d2 := snd (l0_d d) in
  0 <= raw < 256 /\ dinv d2 /\ vroom d /\ vroom d2
  /\ d_budget d2 = d_budget d + 1 /\ d_step_max d2 = d_step_max d /\ d_prog d2 = d_prog d /\ d_cfg d2 = d_cfg d
  /\ d_repeats d2 = d_repeats d /\ d_terse d2 = d_terse d /\ d_steps d2 = d_steps d /\ d_n_ok d2 = d_n_ok d
  /\ d_n_liberr d2 = d_n_liberr d /\ d_n_skip d2 = d_n_skip d /\ d_alloc_n d2 = d_alloc_n d /\ d_out_bytes d2 = d_out_bytes d
  /\ d_n_chk d2 = d_n_chk d /\ d_n_fail d2 = d_n_fail d /\ d_h d2 = d_h d /\ d_t d2 = d_t d /\ d_blocks d2 = d_blocks d
  /\ d_arena d2 = d_arena d /\ d_sched32 d2 = d_sched32 d /\ d_pc d < d_pc d2 /\ d_pc d2 <= d_fe d2 <= zlength (d_prog d)
  /\ d_budget d < d_step_max d.
Proof.
  intros nb d HLI Hlive. destruct HLI as [Hd Hl Hnb Hsm Han Hob Hnc Hnf].
  unfold loop_live in Hlive. apply andb_prop in Hlive. destruct Hlive as [Hpc Hbud]. apply Z.ltb_lt in Hpc. apply Z.ltb_lt in Hbud.
  pose proof (di_wf _ Hd) as W. pose proof (vw_cur _ W) as Hcur.
  rewrite l0_d_eq. cbn [fst snd]. rewrite hdr_d_eq.
  destruct (hdrZ (d_prog d) (d_pc d)) as [[raw p] fe] eqn:E.
  pose proof (SpinePure.dinv_hdr d raw p fe Hd E ltac:(lia)) as [Hd1 Hraw].
  pose proof (hdrZ_pc (d_prog d) (d_pc d) ltac:(lia) (vw_prog _ W)) as Hh. rewrite E in Hh. cbn [fst snd].
  split; [exact Hraw|]. split; [apply SpinePure.dinv_bump; [exact Hd1| cbn; lia]|].
  destruct W. unfold vroom, SpinePure.FRAME_OUT in *. cbn. repeat split; try reflexivity; try lia.
Qed.

 
Lemma vop_factsSU : forall nb (d d3 : DS), LIT nb d -> loop_live d = true -> SpinePure.vf 17 1 1 (snd (l0_d d)) d3 ->
  LIT nb (sd_pc d3 (d_fe d3)) /\ d_budget d3 = d_budget d + 1 /\ d_step_max d3 = d_step_max d /\ d_prog d3 = d_prog d
  /\ d_cfg d3 = d_cfg d /\ d_repeats d3 = d_repeats d /\ d_terse d3 = d_terse d.
Proof.
  intros nb d d3 HLI Hlive V. pose proof (l0_factsSU nb d HLI Hlive) as LF. cbv zeta in LF.
  destruct LF as (Hraw & Hd2 & Hvr & Hvr2 & B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12 & B13 & B14 & B15 & B16 & B17 & B18 & B19 & B20 & B21 & B22).
  destruct HLI as [Hd Hl Hnb Hsm Han Hob Hnc Hnf].
  assert (Hd3 : dinv d3).
  { eapply (SpinePure.dinv_vf 17 1 1 _ d3 Hd2 V); try lia; unfold vroom in Hvr2; lia. }
  destruct V. split; [| repeat split; cbn; congruence].
  constructor; cbn; try exact I; unfold ARM_TICKS_MAX, SpinePure.FRAME_OUT in *; try lia. apply SpinePure.dinv_pcfe. exact Hd3.
Qed.

 
Lemma fl_preSU : forall nb (d : DS), LIT nb d -> loop_live d = true ->
  let d2 := snd (l0_d d) in
  d_steps d2 + 1 <= d_budget d2 /\ d_n_ok d2 < d_budget d2 /\ d_n_liberr d2 < d_budget d2 /\ d_n_skip d2 < d_budget d2
  /\ dinv (sd_steps d2 (d_steps d2 + 1)) /\ arm_room (sd_steps d2 (d_steps d2 + 1)).
Proof.
  intros nb d HLI Hlive. pose proof (l0_factsSU nb d HLI Hlive) as LF. cbv zeta in LF.
  destruct LF as (Hraw & Hd2 & Hvr & Hvr2 & B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12 & B13 & B14 & B15 & B16 & B17 & B18 & B19 & B20 & B21 & B22).
  destruct HLI as [Hd Hl Hnb Hsm Han Hob Hnc Hnf]. pose proof (di_wf _ Hd) as W. destruct W. cbv zeta.
  assert (Hd3 : dinv (sd_steps (snd (l0_d d)) (d_steps (snd (l0_d d)) + 1))) by (apply SpinePure.dinv_steps; [exact Hd2| lia]).
  unfold arm_room, ARM_TICKS_MAX, ARM_OUT_MAX, ARM_NOTES_MAX, SpinePure.FRAME_OUT, SpinePure.NB_MAX in *. cbn.
  split; [lia| split; [lia| split; [lia| split; [lia| split; [exact Hd3| lia]]]]].
Qed.

 
Lemma fl_factsSU : forall nb (d : DS) raw d3, LIT nb d -> loop_live d = true ->
  SpinePure.fl_rel raw (sd_steps (snd (l0_d d)) (d_steps (snd (l0_d d)) + 1)) d3 ->
  LIT nb (sd_pc d3 (d_fe d3)) /\ d_budget d3 = d_budget d + 1 /\ d_step_max d3 = d_step_max d /\ d_prog d3 = d_prog d
  /\ d_cfg d3 = d_cfg d /\ d_repeats d3 = d_repeats d /\ d_terse d3 = d_terse d.
Proof.
  intros nb d raw d3 HLI Hlive (r & d4 & Hr & Hd4 & AF & ->).
  pose proof (l0_factsSU nb d HLI Hlive) as LF. cbv zeta in LF.
  destruct LF as (Hraw & Hd2 & Hvr & Hvr2 & B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12 & B13 & B14 & B15 & B16 & B17 & B18 & B19 & B20 & B21 & B22).
  pose proof (fl_preSU nb d HLI Hlive) as (P1 & P2 & P3 & P4 & P5 & P6).
  destruct HLI as [Hd Hl Hnb Hsm Han Hob Hnc Hnf].
  destruct AF. cbn in *.
  pose proof (SpinePure.account_frame d4 raw r) as AFr. cbv zeta in AFr. destruct AFr as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11).
  assert (Hd5 : dinv (SpinePure.account_fun raw r d4)) by (apply SpinePure.dinv_account; [exact Hd4| lia| lia| lia]).
  split; [| rewrite ?C1, ?C2, ?C3; repeat split; try congruence].
  - constructor; cbn; try exact I; rewrite ?C1, ?C2, ?C3, ?C4, ?C5, ?C6, ?C7; unfold ARM_TICKS_MAX, SpinePure.FRAME_OUT, ARM_OUT_MAX, ARM_NOTES_MAX in *; try lia.
    apply SpinePure.dinv_pcfe. exact Hd5.
  - unfold SpinePure.account_fun. destruct (SpinePure.norm_rc_cases r) as [En|[En|En]]; rewrite En; cbn; congruence.
  - unfold SpinePure.account_fun. destruct (SpinePure.norm_rc_cases r) as [En|[En|En]]; rewrite En; cbn; congruence.
  - unfold SpinePure.account_fun. destruct (SpinePure.norm_rc_cases r) as [En|[En|En]]; rewrite En; cbn; congruence.
Qed.

 
Lemma dconstSU_eq : forall K (d d' : DS), dconstSU K d ->
  d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_repeats d' = d_repeats d -> d_terse d' = d_terse d -> d_step_max d' = d_step_max d ->
  dconstSU K d'.
Proof. intros K d d' (A1 & A2 & A3 & A4 & A5) E1 E2 E3 E4 E5. unfold dconstSU. rewrite E1, E2, E3, E4, E5. auto. Qed.

Lemma nthN_repeat_sameSU : forall {A} (x : A) n i, nthN i (repeat x n) x = x.
Proof. intros A x n. induction n as [|n IH]; intros i; cbn; [reflexivity|]. destruct (i =? 0)%N; [reflexivity| apply IH]. Qed.

Lemma dbud_slots_emptySU : forall B (d : DS), SpinePure.slots_empty d -> dbud B d.
Proof.
  intros B d HSE i z ds Hi. unfold SpinePure.slots_empty in HSE. rewrite HSE, repeatN_repeat, nthN_repeat_sameSU in Hi.
  discriminate Hi.
Qed.
Lemma dblk_slots_emptySU : forall (d : DS), SpinePure.slots_empty d -> BlkDef.dblk d.
Proof.
  intros d HSE i z ds Hi. unfold SpinePure.slots_empty in HSE. rewrite HSE, repeatN_repeat, nthN_repeat_sameSU in Hi.
  discriminate Hi.
Qed.
Lemma bud_post_sameSU : forall (d d' : DS), d_h d' = d_h d -> d_steps d' = d_steps d -> bud_post d -> bud_post d'.
Proof.
  intros d d' EH ES H. unfold bud_post in *. destruct H as [H HK]. rewrite ES.
  split; [eapply dbud_eqh; [exact H| exact EH]| exact (BlkDef.dblk_eqh d d' HK EH)].
Qed.
Lemma bud_pre_bumpSU : forall (d d2 : DS), d_h d2 = d_h d -> d_steps d2 = d_steps d -> 0 <= d_steps d -> bud_post d ->
  bud_pre (sd_steps d2 (d_steps d2 + 1)).
Proof.
  intros d d2 EH ES H0 H. unfold bud_pre, bud_post in *. destruct H as [H HK]. cbn [d_steps sd_steps]. split; [lia|].
  replace (d_steps d2 + 1 - 1) with (d_steps d) by lia.
  split; [eapply dbud_eqh; [exact H|]; cbn; exact EH|].
  eapply BlkDef.dblk_eqh; [exact HK|]. cbn. exact EH.
Qed.

 
Record pkeepSU (d0 d : DS) : Prop := mkPkeepSU {
  pk_alloc_n : d_alloc_n d = d_alloc_n d0;  pk_arena : d_arena d = d_arena d0;  pk_prog : d_prog d = d_prog d0;  pk_cfg : d_cfg d = d_cfg d0;
  pk_repeats : d_repeats d = d_repeats d0;  pk_terse : d_terse d = d_terse d0;  pk_step_max : d_step_max d = d_step_max d0;
  pk_sched32 : d_sched32 d = d_sched32 d0 }.
Lemma pkeepSU_refl : forall d, pkeepSU d d.  Proof. intros d; constructor; reflexivity. Qed.
Lemma pkeepSU_trans : forall d0 d1 d2, pkeepSU d0 d1 -> pkeepSU d1 d2 -> pkeepSU d0 d2.
Proof. intros d0 d1 d2 [A1 A2 A3 A4 A5 A6 A7 A8] [B1 B2 B3 B4 B5 B6 B7 B8]; constructor; congruence. Qed.
Lemma pkeepSU_dconst : forall K d0 d, pkeepSU d0 d -> dconstSU K d0 -> dconstSU K d.
Proof. intros K d0 d [A1 A2 A3 A4 A5 A6 A7 A8] HK. eapply dconstSU_eq; [exact HK| ..]; assumption. Qed.



Record tkeepSU (k : Z) (d0 d : DS) : Prop := mkTkeepSU {
  tk_alloc_n : d_alloc_n d0 <= d_alloc_n d <= d_alloc_n d0 + k;  tk_arena : d_arena d = d_arena d0;
  tk_prog : d_prog d = d_prog d0;  tk_cfg : d_cfg d = d_cfg d0;  tk_repeats : d_repeats d = d_repeats d0;
  tk_terse : d_terse d = d_terse d0;  tk_step_max : d_step_max d = d_step_max d0;  tk_sched32 : d_sched32 d = d_sched32 d0 }.
Lemma tkeepSU_refl : forall k d, 0 <= k -> tkeepSU k d d.  Proof. intros k d Hk; constructor; reflexivity || lia. Qed.
Lemma tkeepSU_trans : forall k1 k2 d0 d1 d2, tkeepSU k1 d0 d1 -> tkeepSU k2 d1 d2 -> tkeepSU (k1 + k2) d0 d2.
Proof. intros k1 k2 d0 d1 d2 [A1 A2 A3 A4 A5 A6 A7 A8] [B1 B2 B3 B4 B5 B6 B7 B8]; constructor; congruence || lia. Qed.
Lemma tkeepSU_mono : forall k k' d0 d, tkeepSU k d0 d -> k <= k' -> tkeepSU k' d0 d.
Proof. intros k k' d0 d [A1 A2 A3 A4 A5 A6 A7 A8] H; constructor; assumption || lia. Qed.
Lemma tkeepSU_dconst : forall k K d0 d, tkeepSU k d0 d -> dconstSU K d0 -> dconstSU K d.
Proof. intros k K d0 d [A1 A2 A3 A4 A5 A6 A7 A8] HK. eapply dconstSU_eq; [exact HK| ..]; assumption. Qed.

 
Lemma hclear_rel_tkeepSU : forall i (d d' : DS), SpinePure.hclear_rel i d d' ->
  tkeepSU GZCLOSE_TICKS_S d d' /\ length (d_h d') = length (d_h d)
  /\ nthN i (d_h d') h_empty = h_empty /\ (forall j, j <> i -> nthN j (d_h d') h_empty = nthN j (d_h d) h_empty).
Proof.
  intros i d d' HR. pose proof (SpinePure.hclear_rel_slots i d d' HR) as (S1 & S2 & S3).
  split; [| auto]. unfold GZCLOSE_TICKS_S.
  destruct HR as [[_ ->]|[_ [[E _]|[E _ T]]]].
  - apply tkeepSU_refl. lia.
  - rewrite E. destruct d; constructor; cbn; reflexivity || lia.
  - unfold GZCLOSE_TICKS_S in T. assert (HA : d_alloc_n (hclr i d) = d_alloc_n d) by (destruct d; reflexivity).
    rewrite HA in T. rewrite E. destruct d; constructor; cbn in *; reflexivity || lia.
Qed.

Lemma td1_rel_tkeepSU : forall k i (d d' : DS), SpinePure.td1_rel k i d d' ->
  tkeepSU GZCLOSE_TICKS_S d d' /\ length (d_h d') = length (d_h d).
Proof.
  intros k i d d' HR. unfold SpinePure.td1_rel in HR. destruct (h_kind (nthN i (d_h d) h_empty) =? k).
  - pose proof (hclear_rel_tkeepSU i d d' HR) as (A & B & _). auto.
  - subst d'. split; [apply tkeepSU_refl; unfold GZCLOSE_TICKS_S; lia| reflexivity].
Qed.

 
 
Lemma sysok_sameSU : forall (d d' : DS), d_t d' = d_t d ->
  SysOkD.sys_ok (DslZlibS.zt_sys (d_t d)) -> SysOkD.sys_ok (DslZlibS.zt_sys (d_t d')).
Proof. intros d d' E H. rewrite E. exact H. Qed.
 
Lemma l0_d_tU : forall d : DS, d_t (snd (l0_d d)) = d_t d.
Proof. intros d. rewrite l0_d_eq, hdr_d_eq. destruct (hdrZ (d_prog d) (d_pc d)) as [[raw p] fe]. reflexivity. Qed.
