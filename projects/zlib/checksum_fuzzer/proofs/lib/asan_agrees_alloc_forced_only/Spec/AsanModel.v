(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 18 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: 2 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires). *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: 3 files joined in one, each now a module with its old name; the Require lines,
   which name the merged files now, stand once at the top; the Import lines name the merged file in front of a module
   that is in one; lines that got too long are broken; a new comment says what the modules hold; the proofs are the
   sources' own; the sources, in the order of the modules:
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/AsanBudget.v,
   sha256 5b3b89a072a07e61c949f7263276de73454c76e2df2668563582a92541d70ce4;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/AsanPlace.v,
   sha256 7cecf3ce99744fcc724afd23ec3d90c90eb10223ef625ee89fa33c68a96282bc;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/AsanVol.v,
   sha256 82c0af2d50f398a4de63e683d29be173e81dff8494275f68f65c8d7c5c3ef020. *)
(* 3 modules, each named after the file that it was; other files name them AsanModel.<module>. What they hold:
   - bounds on the chunks and the memory that the ASan allocator's model holds, for its invariant (AINV,
     Spec/AsanInv.v) and from it: AsanBudget, AsanVol;
   - that the mappings leave a free gap for a new one: AsanPlace. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List Bool.Bool micromega.Lia Sorting.Permutation.
From stdpp Require gmap.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.State LinuxProcessSem.Sys.Mm.Mmap.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require STree AsanCtrl AsanCtrlProps
  MI_Inv LB_Inv LB_Sum SizeHist AsanInv.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require BackingAlgebra.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require ZArithSel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec.

Module AsanBudget.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia
  Stdlib.Sorting.Permutation.
Import stdpp.gmap.
Import STree AsanCtrl AsanCtrlProps MI_Inv LB_Inv LB_Sum SizeHist.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.State.
Import BackingAlgebra.
Import AsanInv.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(LiaTuning.lia_tuned).
Definition mth (c : Z) : Z :=
  match c with
  | 3 => 11 | 4 => 15 | 6 => 23 | 7 => 31 | 8 => 39 | 9 => 47 | 10 => 55 | 11 => 63 | 12 => 71 | 13 => 79
  | 14 => 87 | 15 => 95 | 16 => 103 | 17 => 111 | 18 => 159 | 19 => 223 | 20 => 351 | 21 => 479 | 22 => 735
  | 23 => 991 | 24 => 1471 | 25 => 1983 | 26 => 3007 | 27 => 4031 | 28 => 6015 | 29 => 8063 | 30 => 12031
  | _ => 16128
  end.

Definition pred_of_class (c : Z) (z : Z) : bool :=
  if c =? 1 then z <=? 16 else if c =? 2 then (16 <? z) && (z <=? 48) else 4 * (mth c + 1) <=? z.

Definition class_chk (n : Z) : bool := pred_of_class (class_id (needed_size n)) n.
Definition cs_chk (n : Z) : bool :=
  let c := class_id (needed_size n) in pred_of_class c n && (size_of_class c <=? 2 * n + 32).
Lemma cs_chk_range : forallb cs_chk (zseq 0 (Z.to_nat 64513)) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma class_chk_range : forallb class_chk (zseq 0 (Z.to_nat 64513)) = true.
Proof.
  apply forallb_forall. intros x Hx. pose proof (proj1 (forallb_forall _ _) cs_chk_range x Hx) as H.
  unfold cs_chk in H. cbv zeta in H. apply andb_true_iff in H. exact (proj1 H).
Qed.
Lemma class_chk_ok : forall n, 0 <= n <= 64512 -> pred_of_class (class_id (needed_size n)) n = true.
Proof. intros. apply (forallb_zseq class_chk 0 (Z.to_nat 64513) class_chk_range). rewrite Z2Nat.id; lia. Qed.

Definition budget_chk (c : Z) : bool := (size_of_class c * (HB / mth c + 4) <=? 2^28) && (6 <=? mth c) && (0 <=? size_of_class c).
Lemma budget_chk_range : forallb budget_chk (zseq 3 (Z.to_nat 29)) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma budget_chk_ok : forall c, 3 <= c <= 31 -> size_of_class c * (HB / mth c + 4) <= 2^28 /\ 6 <= mth c /\ 0 <= size_of_class c.
Proof.
  intros c Hc. pose proof (forallb_zseq budget_chk 3 (Z.to_nat 29) budget_chk_range c ltac:(rewrite Z2Nat.id; lia)) as H.
  unfold budget_chk in H. apply andb_true_iff in H as [H H3]. apply andb_true_iff in H as [H1 H2].
  apply Z.leb_le in H1. apply Z.leb_le in H2. apply Z.leb_le in H3. auto.
Qed.

Section Budget.
Variable ATOP : Z.

Definition sizes (L : list achunk) : list Z := map chunk_size L.

Lemma cntP_le_zcount : forall c L, 1 <= c -> Forall (chunk_wf ATOP) L ->
  cntP c L <= LB_Inv.zcount (pred_of_class c) (sizes L).
Proof using ATOP. ltac2:(PinC.pin_clear [@ATOP]).
  intros c L Hc HW. induction L as [|ch L IH]; [unfold cntP, LB_Inv.zcount, LB_Inv.zlen, AsanInv.zlen; cbn; lia|].
  apply Forall_cons_iff in HW as [H1 HW]. rewrite cntP_cons. unfold sizes. cbn [map]. rewrite LB_Sum.zcount_cons. fold (sizes L).
  specialize (IH HW).
  destruct ch as [c' n|mb ms n]; cbn [is_prim_of chunk_size].
  - cbn in H1. destruct H1 as [Hn ->]. destruct (Z.eqb_spec (class_id (needed_size n)) c) as [E|NE].
    + subst c. rewrite (class_chk_ok n Hn). lia.
    + destruct (pred_of_class c n); lia.
  - destruct (pred_of_class c n); lia.
Qed.

Lemma zlen_secs_le : forall L, Forall (chunk_wf ATOP) L -> zlen (secs L) <= LB_Inv.zcount (fun z => 4 * (16127 + 1) <=? z) (sizes L).
Proof using ATOP. ltac2:(PinC.pin_clear [@ATOP]).
  intros L HW. induction L as [|ch L IH]; [unfold LB_Inv.zcount, LB_Inv.zlen, AsanInv.zlen; cbn; lia|].
  apply Forall_cons_iff in HW as [H1 HW]. rewrite secs_cons, zlen_app. unfold sizes. cbn [map]. rewrite LB_Sum.zcount_cons. fold (sizes L).
  specialize (IH HW). destruct ch as [c' n|mb ms n]; cbn [sec_of chunk_size].
  - rewrite zlen_nil. destruct (_ <=? n); lia.
  - cbn in H1. destruct H1 as (Hn & _). replace (4 * (16127 + 1) <=? n) with true by (symmetry; apply Z.leb_le; lia). rewrite zlen_cons, zlen_nil. lia.
Qed.

Lemma secbytes_le : forall L, Forall (chunk_wf ATOP) L -> secbytes L <= zsum (List.filter (fun z => 64512 <? z) (sizes L)).
Proof using ATOP. ltac2:(PinC.pin_clear [@ATOP]).
  intros L HW. induction L as [|ch L IH]; [cbn; lia|].
  apply Forall_cons_iff in HW as [H1 HW]. specialize (IH HW). unfold sizes. cbn [map List.filter]. fold (sizes L).
  destruct ch as [c' n|mb ms n]; cbn [secbytes chunk_size].
  - cbn in H1. destruct H1 as (Hn & _). replace (64512 <? n) with false by (symmetry; apply Z.ltb_ge; lia). exact IH.
  - cbn in H1. destruct H1 as (Hn & _). replace (64512 <? n) with true by (symmetry; apply Z.ltb_lt; lia). rewrite zsum_cons. lia.
Qed.

Definition live_budget_list (L : list achunk) : Prop :=
  (forall c, 1 <= c <= 31 -> size_of_class c * cntP c L <= LMAX c) /\ zlen (secs L) <= SMAX /\ secbytes L <= LSBYTES.

Lemma live_budget_list_iff : forall st, live_budget st <-> live_budget_list (live_chunks st).
Proof using . ltac2:(PinC.pin_clear []). intros. unfold live_budget, live_budget_list. tauto. Qed.

Theorem live_budget_of_HISTOK : forall L, Forall (chunk_wf ATOP) L -> HISTOK (sizes L) -> live_budget_list L.
Proof using ATOP. ltac2:(PinC.pin_clear [@ATOP]).
  intros L HW HH.
  assert (HF : Forall (fun z => 0 <= z <= 2^30) (sizes L)).
  { unfold sizes. apply Forall_map. eapply Forall_impl; [|exact HW]. intros [c n|mb ms n] H; cbn in *; lia. }
  split; [|split].
  - intros c Hc. pose proof (cntP_le_zcount c L ltac:(lia) HW) as HC. unfold pred_of_class in HC.
    destruct (Z.eqb_spec c 1) as [->|N1].
    + pose proof (HISTOK_small _ HH). unfold LMAX. cbn. change (size_of_class 1) with 32. nia.
    + destruct (Z.eqb_spec c 2) as [->|N2].
      * pose proof (HISTOK_mid _ HH). unfold LMAX. cbn. change (size_of_class 2) with 64. nia.
      * destruct (budget_chk_ok c ltac:(lia)) as (B1 & B2 & B3).
        pose proof (HISTOK_large _ HH (mth c) B2).
        unfold LMAX. replace (c =? 1) with false by (symmetry; apply Z.eqb_neq; lia). replace (c =? 2) with false by (symmetry; apply Z.eqb_neq; lia).
        apply Z.le_trans with (size_of_class c * (HB / mth c + 4)); [apply Z.mul_le_mono_nonneg_l; lia| exact B1].
  - pose proof (zlen_secs_le L HW). pose proof (HISTOK_large _ HH 16127 ltac:(lia)). unfold SMAX. lia.
  - pose proof (secbytes_le L HW). pose proof (HISTOK_big_sum' _ HH HF). unfold LSBYTES. lia.
Qed.

Definition size2n_chk (n : Z) : bool := size_of_class (class_id (needed_size n)) <=? 2 * n + 32.
Lemma size2n_range : forallb size2n_chk (zseq 0 (Z.to_nat 64513)) = true.
Proof using . ltac2:(PinC.pin_clear []).
  apply forallb_forall. intros x Hx. pose proof (proj1 (forallb_forall _ _) cs_chk_range x Hx) as H.
  unfold cs_chk in H. cbv zeta in H. apply andb_true_iff in H. exact (proj2 H).
Qed.
Lemma size_le_2n : forall n, 0 <= n <= 64512 -> size_of_class (class_id (needed_size n)) <= 2 * n + 32.
Proof using . ltac2:(PinC.pin_clear []). intros. apply Z.leb_le. apply (forallb_zseq size2n_chk 0 (Z.to_nat 64513)
  size2n_range). rewrite Z2Nat.id; lia. Qed.

Lemma class_chunks_bound : forall c l, 1 <= c <= 31 -> Forall (chunk_wf ATOP) l -> Forall (fun ch => 0 <= chunk_size ch) l ->
  size_of_class c * cntP c l <= 2 * zsumc l + 32 * zlen l.
Proof using ATOP. ltac2:(PinC.pin_clear [@ATOP]).
  intros c l Hc HW HP. induction l as [|ch l IH]; [unfold cntP, zlen; cbn; lia|].
  apply Forall_cons_iff in HW as [H1 HW]. apply Forall_cons_iff in HP as [H2 HP]. specialize (IH HW HP).
  rewrite cntP_cons, zlen_cons. cbn [zsumc]. destruct ch as [c' n|mb ms n]; cbn [is_prim_of chunk_size] in *.
  - destruct H1 as [Hn ->]. destruct (Z.eqb_spec (class_id (needed_size n)) c) as [E|NE].
    + subst c. pose proof (size_le_2n n Hn). nia.
    + nia.
  - nia.
Qed.

Lemma zsumc_nonneg : forall l, Forall (fun ch => 0 <= chunk_size ch) l -> 0 <= zsumc l.
Proof using . ltac2:(PinC.pin_clear []). induction l; intros H; cbn; [lia|]. apply Forall_cons_iff in H as [H1 H].
  specialize (IHl H). lia. Qed.

Lemma quarantine_class_bound : forall c bs, 1 <= c <= 31 -> Forall batch_wf bs -> Forall (chunk_wf ATOP) (qchunks bs) ->
  size_of_class c * cntP c (qchunks bs) <= 6 * bsum bs /\ 8192 * zlen bs <= bsum bs /\ 0 <= bsum bs.
Proof using ATOP. ltac2:(PinC.pin_clear [@ATOP]).
  intros c bs Hc HB HW. induction bs as [|b bs IH]; [unfold cntP, zlen; cbn; lia|].
  apply Forall_cons_iff in HB as [Hb HB]. rewrite qchunks_cons in HW. apply Forall_app in HW as [HWb HW].
  destruct (IH HB HW) as (I1 & I2 & I3). rewrite qchunks_cons, cntP_app, zlen_cons. cbn [bsum].
  destruct Hb as (B1 & B2 & B3 & B4).
  assert (HP : Forall (fun ch => 0 <= chunk_size ch) (b_chunks b)) by (eapply Forall_impl; [|exact B4]; cbv beta; intros ch Hch; lia).
  pose proof (class_chunks_bound c (b_chunks b) Hc HWb HP). pose proof (zsumc_nonneg _ HP).
  unfold Q_BATCH, Q_BATCH_BYTES in *. rewrite <- B1 in *. nia.
Qed.

Lemma room_of_AINV : forall pc pb st c,
  AINV ATOP pc pb st -> 1 <= c <= 31 -> size_of_class c <= 65536 -> 0 <= size_of_class c ->
  bsum (qbatches pb st) <= 2^28 + 2^22 -> size_of_class c * cntP c pc <= 2^20 ->
  size_of_class c * (cntP c (all_chunks pc pb st) + nbatch c (qbatches pb st) + 8) + 2^20 <= K_FREEARR_OFF.
Proof using ATOP. ltac2:(PinC.pin_clear [@ATOP]).
  intros pc pb st c HA Hc Hsz Hs0 HQ Hpc.
  destruct HA as (HC & HW & HBW & _ & _ & _ & _ & _ & _ & _ & _ & _ & HLB).
  destruct HLB as (L1 & L2 & L3). specialize (L1 c Hc).
  unfold all_chunks in *. rewrite !cntP_app. apply Forall_app in HW as [HWpc HW]. apply Forall_app in HW as [HWl HWq].
  destruct (quarantine_class_bound c (qbatches pb st) Hc HBW HWq) as (Q1 & Q2 & Q3).
  assert (HN : size_of_class c * nbatch c (qbatches pb st) <= bsum (qbatches pb st)).
  { unfold nbatch. destruct (Z.eqb_spec c K_BATCH_CLASS) as [->|]; [|lia]. change (size_of_class K_BATCH_CLASS) with 8192. lia. }
  assert (HL : LMAX c <= 64 * (HB + 4)) by (unfold LMAX, HB; destruct (c =? 1); [lia|]; destruct (c =? 2); lia).
  unfold HB, K_FREEARR_OFF in *. nia.
Qed.

Lemma zsum2_app : forall l1 l2, zsum2 (l1 ++ l2) = zsum2 l1 + zsum2 l2.
Proof using . ltac2:(PinC.pin_clear []). induction l1; intros; cbn; [lia|]. rewrite IHl1. lia. Qed.

Lemma secs_bounds : forall L, Forall (chunk_wf ATOP) L ->
  64513 * zlen (secs L) <= secbytes L /\ zsum2 (secs L) <= secbytes L + 12296 * zlen (secs L) /\ 0 <= secbytes L.
Proof using ATOP. ltac2:(PinC.pin_clear [@ATOP]).
  intros L HW. induction L as [|ch L IH]; [unfold zlen; cbn; lia|].
  apply Forall_cons_iff in HW as [H1 HW]. destruct (IH HW) as (A & B & C).
  rewrite secs_cons, zlen_app, zsum2_app. destruct ch as [c n|mb ms n]; cbn [sec_of secbytes zsum2 snd] in *.
  - unfold zlen in *. cbn in *. lia.
  - destruct H1 as (Hn & -> & _). pose proof (sec_map_size_bounds n ltac:(lia)). unfold zlen in *. cbn [length app Z.of_nat] in *. lia.
Qed.

Lemma secbytes_le_zsumc : forall L, Forall (fun ch => 0 <= chunk_size ch) L -> secbytes L <= zsumc L.
Proof using . ltac2:(PinC.pin_clear []).
  induction L as [|ch L IH]; intros H; [cbn; lia|]. apply Forall_cons_iff in H as [H1 H]. specialize (IH H).
  destruct ch; cbn in *; lia.
Qed.

Lemma qchunks_secbytes : forall bs, Forall batch_wf bs -> secbytes (qchunks bs) <= bsum bs.
Proof using . ltac2:(PinC.pin_clear []).
  induction bs as [|b bs IH]; intros HB; [cbn; lia|]. apply Forall_cons_iff in HB as [Hb HB]. specialize (IH HB).
  rewrite qchunks_cons. cbn [bsum]. destruct Hb as (B1 & B2 & B3 & B4).
  assert (HP : Forall (fun ch => 0 <= chunk_size ch) (b_chunks b)) by (eapply Forall_impl; [|exact B4]; cbv beta; intros; lia).
  pose proof (secbytes_le_zsumc _ HP).
  assert (SA : forall l1 l2, secbytes (l1 ++ l2) = secbytes l1 + secbytes l2) by (induction l1 as [|[? ?|? ? ?] l1 IH1]; intros; cbn; rewrite ?IH1; lia).
  rewrite SA. unfold Q_BATCH_BYTES in *. lia.
Qed.

Lemma CH_bounds_gen : forall pc pb st QB,
  AINV ATOP pc pb st -> bsum (qbatches pb st) <= QB -> 0 <= QB <= 2^31 -> zlen (secs pc) <= 2 -> secbytes pc <= 2^31 ->
  64513 * zlen (CH pc pb st) <= 64513 * 1100 + QB /\ zsum2 (CH pc pb st) <= 2^33 + 2 * QB.
Proof using ATOP. ltac2:(PinC.pin_clear [@ATOP]).
  intros pc pb st QB HA HQ HQB Hpc1 Hpc2.
  destruct HA as (HC & HW & HBW & _ & _ & _ & _ & _ & _ & _ & _ & _ & (L1 & L2 & L3)).
  unfold CH, all_chunks in *. rewrite !secs_app, !zlen_app, !zsum2_app.
  apply Forall_app in HW as [HWpc HW]. apply Forall_app in HW as [HWl HWq].
  destruct (secs_bounds _ HWpc) as (P1 & P2 & P3). destruct (secs_bounds _ HWl) as (A1 & A2 & A3). destruct (secs_bounds _ HWq) as (Q1 & Q2 & Q3).
  pose proof (qchunks_secbytes _ HBW). unfold SMAX, LSBYTES, HB in *. nia.
Qed.

Lemma CH_bounds : forall pc pb st,
  AINV ATOP pc pb st -> bsum (qbatches pb st) <= 2^29 -> zlen (secs pc) <= 2 -> secbytes pc <= 2^31 ->
  zlen (CH pc pb st) <= 15000 /\ zsum2 (CH pc pb st) <= 2^34.
Proof using ATOP. ltac2:(PinC.pin_clear [@ATOP]).
  intros pc pb st HA HQ Hpc1 Hpc2. destruct (CH_bounds_gen pc pb st (2^29) HA HQ ltac:(lia) Hpc1 Hpc2) as [X Y]. split; [nia| lia].
Qed.

Lemma CH_bounds2 : forall pc pb st,
  AINV ATOP pc pb st -> bsum (qbatches pb st) <= 2^30 -> zlen (secs pc) <= 2 -> secbytes pc <= 2^31 ->
  zlen (CH pc pb st) <= 18000 /\ zsum2 (CH pc pb st) <= 2^34 + 2^32.
Proof using ATOP. ltac2:(PinC.pin_clear [@ATOP]).
  intros pc pb st HA HQ Hpc1 Hpc2. destruct (CH_bounds_gen pc pb st (2^30) HA HQ ltac:(lia) Hpc1 Hpc2) as [X Y]. split; [nia| lia].
Qed.
End Budget.

Arguments cntP_le_zcount {ATOP} c L.
Arguments zlen_secs_le {ATOP} L.
Arguments secbytes_le {ATOP} L.
Arguments live_budget_of_HISTOK {ATOP} L.
Arguments class_chunks_bound {ATOP} c l.
Arguments quarantine_class_bound {ATOP} c bs.
Arguments room_of_AINV {ATOP} pc pb st c.
Arguments secs_bounds {ATOP} L.
Arguments CH_bounds_gen {ATOP} pc pb st QB.
Arguments CH_bounds {ATOP} pc pb st.
Arguments CH_bounds2 {ATOP} pc pb st.
End AsanBudget.

Module AsanPlace.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.State.
Import LinuxProcessSemantics.LinuxProcessSem.Sys.Mm.Mmap.
Import MachineSteps_MStateAndPropExec.MState.
Import AsanInv.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.


Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(LiaTuning.lia_tuned).
Fixpoint zsizes (l : list (Z * Z)) : Z := match l with [] => 0 | e :: l' => snd e + zsizes l' end.

Lemma zsizes_app : forall l1 l2, zsizes (l1 ++ l2) = zsizes l1 + zsizes l2.
Proof. induction l1 as [|e l1 IH]; intros; cbn; [reflexivity| rewrite IH; lia]. Qed.

Lemma zargmin : forall (l : list (Z * Z)), l <> [] -> exists e, In e l /\ forall e', In e' l -> fst e <= fst e'.
Proof.
  induction l as [|e l IH]; intros Hne; [congruence|].
  destruct l as [|e2 l2].
  - exists e. split; [left; reflexivity|]. intros e' [<-|[]]. lia.
  - destruct (IH ltac:(discriminate)) as (m & Hm & Hmin).
    destruct (Z_le_gt_dec (fst e) (fst m)).
    + exists e. split; [left; reflexivity|]. intros e' [<-|Hin]; [lia|]. specialize (Hmin e' Hin). lia.
    + exists m. split; [right; exact Hm|]. intros e' [<-|Hin]; [lia|]. apply Hmin. exact Hin.
Qed.

Definition pgup (x : Z) : Z := (x + 4095) / 4096 * 4096.
Lemma pgup_facts : forall x, pgup x mod 4096 = 0 /\ x <= pgup x <= x + 4095.
Proof. intros x. unfold pgup. split; [apply Z_mod_mult|]. Z.div_mod_to_equations. lia. Qed.

Lemma free_gap : forall (n : nat) (l : list (Z * Z)) (lo hi G : Z),
  length l = n -> 0 <= G -> Forall (fun e => 0 <= snd e) l ->
  (hi - lo) - zsizes l >= (Z.of_nat n + 1) * (G + 4095) ->
  exists g, g mod 4096 = 0 /\ lo <= g /\ g + G <= hi /\ Forall (fun e => g + G <= fst e \/ fst e + snd e <= g) l.
Proof.
  induction n as [|n IH]; intros l lo hi G Hlen HG Hpos Hroom.
  - destruct l; [|discriminate]. cbn [zsizes] in Hroom.
    exists (pgup lo). pose proof (pgup_facts lo) as [HM HR].
    split; [exact HM|]. split; [lia|]. split; [lia| constructor].
  - destruct l as [|e0 l0]; [discriminate|].
    destruct (zargmin (e0 :: l0) ltac:(discriminate)) as (m & Hm & Hmin).
    apply in_split in Hm as (l1 & l2 & El). rewrite El in *.
    assert (Hlen' : length (l1 ++ l2) = n) by (rewrite length_app in *; cbn in Hlen; lia).
    assert (Hpos' : Forall (fun e => 0 <= snd e) (l1 ++ l2)).
    { apply Forall_app in Hpos as [P1 P2]. apply Forall_cons_iff in P2 as [_ P2]. apply Forall_app. split; assumption. }
    assert (Hm0 : 0 <= snd m). { apply Forall_app in Hpos as [_ P2]. apply Forall_cons_iff in P2 as [P _]. exact P. }
    rewrite zsizes_app in Hroom. cbn [zsizes] in Hroom.
    destruct (Z_le_gt_dec (lo + G + 4095) (fst m)) as [Hfar|Hnear].
    +
      exists (pgup lo). pose proof (pgup_facts lo) as [HM HR].
      split; [exact HM|]. split; [lia|].
      assert (ZS : 0 <= zsizes l1 /\ 0 <= zsizes l2).
      { apply Forall_app in Hpos' as [P1 P2]. split; [clear -P1; induction l1 as [|x l1 IH1]| clear -P2; induction l2 as [|x l2 IH1]]; cbn; try lia;
          match goal with H : Forall _ (_ :: _) |- _ => apply Forall_cons_iff in H as [Hx H]; specialize (IH1 H); lia end. }
      split; [nia|].
      rewrite Forall_forall. intros e' He'. left. specialize (Hmin e' He'). lia.
    +
      set (lo' := Z.max lo (fst m + snd m)).
      destruct (IH (l1 ++ l2) lo' hi G Hlen' HG Hpos') as (g & G1 & G2 & G3 & G4).
      { subst lo'. rewrite zsizes_app. nia. }
      exists g. split; [exact G1|]. split; [lia|]. split; [exact G3|].
      apply Forall_app in G4 as [G4a G4b]. apply Forall_app. split; [exact G4a|]. constructor; [|exact G4b].
      right. lia.
Qed.

Definition meets (lo hi : Z) (e : Z * Z) : bool := (fst e <? hi) && (lo <? fst e + snd e).

Lemma free_gap_filter : forall (l : list (Z * Z)) (lo hi G N T : Z),
  0 <= G -> Forall (fun e => 0 <= snd e) l ->
  Z.of_nat (length (List.filter (meets lo hi) l)) <= N -> zsizes (List.filter (meets lo hi) l) <= T ->
  0 <= N -> (hi - lo) - T >= (N + 1) * (G + 4095) ->
  exists g, g mod 4096 = 0 /\ lo <= g /\ g + G <= hi /\ Forall (fun e => g + G <= fst e \/ fst e + snd e <= g) l.
Proof.
  intros l lo hi G N T HG Hpos HN HT HN0 Hroom.
  destruct (free_gap (length (List.filter (meets lo hi) l)) (List.filter (meets lo hi) l) lo hi G eq_refl HG) as (g & G1 & G2 & G3 & G4).
  - apply Forall_forall. intros e He. apply filter_In in He as [He _]. exact (proj1 (Forall_forall _ _) Hpos e He).
  - nia.
  - exists g. split; [exact G1|]. split; [exact G2|]. split; [exact G3|].
    apply Forall_forall. intros e He.
    destruct (meets lo hi e) eqn:Em.
    + apply (proj1 (Forall_forall _ _) G4). apply filter_In. split; assumption.
    + unfold meets in Em. apply andb_false_iff in Em as [Em|Em]; [apply Z.ltb_ge in Em; left| apply Z.ltb_ge in Em; right]; lia.
Qed.


Definition zent (e : word * word) : Z * Z := (bv_unsigned (fst e), bv_unsigned (snd e)).

Lemma region_free_of_clear : forall (maps : list (word * word)) (g G : Z),
  0 <= g -> 0 <= G -> g + G < 2^64 ->
  Forall (fun e => g + G <= fst e \/ fst e + snd e <= g) (map zent maps) ->
  region_free maps (Z_to_bv 64 g) (Z_to_bv 64 G) = true.
Proof.
  induction maps as [|[a sz] maps IH]; intros g G Hg HG Hhi HF; [reflexivity|].
  cbn [map zent fst snd] in HF. apply Forall_cons_iff in HF as [H1 HF].
  cbn [region_free]. rewrite (IH g G Hg HG Hhi HF), andb_true_r.
  unfold iv_overlap. rewrite !unsigned_lit by lia. unfold zent in H1. cbn [fst snd] in H1.
  apply negb_true_iff. apply andb_false_iff.
  destruct H1 as [H1|H1]; [right| left]; apply Z.ltb_ge; lia.
Qed.
End AsanPlace.

Module AsanVol.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia
  Stdlib.Sorting.Permutation.
Import stdpp.gmap.
Import AsanCtrl AsanCtrlProps AsanInv.
Import ListNotations.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(LiaTuning.lia_tuned).
Lemma pick_seq : forall (f : Z -> Z) c0 n a,
  fold_right (fun c acc => (if c0 =? c then f c else 0) + acc) 0 (map Z.of_nat (seq a n))
  = if (Z.of_nat a <=? c0) && (c0 <? Z.of_nat a + Z.of_nat n) then f c0 else 0.
Proof.
  intros f c0. induction n as [|n IH]; intros a.
  - cbn [seq map fold_right]. destruct (Z.leb_spec (Z.of_nat a) c0), (Z.ltb_spec c0 (Z.of_nat a + Z.of_nat 0)); cbn [andb]; try reflexivity; lia.
  - cbn [seq map fold_right]. rewrite IH.
    destruct (Z.eqb_spec c0 (Z.of_nat a)) as [E|E];
      destruct (Z.leb_spec (Z.of_nat (S a)) c0), (Z.ltb_spec c0 (Z.of_nat (S a) + Z.of_nat n)),
               (Z.leb_spec (Z.of_nat a) c0), (Z.ltb_spec c0 (Z.of_nat a + Z.of_nat (S n))); cbn [andb]; try lia; subst; lia.
Qed.

Lemma pick_CLASSES : forall (f : Z -> Z) c0, 1 <= c0 <= 31 ->
  fold_right (fun c acc => (if c0 =? c then f c else 0) + acc) 0 CLASSES = f c0.
Proof.
  intros f c0 Hc. unfold CLASSES. rewrite pick_seq.
  destruct (Z.leb_spec (Z.of_nat 1) c0), (Z.ltb_spec c0 (Z.of_nat 1 + Z.of_nat 31)); cbn [andb]; try reflexivity; lia.
Qed.

Lemma fold_add : forall (f g : Z -> Z) l,
  fold_right (fun c acc => (f c + g c) + acc) 0 l = fold_right (fun c acc => f c + acc) 0 l + fold_right (fun c acc => g c + acc) 0 l.
Proof. induction l as [|c l IH]; cbn [fold_right]; [reflexivity| rewrite IH; lia]. Qed.
Lemma fold_ext : forall (f g : Z -> Z) l, (forall c, In c l -> f c = g c) ->
  fold_right (fun c acc => f c + acc) 0 l = fold_right (fun c acc => g c + acc) 0 l.
Proof. induction l as [|c l IH]; intros H; cbn [fold_right]; [reflexivity|]. rewrite (H c (or_introl eq_refl)), IH; [reflexivity|]. intros; apply H; right; assumption. Qed.
Lemma fold_le : forall (f g : Z -> Z) l, (forall c, In c l -> f c <= g c) ->
  fold_right (fun c acc => f c + acc) 0 l <= fold_right (fun c acc => g c + acc) 0 l.
Proof. induction l as [|c l IH]; intros H; cbn [fold_right]; [lia|]. pose proof (H c (or_introl eq_refl)). specialize (IH ltac:(intros; apply H; right; assumption)). lia. Qed.
Lemma fold_const : forall (k : Z) (l : list Z), fold_right (fun _ acc => k + acc) 0 l = k * zlen l.
Proof. induction l as [|c l IH]; cbn [fold_right]; [unfold zlen; cbn [length]; lia| rewrite IH, zlen_cons; lia]. Qed.

Fixpoint pvol (l : list achunk) : Z :=
  match l with [] => 0 | CPrim c _ :: l' => size_of_class c + pvol l' | CSec _ _ _ :: l' => pvol l' end.

Definition cls_ok1 (ch : achunk) : Prop := match ch with CPrim c _ => 1 <= c <= 31 | CSec _ _ _ => True end.

Lemma csum_cntP : forall l, Forall cls_ok1 l ->
  fold_right (fun c acc => size_of_class c * cntP c l + acc) 0 CLASSES = pvol l.
Proof.
  induction l as [|ch l IH]; intros HF.
  - cbn [pvol]. rewrite (fold_ext (fun c => size_of_class c * cntP c []) (fun _ => 0)) by (intros; rewrite cntP_nil; lia). rewrite fold_const. lia.
  - apply Forall_cons_iff in HF as [H1 HF]. specialize (IH HF).
    rewrite (fold_ext (fun c => size_of_class c * cntP c (ch :: l))
                      (fun c => (if is_prim_of c ch then size_of_class c else 0) + size_of_class c * cntP c l)).
    2:{ intros c _. rewrite cntP_cons. destruct (is_prim_of c ch); lia. }
    rewrite (fold_add (fun c => if is_prim_of c ch then size_of_class c else 0) (fun c => size_of_class c * cntP c l)), IH.
    destruct ch as [c0 n|mb ms n]; cbn [is_prim_of pvol cls_ok1] in *.
    + rewrite (pick_CLASSES size_of_class c0 H1). reflexivity.
    + rewrite (fold_const 0). lia.
Qed.

Lemma vol_chunks : forall ATOP l, Forall (chunk_wf ATOP) l ->
  Forall cls_ok1 l /\ pvol l + zsum2 (secs l) <= 2 * zsumc l + 128 * zlen l.
Proof.
  intros ATOP. induction l as [|ch l IH]; intros HF.
  - split; [constructor|]. unfold zlen. cbn. lia.
  - apply Forall_cons_iff in HF as [H1 HF]. destruct (IH HF) as [IH1 IH2]. rewrite zlen_cons, secs_cons.
    destruct ch as [c n|mb ms n]; cbn [chunk_wf] in H1; cbn [pvol zsumc chunk_size sec_of app].
    + destruct H1 as [Hn ->]. destruct (class_size_bound n Hn) as (Hp & Hsz & _).
      pose proof (primary_class_facts n ltac:(lia) Hp) as F. cbv zeta in F. destruct F as (F1 & _).
      split; [constructor; [cbn [cls_ok1]; lia| exact IH1]|]. lia.
    + destruct H1 as (Hn & -> & _). pose proof (sec_map_size_bounds n ltac:(lia)) as SB.
      split; [constructor; [exact I| exact IH1]|]. cbn [zsum2 snd]. lia.
Qed.

Lemma zsum2_secs_nonneg : forall ATOP l, Forall (chunk_wf ATOP) l -> 0 <= zsum2 (secs l).
Proof.
  intros ATOP. induction l as [|ch l IH]; intros HF; [cbn; lia|]. apply Forall_cons_iff in HF as [H1 HF]. specialize (IH HF). rewrite secs_cons.
  destruct ch as [c n|mb ms n]; cbn [sec_of app]; [exact IH|]. cbn [chunk_wf] in H1. destruct H1 as (Hn & -> & _).
  pose proof (sec_map_size_bounds n ltac:(lia)). cbn [zsum2 snd]. lia.
Qed.

Definition CLS_SLACK : Z := UNUSED_MAX + 2 * K_USER_MAP + K_FREEARR_MAP.

Lemma cls_vol : forall pc pb st c, cls_inv pc pb st c ->
  cls_mapped_bytes' (get_cls st c) <= size_of_class c * cntP c (all_chunks pc pb st) + size_of_class c * nbatch c (qbatches pb st) + CLS_SLACK.
Proof.
  intros pc pb st c H. unfold cls_inv in H. cbv zeta in H. destruct H as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11 & C12).
  unfold cls_mapped_bytes', CLS_SLACK.
  replace (size_of_class c * (cntP c (all_chunks pc pb st) + nbatch c (qbatches pb st) + c_count (get_cls st c) + c_num_freed (get_cls st c)))
    with (size_of_class c * cntP c (all_chunks pc pb st) + size_of_class c * nbatch c (qbatches pb st)
          + size_of_class c * (c_count (get_cls st c) + c_num_freed (get_cls st c))) in C10 by ring.
  lia.
Qed.

Lemma nbatch_sum : forall bs, fold_right (fun c acc => size_of_class c * nbatch c bs + acc) 0 CLASSES = Q_BATCH_BYTES * zlen bs.
Proof.
  intros bs. rewrite (fold_ext (fun c => size_of_class c * nbatch c bs) (fun c => if K_BATCH_CLASS =? c then size_of_class c * zlen bs else 0)).
  2:{ intros c _. unfold nbatch. rewrite (Z.eqb_sym c K_BATCH_CLASS). destruct (K_BATCH_CLASS =? c); lia. }
  rewrite (pick_CLASSES (fun c => size_of_class c * zlen bs) K_BATCH_CLASS ltac:(unfold K_BATCH_CLASS; lia)). reflexivity.
Qed.

Definition VOL_CONST : Z := 31 * CLS_SLACK + 8 * K_CHUNKS_BLOCK.

Theorem VOL : forall ATOP pc pb st, AINV ATOP pc pb st ->
  commit_bytes st + zsum2 (CH pc pb st)
  <= 2 * zsumc (all_chunks pc pb st) + 128 * zlen (all_chunks pc pb st) + Q_BATCH_BYTES * zlen (qbatches pb st) + VOL_CONST.
Proof.
  intros ATOP pc pb st H. pose proof H as (HC & HW & _ & _ & _ & _ & Hres & _).
  destruct (vol_chunks ATOP _ HW) as [HK HV].
  unfold commit_bytes, csum, CH, VOL_CONST.
  pose proof (fold_le (fun c => cls_mapped_bytes' (get_cls st c))
                (fun c => (size_of_class c * cntP c (all_chunks pc pb st) + size_of_class c * nbatch c (qbatches pb st)) + CLS_SLACK) CLASSES) as B.
  specialize (B ltac:(intros c Hc; apply In_CLASSES in Hc; pose proof (cls_vol pc pb st c (HC c Hc)); cbv beta; lia)).
  rewrite (fold_add (fun c => size_of_class c * cntP c (all_chunks pc pb st) + size_of_class c * nbatch c (qbatches pb st)) (fun _ => CLS_SLACK)) in B.
  rewrite (fold_add (fun c => size_of_class c * cntP c (all_chunks pc pb st)) (fun c => size_of_class c * nbatch c (qbatches pb st))) in B.
  rewrite (csum_cntP _ HK), nbatch_sum, (fold_const CLS_SLACK) in B. change (zlen CLASSES) with 31 in B.
  unfold K_CHUNKS_BLOCK in *. destruct Hres as [E | E]; rewrite E; lia.
Qed.

Definition W (pc : list achunk) (pb : list abatch) (st : astate) : Z :=
  2 * zsumc (all_chunks pc pb st) + 128 * zlen (all_chunks pc pb st) + Q_BATCH_BYTES * zlen (qbatches pb st).
Definition WCAP : Z := 2^33.
Definition vroomL (pc : list achunk) (pb : list abatch) (st : astate) : Prop := W pc pb st <= WCAP.
Definition WPCAP : Z := 2^30 - 2^22.
Definition vroom (pc : list achunk) (pb : list abatch) (st : astate) : Prop := W pc pb st <= WPCAP.
Lemma vroom_L : forall pc pb st, vroom pc pb st -> vroomL pc pb st.
Proof. intros pc pb st H. unfold vroom, vroomL, WPCAP, WCAP in *. change (2 ^ 30) with 1073741824 in H. change (2 ^ 22) with 4194304 in H. change (2 ^ 33) with 8589934592. lia. Qed.

Lemma VOL_W : forall ATOP pc pb st, AINV ATOP pc pb st -> commit_bytes st + zsum2 (CH pc pb st) <= W pc pb st + VOL_CONST.
Proof. intros. unfold W. apply (VOL ATOP). assumption. Qed.

Lemma W_same : forall pc pb st st', all_chunks pc pb st' = all_chunks pc pb st -> qbatches pb st' = qbatches pb st -> W pc pb st' = W pc pb st.
Proof. intros pc pb st st' E1 E2. unfold W. rewrite E1, E2. reflexivity. Qed.
Lemma vroom_put : forall pc pb c r st, vroom pc pb st -> vroom pc pb (put_cls c r st).
Proof. intros. unfold vroom in *. rewrite (W_same pc pb st); [assumption| reflexivity| reflexivity]. Qed.
Lemma vroom_init_cache : forall pc pb st, vroom pc pb st -> vroom pc pb (init_cache st).
Proof. intros. unfold vroom in *. rewrite (W_same pc pb st); [assumption| apply all_chunks_init_cache| apply qbatches_init_cache]. Qed.
Lemma W_cons : forall ch pc pb st, W (ch :: pc) pb st = W pc pb st + 2 * chunk_size ch + 128.
Proof. intros. unfold W. change (all_chunks (ch :: pc) pb st) with (ch :: all_chunks pc pb st). cbn [zsumc]. rewrite zlen_cons. lia. Qed.

Lemma fold_ge_term : forall (f : Z -> Z) l c, (forall x, In x l -> 0 <= f x) -> In c l -> f c <= fold_right (fun x acc => f x + acc) 0 l.
Proof.
  induction l as [|x l IH]; intros c H0 Hin; [destruct Hin|]. cbn [fold_right].
  assert (G : 0 <= fold_right (fun x acc => f x + acc) 0 l).
  { clear - H0. induction l as [|y l IH]; cbn [fold_right]; [lia|]. pose proof (H0 y (or_intror (or_introl eq_refl))).
    specialize (IH ltac:(intros z Hz; apply H0; destruct Hz as [->|Hz]; [left; reflexivity| right; right; exact Hz])). lia. }
  destruct Hin as [->|Hin]; [lia|]. pose proof (H0 x (or_introl eq_refl)). specialize (IH c ltac:(intros z Hz; apply H0; right; exact Hz) Hin). lia.
Qed.

Lemma size_of_class_pos : forall c, 1 <= c <= 31 -> 0 < size_of_class c.
Proof.
  intros c Hc. assert (H : c = 1 \/ c = 2 \/ c = 3 \/ c = 4 \/ c = 5 \/ c = 6 \/ c = 7 \/ c = 8 \/ c = 9 \/ c = 10 \/ c = 11 \/ c = 12 \/ c = 13 \/ c = 14 \/ c = 15 \/ c = 16
    \/ c = 17 \/ c = 18 \/ c = 19 \/ c = 20 \/ c = 21 \/ c = 22 \/ c = 23 \/ c = 24 \/ c = 25 \/ c = 26 \/ c = 27 \/ c = 28 \/ c = 29 \/ c = 30 \/ c = 31) by lia.
  repeat (destruct H as [->|H]; [reflexivity|]). subst c. reflexivity.
Qed.

Lemma cls_user_W : forall ATOP pc pb st c, AINV ATOP pc pb st -> 1 <= c <= 31 ->
  c_mapped_user (get_cls st c) <= W pc pb st + CLS_SLACK.
Proof.
  intros ATOP pc pb st c H Hc. pose proof H as (HC & HW & _). destruct (vol_chunks ATOP _ HW) as [HK HV].
  pose proof (cls_vol pc pb st c (HC c Hc)) as CV. unfold cls_mapped_bytes' in CV.
  destruct (HC c Hc) as (_ & _ & _ & _ & _ & F6 & _).
  pose proof (size_of_class_pos c Hc) as SP.
  assert (T1 : size_of_class c * cntP c (all_chunks pc pb st) <= pvol (all_chunks pc pb st)).
  { rewrite <- (csum_cntP _ HK). apply (fold_ge_term (fun x => size_of_class x * cntP x (all_chunks pc pb st))); [| apply In_CLASSES; exact Hc].
    intros x Hx. apply In_CLASSES in Hx. pose proof (size_of_class_pos x Hx). pose proof (cntP_nonneg x (all_chunks pc pb st)). apply Z.mul_nonneg_nonneg; lia. }
  assert (T2 : size_of_class c * nbatch c (qbatches pb st) <= Q_BATCH_BYTES * zlen (qbatches pb st)).
  { rewrite <- (nbatch_sum (qbatches pb st)). apply (fold_ge_term (fun x => size_of_class x * nbatch x (qbatches pb st))); [| apply In_CLASSES; exact Hc].
    intros x Hx. apply In_CLASSES in Hx. pose proof (size_of_class_pos x Hx). unfold nbatch. destruct (x =? K_BATCH_CLASS); [pose proof (zlen_nonneg (qbatches pb st))|]; nia. }
  pose proof (zsum2_secs_nonneg ATOP _ HW) as S0.
  unfold W. lia.
Qed.

Lemma VOL_CONST_val : VOL_CONST = 48889856. Proof. reflexivity. Qed.
End AsanVol.
