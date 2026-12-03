(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate StartRanges to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/AS/MainExport.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import VmMapsDisjoint.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState Mem RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require AKl AFreeK.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require StartModel.
Import ListNotations.
Local Open Scope Z_scope.

 
Lemma coverage_one : forall maps a n lo hi, In (wa a, wa n) maps -> 0 <= a -> 0 <= n -> a + n < 2 ^ 64 ->
  a <= lo -> hi <= a + n -> lo < hi -> lo < hi /\ wcov maps lo hi.
Proof.
  intros maps a n lo hi Hin A0 N0 AN L1 L2 L3. split; [exact L3|].
  intros x Hx. exists (wa a, wa n). split; [exact Hin|].
  unfold elo, ehi. cbn [fst snd]. rewrite !wa_unsigned by lia. lia.
Qed.

Definition ivs_sep (l : list (word * word)) : Prop :=
  forall i j p q, (i < j)%nat -> nth_error l i = Some p -> nth_error l j = Some q ->
    bv_unsigned (fst p) + bv_unsigned (snd p) <= bv_unsigned (fst q)
    \/ bv_unsigned (fst q) + bv_unsigned (snd q) <= bv_unsigned (fst p).

 
Lemma separated_maps_wf : forall l, ivs_sep l -> Forall (fun iv => 0 < bv_unsigned (snd iv)) l -> maps_wf l.
Proof.
  induction l as [|e l IH]; intros SEP P.
  - split; [constructor|]. intros p _. cbn. lia.
  - apply Forall_cons_iff in P as [Pe P].
    assert (Sl : ivs_sep l).
    { intros i j p q Hij Hp Hq. exact (SEP (S i) (S j) p q ltac:(lia) Hp Hq). }
    assert (D : forall q, In q l -> bv_unsigned (fst e) + bv_unsigned (snd e) <= bv_unsigned (fst q)
                                   \/ bv_unsigned (fst q) + bv_unsigned (snd q) <= bv_unsigned (fst e)).
    { intros q Hq. apply In_nth_error in Hq as (j & Hj). exact (SEP 0%nat (S j) e q ltac:(lia) eq_refl Hj). }
    destruct e as [a n]. cbn [fst snd] in Pe, D.
    apply maps_wf_cons_free; [exact (IH Sl P)| lia|].
    clear - D. induction l as [|[b k] l IHl]; [reflexivity|]. cbn [region_free].
    apply andb_true_intro. split.
    + pose proof (D (b, k) (or_introl eq_refl)) as Dq. cbn [fst snd] in Dq. unfold iv_overlap.
      apply negb_true_iff. apply andb_false_iff. destruct Dq as [Dq|Dq]; [right| left]; apply Z.ltb_ge; lia.
    + apply IHl. intros q Hq. exact (D q (or_intror Hq)).
Qed.
 
Fixpoint covers (fuel : nat) (ms : list (word * word)) (lo hi : Z) : bool :=
  match fuel with
  | O => false
  | S f => (hi <=? lo) ||
           match find (fun e => (elo e <=? lo) && (lo <? ehi e)) ms with
           | Some e => covers f ms (ehi e) hi
           | None => false
           end
  end.

Lemma covers_ok : forall fuel ms lo hi, covers fuel ms lo hi = true -> wcov ms lo hi.
Proof.
  induction fuel as [|f IH]; intros ms lo hi H; [discriminate|].
  cbn [covers] in H. apply orb_true_iff in H as [H|H].
  - apply Z.leb_le in H. intros x Hx. exfalso. lia.
  - destruct (find _ ms) as [e|] eqn:F; [|discriminate].
    apply find_some in F as (Hin & He). apply andb_true_iff in He as [H1 H2].
    apply Z.leb_le in H1. apply Z.ltb_lt in H2.
    intros x Hx. destruct (Z_lt_le_dec x (ehi e)) as [Lt|Ge].
    + exists e. split; [exact Hin| lia].
    + exact (IH ms (ehi e) hi H x ltac:(lia)).
Qed.

Lemma coverage_incl : forall ms ms' lo hi, incl ms ms' -> wcov ms lo hi -> wcov ms' lo hi.
Proof.
  intros ms ms' lo hi I W x Hx. destruct (W x Hx) as (e & He & R). exists e. split; [exact (I e He)| exact R].
Qed.

Definition page_rows (last : nat) : list (nat * Z) :=
  [(208%nat,137439023104); (226%nat,K_PTRARR_RESERVE); (227%nat,4096); (228%nat,65536);
   (453%nat,1048576); (454%nat,8388608); (377%nat,11571200); (310%nat,4096);
   (78%nat,65536); (207%nat,3727360); (245%nat,4096); (471%nat,4096); (last,4096)].

Definition page_range (V : nat -> Z) (row : nat * Z) :=
  (4096 * V (fst row), 4096 * V (fst row) + snd row).

Definition resv (V : nat -> Z) (lo hi : Z) (last : nat) :=
  (lo,hi) :: (0x7fff7000, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.KHIGH)
          :: map (page_range V) (page_rows last).
Definition space_beg (V : nat -> Z) := 4096 * (V 208%nat - V 209%nat) + 65536.
Definition ptr_array (V : nat -> Z) := 4096 * V 226%nat.

Inductive ledger_base := Literal (addr : Z) | Page (idx : nat).
Definition resolve V (r : ledger_base * Z) :=
  (wa (match fst r with Literal a => a | Page k => 4096 * V k end), wa (snd r)).
Definition literals (rows : list (ledger_base * Z)) :=
  flat_map (fun r => match fst r with Literal a => [(wa a, wa (snd r))] | _ => [] end) rows.
Lemma literals_in V rows : incl (literals rows) (map (resolve V) rows).
Proof.
  intros iv H. apply in_flat_map in H as [[b n] [I E]].
  destruct b; cbn in E; [|contradiction]. destruct E as [<-|[]].
  apply in_map_iff. exists (Literal addr,n). auto.
Qed.

Definition page_match (need : nat * Z) (r : ledger_base * Z) :=
  match fst r with
  | Page k => Nat.eqb k (fst need) && (0 <? snd need) && (snd need <=? snd r) && (snd r <=? 2^42)
  | Literal _ => false
  end.

Lemma page_coverage V maps rows table :
  incl (map (resolve V) rows) maps ->
  forallb (fun need => existsb (page_match need) rows) table = true ->
  (forall k n, In (k,n) table -> 0 <= V k <= 2^48) ->
  forall lo hi, In (lo,hi) (map (page_range V) table) -> lo < hi /\ wcov maps lo hi.
Proof.
  intros HM HC HB lo hi Hin.
  apply in_map_iff in Hin as [[k n] [E I]]. injection E as <- <-.
  rewrite forallb_forall in HC. specialize (HC _ I). apply existsb_exists in HC as [[b len] [J B]].
  destruct b as [|j]; [discriminate|]. cbn [page_match fst snd] in B.
  repeat rewrite andb_true_iff in B. destruct B as [[[K Pos] Ln] B].
  apply Nat.eqb_eq in K. subst j. apply Z.ltb_lt in Pos. apply Z.leb_le in Ln, B.
  pose proof (HB _ _ I) as BK. unfold page_range. cbn [fst snd].
  apply (coverage_one _ (4096 * V k) len); try lia.
  apply HM, in_map_iff. exists (Page k,len). auto.
Qed.

Lemma allocator_maps {rc : runConstT} V lo hi last mo rows img sp :
  ATOP = bv_unsigned sp - stack_max_size ->
  8388608 <= bv_unsigned sp ->
  vm_init_sp (m_vmmaps mo) = sp ->
  incl img (vm_reserved (m_vmmaps mo)) ->
  incl (map (resolve V) rows) (vm_maps (m_vmmaps mo)) ->
  lo < hi -> covers 8 img lo hi = true ->
  covers 8 (literals rows) 0x7fff7000 Shadow.KHIGH = true ->
  forallb (fun need => existsb (page_match need) rows) (page_rows last) = true ->
  (forall k n, In (k,n) (page_rows last) -> 0 <= V k <= 2^48) ->
  ivs_sep (vm_maps (m_vmmaps mo)) ->
  Forall (fun iv => 0 < bv_unsigned (snd iv)) (vm_maps (m_vmmaps mo)) ->
  AFreeK.AKLw (resv V lo hi last) (StartModel.demat mo).
Proof.
  intros Htop Hsp Hinit Himg Hrows LH HimgC Hshadow Hpage Hvar Hsep Hsz.
  unfold AFreeK.AKLw, AKl.AKLc. change (m_vmmaps (StartModel.demat mo)) with (m_vmmaps mo).
  split; [split|apply separated_maps_wf; assumption].
  - unfold alloc_top. rewrite Hinit, Htop. unfold stack_max_size. lia.
  - intros b e [E|[E|I]].
    + injection E as <- <-. split; [exact LH|].
      apply (coverage_incl img); [intros x H; apply in_or_app; left; now apply Himg|now apply (covers_ok 8)].
    + injection E as <- <-. split; [vm_compute; reflexivity|].
      apply (coverage_incl (literals rows)); [|now apply (covers_ok 8)].
      intros x H. apply in_or_app. right. apply Hrows. now apply (literals_in V).
    + eapply (page_coverage V _ rows); [|exact Hpage|exact Hvar|exact I].
      intros x H. apply in_or_app. right. now apply Hrows.
Qed.

Lemma variable_bounds V (lookup : nat -> Z * Z) table :
  (forall k, fst (lookup k) <= V k <= snd (lookup k)) ->
  forallb (fun row => (0 <=? fst (lookup (fst row))) && (snd (lookup (fst row)) <=? 2^48)) table = true ->
  forall k (n : Z), In (k,n) table -> 0 <= V k <= 2^48.
Proof.
  intros H B k n I. rewrite forallb_forall in B. specialize (B _ I). specialize (H k).
  apply andb_true_iff in B as [L U]. cbn [fst] in L, U. apply Z.leb_le in L, U. lia.
Qed.
