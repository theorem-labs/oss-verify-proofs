(* U twin of              (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.S1Adapt —        's table invariant gives S1's table premise (            ,           )

    [TabOK_of_tables]: [tables_ok s = true] and [tables_rep s] (spec/zmodel/InflateInv, part of sinv at LEN) give
    [TabOK] for the length table and the distance table, the premises of UB.R2.S1Fast.S1_stmt.  The fixed tables come from
    S1Tab (vm_compute); the dynamic ones from tab_ok's entry checks and rep_ok's two replication clauses. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inftrees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateGarbBase.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.S1Fast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.S1Tab.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.S1Bits.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.S1Fwd.
Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma term_ok_leaf : forall ty lens maxb e, (ty = LENS /\ lens = true) \/ (ty = DISTS /\ lens = false) ->
  term_ok ty maxb e = true -> leaf_ok_e lens e /\ code_bits e <= maxb.
Proof.
  intros ty lens maxb e Hty H. pose proof (term_ok_bits _ _ _ H) as Hb.
  pose proof (code_op_range e) as Ro.
  split; [|lia]. unfold term_ok in H. apply andb_prop in H as [_ H].
  destruct Hty as [[-> ->]|[-> ->]].
  - apply orb_prop in H as [H|H]; [apply orb_prop in H as [H|H]|].
    + apply andb_prop in H as [H0 _]. apply Z.eqb_eq in H0.
      split; [left; left; exact H0 | intros _ C; lia].
    + apply andb_prop in H as [H Hv2]. apply andb_prop in H as [H Hv1]. apply andb_prop in H as [Ho1 Ho2].
      apply Z.leb_le in Ho1, Ho2, Hv1, Hv2. rewrite Z.shiftl_1_l in Hv2.
      split; [left; right; lia | intros _ _; lia].
    + apply andb_prop in H as [H64 H16]. apply negb_true_iff, Z.eqb_neq in H64. apply Z.eqb_eq in H16.
      split; [right; split; assumption|].
      intros _ C. destruct (base_bits (code_op e) ltac:(lia)) as (B16 & _). lia.
  - apply orb_prop in H as [H|H].
    + apply andb_prop in H as [H _]. apply andb_prop in H as [H _]. apply andb_prop in H as [Ho1 Ho2].
      apply Z.leb_le in Ho1, Ho2. split; [left; lia | intros C; discriminate C].
    + apply andb_prop in H as [H _]. apply andb_prop in H as [H64 H16].
      apply negb_true_iff, Z.eqb_neq in H64. apply Z.eqb_eq in H16.
      split; [right; split; assumption | intros C; discriminate C].
Qed.

Lemma TabOK_of_tab_ok : forall s p R ty lens ext,
  (ty = LENS /\ lens = true) \/ (ty = DISTS /\ lens = false) ->
  tab_ok ty (cat (is_codes s) p) R ext = true -> rep_ok (cat (is_codes s) p) R -> TabOK s p R lens.
Proof.
  intros s p R ty lens ext Hty Ht [Rr Rs].
  destruct (tab_ok_root _ _ _ _ Ht) as (HR & _ & Hent).
  assert (Ca : forall i, code_at s p i = cat (is_codes s) p i) by (intros i; apply code_at_cat).
  split; [exact HR|]. split.
  - intros j j' Hj Hj' E. rewrite !Z.add_0_l in *. rewrite !Ca in *.
    destruct (root_ok_cases ty (cat (is_codes s) p) R ext _ ltac:(lia) (Hent j Hj)) as [(NL & _)|(_ & Cb & _)].
    + apply (Rr j j' Hj Hj' NL). symmetry. exact E.
    + rewrite Cb in E. rewrite !Z.mod_small in E by lia. subst j'. reflexivity.
  - intros i Hi. rewrite !Ca.
    destruct (root_ok_cases ty (cat (is_codes s) p) R ext _ ltac:(lia) (Hent i Hi)) as [(NL & T)|(L & Cb & Op & _ & _ & Sub)].
    + left. exact (term_ok_leaf _ _ _ _ Hty T).
    + right. unfold is_linkop in L. apply andb_prop in L as [L1 L2]. apply Z.leb_le in L1, L2.
      split; [unfold is_link; lia|]. split; [exact Cb|]. split; [lia|].
      split.
      * intros j j' Hj Hj' E. rewrite !Ca in *.
        apply (Rs i Hi ltac:(unfold is_linkop; apply andb_true_iff; split; apply Z.leb_le; lia) j j' Hj Hj').
        symmetry. exact E.
      * intros j Hj. rewrite !Ca. destruct (Sub j Hj) as [_ T].
        destruct (term_ok_leaf _ _ _ _ Hty T) as [Lf Cs]. split; [exact Lf | lia].
Qed.

(** S1's two table premises from        's invariant. *)
Theorem TabOK_of_tables : forall s, tables_ok s = true -> tables_rep s ->
  TabOK s (is_lencode s) (is_lenbits s) true /\ TabOK s (is_distcode s) (is_distbits s) false.
Proof.
  intros s Hok [Rl Rd]. unfold tables_ok, tables_okf in Hok.
  destruct (is_lencode s) as [o1| |] eqn:Lc; destruct (is_distcode s) as [o2| |] eqn:Dc; try discriminate Hok.
  - repeat (apply andb_prop in Hok as [Hok ?]).
    split; [apply (TabOK_of_tab_ok s (CDyn o1) _ LENS true o2) | apply (TabOK_of_tab_ok s (CDyn o2) _ DISTS false (is_next s - o2))];
      first [left; split; reflexivity | right; split; reflexivity | assumption].
  - apply andb_prop in Hok as [Hl Hd]. apply Z.eqb_eq in Hl, Hd. rewrite Hl, Hd.
    split; [apply TabOK_lenfix | apply TabOK_distfix].
Qed.

End RtBudS.
