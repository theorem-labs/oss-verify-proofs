(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Exec Step Frame RunConst.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Fixpoint outsideb27 (W : list ivl) (x : Z) : bool :=
  match W with
  | [] => true
  | (lo, hi) :: W' => negb ((lo <=? x) && (x <? hi)) && outsideb27 W' x
  end.

Lemma outsideb27_spec : forall W x, outsideb27 W x = true <-> outside W x.
Proof.
  induction W as [|[lo hi] W IH]; intros x; cbn [outsideb27 outside]; [tauto|].
  rewrite Bool.andb_true_iff, Bool.negb_true_iff, Bool.andb_false_iff, Z.leb_gt, Z.ltb_ge, IH.
  split; intros [H1 H2]; split; try exact H2; lia.
Qed.

Lemma outside_app27 : forall W1 W2 x, outside (W1 ++ W2) x <-> outside W1 x /\ outside W2 x.
Proof.
  induction W1 as [|[lo hi] W1 IH]; intros W2 x; cbn [app outside]; [tauto|].
  rewrite IH. tauto.
Qed.

Lemma wview_agree27 : forall segs (m m' : word -> option byte) a, m' a = m a -> wview segs m' a = wview segs m a.
Proof. intros segs m m' a E. unfold wview. rewrite E. reflexivity. Qed.

 
Definition msplit27 (W1 : list ivl) (m m' : word -> option byte) : word -> option byte :=
  fun a => if outsideb27 W1 (bv_unsigned a) then m a else m' a.

Lemma msplit27_eq : forall W1 m m' a,
  msplit27 W1 m m' a = if outsideb27 W1 (bv_unsigned a) then m a else m' a.
Proof. reflexivity. Qed.

Lemma munch_split27 : forall segs W1 W2 (m m' : word -> option byte),
  munch (W1 ++ W2) m m' -> wmono segs m m' -> mem_inv segs m -> mem_inv segs m' ->
  munch W1 m (msplit27 W1 m m') /\ munch W2 (msplit27 W1 m m') m'
  /\ wmono segs m (msplit27 W1 m m') /\ wmono segs (msplit27 W1 m m') m' /\ mem_inv segs (msplit27 W1 m m').
Proof.
  intros segs W1 W2 m m' MU WM MI MI'.
  split; [| split; [| split; [| split]]].
  - intros x Hx. rewrite msplit27_eq. apply outsideb27_spec in Hx. rewrite Hx. reflexivity.
  - intros x Hx. rewrite msplit27_eq. destruct (outsideb27 W1 (bv_unsigned x)) eqn:E; [|reflexivity].
    apply outsideb27_spec in E. apply MU. apply outside_app27. split; assumption.
  - intros x Hx. destruct (outsideb27 W1 (bv_unsigned x)) eqn:E.
    + rewrite (wview_agree27 segs m (msplit27 W1 m m') x); [exact Hx| rewrite msplit27_eq, E; reflexivity].
    + rewrite (wview_agree27 segs m' (msplit27 W1 m m') x); [exact (WM x Hx)| rewrite msplit27_eq, E; reflexivity].
  - intros x Hx. destruct (outsideb27 W1 (bv_unsigned x)) eqn:E.
    + rewrite (wview_agree27 segs m (msplit27 W1 m m') x) in Hx by (rewrite msplit27_eq, E; reflexivity). exact (WM x Hx).
    + rewrite (wview_agree27 segs m' (msplit27 W1 m m') x) in Hx by (rewrite msplit27_eq, E; reflexivity). exact Hx.
  - intros a b H. rewrite msplit27_eq in H. destruct (outsideb27 W1 (bv_unsigned a)).
    + exact (MI a b H).
    + exact (MI' a b H).
Qed.
