(* SPDX-License-Identifier: MIT *)
(* Kit for the piecewise stage-2 start-up certificate: exact splits, over windows, of the three costly steps of a
   check run, so that each window is computed in its own sentence.
   - windows (StartupHSMach.HSM.win l i m L, part i of m of a list of length L) cover the list: win_all;
   - a block close (StartupHSMach.HSM.close_parts): mk_stxs over windows of the log, oldest window first (stx_win),
     and entriesG over windows at the same positions of the knowledge and info lists (eG_win);
   - a hand-off leaf: entails = its cheap conjuncts && the knowledge part, and the knowledge part over windows
     (leaf_ok). No table and no state is computed here. *)
From Stdlib Require Import ZArith NArith List Bool Lia Btauto.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require AxSymExec3B.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlanCore AsanPlan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require StartupHSMach.
Import ListNotations. Import AX2. Import APC. Import AP.
Local Open Scope nat_scope.

Module N2K.

(* ---- windows ---- *)

Lemma win_cover {A : Type} (c k : nat) : forall (l : list A) s, length l <= (s + k) * c ->
  skipn (s * c) l = concat (map (fun i => firstn c (skipn (i * c) l)) (seq s k)).
Proof.
  induction k as [|k IH]; intros l s H.
  - rewrite Nat.add_0_r in H. simpl. apply skipn_all2. exact H.
  - cbn [seq map concat].
    rewrite <- (IH l (S s)) by (rewrite Nat.add_succ_l, <- Nat.add_succ_r; exact H).
    replace (S s * c) with (c + s * c) by (rewrite Nat.mul_succ_l; apply Nat.add_comm).
    rewrite <- skipn_skipn. symmetry. apply firstn_skipn.
Qed.

Lemma cover_bound : forall L m, Nat.eqb m 0 = false -> L <= (0 + m) * Nat.div (L + m - 1) m.
Proof.
  intros L m Hm. apply Nat.eqb_neq in Hm. rewrite Nat.add_0_l.
  pose proof (Nat.div_mod (L + m - 1) m Hm) as E.
  pose proof (Nat.mod_upper_bound (L + m - 1) m Hm) as B. lia.
Qed.

Lemma win_all {A : Type} (l : list A) (m : nat) : Nat.eqb m 0 = false ->
  l = concat (map (fun i => StartupHSMach.HSM.win l i m (length l)) (seq 0 m)).
Proof.
  intros Hm. unfold StartupHSMach.HSM.win. cbv zeta.
  change l with (skipn (0 * Nat.div (length l + m - 1) m) l) at 1.
  apply win_cover. apply cover_bound. exact Hm.
Qed.

Lemma forallb_concat {A : Type} (f : A -> bool) : forall ls, forallb f (concat ls) = forallb (forallb f) ls.
Proof. induction ls as [|l ls IH]; [reflexivity|]. simpl. rewrite forallb_app, IH. reflexivity. Qed.

Lemma forallb_map_c {A B : Type} (g : B -> bool) (h : A -> B) : forall l,
  forallb g (map h l) = forallb (fun x => g (h x)) l.
Proof. induction l as [|a l IH]; [reflexivity|]. simpl. rewrite IH. reflexivity. Qed.

(* ---- entriesG over windows ---- *)

Lemma eG_nil_r : forall bc s gl kn, AxSymExec3B.AX2B.entriesG bc s gl kn [] = [].
Proof. intros bc s gl kn. destruct kn; reflexivity. Qed.

Lemma eG_split : forall bc s gl n kn infos,
  AxSymExec3B.AX2B.entriesG bc s gl kn infos =
  AxSymExec3B.AX2B.entriesG bc s gl (firstn n kn) (firstn n infos)
    ++ AxSymExec3B.AX2B.entriesG bc s gl (skipn n kn) (skipn n infos).
Proof.
  intros bc s gl n. induction n as [|n IH]; intros kn infos.
  - reflexivity.
  - destruct kn as [|K kn]; [reflexivity|].
    destruct infos as [|oi infos].
    + simpl. rewrite eG_nil_r. reflexivity.
    + simpl. rewrite (IH kn infos), app_assoc. reflexivity.
Qed.

Lemma eG_cover : forall bc s gl c k st kn infos, length kn <= (st + k) * c ->
  AxSymExec3B.AX2B.entriesG bc s gl (skipn (st * c) kn) (skipn (st * c) infos) =
  concat (map (fun i => AxSymExec3B.AX2B.entriesG bc s gl (firstn c (skipn (i * c) kn)) (firstn c (skipn (i * c) infos)))
            (seq st k)).
Proof.
  intros bc s gl c k. induction k as [|k IH]; intros st kn infos H.
  - rewrite Nat.add_0_r in H. rewrite (skipn_all2 _ H). reflexivity.
  - cbn [seq map concat].
    rewrite <- (IH (S st) kn infos) by (rewrite Nat.add_succ_l, <- Nat.add_succ_r; exact H).
    replace (S st * c) with (c + st * c) by (rewrite Nat.mul_succ_l; apply Nat.add_comm).
    rewrite <- !skipn_skipn. apply eG_split.
Qed.

Lemma eG_win : forall bc s gl kn infos m, Nat.eqb m 0 = false ->
  AxSymExec3B.AX2B.entriesG bc s gl kn infos =
  concat (map (fun i => AxSymExec3B.AX2B.entriesG bc s gl (StartupHSMach.HSM.win kn i m (length kn))
                          (StartupHSMach.HSM.win infos i m (length kn))) (seq 0 m)).
Proof.
  intros bc s gl kn infos m Hm. unfold StartupHSMach.HSM.win. cbv zeta.
  change (AxSymExec3B.AX2B.entriesG bc s gl kn infos) with
    (AxSymExec3B.AX2B.entriesG bc s gl (skipn (0 * Nat.div (length kn + m - 1) m) kn)
       (skipn (0 * Nat.div (length kn + m - 1) m) infos)).
  apply eG_cover. apply cover_bound. exact Hm.
Qed.

(* ---- mk_stxs over windows of the log ---- *)

Definition sxs (bc : AxSymExec3B.AX2B.bctx) (w : list sentry)
  (p : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab) : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab :=
  let q := AxSymExec3B.AX2B.mk_stxs bc w (snd p) in (fst p ++ fst q, snd q).

Fixpoint sxc (bc : AxSymExec3B.AX2B.bctx) (ws : list (list sentry)) (t : AxSymExec3B.AX2B.ntab)
  : list AxSymExec3B.AX2B.stx * AxSymExec3B.AX2B.ntab :=
  match ws with [] => ([], t) | w :: ws' => sxs bc w (sxc bc ws' t) end.

Lemma stx_app : forall bc l1 l2 t,
  AxSymExec3B.AX2B.mk_stxs bc (l1 ++ l2) t = sxs bc l1 (AxSymExec3B.AX2B.mk_stxs bc l2 t).
Proof.
  intros bc l1 l2 t. induction l1 as [|e l1 IH].
  - unfold sxs. simpl. rewrite app_nil_r. destruct (AxSymExec3B.AX2B.mk_stxs bc l2 t); reflexivity.
  - destruct e as [a w v]. simpl. rewrite IH. unfold sxs. simpl.
    destruct (AxSymExec3B.AX2B.mk_stxs bc l1 (snd (AxSymExec3B.AX2B.mk_stxs bc l2 t))) as [B T1]. simpl.
    destruct (AxSymExec3B.AX2B.intern bc T1 (a_base a)) as [[bid bi] t2]. simpl.
    rewrite app_assoc. reflexivity.
Qed.

Lemma stx_concat : forall bc ws t, AxSymExec3B.AX2B.mk_stxs bc (concat ws) t = sxc bc ws t.
Proof.
  intros bc ws t. induction ws as [|w ws IH]; [reflexivity|].
  simpl. rewrite stx_app, IH. reflexivity.
Qed.

Lemma stx_win : forall bc lg m t, Nat.eqb m 0 = false ->
  AxSymExec3B.AX2B.mk_stxs bc lg t = sxc bc (map (fun i => StartupHSMach.HSM.win lg i m (length lg)) (seq 0 m)) t.
Proof.
  intros bc lg m t Hm. rewrite (win_all lg m Hm) at 1. apply stx_concat.
Qed.

(* ---- a hand-off leaf ---- *)

Lemma entails_split : forall cs ch,
  entails cs ch = (StartupHSMach.HSM.ent_pre cs (Some ch) && forallb (fun K => existsb (kentry_eqb K) (kn cs)) (kn ch))%bool.
Proof. intros cs ch. unfold entails, StartupHSMach.HSM.ent_pre. btauto. Qed.

Lemma ent_win_all : forall cs ch m, Nat.eqb m 0 = false ->
  forallb (fun K => existsb (kentry_eqb K) (kn cs)) (kn ch)
  = forallb (fun b => b) (map (fun i => StartupHSMach.HSM.ent_win cs (Some ch) i m) (seq 0 m)).
Proof.
  intros cs ch m Hm. rewrite (win_all (kn ch) m Hm) at 1.
  rewrite forallb_concat, !forallb_map_c. reflexivity.
Qed.

Lemma check_handoff : forall segs IT A nx0 LIM XN XE XB HS KC bf F cs h ch,
  HS h = Some ch -> entails cs ch = true ->
  check segs IT A nx0 LIM XN XE XB HS KC bf (S F) None cs (PHandoff h) = COk (SHole h).
Proof. intros segs IT A nx0 LIM XN XE XB HS KC bf F cs h ch H1 H2. simpl. rewrite H1, H2. reflexivity. Qed.

Lemma leaf_ok : forall segs IT A nx0 LIM XN XE XB HS KC bf F cs h ch m, Nat.eqb m 0 = false ->
  HS h = Some ch -> StartupHSMach.HSM.ent_pre cs (Some ch) = true ->
  forallb (fun b => b) (map (fun i => StartupHSMach.HSM.ent_win cs (Some ch) i m) (seq 0 m)) = true ->
  check segs IT A nx0 LIM XN XE XB HS KC bf (S F) None cs (PHandoff h) = COk (SHole h).
Proof.
  intros segs IT A nx0 LIM XN XE XB HS KC bf F cs h ch m Hm H1 H2 H3.
  apply check_handoff with ch; [exact H1|].
  rewrite entails_split, H2, (ent_win_all cs ch m Hm), H3. reflexivity.
Qed.

(* forcing a decode-tree value (any constructor) *)
Definition warm_pt {X : Type} (t : ptree X) : bool := match t with PTLeaf => true | PTNode _ _ _ => true end.

End N2K.
