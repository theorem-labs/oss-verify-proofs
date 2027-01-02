(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5D.ZmapsA —                   (                     MRS's Z0, option (a)).  NEW.
    [zmaps h] is the VM maps record [h] with its zero-size map entries dropped.  The top's model state
    [JInstS.clear_mat] is built on it, so the model starts with [entries_nonzero] maps (lps State's predicate, which
    comes with its closure lemmas under maps_subtract), and MRS's Z0 holds at the top.
    Every fact the top reads of the model's maps survives the filter:
    - [zfilter_nonzero]: the filtered list is entries_nonzero;
    - [zfilter_incl] / [zfilter_in]: it is a sublist, and every POSITIVE entry stays;
    - [zfilter_ForallOrdPairs], [zfilter_length], [zfilter_length_app]: pairwise facts and the entry count;
    - [zfilter_live_msa]: the live bytes after any two rounds of cuts are the same (a zero-size entry stays zero-size
      under every cut, so it carries no live byte).  That is the eager total (AsanAcct.eager_used). *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State.
Import ListNotations.
Local Open Scope Z_scope.

Definition zpos (e : word * word) : bool := Z.ltb 0 (bv_unsigned (snd e)).

Definition zmaps (h : VmMaps) : VmMaps :=
  mkVmMapsFull (vm_reserved h) (List.filter zpos (vm_maps h)) (vm_noaccess h) (vm_start_brk h) (vm_brk h)
               (vm_limit h) (vm_mmap_base h) (vm_init_sp h).

Lemma zfilter_nonzero : forall l, entries_nonzero (List.filter zpos l).
Proof.
  intros l a n H. apply filter_In in H as [_ H]. unfold zpos in H. cbn [snd] in H. now apply Z.ltb_lt in H.
Qed.

Lemma zfilter_incl : forall l, incl (List.filter zpos l) l.
Proof. intros l e H. apply filter_In in H. exact (proj1 H). Qed.

Lemma zfilter_in : forall l e, In e l -> 0 < bv_unsigned (snd e) -> In e (List.filter zpos l).
Proof. intros l e H Hp. apply filter_In. split; [exact H|]. unfold zpos. now apply Z.ltb_lt. Qed.

Lemma zfilter_ForallOrdPairs : forall (R : word * word -> word * word -> Prop) l,
  ForallOrdPairs R l -> ForallOrdPairs R (List.filter zpos l).
Proof.
  intros R l H. induction H as [|a l HF _ IH]; cbn [List.filter]; [constructor|].
  destruct (zpos a); [|exact IH]. constructor; [|exact IH].
  apply Forall_forall. intros x Hx. apply filter_In in Hx. exact (proj1 (Forall_forall _ _) HF x (proj1 Hx)).
Qed.

Lemma zfilter_length : forall l, (length (List.filter zpos l) <= length l)%nat.
Proof. induction l as [|e r IH]; cbn [List.filter length]; [lia|]. destruct (zpos e); cbn [length]; lia. Qed.

Lemma zfilter_length_app : forall r l, (length (r ++ List.filter zpos l) <= length (r ++ l))%nat.
Proof. induction r as [|e r IH]; intros l; cbn [app length]; [apply zfilter_length| specialize (IH l); lia]. Qed.

(** ** the live bytes: a zero-size entry stays zero-size under any cut *)
Definition zero_all (l : list (word * word)) : Prop := Forall (fun e => bv_unsigned (snd e) = 0) l.

Lemma zall_iv : forall a sz lo hi, bv_unsigned sz = 0 -> zero_all (iv_subtract a sz lo hi).
Proof.
  intros a sz lo hi H. unfold iv_subtract. rewrite H.
  destruct (bv_unsigned a <? lo) eqn:E1; destruct (hi <? bv_unsigned a + 0) eqn:E2; cbn [app]; unfold zero_all;
    repeat constructor; cbn [snd]; try (apply Z.ltb_lt in E1); try (apply Z.ltb_lt in E2).
  all: first [ rewrite (Z.min_l 0 (lo - bv_unsigned a)) by lia; reflexivity
             | rewrite (Z.max_l (bv_unsigned a) hi) by lia; rewrite Z.add_0_r, Z.sub_diag; reflexivity ].
Qed.

Lemma zall_ms : forall l lo hi, zero_all l -> zero_all (maps_subtract l lo hi).
Proof.
  induction l as [|[a s] r IH]; intros lo hi H; cbn [maps_subtract]; [constructor|].
  inversion H as [|x y Hs Hr]; subst. unfold zero_all. apply Forall_app. split.
  - exact (zall_iv a s lo hi Hs).
  - exact (IH lo hi Hr).
Qed.

Lemma zall_msa : forall cuts l, zero_all l -> zero_all (maps_subtract_all l cuts).
Proof. induction cuts as [|[a n] rest IH]; intros l H; cbn [maps_subtract_all]; [exact H|]. apply IH. now apply zall_ms. Qed.

Lemma zall_live : forall l, zero_all l -> live_bytes l = 0.
Proof.
  induction l as [|[a s] r IH]; intros H; cbn [live_bytes]; [reflexivity|].
  inversion H as [|x y Hs Hr]; subst. rewrite (IH Hr). cbn [snd] in Hs. lia.
Qed.

Lemma zms_app : forall l1 l2 lo hi, maps_subtract (l1 ++ l2) lo hi = maps_subtract l1 lo hi ++ maps_subtract l2 lo hi.
Proof. induction l1 as [|[a s] r IH]; intros l2 lo hi; cbn [app maps_subtract]; [reflexivity|]. rewrite IH, app_assoc. reflexivity. Qed.

Lemma zmsa_app : forall cuts l1 l2,
  maps_subtract_all (l1 ++ l2) cuts = maps_subtract_all l1 cuts ++ maps_subtract_all l2 cuts.
Proof. induction cuts as [|[a n] rest IH]; intros l1 l2; cbn [maps_subtract_all]; [reflexivity|]. rewrite zms_app. apply IH. Qed.

Lemma zmsa_cons : forall cuts e l, maps_subtract_all (e :: l) cuts = maps_subtract_all [e] cuts ++ maps_subtract_all l cuts.
Proof. intros cuts e l. exact (zmsa_app cuts [e] l). Qed.

Lemma zlive_app : forall l1 l2, live_bytes (l1 ++ l2) = live_bytes l1 + live_bytes l2.
Proof. induction l1 as [|[a s] r IH]; intros l2; cbn [app live_bytes]; [lia|]. rewrite IH. lia. Qed.

Lemma zfilter_live_msa : forall c1 c2 l,
  live_bytes (maps_subtract_all (maps_subtract_all (List.filter zpos l) c1) c2)
  = live_bytes (maps_subtract_all (maps_subtract_all l c1) c2).
Proof.
  intros c1 c2 l. induction l as [|e r IH]; [reflexivity|].
  cbn [List.filter]. rewrite (zmsa_cons c1 e r), (zmsa_app c2 (maps_subtract_all [e] c1)), zlive_app.
  destruct (zpos e) eqn:E.
  - rewrite (zmsa_cons c1 e (List.filter zpos r)), (zmsa_app c2 (maps_subtract_all [e] c1)), zlive_app, IH.
    reflexivity.
  - rewrite IH, (zall_live (maps_subtract_all (maps_subtract_all [e] c1) c2)); [lia|].
    apply zall_msa, zall_msa. constructor; [|constructor].
    unfold zpos in E. apply Z.ltb_ge in E. pose proof (bv_unsigned_in_range 64 (snd e)) as R. lia.
Qed.

(** the record facts, by conversion *)
Lemma zmaps_maps : forall h, vm_maps (zmaps h) = List.filter zpos (vm_maps h).
Proof. reflexivity. Qed.

Lemma zmaps_nonzero : forall h, entries_nonzero (vm_maps (zmaps h)).
Proof. intros h. exact (zfilter_nonzero (vm_maps h)). Qed.
