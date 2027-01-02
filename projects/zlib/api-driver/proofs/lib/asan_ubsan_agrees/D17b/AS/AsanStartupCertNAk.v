(* SPDX-License-Identifier: MIT *)
(* Kit for the piecewise start-up certificates of stages A, B and D: exact splits of two more check steps.
   - a PDropRange node: node_droprange's knowledge pass (a flat_map over the knowledge list) over windows of that list,
     in StartupHSMach's dr_sp / dr_part / dr_fin form (drop_ok), and check's step through the node (check_drop);
   - a PBrk2 node: check's two branches from node_brk2's two states, joined when their shapes agree (brk2_ok).
   No table and no state is computed here. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlanCore AsanPlan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require StartupHSMach AsanStartupCertN2k.
Import ListNotations. Import AX2. Import APC. Import AP.
Local Open Scope nat_scope.

Module NAK.

Lemma flat_map_concat {A B : Type} (g : A -> list B) : forall ls,
  flat_map g (concat ls) = concat (map (flat_map g) ls).
Proof. induction ls as [|l ls IH]; [reflexivity|]. simpl. rewrite flat_map_app, IH. reflexivity. Qed.

Lemma flat_map_win {A B : Type} (g : A -> list B) (l : list A) (m : nat) : Nat.eqb m 0 = false ->
  flat_map g l = concat (map (fun i => flat_map g (StartupHSMach.HSM.win l i m (length l))) (seq 0 m)).
Proof.
  intros Hm. rewrite (AsanStartupCertN2k.N2K.win_all l m Hm) at 1.
  rewrite flat_map_concat, map_map. reflexivity.
Qed.

Lemma drop_ok : forall cs q b n k m, q = PDropRange b n k -> Nat.eqb m 0 = false ->
  node_droprange cs b n =
  StartupHSMach.HSM.dr_fin cs
    (map (fun i => StartupHSMach.HSM.dr_part cs q (StartupHSMach.HSM.dr_sp cs q) i m) (seq 0 m)).
Proof.
  intros cs q b n k m Hq Hm. subst q.
  unfold node_droprange, StartupHSMach.HSM.dr_fin, StartupHSMach.HSM.dr_part, StartupHSMach.HSM.dr_sp, kn_havoc.
  cbn [StartupHSMach.HSM.dr_b StartupHSMach.HSM.dr_n].
  destruct (split_lit b) as [bb bk]. cbn [fst snd].
  f_equal. apply flat_map_win. exact Hm.
Qed.

Lemma check_drop : forall segs IT A nx0 LIM XN XE XB HS KC bf F cs b n k,
  check segs IT A nx0 LIM XN XE XB HS KC bf (S F) None cs (PDropRange b n k) =
  check segs IT A nx0 LIM XN XE XB HS KC bf F None (node_droprange cs b n) k.
Proof. intros. reflexivity. Qed.

(* the two continuations of a PBrk2 node *)
Definition b2_k1 (q : plan) : plan := match q with PBrk2 ka _ => ka | _ => PNext end.
Definition b2_k2 (q : plan) : plan := match q with PBrk2 _ kb => kb | _ => PNext end.

Lemma brk2_ok : forall segs IT A nx0 LIM XN XE XB HS KC bf F cs ka kb a b sa sb,
  is_ecall_at segs cs = true -> node_brk2 A LIM cs = Some (a, b) ->
  check segs IT A nx0 LIM XN XE XB HS KC bf F None a ka = COk sa ->
  check segs IT A nx0 LIM XN XE XB HS KC bf F None b kb = COk sb ->
  shape_eqb sa sb = true ->
  check segs IT A nx0 LIM XN XE XB HS KC bf (S F) None cs (PBrk2 ka kb) = COk sa.
Proof.
  intros segs IT A nx0 LIM XN XE XB HS KC bf F cs ka kb a b sa sb H1 H2 H3 H4 H5.
  simpl. rewrite H1, H2, H3, H4, H5. reflexivity.
Qed.

(* the parts of a PCase2 node *)
Definition c2_e (q : plan) : expr := match q with PCase2 e _ _ _ => e | _ => ELit 0 end.
Definition c2_mid (q : plan) : Z := match q with PCase2 _ m _ _ => m | _ => 0%Z end.
Definition c2_k1 (q : plan) : plan := match q with PCase2 _ _ k1 _ => k1 | _ => PNext end.
Definition c2_k2 (q : plan) : plan := match q with PCase2 _ _ _ k2 => k2 | _ => PNext end.

(* a PCase2 node, as check opens it: both sides (in range, neither narrowed state contradictory), and out of range *)
Lemma case2_both : forall segs IT A nx0 LIM XN XE XB HS KC bf F cs e mid k1 k2 lo hi s1 s2,
  erange (kn cs) e = Some (lo, hi) ->
  (Z.leb lo mid && Z.ltb mid hi)%bool = true ->
  kn_contra (kn (set_kn cs (KRange e lo mid :: kn cs))) = false ->
  kn_contra (kn (set_kn cs (KRange e (mid + 1) hi :: kn cs))) = false ->
  check segs IT A nx0 LIM XN XE XB HS KC bf F None (set_kn cs (KRange e lo mid :: kn cs)) k1 = COk s1 ->
  check segs IT A nx0 LIM XN XE XB HS KC bf F None (set_kn cs (KRange e (mid + 1) hi :: kn cs)) k2 = COk s2 ->
  shape_eqb s1 s2 = true ->
  check segs IT A nx0 LIM XN XE XB HS KC bf (S F) None cs (PCase2 e mid k1 k2) = COk s1.
Proof.
  intros segs IT A nx0 LIM XN XE XB HS KC bf F cs e mid k1 k2 lo hi s1 s2 H1 H2 H3 H4 H5 H6 H7.
  simpl. rewrite H1. simpl. rewrite H2. simpl. rewrite H3, H4, H5, H6, H7. reflexivity.
Qed.

Lemma case2_out : forall segs IT A nx0 LIM XN XE XB HS KC bf F cs e mid k1 k2 lo hi,
  erange (kn cs) e = Some (lo, hi) ->
  (Z.leb lo mid && Z.ltb mid hi)%bool = false ->
  check segs IT A nx0 LIM XN XE XB HS KC bf (S F) None cs (PCase2 e mid k1 k2) =
  (if Z.leb hi mid then check segs IT A nx0 LIM XN XE XB HS KC bf F None cs k1
   else check segs IT A nx0 LIM XN XE XB HS KC bf F None cs k2).
Proof.
  intros segs IT A nx0 LIM XN XE XB HS KC bf F cs e mid k1 k2 lo hi H1 H2.
  simpl. rewrite H1. simpl. rewrite H2. reflexivity.
Qed.

End NAK.
