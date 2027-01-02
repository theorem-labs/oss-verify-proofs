(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Fs Require Import Namei.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzInst Require Import GzSt.
Import ListNotations.

Local Notation SL := (Z_to_bv 8 47).

(* ------------------------------------------------------------------------- *)
(* Paths                                                                     *)
(* ------------------------------------------------------------------------- *)

Lemma nr_bv_refl : forall b : byte, bv_eqb b b = true.
Proof. intros b. apply bv_eqb_eq. reflexivity. Qed.

(** Fs.v's spelling of Namei's [dir_prefixb]. *)
Lemma nr_kdp : forall p q, key_dir_prefixb p q = dir_prefixb p q.
Proof. induction p as [|a p IH]; destruct q as [|b q]; cbn; try reflexivity; rewrite IH; reflexivity. Qed.

Lemma nr_strip : forall p rest, path_strip_prefix (p ++ [slash_byte]) (p ++ slash_byte :: rest) = Some rest.
Proof.
  induction p as [|a p IH]; intros rest; cbn [app path_strip_prefix]; rewrite nr_bv_refl; [reflexivity| exact (IH rest)].
Qed.

(** A single component, then "/": the components are it, then the rest's. *)
Lemma nr_kc_app : forall p rest, Forall (fun c => bv_eqb c SL = false) p ->
  key_components (p ++ SL :: rest) = p :: key_components rest.
Proof.
  induction p as [|b p IH]; intros rest H; cbn [app key_components]; change path_slash_byte with SL.
  - rewrite nr_bv_refl. reflexivity.
  - inversion H as [|? ? Hb Hp]; subst. rewrite Hb, (IH rest Hp). reflexivity.
Qed.

(** The first of a path's components is its first component. *)
Lemma nr_kc_head : forall r, exists cs, key_components r = path_first_component r :: cs.
Proof.
  induction r as [|b r IH]; [exists []; reflexivity|].
  cbn [key_components path_first_component]. change slash_byte with SL. change path_slash_byte with SL.
  destruct (bv_eqb b SL); [exists (key_components r); reflexivity|].
  destruct IH as [cs Hc]. rewrite Hc. exists cs. reflexivity.
Qed.

(** A first component that is a name: the walk skips nothing before it. *)
Lemma nr_noop : forall rest, key_component_okb (path_first_component rest) = true ->
  path_skip_noop_components rest = rest.
Proof.
  intros [|b r] H; [reflexivity|].
  cbn [path_skip_noop_components path_first_component] in *. change slash_byte with SL in *.
  destruct (bv_eqb b SL) eqn:E1; [vm_compute in H; discriminate H|].
  destruct (bv_eqb b (Z_to_bv 8 46)) eqn:E2; [|reflexivity].
  apply bv_eqb_eq in E2. subst b.
  destruct r as [|b' r']; [vm_compute in H; discriminate H|].
  cbn [path_first_component] in H. change slash_byte with SL in H. cbv iota.
  destruct (bv_eqb b' SL) eqn:E3; [vm_compute in H; discriminate H| reflexivity].
Qed.

(* ------------------------------------------------------------------------- *)
(* The flat map                                                              *)
(* ------------------------------------------------------------------------- *)

Lemma nr_under_In : forall fs p, fs_under fs p = true -> exists q e, In (q, e) fs /\ dir_prefixb p q = true.
Proof.
  induction fs as [|[q e] r IH]; intros p H; cbn [fs_under] in H; [discriminate H|].
  apply orb_true_iff in H as [H|H]; [exists q, e; split; [left; reflexivity| exact H]|].
  destruct (IH p H) as (q' & e' & Hi & Hd). exists q', e'. split; [right; exact Hi| exact Hd].
Qed.

Lemma nr_lookup_In : forall fs p d, fs_lookup fs p = Some d -> In (p, d) fs.
Proof.
  induction fs as [|[q e] r IH]; intros p d H; cbn [fs_lookup] in H; [discriminate H|].
  destruct (path_eqb p q) eqn:E.
  - apply path_eqb_eq in E. subst q. injection H as ->. left. reflexivity.
  - right. exact (IH p d H).
Qed.

Lemma nr_entry_In : forall fs p q e rest, In (q, e) fs -> path_strip_prefix (p ++ [slash_byte]) q = Some rest ->
  negb (path_eqb (path_first_component (path_skip_noop_components rest)) [])
  && negb (path_eqb (path_first_component (path_skip_noop_components rest)) dotdot_path) = true ->
  fs_entry_under fs p = true.
Proof.
  induction fs as [|[q' e'] r IH]; intros p q e rest Hi Hs Hn; [destruct Hi|].
  cbn [fs_entry_under]. destruct Hi as [E|Hi].
  - injection E as -> ->. rewrite Hs. cbv beta iota zeta. rewrite Hn. reflexivity.
  - destruct (path_strip_prefix (p ++ [slash_byte]) q') as [rest'|]; cbv beta iota zeta;
      rewrite (IH p q e rest Hi Hs Hn); [apply orb_true_r| reflexivity].
Qed.

(** One insertion at a key far from [P] changes nothing [P] reads. *)
Lemma nr_set_far : forall fs P K d, path_eqb P K = false -> dir_prefixb P K = false ->
  path_strip_prefix (P ++ [slash_byte]) K = None ->
  fs_lookup (fs_set fs K d) P = fs_lookup fs P /\ fs_under (fs_set fs K d) P = fs_under fs P
  /\ fs_entry_under (fs_set fs K d) P = fs_entry_under fs P.
Proof.
  intros fs P K d E1 E2 E3. induction fs as [|[q e] r IH].
  - cbn [fs_set fs_lookup fs_under fs_entry_under]. rewrite E1, E2, E3. split; [|split]; reflexivity.
  - cbn [fs_set]. destruct (path_ltb K q).
    + cbn [fs_lookup fs_under fs_entry_under]. rewrite E1, E2, E3. split; [|split]; reflexivity.
    + destruct (path_eqb K q) eqn:Ekq.
      * apply path_eqb_eq in Ekq. subst q. cbn [fs_lookup fs_under fs_entry_under]. rewrite E1, E2, E3.
        split; [|split]; reflexivity.
      * destruct IH as (I1 & I2 & I3). cbn [fs_lookup fs_under fs_entry_under]. rewrite I1, I2, I3.
        split; [|split]; reflexivity.
Qed.

(** The seeding of the declared /tmp changes nothing a single-component name reads. *)
Lemma nr_seed : forall P, P <> [] -> Forall (fun c => bv_eqb c SL = false) P -> forall t fs,
  fs_lookup (fs_seed_tmp fs t) P = fs_lookup fs P /\ fs_under (fs_seed_tmp fs t) P = fs_under fs P
  /\ fs_entry_under (fs_seed_tmp fs t) P = fs_entry_under fs P.
Proof.
  intros P Hne Hns. destruct P as [|b P']; [contradiction|].
  inversion Hns as [|? ? Hb _]; subst.
  assert (Far : forall n, path_eqb (b :: P') (tmp_key n) = false /\ dir_prefixb (b :: P') (tmp_key n) = false
                          /\ path_strip_prefix ((b :: P') ++ [slash_byte]) (tmp_key n) = None).
  { intros n. unfold tmp_key, tmp_prefix. cbn [app path_eqb dir_prefixb path_strip_prefix]. rewrite Hb.
    split; [reflexivity| split; reflexivity]. }
  induction t as [|[name data] t IH]; intros fs; [split; [|split]; reflexivity|].
  cbn [fs_seed_tmp fold_left fst snd].
  destruct (tmp_nul_free name).
  - destruct (IH (fs_set fs (tmp_key name) data)) as (I1 & I2 & I3).
    destruct (Far name) as (F1 & F2 & F3).
    destruct (nr_set_far fs (b :: P') (tmp_key name) data F1 F2 F3) as (S1 & S2 & S3).
    fold (fs_seed_tmp (fs_set fs (tmp_key name) data) t).
    rewrite I1, I2, I3, S1, S2, S3. split; [|split]; reflexivity.
  - fold (fs_seed_tmp fs t). exact (IH fs).
Qed.

(* ------------------------------------------------------------------------- *)
(* The image, the run's file system                                          *)
(* ------------------------------------------------------------------------- *)

(** No key of a real image is a name some key lives under. *)
Lemma nr_ok_img : forall FS0 P, fs_image_real FS0 = true -> fs_under FS0 P = true -> fs_lookup FS0 P = None.
Proof.
  intros FS0 P Hr Hu. destruct (fs_lookup FS0 P) as [d|] eqn:El; [|reflexivity]. exfalso.
  destruct (nr_under_In FS0 P Hu) as (q & e & Hi & Hd).
  pose proof (fs_image_real_no_dir_key FS0 P d q e Hr (nr_lookup_In FS0 P d El) Hi) as H.
  rewrite nr_kdp, Hd in H. discriminate H.
Qed.

(** A key of a real image under a single-component name shows an entry in it. *)
Lemma nr_canon_img : forall FS0 P, P <> [] -> Forall (fun c => bv_eqb c SL = false) P ->
  fs_image_real FS0 = true -> fs_under FS0 P = true -> fs_entry_under FS0 P = true.
Proof.
  intros FS0 P Hne Hns Hr Hu.
  destruct (nr_under_In FS0 P Hu) as (q & e & Hi & Hd).
  destruct (dir_prefixb_app P q Hd) as [rest ->].
  pose proof (fs_image_real_canonical FS0 _ e Hr Hi) as Hc.
  apply (nr_entry_In FS0 P (P ++ slash_byte :: rest) e rest Hi (nr_strip P rest)).
  destruct P as [|b P']; [contradiction|].
  inversion Hns as [|? ? Hb _]; subst.
  change slash_byte with SL in Hc. cbn [app key_canonicalb] in Hc. change path_slash_byte with SL in Hc.
  rewrite Hb in Hc. cbv iota in Hc.
  change (b :: P' ++ SL :: rest) with ((b :: P') ++ SL :: rest) in Hc.
  rewrite (nr_kc_app (b :: P') rest Hns) in Hc. cbn [forallb] in Hc.
  apply andb_true_iff in Hc as [_ Hc].
  destruct (nr_kc_head rest) as [cs Ec]. rewrite Ec in Hc. cbn [forallb] in Hc.
  apply andb_true_iff in Hc as [Hok _].
  rewrite (nr_noop rest Hok). unfold key_component_okb in Hok.
  apply andb_true_iff in Hok as [Hok H3]. apply andb_true_iff in Hok as [H1 _].
  rewrite H1. exact H3.
Qed.

(** Both premises on a valid input's file system, at a single-component name. *)
Theorem name_real : forall P, P <> [] -> Forall (fun c => bv_eqb c SL = false) P ->
  forall inp, valid_input inp ->
  (fs_under (in_fs inp) P = true -> fs_lookup (in_fs inp) P = None)
  /\ (fs_under (in_fs inp) P = true -> fs_entry_under (in_fs inp) P = true).
Proof.
  intros P Hne Hns inp Hv. pose proof (valid_input_image_real inp Hv) as Hr.
  unfold in_fs. destruct (nr_seed P Hne Hns (in_tmp inp) (in_image_fs inp)) as (E1 & E2 & E3).
  rewrite E1, E2, E3. split; [apply nr_ok_img| apply nr_canon_img]; assumption.
Qed.

(** gzio's temp-file name "gzio.000000", as GzSt's [bytes_of GZIO_NAME] spells it. *)
Definition GZN : path := map (Z_to_bv 8) [103; 122; 105; 111; 46; 48; 48; 48; 48; 48; 48]%Z.

(** [name_real] there: [NAME_OK] of projects/zlib/gzio_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/GzInst/GzHalts.v once GzSt's two definitions are unfolded. *)
Theorem name_real_gzio : forall inp, valid_input inp ->
  (fs_under (in_fs inp) GZN = true -> fs_lookup (in_fs inp) GZN = None)
  /\ (fs_under (in_fs inp) GZN = true -> fs_entry_under (in_fs inp) GZN = true).
Proof.
  apply name_real; [discriminate|]. unfold GZN. cbn [map]. repeat constructor.
Qed.
