(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState ITree Nodes Decode RelSpecF Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Monad MSafe STree Malloc Stdio Prog KInv KStep KStepC.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzLib GzRead GzWrite GzClose.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioNodes GzioNodesFO GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt GzProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzInst Require GzGhost.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzM Require Import MOwn MHandle MFile MDriver MSafeFO MApiS MHarnessP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).

(** The temp file's name, as the file nodes see it. *)
Definition GZP : path := bytes_of GZIO_NAME.

(** What the harness needs of the file system: GzSt's two named premises. *)
Definition gz_fs_ok (FS : Fs.Fs) : Prop := gzio_name_ok FS /\ gzio_name_canon FS.

(* ------------------------------------------------------------------------- *)
(* lps's starting fd table, the temp file's fd 3                             *)
(* ------------------------------------------------------------------------- *)

Lemma h_alloc0 : alloc_fd md_fds0 = wz 3.
Proof. reflexivity. Qed.

Lemma h_lookup0 : fd_lookup md_fds0 (wz 3) = None.
Proof. reflexivity. Qed.

Lemma h_names0 : forall p, fd_names_path md_fds0 p = false.
Proof. intros p. reflexivity. Qed.

Lemma h_hasfile0 : has_file_fd md_fds0 = false.
Proof. reflexivity. Qed.

Lemma h_keyunder0 : forall fs p, fd_names_key_under md_fds0 fs p = false.
Proof.
  intros fs p. unfold fd_names_key_under. induction fs as [|[q d] r IH]; [reflexivity|].
  cbn [existsb fst]. rewrite h_names0, andb_false_r. exact IH.
Qed.

Lemma h_rem_neg : fd_remove md_fds0 (wz (2 ^ 32 - 1)) = md_fds0.
Proof. reflexivity. Qed.

(* ------------------------------------------------------------------------- *)
(* The temp file's name in the file system                                   *)
(* ------------------------------------------------------------------------- *)

Lemma h_dirpre_self : forall p, dir_prefixb p p = false.
Proof.
  induction p as [|a p IH]; [reflexivity|]. cbn [dir_prefixb]. rewrite IH, andb_false_r. reflexivity.
Qed.

Lemma h_strip_self : forall p, path_strip_prefix (p ++ [slash_byte]) p = None.
Proof.
  induction p as [|a p IH]; [reflexivity|]. cbn [app path_strip_prefix].
  rewrite (proj2 (bv_eqb_eq a a) eq_refl). exact IH.
Qed.

(** Setting or removing the key [p] itself shows nothing new under [p]. *)
Lemma h_under_set : forall fs p d, fs_under (fs_set fs p d) p = fs_under fs p.
Proof.
  induction fs as [|[q e] r IH]; intros p d.
  - cbn [fs_set fs_under]. rewrite h_dirpre_self. reflexivity.
  - cbn [fs_set]. destruct (path_ltb p q).
    + cbn [fs_under]. rewrite h_dirpre_self. reflexivity.
    + destruct (path_eqb p q) eqn:E.
      * apply path_eqb_eq in E. subst q. cbn [fs_under]. rewrite h_dirpre_self. reflexivity.
      * cbn [fs_under]. rewrite IH. reflexivity.
Qed.

Lemma h_under_remove : forall fs p, fs_under (fs_remove fs p) p = fs_under fs p.
Proof.
  induction fs as [|[q e] r IH]; intros p; [reflexivity|].
  cbn [fs_remove]. destruct (path_eqb p q) eqn:E.
  - apply path_eqb_eq in E. subst q. cbn [fs_under]. rewrite h_dirpre_self. reflexivity.
  - cbn [fs_under]. rewrite IH. reflexivity.
Qed.

(** A file system where the name is no implied directory keeps both premises. *)
Lemma fsok_of_notunder : forall FS, fs_under FS GZP = false -> gz_fs_ok FS.
Proof.
  intros FS U. unfold gz_fs_ok, gzio_name_ok, gzio_name_canon. fold GZP. rewrite U.
  split; intros H; discriminate H.
Qed.

Lemma h_lookup_set_self : forall fs d, fs_lookup (fs_set fs GZP d) GZP = Some d.
Proof. intros fs d. rewrite GzGhost.fs_lookup_set, path_eqb_refl. reflexivity. Qed.

(* ------------------------------------------------------------------------- *)
(* Decoders, the sealed mkstemp's flags                                      *)
(* ------------------------------------------------------------------------- *)

Lemma h_dec_err : forall ok e, 1 <= e <= 4095 -> dec_rz ok (mkEffect (errno_ret e) [] []) = Some (- e).
Proof. intros ok e He. exact (dec_rz_err ok e He). Qed.

Lemma h_dec_val3 : dec_rz fd_ok (mkEffect (wz 3) [] []) = Some 3.
Proof. exact (dec_rz_val fd_ok 3 ltac:(lia) eq_refl). Qed.

Lemma h_dec_val0 : dec_rz zero_ok (mkEffect (wz 0) [] []) = Some 0.
Proof. exact (dec_rz_val zero_ok 0 ltac:(lia) eq_refl). Qed.

Definition MKF : Z := Z.lor MKSTEMP_FLAGS O_LARGEFILE.

Lemma h_mkf : MKF = 33345.
Proof. reflexivity. Qed.

Lemma h_mkf_node : open_node GZP MKF = NOpenF GZP MKF.
Proof. reflexivity. Qed.

Lemma h_gzp_ok : name_okb GZP = true.
Proof. reflexivity. Qed.

Lemma h_gzn_bytes : Forall (fun c => 0 < c < 256) GZIO_NAME.
Proof. unfold GZIO_NAME. repeat (apply Forall_cons; [lia|]). apply Forall_nil. Qed.

Lemma h_gzn_len : zlen GZIO_NAME < 32.
Proof. reflexivity. Qed.

Lemma h_mkf_okb : forall s, open_okb s GZP MKF = negb (fs_under (gs_fs s) GZP).
Proof. intros s. unfold open_okb. destruct (fs_under (gs_fs s) GZP); reflexivity. Qed.

Lemma h_mkf_guard : forall s, gs_fds s = md_fds0 -> open_guard s GZP MKF = false.
Proof. intros s E. unfold open_guard. rewrite E, h_names0. reflexivity. Qed.

(* ------------------------------------------------------------------------- *)
(* The decoder's operands                                                    *)
(* ------------------------------------------------------------------------- *)

(** The most position room, or write input, one operation asks for (gzfread: 255 * 255). *)
Definition KMAX : Z := 65025.

(** The bounds the harness's spec needs of a decoded operation. *)
Definition op_ok (o : gop) : Prop :=
  match o with
  | GPuts v => v_size v <= 16
  | GFwrite sz n v => 1 <= sz <= 16 /\ 1 <= n <= 16 /\ v_size v = sz * n
  | GRead sz | GGets sz => 0 <= sz <= 255
  | GSeek off _ => off <= 256
  | GSetparams l st => in_int l /\ in_int st
  | GPrintfD v => in_int v
  | GPrintfF b => 0 <= b < 2 ^ 32
  | GPrintfC c => 0 <= c < 256
  | GPrintfS v | GPrintfFmt v => v_size v <= 16
  | GFread sz n => 0 <= sz <= 255 /\ 0 <= n <= 255
  | GBuffer sz => sz <= 32256
  | _ => True
  end.

Lemma nth_byte : forall n l, Forall (fun b => 0 <= b < 256) l -> 0 <= nth n l 0 < 256.
Proof.
  intros n l Hl. revert n. induction Hl as [|x l Hx Hl IH]; intros [|n]; cbn [nth]; first [lia | apply IH].
Qed.

(** gzprintf's "%d" and "%f" operands: four input bytes, little-endian, then a C int for "%d". *)
Lemma le32_range : forall d, Forall (fun b => 0 <= b < 256) d -> 0 <= le32 d < 2 ^ 32.
Proof.
  intros d Hd. unfold le32.
  pose proof (nth_byte 0 d Hd). pose proof (nth_byte 1 d Hd). pose proof (nth_byte 2 d Hd). pose proof (nth_byte 3 d Hd).
  lia.
Qed.

Lemma s32_int : forall x, 0 <= x < 2 ^ 32 -> - 2 ^ 31 <= s32 x < 2 ^ 31.
Proof.
  intros x Hx. unfold s32. destruct (Z.ltb_spec x 2147483648); lia.
Qed.

Lemma land15 : forall x, 0 <= x -> 0 <= Z.land x 15 <= 15.
Proof.
  intros x _. assert (E : Z.land x 15 = x mod 16) by (change 15 with (Z.ones 4); rewrite Z.land_ones by lia; reflexivity).
  rewrite E. pose proof (Z.mod_pos_bound x 16 eq_refl). lia.
Qed.

(** gzbuffer's decoded size, a byte with its low bit set, stays a byte. *)
Lemma lor1_byte : forall x, 0 <= x < 256 -> 0 <= Z.lor x 1 < 256.
Proof.
  intros x Hx. assert (H0 : 0 <= Z.lor x 1) by (apply Z.lor_nonneg; lia). split; [exact H0|].
  destruct (Z.eq_dec (Z.lor x 1) 0) as [E|E]; [lia|].
  change 256 with (2 ^ 8). apply Z.log2_lt_pow2; [lia|]. rewrite Z.log2_lor by lia.
  assert (Hl : Z.log2 x < 8).
  { destruct (Z.eq_dec x 0) as [->|Hne]; [reflexivity|]. apply Z.log2_lt_pow2; [lia| change (2 ^ 8) with 256; lia]. }
  change (Z.log2 1) with 0. lia.
Qed.

Lemma z5 : forall s, 0 <= s < 5 -> s = 0 \/ s = 1 \/ s = 2 \/ s = 3 \/ s = 4.
Proof. intros s H. lia. Qed.

(** One selector's case: compute the decoder on the input's first bytes, then the bounds. *)
Local Ltac dec_close :=
  unfold dec_op_body, byte_or, byte_map, size16_or8, vla_peek, op_ok, in_int, F32_ONE; cbn -[s32 le32];
  try (match goal with
       | |- context [?x mod 5] =>
           let E := fresh "E" in
           destruct (z5 (x mod 5) (Z.mod_pos_bound x 5 eq_refl)) as [E|[E|[E|[E|E]]]]; rewrite E; cbn -[s32 le32]
       end);
  repeat match goal with |- context [if ?c then _ else _] => destruct c end;
  repeat split; repeat constructor; try assumption; try lia.

(** Each selector [k <= s < 26] in turn, as a literal. *)
Local Ltac zcases H tac :=
  lazymatch type of H with
  | ?k <= ?s < 26 =>
      destruct (Z.eq_dec s k) as [->|Hne];
      [ tac
      | let k' := eval vm_compute in (k + 1) in
        let H' := fresh "Hs" in
        assert (H' : k' <= s < 26) by lia; clear H Hne;
        first [ exfalso; lia | zcases H' tac ] ]
  end.

Lemma dec_op_body_ok : forall sel d, 0 <= sel < 26 -> Forall (fun b => 0 <= b < 256) d ->
  op_ok (fst (dec_op_body sel d)) /\ Forall (fun b => 0 <= b < 256) (snd (dec_op_body sel d)).
Proof.
  intros sel d Hs Hd.
  destruct d as [|x1 [|x2 dd]];
    [ | inversion Hd as [|? ? Hx1 Hr1]; subst
      | inversion Hd as [|? ? Hx1 Hr1]; subst; inversion Hr1 as [|? ? Hx2 Hdd]; subst ];
    cbv beta in *;
    try pose proof (land15 x1 (proj1 Hx1)); try pose proof (land15 x2 (proj1 Hx2));
    try pose proof (lor1_byte x1 Hx1);
    try (pose proof (le32_range (x2 :: dd) ltac:(constructor; assumption)) as Hle;
         pose proof (s32_int _ Hle));
    pose proof (le32_range [] (Forall_nil _)) as Hle0; pose proof (s32_int _ Hle0);
    zcases Hs ltac:(dec_close).
Qed.

Lemma dec_plan_ok : forall d, Forall (fun b => 0 <= b < 256) d ->
  Forall op_ok (p_ops (dec_plan d)) /\ (length (p_ops (dec_plan d)) <= 2)%nat.
Proof.
  intros d Hd. unfold dec_plan.
  assert (H1 : Forall (fun b => 0 <= b < 256) (snd (dec_mode d))).
  { destruct d as [|b d']; [constructor| inversion Hd; subst; assumption]. }
  revert H1. destruct (dec_mode d) as [mv d1]. intros H1. cbn [snd] in H1.
  unfold dec_op. destruct d1 as [|b d1']; [cbn; split; [constructor| lia]|].
  inversion H1 as [|? ? Hb Hd1']; subst.
  destruct (dec_op_body_ok (b mod 26) d1' (Z.mod_pos_bound b 26 eq_refl) Hd1') as [Ho1 Hr1].
  cbn -[dec_op_body].
  revert Ho1 Hr1. destruct (dec_op_body (b mod 26) d1') as [o1 d2]. intros Ho1 Hr1. cbn [fst snd] in Ho1, Hr1.
  destruct d2 as [|b2 d2']; [cbn; split; [constructor; [exact Ho1| constructor]| lia]|].
  inversion Hr1 as [|? ? Hb2 Hd2']; subst.
  destruct (dec_op_body_ok (b2 mod 26) d2' (Z.mod_pos_bound b2 26 eq_refl) Hd2') as [Ho2 _].
  cbn -[dec_op_body].
  revert Ho2. destruct (dec_op_body (b2 mod 26) d2') as [o2 d3]. intros Ho2. cbn [fst] in Ho2.
  cbn. split; [repeat constructor; assumption| lia].
Qed.

Lemma upto_nul_len : forall l, (length (upto_nul l) <= length l)%nat.
Proof. induction l as [|b r IH]; [cbn; lia|]. cbn [upto_nul]. destruct (b =? 0); cbn [length]; lia. Qed.

Lemma vla_len : forall v, (length (vla_bytes v []) <= Z.to_nat (v_size v - 1) + 1)%nat.
Proof.
  intros v. unfold vla_bytes. cbv zeta. rewrite length_app.
  pose proof (firstn_le_length (Z.to_nat (v_size v - 1)) (v_copy v ++ [] ++ repeat 0 (Z.to_nat (v_size v - 1)))).
  destruct (1 <=? v_size v); cbn [length]; lia.
Qed.

(** A cell of at least one byte is [v_size] bytes long. *)
Lemma vla_len_eq : forall v, 1 <= v_size v -> length (vla_bytes v []) = Z.to_nat (v_size v).
Proof.
  intros v H. unfold vla_bytes. cbv zeta. rewrite length_app.
  replace (1 <=? v_size v) with true by (symmetry; apply Z.leb_le; lia). cbn [length].
  rewrite firstn_length_le; [lia|]. rewrite !length_app, repeat_length. lia.
Qed.

Definition pf80 (vsnprintf : list Z -> list gz_arg -> option (list Z)) : Prop :=
  (forall v out, in_int v -> vsnprintf FMT_D [GaInt v] = Some out -> zlen out <= 80)
  /\ (forall b out, 0 <= b < 2 ^ 32 -> vsnprintf FMT_F [GaDouble (f32_to_f64 b)] = Some out -> zlen out <= 80)
  /\ (forall c out, 0 <= c < 256 -> vsnprintf FMT_C [GaInt c] = Some out -> zlen out <= 80)
  /\ (forall s out, zlen s <= 16 -> vsnprintf FMT_S [GaStr s] = Some out -> zlen out <= 80)
  /\ (forall s out, zlen s <= 16 -> vsnprintf (upto_nul (no_percent s)) [] = Some out -> zlen out <= 80).

Section WithCeiling.
Context {CE__ : Ceiling}.

(* ------------------------------------------------------------------------- *)
(* The sealed mkstemp's open, at forced_only                                 *)
(* ------------------------------------------------------------------------- *)

(** The open itself: fd 3 on the created (or truncated) file, or a forced EISDIR. *)
Lemma h_sys_mkstemp : forall X s0 mode, gs_fds s0 = md_fds0 ->
  mspec_fo (fun s mo => s = s0 /\ own_g X s mo) (g_sys_open GZIO_NAME MKSTEMP_FLAGS mode)
    (fun v s mo => own_g X s mo /\
       ((fs_under (gs_fs s0) GZP = false /\ v = 3 /\ s = open_ghost GZP MKF 3 s0)
        \/ (fs_under (gs_fs s0) GZP = true /\ v = - EISDIR /\ s = s0))).
Proof.
  intros X s0 mode Hfds. unfold g_sys_open.
  eapply mspec_fo_bind; [apply mspec_fo_get|]. intros s1.
  apply mspec_fo_pointwise. intros s2 mo2 [-> (-> & Ho)].
  cbv zeta. fold GZP. fold MKF. rewrite (h_mkf_guard s0 Hfds), h_mkf_node.
  destruct (own_g_ghost _ _ _ Ho) as [EF EFS].
  eapply mspec_fo_bind with (Q1 := fun v s mo => s = s0 /\
      ((fs_under (gs_fs s0) GZP = false /\ v = 3
        /\ OWN X (Gg (fd_insert md_fds0 (wz 3) (open_entry GZP MKF)) (open_fs (gs_fs s0) GZP MKF)) (gs_p s0) mo)
       \/ (fs_under (gs_fs s0) GZP = true /\ v = - EISDIR /\ own_g X s mo))).
  - apply mspec_fo_sys. intros s mo [-> ->].
    assert (Hsafe : nsafe (NOpenF GZP MKF) mo2).
    { destruct (name_okb_spec GZP h_gzp_ok) as (Hsl & Hdr & Hl1 & Hl2).
      cbn [nsafe]. split; [rewrite h_mkf; lia|]. split; [reflexivity|].
      split; [intros E; rewrite E in Hl1; cbn [length] in Hl1; lia|]. split; [exact Hl2|]. split; assumption. }
    split; [exact Hsafe|]. intros rsp mo' evs Hst. pose proof Hst as Hst0.
    apply nstep_fo_openf in Hst. unfold wcreate_res_fo in Hst. cbv beta zeta in Hst.
    change (Z.ldiff MKF open_ignored_flags) with wr_create_flags in Hst.
    rewrite wcf_wr_ea, wcf_wr_a, wcf_xc_wr in Hst. cbv iota in Hst. rewrite EFS in Hst.
    destruct (fs_under (gs_fs s0) GZP) eqn:U; cbv iota in Hst.
    + injection Hst as E1 E2 E3. subst rsp mo' evs. exists (- EISDIR). split.
      * unfold dec_open_g. rewrite h_dec_err by (unfold EISDIR; lia). reflexivity.
      * split; [reflexivity|]. right. split; [reflexivity| split; [reflexivity| exact Ho]].
    + unfold create_res_fo in Hst. cbv zeta in Hst. rewrite EF, Hfds, h_alloc0, h_lookup0 in Hst. cbv iota in Hst.
      injection Hst as E1 E2 E3. subst rsp mo' evs. exists 3. split.
      * unfold dec_open_g. rewrite h_dec_val3. rewrite Hfds, h_alloc0, h_lookup0, h_mkf_okb, U. reflexivity.
      * split; [reflexivity|]. left. split; [reflexivity| split; [reflexivity|]].
        eapply own_g_node; [exact Ho| exact (nstep_fo_sub _ _ _ _ _ Hst0)| exact Hsafe| reflexivity| reflexivity|
                            reflexivity].
  - intros v. apply mspec_fo_pointwise. intros s mo [Es H].
    destruct H as [(U & -> & H) | (U & -> & H)].
    + replace (0 <=? 3) with true by reflexivity.
      eapply mspec_fo_bind with (Q1 := fun _ s' mo' => own_g X s' mo' /\ s' = open_ghost GZP MKF 3 s0).
      * apply mspec_fo_upd'. intros s' mo' [-> ->]. rewrite Es. split; [| reflexivity].
        unfold own_g, open_ghost. cbn [gs_p gs_fds gs_fs set_ghost]. rewrite Hfds. exact H.
      * intros u. apply mspec_fo_ret. intros s' mo' [H' E']. split; [exact H'| left; auto].
    + replace (0 <=? - EISDIR) with false by reflexivity.
      apply mspec_fo_ret. intros s' mo' [-> ->]. split; [exact H| right; auto].
Qed.

(* ------------------------------------------------------------------------- *)
(* close                                                                     *)
(* ------------------------------------------------------------------------- *)

(** close of a fd in the table answers 0 and removes it. *)
Lemma h_close_in : forall X fd e s0, fd_rangeb fd = true -> fd_lookup (gs_fds s0) (wz fd) = Some e ->
  mspec (fun s mo => s = s0 /\ own_g X s mo) (g_sys_close fd)
        (fun r s mo => own_g X s mo /\ r = 0 /\ s = close_ghost fd s0).
Proof.
  intros X fd e s0 Hr Hl. unfold g_sys_close. cbv zeta.
  assert (Hn : (fd =? -1) = false).
  { apply Z.eqb_neq. unfold fd_rangeb in Hr. apply andb_true_iff in Hr as [H1 _]. apply Z.leb_le in H1. lia. }
  rewrite Hn, Hr. cbn [orb].
  eapply mspec_bind with (Q1 := fun v s mo => s = s0 /\ v = 0
                                  /\ OWN X (Gg (fd_remove (gs_fds s0) (wz fd)) (gs_fs s0)) (gs_p s0) mo).
  - apply mspec_sys. intros s mo [-> Ho]. split; [exact I|]. intros rsp mo' evs Hst.
    destruct (own_g_ghost _ _ _ Ho) as [EF EFS].
    pose proof Hst as Hst0. destruct Hst as (_ & _ & H). rewrite EF, Hl in H. destruct H as [-> ->].
    exists 0. split; [exact h_dec_val0|]. split; [reflexivity|]. split; [reflexivity|].
    eapply own_g_node; [exact Ho| exact Hst0| exact I| reflexivity| |].
    + cbn [m_fds with_fds]. reflexivity.
    + cbn [m_fs with_fds]. exact EFS.
  - intros v. apply mspec_pointwise. intros s mo (Es & -> & H).
    replace (0 =? 0) with true by reflexivity.
    eapply mspec_bind with (Q1 := fun _ s' mo' => own_g X s' mo' /\ s' = close_ghost fd s0).
    + apply mspec_upd'. intros s' mo' [-> ->]. rewrite Es. split; [| reflexivity].
      unfold own_g, close_ghost. cbn [gs_p gs_fds gs_fs set_ghost]. exact H.
    + intros u. apply mspec_ret. intros s' mo' [H' E']. split; [exact H'| split; [reflexivity| exact E']].
Qed.

(* ------------------------------------------------------------------------- *)
(* unlinkat, at forced_only                                                  *)
(* ------------------------------------------------------------------------- *)

(** unlinkat(name, 0) with no fd on the name and no key under it: the file removed or -ENOENT. *)
Lemma h_unlink0 : forall X s0, fd_names_path (gs_fds s0) GZP = false -> fs_under (gs_fs s0) GZP = false ->
  mspec_fo (fun s mo => s = s0 /\ own_g X s mo) (g_unlinkat GZIO_NAME 0)
    (fun v s mo => own_g X s mo
       /\ ((fs_under (gs_fs s0) GZP = true /\ v = - EISDIR_N /\ s = s0)
           \/ (fs_under (gs_fs s0) GZP = false /\ v <> - EISDIR_N
               /\ (s = s0 \/ s = set_ghost (gs_fds s0) (fs_remove (gs_fs s0) GZP) s0)))).
Proof.
  intros X s0 Hn Hu. unfold g_unlinkat.
  eapply mspec_fo_bind; [apply mspec_fo_get|]. intros s1.
  apply mspec_fo_pointwise. intros s2 mo2 [-> (-> & Ho)].
  cbv zeta. fold GZP.
  replace (0 =? AT_REMOVEDIR) with false by reflexivity.
  replace (unlink_guard s0 GZP false) with false by (unfold unlink_guard; rewrite Hu, Hn; reflexivity).
  destruct (own_g_ghost _ _ _ Ho) as [EF EFS].
  eapply mspec_fo_bind with (Q1 := fun v s mo => s = s0 /\
      ((fs_under (gs_fs s0) GZP = true /\ v = - EISDIR_N /\ own_g X s mo)
       \/ (fs_under (gs_fs s0) GZP = false /\ v <> - EISDIR_N
           /\ ((v <> 0 /\ own_g X s mo)
               \/ (v = 0 /\ OWN X (Gg (gs_fds s0) (fs_remove (gs_fs s0) GZP)) (gs_p s0) mo))))).
  - apply mspec_fo_sys. intros s mo [-> ->].
    destruct (name_okb_spec GZP h_gzp_ok) as (Hsl & Hdr & Hl1 & Hl2).
    assert (Hsafe : nsafe (NUnlinkat GZP false) mo2).
    { cbn [nsafe]. split; [intros E; rewrite E in Hl1; cbn [length] in Hl1; lia|].
      split; [exact Hl2|]. split; [exact Hsl|]. split; [exact Hdr|].
      split; [rewrite EFS; exact Hu|]. rewrite EF. exact Hn. }
    split; [exact Hsafe|]. intros rsp mo' evs Hst. pose proof Hst as Hst0.
    apply nstep_fo_unlinkat in Hst. unfold unlink_res_fo in Hst. cbv beta zeta in Hst. rewrite EFS, Hu in Hst.
    cbv iota in Hst.
    destruct (fs_lookup (gs_fs s0) GZP) as [d|] eqn:L; cbv iota in Hst.
    + rewrite EF, Hn in Hst. cbv iota in Hst. injection Hst as E1 E2 E3. subst rsp mo' evs.
      exists 0. split; [exact h_dec_val0|]. split; [reflexivity|]. right. split; [exact Hu|].
      split; [unfold EISDIR_N; lia|]. right. split; [reflexivity|].
      eapply own_g_node; [exact Ho| exact (nstep_fo_sub _ _ _ _ _ Hst0)| exact Hsafe| reflexivity| |].
      * cbn [m_fds with_fs]. exact EF.
      * cbn [m_fs with_fs]. reflexivity.
    + injection Hst as E1 E2 E3. subst rsp mo' evs. exists (- ENOENT).
      split; [apply h_dec_err; unfold ENOENT; lia|]. split; [reflexivity|]. right. split; [exact Hu|].
      split; [unfold ENOENT, EISDIR_N; lia|]. left. split; [unfold ENOENT; lia| exact Ho].
  - intros v. apply mspec_fo_pointwise. intros s mo [Es H].
    destruct H as [(U & -> & H) | (U & Hv & [(Hv0 & H) | (-> & H)])].
    + replace (- EISDIR_N =? 0) with false by reflexivity. apply mspec_fo_ret. intros s' mo' [-> ->].
      split; [exact H|]. left. split; [exact U|]. split; [reflexivity| exact Es].
    + replace (v =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hv0). apply mspec_fo_ret.
      intros s' mo' [-> ->]. split; [exact H|]. right. split; [exact U|]. split; [exact Hv| left; exact Es].
    + replace (0 =? 0) with true by reflexivity.
      eapply mspec_fo_bind with
        (Q1 := fun _ s' mo' => own_g X s' mo' /\ s' = set_ghost (gs_fds s0) (fs_remove (gs_fs s0) GZP) s0).
      * apply mspec_fo_upd'. intros s' mo' [-> ->]. rewrite Es. split; [|reflexivity].
        unfold own_g, set_ghost. cbn [gs_p gs_fds gs_fs]. exact H.
      * intros u. apply mspec_fo_ret. intros s' mo' [H' E']. split; [exact H'|]. right.
        split; [exact U|]. split; [exact Hv| right; exact E'].
Qed.

Lemma h_rmdir : forall X s0, gs_fds s0 = md_fds0 ->
  fs_under (gs_fs s0) GZP = false ->
  mspec_fo (fun s mo => s = s0 /\ own_g X s mo) (g_unlinkat GZIO_NAME AT_REMOVEDIR)
           (fun _ s mo => own_g X s mo /\ s = s0).
Proof.
  intros X s0 Hfds Hu. unfold g_unlinkat.
  eapply mspec_fo_bind; [apply mspec_fo_get|]. intros s1.
  apply mspec_fo_pointwise. intros s2 mo2 [-> (-> & Ho)].
  cbv zeta. fold GZP.
  replace (AT_REMOVEDIR =? AT_REMOVEDIR) with true by reflexivity.
  replace (unlink_guard s0 GZP true) with false
    by (unfold unlink_guard; rewrite Hfds, Hu, h_hasfile0; reflexivity).
  destruct (own_g_ghost _ _ _ Ho) as [EF EFS].
  eapply mspec_fo_bind with (Q1 := fun v s mo => s = s0 /\ v <> 0 /\ own_g X s mo).
  - apply mspec_fo_sys. intros s mo [-> ->].
    destruct (name_okb_spec GZP h_gzp_ok) as (Hsl & Hdr & Hl1 & Hl2).
    assert (Hsafe : nsafe (NUnlinkat GZP true) mo2).
    { cbn [nsafe]. split; [intros E; rewrite E in Hl1; cbn [length] in Hl1; lia|].
      split; [exact Hl2|]. split; [exact Hsl|]. split; [exact Hdr|].
      split; [rewrite EFS; exact Hu| exact I]. }
    split; [exact Hsafe|]. intros rsp mo' evs Hst.
    apply nstep_fo_unlinkat in Hst. unfold unlink_res_fo in Hst. cbv beta zeta in Hst. rewrite EFS, Hu in Hst.
    cbv iota in Hst.
    destruct (fs_lookup (gs_fs s0) GZP) as [d|]; cbv iota in Hst; injection Hst as E1 E2 E3; subst rsp mo' evs.
    + exists (- ENOTDIR). split; [apply h_dec_err; unfold ENOTDIR; lia|].
      split; [reflexivity|]. split; [unfold ENOTDIR; lia| exact Ho].
    + exists (- ENOENT). split; [apply h_dec_err; unfold ENOENT; lia|].
      split; [reflexivity|]. split; [unfold ENOENT; lia| exact Ho].
  - intros v. apply mspec_fo_pointwise. intros s mo (Es & Hv & H).
    replace (v =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hv).
    apply mspec_fo_ret. intros s' mo' [-> ->]. split; [exact H| exact Es].
Qed.

(** The driver's malloc at a fixed ghost. *)
Lemma h_malloc_k : forall X n F FS, 0 <= n ->
  mspec (own_k X F FS) (g_malloc n)
        (fun r s mo => match r with Some p => own_k (fst p :: X) F FS s mo | None => own_k X F FS s mo end).
Proof.
  intros X n F FS Hn. unfold g_malloc. eapply mspec_bind; [exact (g_raw_malloc_spec_k X n F FS Hn)|].
  intros [b|]; cbn beta iota.
  - unfold pick_z. eapply mspec_bind with (Q1 := fun _ s mo => own_k (b :: X) F FS s mo).
    + eapply mspec_bind; [apply mspec_pick|]. intros bs. apply mspec_ret. intros s mo [[H _] _]. exact H.
    + intros a. apply mspec_ret. intros s mo H. exact H.
  - apply mspec_ret. intros s mo H. exact H.
Qed.

End WithCeiling.

(* ------------------------------------------------------------------------- *)
(* The harness                                                               *)
(* ------------------------------------------------------------------------- *)

Section Harn.
Context {CE__ : Ceiling}.
Context {DS IS : Type}.
Context {ISI__ : ISInv IS}.
Variables (dblocks : DS -> list (gptr * Z)) (iblocks : IS -> list (gptr * Z)).
Variables (dsinv : bool -> DS -> Prop) (obound : gzst gptr DS IS -> Z).
Variable wcost : Z -> Z.
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Z -> Z -> Monad.M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : DS -> Monad.M GSt Z.
Variable i_init2 : Monad.M GSt (IS + Z).
Variable i_inflate : IS -> list Z -> Z -> Monad.M GSt (IS * Z * list Z * Z * option (list Z)).
Variable i_reset : IS -> IS.
Variable i_end : IS -> Monad.M GSt Z.
Variable gfuel : nat.
(** The adapter's line on stdout. *)
Variable out : list Z -> Monad.M GSt unit.
Local Notation gops := (gzops strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                               i_reset i_end).
Local Notation hops := (hzops out).
Local Notation G := (gzst gptr DS IS).
Local Notation h_own := (h_own dblocks iblocks dsinv obound).

(** The gz API's rows. *)
Hypothesis ROWS : api_rows dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset d_params
                    d_end i_init2 i_inflate i_reset i_end gfuel.
(** One row of [ROWS] ([r_putc] .. [r_close]). *)
Local Notation R f := (f dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset d_params
                         d_end i_init2 i_inflate i_reset i_end gfuel ROWS).
(** The harness's gzprintf texts are at most 80 bytes (gzprintf_s's premise). *)
Hypothesis PF80 : pf80 vsnprintf.
(** The adapter's line keeps the model side's assertion and the ghost. *)
Hypothesis OUT : forall X F FS l, (l = [48; 10] \/ l = [45; 49; 10]) ->
  mspec_fo (own_k X F FS) (out l) (fun _ => own_k X F FS).
(** The write cap. *)
Variables OB WMAX : Z.
Hypothesis OB0 : forall g : G, g_size g = 0 -> s_ain (g_strm g) = 0 -> g_seek g = 0 -> obound g <= OB.
Hypothesis WC : forall k, 0 <= k <= KMAX -> wcost k <= WMAX.
Hypothesis WMAX_nn : 0 <= WMAX.
Hypothesis CAP : OB + 3 * WMAX < WFILE_MAX.

Definition CAPV : Z := OB + 3 * WMAX.

(* ------------------------------------------------------------------------- *)
(* The steps on gzops / hzops                                                *)
(* ------------------------------------------------------------------------- *)

Lemma fo_gbind : forall {A B} (m : Monad.M GSt A) (f : A -> Monad.M GSt B) (P : @assn GSt) Q1 Q,
  mspec_fo P m Q1 -> (forall a, mspec_fo (Q1 a) (f a) Q) -> mspec_fo P (gbind gops m f) Q.
Proof. intros A B m f P Q1 Q H1 H2. exact (mspec_fo_bind m f P Q1 Q H1 H2). Qed.

Lemma fo_gret : forall {A} (a : A) (P : @assn GSt) (Q : A -> @assn GSt),
  (forall s mo, P s mo -> Q a s mo) -> mspec_fo P (gret gops a) Q.
Proof. intros A a P Q H. exact (mspec_fo_ret a P Q H). Qed.

Lemma fo_cell : forall (P : @assn GSt) i, mspec_fo P (h_vla_open hops i) (fun _ => P).
Proof.
  intros P i. apply mspec_fo_of. change (h_vla_open hops i) with (g_vla_open i). unfold g_vla_open.
  destruct i as [v|v|sz].
  - eapply mspec_bind; [apply mspec_pick|]. intros J. apply mspec_ret. intros s mo [H _]. exact H.
  - apply mspec_ret. auto.
  - eapply mspec_bind; [apply mspec_pick|]. intros J. apply mspec_ret. intros s mo [H _]. exact H.
Qed.

Lemma fo_cell_copy : forall (P : @assn GSt) v,
  mspec_fo P (h_vla_open hops (VCopy v)) (fun J s mo => P s mo /\ length J = length (vla_bytes v [])).
Proof.
  intros P v. apply mspec_fo_of. change (h_vla_open hops (VCopy v)) with (g_vla_open (VCopy v)).
  unfold g_vla_open.
  eapply mspec_bind; [apply mspec_pick|]. intros J. apply mspec_ret. intros s mo [H HL].
  split; [exact H|]. rewrite Nat2Z.id in HL. destruct (cell_okb v J); [exact HL| reflexivity].
Qed.

Lemma fo_cell_zero : forall (P : @assn GSt) v,
  mspec_fo P (h_vla_open hops (VZero v)) (fun J s mo => P s mo /\ J = vla_bytes v []).
Proof.
  intros P v. apply mspec_fo_of. change (h_vla_open hops (VZero v)) with (g_vla_open (VZero v)).
  unfold g_vla_open. apply mspec_ret. intros s mo H. split; [exact H| reflexivity].
Qed.

Lemma fo_close : forall (P : @assn GSt), mspec_fo P (h_vla_close hops) (fun _ => P).
Proof. intros P. exact (mspec_fo_ret tt P (fun _ => P) (fun s mo H => H)). Qed.

(** The sealed mkstemp through musl's open. *)
Lemma h_c_mkstemp : forall X s0, gs_fds s0 = md_fds0 ->
  mspec_fo (fun s mo => s = s0 /\ own_g X s mo) (c_open gops GZIO_NAME MKSTEMP_FLAGS MKSTEMP_MODE)
    (fun r s mo => own_g X s mo /\
       ((fs_under (gs_fs s0) GZP = false /\ r = inl 3 /\ s = open_ghost GZP MKF 3 s0)
        \/ (fs_under (gs_fs s0) GZP = true /\ (exists e, r = inr e) /\ s = s0))).
Proof.
  intros X s0 Hfds. unfold c_open.
  eapply fo_gbind; [exact (h_sys_mkstemp X s0 _ Hfds)|]. intros v. cbv beta.
  apply mspec_fo_pointwise. intros s mo (Ho & H).
  replace ((0 <=? v) && negb (Z.land MKSTEMP_FLAGS O_CLOEXEC =? 0)) with false
    by (destruct (0 <=? v); reflexivity).
  eapply fo_gbind with (Q1 := fun _ s' mo' => s' = s /\ mo' = mo); [apply fo_gret; intros s1 mo1 H1; exact H1|].
  intros u.
  apply fo_gret. intros s' mo' [-> ->]. split; [exact Ho|].
  destruct H as [(U & -> & ->)|(U & -> & ->)].
  - left. split; [exact U| split; reflexivity].
  - right. split; [exact U| split; [eexists; reflexivity| reflexivity]].
Qed.

Lemma h_c_close3 : forall X e s0, fd_lookup (gs_fds s0) (wz 3) = Some e ->
  mspec_fo (fun s mo => s = s0 /\ own_g X s mo) (c_close gops 3) (fun _ s mo => own_g X s mo /\ s = close_ghost 3 s0).
Proof.
  intros X e s0 Hl. unfold c_close.
  eapply fo_gbind; [apply mspec_fo_of; exact (h_close_in X 3 e s0 eq_refl Hl)|].
  intros r. cbv beta zeta. apply mspec_fo_pointwise. intros s mo (Ho & -> & ->).
  apply fo_gret. intros s' mo' [-> ->]. split; [exact Ho| reflexivity].
Qed.

Lemma h_c_close_neg : forall X s0, gs_fds s0 = md_fds0 ->
  mspec_fo (fun s mo => s = s0 /\ own_g X s mo) (c_close gops (-1))
           (fun _ s mo => own_g X s mo /\ gs_fds s = md_fds0 /\ gs_fs s = gs_fs s0).
Proof.
  intros X s0 Hfds. unfold c_close.
  eapply fo_gbind; [apply mspec_fo_of; exact (g_sys_close_spec_s X (-1) s0 (or_introl eq_refl))|].
  intros r. cbv beta zeta. apply mspec_fo_pointwise. intros s mo (Ho & [(_ & ->)|(_ & ->)]).
  - apply fo_gret. intros s' mo' [-> ->]. split; [exact Ho|]. unfold close_ghost. cbn [gs_fds gs_fs set_ghost].
    rewrite Hfds. split; [exact h_rem_neg| reflexivity].
  - apply fo_gret. intros s' mo' [-> ->]. split; [exact Ho| split; [exact Hfds| reflexivity]].
Qed.

(** Between calls: lps's starting table, a file system keeping both premises. *)
Definition hinv (Y : list bptr) : @assn GSt := fun s mo => own_g Y s mo /\ gs_fds s = md_fds0 /\ gz_fs_ok (gs_fs s).

(** musl's remove of the temp file, where no key lives under the name. *)
Lemma h_remove : forall X s0, gs_fds s0 = md_fds0 -> fs_under (gs_fs s0) GZP = false ->
  mspec_fo (fun s mo => s = s0 /\ own_g X s mo) (remove_path gops hops GZIO_NAME) (fun _ => hinv X).
Proof.
  intros X s0 Hfds Hu. unfold remove_path.
  eapply fo_gbind; [exact (h_unlink0 X s0 ltac:(rewrite Hfds; reflexivity) Hu)|]. intros r. cbv beta.
  apply mspec_fo_pointwise. intros s mo (Ho & [(U & -> & ->)|(U & Hr & Es)]).
  - rewrite Hu in U. discriminate U.
  - replace (r =? - EISDIR_N) with false by (symmetry; apply Z.eqb_neq; exact Hr).
    apply fo_gret. intros s' mo' [-> ->]. split; [exact Ho|].
    destruct Es as [->| ->]; cbn [gs_fds gs_fs set_ghost].
    + split; [exact Hfds| apply fsok_of_notunder; exact Hu].
    + split; [exact Hfds|]. apply fsok_of_notunder. rewrite h_under_remove. exact U.
Qed.

(* ------------------------------------------------------------------------- *)
(* Within a call                                                             *)
(* ------------------------------------------------------------------------- *)

Definition hci (Y : list bptr) (i : Z) (f : option G) : @assn GSt := fun s mo =>
  h_own Y CAPV f s mo /\
  match f with
  | None => gs_fds s = md_fds0 /\ fs_under (gs_fs s) GZP = false
  | Some g => g_fd g = 3 /\ fd_on s 3 GZP /\ (exists e, gs_fds s = fd_insert md_fds0 (wz 3) e)
              /\ fs_under (gs_fs s) GZP = false /\ gz_used g <= i * KMAX /\ - i <= x_pos (g_x g)
              /\ (g_mode g = GZ_WRITE -> flen s 3 + obound g <= OB + i * WMAX)
  end.

Lemma hci_mono : forall Y i j f s mo, 0 <= i <= j -> hci Y i f s mo -> hci Y j f s mo.
Proof.
  intros Y i j f s mo Hij [Ho Hc]. split; [exact Ho|]. destruct f as [g|]; [|exact Hc].
  destruct Hc as (H1 & H2 & H3 & H4 & H5 & H6 & H7).
  assert (i * WMAX <= j * WMAX) by (apply Z.mul_le_mono_nonneg_r; lia).
  split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|].
  split; [unfold KMAX in *; lia|]. split; [lia|]. intros Hw. specialize (H7 Hw). lia.
Qed.

(** One API row, from [hci] after [i] operations to [hci] after [i + 1]. *)
Lemma hci_api : forall {A} k (hd : option G -> A -> option G) m Y i f,
  api_s dblocks iblocks dsinv obound wcost k hd m -> 0 <= k <= KMAX -> 0 <= i <= 1 ->
  mspec_fo (hci Y i f) (m f) (fun r => hci Y (i + 1) (hd f r)).
Proof.
  intros A k hd m Y i f Hrow Hk Hi.
  apply mspec_fo_pointwise. intros s0 mo0 [Ho Hc].
  assert (Hiw : i * WMAX <= WMAX) by nia.
  eapply mspec_fo_conseq.
  - apply mspec_fo_of. apply (Hrow Y CAPV f GZP s0).
    + intros g ->. destruct Hc as (_ & _ & _ & _ & Hu & _). unfold gz_used in Hu. unfold POS_MAX, KMAX in *. lia.
    + intros g ->. destruct Hc as (_ & _ & _ & _ & _ & Hx & _). unfold POS_MAX. lia.
    + intros g ->. destruct Hc as (Hfd & Hon & _). rewrite Hfd. exact Hon.
    + intros g -> Hw. destruct Hc as (Hfd & _ & _ & _ & _ & _ & Hfl). rewrite Hfd. specialize (Hfl Hw).
      pose proof (WC k Hk). unfold CAPV. lia.
  - intros s mo [-> ->]. split; [reflexivity| exact Ho].
  - intros r s mo (Ho' & Hstep & Hgrow & Hmove & Hnull). split; [exact Ho'|].
    destruct f as [g|].
    + destruct Hc as (Hfd & Hon & (e0 & Ef0) & Hu0 & Hused & Hx & Hfl).
      destruct (hd (Some g) r) as [g'|] eqn:Ehd.
      * destruct (proj2 Hstep g g' eq_refl ltac:(first [exact Ehd | reflexivity])) as (Hm & Hfd' & Hused' & Hx').
        destruct (Hmove g eq_refl) as [HF HS]. rewrite Hfd in HF.
        split; [rewrite Hfd', Hfd; reflexivity|].
        assert (Htab : (exists e, gs_fds s = fd_insert md_fds0 (wz 3) e) /\ fd_on s 3 GZP).
        { destruct HF as [(e & He & EF)|EF].
          - split; [exists e; rewrite EF, Ef0; apply md_insert_insert|].
            exists e. split; [unfold gfd; rewrite EF; apply md_lookup_insert_same| exact He].
          - split; [exists e0; rewrite EF; exact Ef0|]. unfold fd_on, gfd in *. rewrite EF. exact Hon. }
        destruct Htab as [Htab Hon']. split; [exact Hon'|]. split; [exact Htab|].
        split; [destruct HS as [ES|(d & ES)]; rewrite ES; [exact Hu0| rewrite h_under_set; exact Hu0]|].
        split; [unfold KMAX in *; lia|]. split; [lia|].
        intros Hw. rewrite Hm in Hw.
        pose proof (Hgrow g g' eq_refl ltac:(first [exact Ehd | reflexivity]) Hw) as Hg.
        rewrite Hfd', Hfd in Hg. specialize (Hfl Hw). pose proof (WC k Hk). lia.
      * exfalso. pose proof (proj1 Hstep ltac:(first [exact Ehd | reflexivity])) as E. discriminate E.
    + destruct (Hnull eq_refl) as (Ehd & EF & ES). rewrite Ehd. destruct Hc as [Hf0 Hfs0].
      split; [rewrite EF; exact Hf0| rewrite ES; exact Hfs0].
Qed.

(** gzclose from [hci]: the table back at [md_fds0], the name no directory. *)
Lemma hci_close : forall Y i f, 0 <= i <= 2 ->
  mspec_fo (hci Y i f) (gzclose gops gfuel f)
           (fun _ s mo => own_g Y s mo /\ gs_fds s = md_fds0 /\ fs_under (gs_fs s) GZP = false).
Proof.
  intros Y i f Hi. apply mspec_fo_pointwise. intros s0 mo0 [Ho Hc].
  assert (Hiw : i * WMAX <= 2 * WMAX) by nia.
  eapply mspec_fo_conseq.
  - apply mspec_fo_of. apply (R r_close Y CAPV f GZP s0).
    + intros g ->. destruct Hc as (_ & _ & _ & _ & Hu & _). unfold gz_used in Hu. unfold POS_MAX, KMAX in *. lia.
    + intros g ->. destruct Hc as (Hfd & Hon & _). rewrite Hfd. exact Hon.
    + intros g -> Hw. destruct Hc as (Hfd & _ & _ & _ & _ & _ & Hfl). rewrite Hfd. specialize (Hfl Hw).
      pose proof (WC 0 ltac:(unfold KMAX; lia)). unfold CAPV. lia.
  - intros s mo [-> ->]. split; [reflexivity| exact Ho].
  - intros r s mo (Ho' & Hsome & Hnone). split; [exact Ho'|].
    destruct f as [g|].
    + destruct Hc as (Hfd & _ & (e0 & Ef0) & Hu0 & _). destruct (Hsome g eq_refl) as [EF ES].
      rewrite Hfd, Ef0 in EF. rewrite md_remove_insert in EF by exact h_lookup0. split; [exact EF|].
      destruct ES as [ES|(d & ES)]; rewrite ES; [exact Hu0| rewrite h_under_set; exact Hu0].
    + destruct Hc as [Hf0 Hfs0]. destruct (Hnone eq_refl) as [EF ES]. rewrite EF, ES. split; assumption.
Qed.

(** One decoded operation. *)
Lemma h_run_op : forall Y i f o, op_ok o -> 0 <= i <= 1 ->
  mspec_fo (hci Y i f) (run_op gops hops gfuel f o) (fun r => hci Y (i + 1) (fst r)).
Proof.
  intros Y i f o Ho Hi. unfold run_op. cbv beta zeta.
  pose proof PF80 as (PFD & PFF & PFC & PFS & PFT).
  destruct o; cbn [op_ok] in Ho.
  - (* GPutc *)
    eapply fo_gbind; [apply (hci_api 1 hd1 _ Y i f (R r_putc _)); unfold KMAX; lia|].
    intros [f' r']. cbn beta iota. apply fo_gret. intros s mo H. exact H.
  - (* GPuts *)
    eapply fo_gbind; [apply fo_cell_copy|]. intros J. cbn beta. apply mspec_fo_pure. intros HJ.
    eapply fo_gbind; [apply (hci_api _ hd1 _ Y i f (R r_puts _)); [| exact Hi]|].
    { unfold zlen, KMAX. pose proof (upto_nul_len J).
      match goal with H : v_size ?v <= 16 |- _ => pose proof (vla_len v) end. lia. }
    intros [f' r']. cbn beta iota.
    eapply fo_gbind; [apply fo_close|]. intros u. apply fo_gret. intros s mo H. exact H.
  - (* GFwrite *)
    eapply fo_gbind; [apply fo_cell_copy|]. intros J. cbn beta. apply mspec_fo_pure. intros HJ.
    destruct Ho as (Hsz & Hn & Hv).
    assert (Hb : sz * nitems <= zlen J) by (unfold zlen; rewrite HJ, vla_len_eq by nia; lia).
    eapply fo_gbind; [apply (hci_api _ hd1 _ Y i f (R r_fwrite J sz nitems ltac:(lia) ltac:(lia) Hb ltac:(nia)));
                      [unfold KMAX; nia| exact Hi]|].
    intros [f' r']. cbn beta iota.
    eapply fo_gbind; [apply fo_close|]. intros u. apply fo_gret. intros s mo H. exact H.
  - (* GRead *)
    eapply fo_gbind; [apply fo_cell|]. intros J. cbn beta.
    eapply fo_gbind; [apply (hci_api _ hd2 _ Y i f (R r_read sz ltac:(lia))); [unfold KMAX; lia| exact Hi]|].
    intros [[f' r'] x]. cbn beta iota.
    eapply fo_gbind; [apply fo_close|]. intros u. apply fo_gret. intros s mo H. exact H.
  - (* GSeek *)
    assert (Hp : forall x, x <= 256 -> x <= POS_MAX) by (intros x Hx; unfold POS_MAX; lia).
    eapply fo_gbind; [apply (hci_api _ hd1 _ Y i f (R r_seek _ _ (Hp _ Ho))); [unfold KMAX; lia| exact Hi]|].
    intros [f' r']. cbn beta iota. apply fo_gret. intros s mo H. exact H.
  - (* GTell *)
    apply fo_gret. intros s mo H. eapply hci_mono; [| exact H]. lia.
  - (* GGetc *)
    eapply fo_gbind; [apply (hci_api 1 hd1 _ Y i f (R r_getc)); unfold KMAX; lia|].
    intros [f' r']. cbn beta iota. apply fo_gret. intros s mo H. exact H.
  - (* GUngetc *)
    eapply fo_gbind; [apply (hci_api 1 hd1 _ Y i f (R r_ungetc _)); unfold KMAX; lia|].
    intros [f' r']. cbn beta iota. apply fo_gret. intros s mo H. exact H.
  - (* GGets *)
    eapply fo_gbind; [apply fo_cell|]. intros J. cbn beta.
    eapply fo_gbind; [apply (hci_api _ hd1 _ Y i f (R r_gets sz ltac:(lia))); [unfold KMAX; lia| exact Hi]|].
    intros [f' r']. cbn beta iota.
    eapply fo_gbind; [apply fo_close|]. intros u. apply fo_gret. intros s mo H. exact H.
  - (* GSetparams *)
    eapply fo_gbind; [apply (hci_api 0 hd1 _ Y i f (R r_setparams _ _ (proj1 Ho) (proj2 Ho))); unfold KMAX; lia|].
    intros [f' r']. cbn beta iota. apply fo_gret. intros s mo H. exact H.
  - (* GFlush *)
    eapply fo_gbind; [apply (hci_api 0 hd1 _ Y i f (R r_flush _)); unfold KMAX; lia|].
    intros [f' r']. cbn beta iota. apply fo_gret. intros s mo H. exact H.
  - (* GPrintfD *)
    eapply fo_gbind; [apply (hci_api 80 hd1 _ Y i f (R r_printf _ _ (fun o => PFD value o Ho))); unfold KMAX; lia|].
    intros [f' r']. cbn beta iota. apply fo_gret. intros s mo H. exact H.
  - (* GPrintfF *)
    eapply fo_gbind; [apply (hci_api 80 hd1 _ Y i f (R r_printf _ _ (fun o => PFF bits o Ho))); unfold KMAX; lia|].
    intros [f' r']. cbn beta iota. apply fo_gret. intros s mo H. exact H.
  - (* GPrintfC *)
    eapply fo_gbind; [apply (hci_api 80 hd1 _ Y i f (R r_printf _ _ (fun o => PFC c o Ho))); unfold KMAX; lia|].
    intros [f' r']. cbn beta iota. apply fo_gret. intros s mo H. exact H.
  - (* GPrintfS *)
    eapply fo_gbind; [apply fo_cell_copy|]. intros J. cbn beta. apply mspec_fo_pure. intros HJ.
    assert (HJ16 : zlen (upto_nul J) <= 16) by (unfold zlen; pose proof (upto_nul_len J); pose proof (vla_len v); lia).
    eapply fo_gbind; [apply (hci_api 80 hd1 _ Y i f (R r_printf _ _ (fun o => PFS _ o HJ16))); unfold KMAX; lia|].
    intros [f' r']. cbn beta iota.
    eapply fo_gbind; [apply fo_close|]. intros u. apply fo_gret. intros s mo H. exact H.
  - (* GPrintfFmt *)
    eapply fo_gbind; [apply fo_cell_zero|]. intros J. cbn beta. apply mspec_fo_pure. intros HJ.
    assert (HJ16 : zlen J <= 16) by (subst J; unfold zlen; pose proof (vla_len v); lia).
    eapply fo_gbind; [apply (hci_api 80 hd1 _ Y i f (R r_printf _ _ (fun o => PFT _ o HJ16))); unfold KMAX; lia|].
    intros [f' r']. cbn beta iota.
    eapply fo_gbind; [apply fo_close|]. intros u. apply fo_gret. intros s mo H. exact H.
  - (* GOffset *)
    eapply fo_gbind; [apply (hci_api 0 hd0 _ Y i f (R r_offset)); unfold KMAX; lia|].
    intros x. cbn beta. apply fo_gret. intros s mo H. exact H.
  - (* GRewind *)
    eapply fo_gbind; [apply (hci_api 0 hd1 _ Y i f (R r_rewind)); unfold KMAX; lia|].
    intros [f' r']. cbn beta iota. apply fo_gret. intros s mo H. exact H.
  - (* GEof *)
    apply fo_gret. intros s mo H. eapply hci_mono; [| exact H]. lia.
  - (* GDirect *)
    eapply fo_gbind; [apply (hci_api 0 hd1 _ Y i f (R r_direct)); unfold KMAX; lia|].
    intros [f' r']. cbn beta iota. apply fo_gret. intros s mo H. exact H.
  - (* GBuffer *)
    eapply fo_gbind; [apply (hci_api 0 hd1 _ Y i f (R r_buffer _ Ho)); unfold KMAX; lia|].
    intros [f' r']. cbn beta iota. apply fo_gret. intros s mo H. exact H.
  - (* GError *)
    apply fo_gret. intros s mo H. eapply hci_mono; [| exact H]. lia.
  - (* GClearerr *)
    eapply fo_gbind; [apply (hci_api 0 hdi _ Y i f (R r_clearerr)); unfold KMAX; lia|].
    intros f'. cbn beta. apply fo_gret. intros s mo H. exact H.
  - (* GFread *)
    eapply fo_gbind; [apply fo_cell|]. intros J. cbn beta.
    eapply fo_gbind; [apply (hci_api _ hd2 _ Y i f (R r_fread sz nitems ltac:(lia) ltac:(lia) ltac:(nia)));
                      [unfold KMAX; nia| exact Hi]|].
    intros [[f' r'] x]. cbn beta iota.
    eapply fo_gbind; [apply fo_close|]. intros u. apply fo_gret. intros s mo H. exact H.
  - (* GGetc_ *)
    eapply fo_gbind; [apply (hci_api 1 hd1 _ Y i f (R r_getc)); unfold KMAX; lia|].
    intros [f' r']. cbn beta iota. apply fo_gret. intros s mo H. exact H.
  - (* GClose *)
    eapply fo_gbind; [apply (hci_close Y i f); lia|]. intros [r1 r2]. cbn beta iota.
    apply fo_gret. intros s mo (Ho' & Hf & Hfs). split; [apply h_own_None; exact Ho'| split; assumption].
  - (* GVersion *)
    apply fo_gret. intros s mo H. eapply hci_mono; [| exact H]. lia.
  - (* GCompileFlags *)
    apply fo_gret. intros s mo H. eapply hci_mono; [| exact H]. lia.
  - (* GCrcTable *)
    apply fo_gret. intros s mo H. eapply hci_mono; [| exact H]. lia.
  - (* GZError *)
    apply fo_gret. intros s mo H. eapply hci_mono; [| exact H]. lia.
Qed.

Lemma h_run_ops : forall Y os i f, Forall op_ok os -> 0 <= i -> i + Z.of_nat (length os) <= 2 ->
  mspec_fo (hci Y i f) (run_ops gops hops gfuel f os) (fun r => hci Y 2 (fst r)).
Proof.
  intros Y os. induction os as [|o os IH]; intros i f Hok Hi Hl; cbn [run_ops].
  - apply fo_gret. intros s mo H. eapply hci_mono; [| exact H]. cbn [length Z.of_nat] in Hl. lia.
  - inversion Hok as [|? ? Ho Hos]; subst. cbn [length] in Hl. rewrite Nat2Z.inj_succ in Hl.
    eapply fo_gbind; [apply h_run_op; [exact Ho| lia]|]. intros [f' stop]. cbn beta iota.
    destruct stop.
    + apply fo_gret. intros s mo H. eapply hci_mono; [| exact H]. lia.
    + apply (IH (i + 1) f' Hos); lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* One call, the calls, the adapter                                          *)
(* ------------------------------------------------------------------------- *)


Lemma h_out : forall Y rc, rc = 0 \/ rc = -1 -> mspec_fo (hinv Y) (h_stdout hops (dec_line rc)) (fun _ => hinv Y).
Proof.
  intros Y rc Hrc. apply mspec_fo_pointwise. intros s mo (Ho & Hf & Hfs).
  eapply mspec_fo_conseq;
    [apply (OUT Y (gs_fds s) (gs_fs s) (dec_line rc)); destruct Hrc as [->| ->]; [left| right]; reflexivity| |].
  - intros s' mo' [-> ->]. split; [exact Ho| split; reflexivity].
  - intros _ s' mo' [Ho' [E1 E2]]. split; [exact Ho'|]. rewrite E1, E2. split; assumption.
Qed.

(* ------------------------------------------------------------------------- *)
(* The patched harness (GzM/MHarnessP)                                       *)
(* ------------------------------------------------------------------------- *)

(** One operation of the patched harness: [h_run_op]'s steps, with patch 03's zero-filled cells (cases 1, 2,
    11/3).  Every other case is [h_run_op]'s as it is: patch 01's one-byte minimum (cases 3, 8, 19) only resizes a
    cell nobody reads, so those cases are [run_op]'s up to conversion. *)
Lemma h_run_op_p : forall Y i f o, op_ok o -> 0 <= i <= 1 ->
  mspec_fo (hci Y i f) (run_op_p gops hops gfuel f o) (fun r => hci Y (i + 1) (fst r)).
Proof.
  intros Y i f o Ho Hi.
  destruct o; cbn [run_op_p]; try exact (h_run_op Y i f _ Ho Hi); cbv beta zeta; cbn [op_ok] in Ho.
  - (* GPuts *)
    eapply fo_gbind; [apply fo_cell_zero|]. intros J. cbn beta. apply mspec_fo_pure. intros HJ. subst J.
    eapply fo_gbind; [apply (hci_api _ hd1 _ Y i f (R r_puts _)); [| exact Hi]|].
    { unfold zlen, KMAX. pose proof (upto_nul_len (vla_bytes v [])). pose proof (vla_len v). lia. }
    intros [f' r']. cbn beta iota.
    eapply fo_gbind; [apply fo_close|]. intros u. apply fo_gret. intros s mo H. exact H.
  - (* GFwrite *)
    eapply fo_gbind; [apply fo_cell_zero|]. intros J. cbn beta. apply mspec_fo_pure. intros HJ. subst J.
    destruct Ho as (Hsz & Hn & Hv).
    assert (Hb : sz * nitems <= zlen (vla_bytes v [])) by (unfold zlen; rewrite vla_len_eq by nia; lia).
    eapply fo_gbind; [apply (hci_api _ hd1 _ Y i f (R r_fwrite _ sz nitems ltac:(lia) ltac:(lia) Hb ltac:(nia)));
                      [unfold KMAX; nia| exact Hi]|].
    intros [f' r']. cbn beta iota.
    eapply fo_gbind; [apply fo_close|]. intros u. apply fo_gret. intros s mo H. exact H.
  - (* GPrintfS *)
    pose proof PF80 as (_ & _ & _ & PFS & _).
    eapply fo_gbind; [apply fo_cell_zero|]. intros J. cbn beta. apply mspec_fo_pure. intros HJ. subst J.
    assert (HJ16 : zlen (upto_nul (vla_bytes v [])) <= 16)
      by (unfold zlen; pose proof (upto_nul_len (vla_bytes v [])); pose proof (vla_len v); lia).
    eapply fo_gbind; [apply (hci_api 80 hd1 _ Y i f (R r_printf _ _ (fun o => PFS _ o HJ16))); unfold KMAX; lia|].
    intros [f' r']. cbn beta iota.
    eapply fo_gbind; [apply fo_close|]. intros u. apply fo_gret. intros s mo H. exact H.
Qed.

Lemma h_run_ops_p : forall Y os i f, Forall op_ok os -> 0 <= i -> i + Z.of_nat (length os) <= 2 ->
  mspec_fo (hci Y i f) (run_ops_p gops hops gfuel f os) (fun r => hci Y 2 (fst r)).
Proof.
  intros Y os. induction os as [|o os IH]; intros i f Hok Hi Hl; cbn [run_ops_p].
  - apply fo_gret. intros s mo H. eapply hci_mono; [| exact H]. cbn [length Z.of_nat] in Hl. lia.
  - inversion Hok as [|? ? Ho Hos]; subst. cbn [length] in Hl. rewrite Nat2Z.inj_succ in Hl.
    eapply fo_gbind; [apply h_run_op_p; [exact Ho| lia]|]. intros [f' stop]. cbn beta iota.
    destruct stop.
    + apply fo_gret. intros s mo H. eapply hci_mono; [| exact H]. lia.
    + apply (IH (i + 1) f' Hos); lia.
Qed.

(* here stood the unpatched harness's run lemmas [h_fuzz_one], [h_run_calls], [h_target_run];
   they are gone because on model that run reaches unlinkat of an implied directory, so they are false,
   and no text used them. *)

(** One patched call: [h_fuzz_one]'s proof, the mode cell zero-filled; since patch 05 a failed mkstemp (a forced
    EISDIR here) returns 0 at once, and a created file is closed, then the rest runs from the empty file. *)
Lemma h_fuzz_one_p : forall Y d, Forall (fun b => 0 <= b < 256) d ->
  mspec_fo (hinv Y) (fuzz_one_p gops hops gfuel d) (fun rc s mo => hinv Y s mo /\ (rc = 0 \/ rc = -1)).
Proof.
  intros Y d Hd. destruct (dec_plan_ok d Hd) as [Hops Hlen].
  unfold fuzz_one_p.
  apply mspec_fo_pointwise. intros s0 mo0 (Ho & Hfds & Hfs).
  eapply fo_gbind;
    [eapply mspec_fo_pre; [exact (h_c_mkstemp Y s0 Hfds)| intros s mo [-> ->]; split; [reflexivity| exact Ho]]|].
  intros rfd. apply mspec_fo_pointwise. intros s1 mo1 (Ho1 & [(Um & -> & ->)|(Um & (e & ->) & ->)]); cbv beta iota.
  2: { apply fo_gret. intros s mo [-> ->]. split; [split; [exact Ho1| split; assumption]| left; reflexivity]. }
  (* the call carries "the name no directory" (Um), which the remove needs on *)
  eapply fo_gbind with (Q1 := fun _ s mo => (own_g Y s mo /\ gs_fds s = md_fds0 /\ fs_under (gs_fs s) GZP = false)
                                           /\ (forall dd, fs_lookup (gs_fs s) GZP = Some dd -> dd = [])).
  { eapply mspec_fo_conseq;
      [apply (h_c_close3 Y (open_entry GZP MKF) (open_ghost GZP MKF 3 s0));
       unfold open_ghost; cbn [gs_fds set_ghost]; rewrite Hfds; reflexivity
      | intros s mo [-> ->]; split; [reflexivity| exact Ho1]|].
    intros _ s mo [Ho2 ->]. split; [split; [exact Ho2| split]|].
    - unfold close_ghost, open_ghost. cbn [gs_fds set_ghost]. rewrite Hfds. apply md_remove_insert.
      exact h_lookup0.
    - unfold close_ghost, open_ghost. cbn [gs_fs set_ghost].
      change (open_fs (gs_fs s0) GZP MKF) with (fs_set (gs_fs s0) GZP []). rewrite h_under_set. exact Um.
    - intros dd. unfold close_ghost, open_ghost. cbn [gs_fs set_ghost].
      change (open_fs (gs_fs s0) GZP MKF) with (fs_set (gs_fs s0) GZP []).
      rewrite h_lookup_set_self. intros E. injection E as <-. reflexivity. }
  intros u. unfold fuzz_rest_p. cbv beta zeta.
  eapply fo_gbind; [apply fo_cell|]. intros m. cbv beta.
  apply mspec_fo_pointwise. intros s2 mo2 ((Ho2 & Hfds2 & Hfs2) & Hemp2).
  assert (Ha : 3 <= bv_unsigned (alloc_fd (gs_fds s2)) <= 4096).
  { rewrite Hfds2, h_alloc0. change (bv_unsigned (wz 3)) with 3. lia. }
  assert (Hob : forall g : G, g_size g = 0 -> s_ain (g_strm g) = 0 -> g_seek g = 0 -> obound g <= CAPV).
  { intros g Hs Hn Hk. pose proof (OB0 g Hs Hn Hk). unfold CAPV. lia. }
  pose proof (R r_open Y CAPV GZIO_NAME (upto_nul m) s2 h_gzp_ok h_gzn_bytes h_gzn_len Ha
                ltac:(rewrite Hfds2; reflexivity) Hemp2
                (proj1 (fsok_of_notunder _ Hfs2)) Hob CAP) as Hopen.
  eapply fo_gbind;
    [eapply mspec_fo_pre; [exact (mspec_fo_of _ _ _ Hopen)| intros s mo [-> ->]; split; [reflexivity| exact Ho2]]|].
  intros f. cbv beta. apply mspec_fo_pointwise. intros s3 mo3 (Ho3 & Hok & Hfs3 & Hsome & Hnone).
  fold GZP in Hfs3, Hsome.
  assert (Hci : hci Y 0 f s3 mo3).
  { split; [exact Ho3|]. destruct f as [g|].
    - destruct (Hsome g eq_refl) as (Hfd & Hon & (e & Ef) & Hu & Hsz & Hsk & Hfl).
      rewrite Hfds2, h_alloc0 in Hfd, Ef. change (bv_unsigned (wz 3)) with 3 in Hfd.
      destruct Hok as [_ Hok]. destruct (Hok g eq_refl) as [Hused Hx].
      split; [exact Hfd|]. split; [rewrite <- Hfd; exact Hon|]. split; [exists e; exact Ef|].
      split; [destruct Hfs3 as [E|(U & E)]; rewrite E; [exact Hu| rewrite h_under_set; exact Hu]|].
      split; [lia|]. split; [lia|].
      intros Hw. pose proof (proj2 Ho3) as Hh. apply h_ok_Some in Hh as (_ & Hwr & _).
      destruct (Hwr Hw) as [[Hfresh _] _]. destruct (Hfresh Hsz) as [Hain _].
      pose proof (OB0 g Hsz Hain Hsk). rewrite Hfd in Hfl. lia.
    - split; [rewrite (Hnone eq_refl); exact Hfds2|].
      destruct Hfs3 as [E|(U & E)]; rewrite E; [exact Hfs2| rewrite h_under_set; exact U]. }
  eapply fo_gbind;
    [eapply mspec_fo_pre; [apply (h_run_ops_p Y (p_ops (dec_plan d)) 0 f Hops); lia| intros s mo [-> ->]; exact Hci]|].
  intros [f' stop]. cbv beta iota.
  eapply fo_gbind; [apply (hci_close Y 2 f'); lia|]. intros r. cbv beta.
  apply mspec_fo_pointwise. intros s4 mo4 (Ho4 & Hfds4 & Hfs4).
  eapply fo_gbind;
    [eapply mspec_fo_pre; [exact (h_remove Y s4 Hfds4 Hfs4)| intros s mo [-> ->]; split; [reflexivity| exact Ho4]]|].
  intros r2. cbv beta.
  eapply fo_gbind; [apply fo_close|]. intros u2.
  apply fo_gret. intros s mo H. split; [exact H|]. destruct stop; [right| left]; reflexivity.
Qed.

Lemma h_run_calls_p : forall Y d n bad, Forall (fun b => 0 <= b < 256) d ->
  mspec_fo (hinv Y) (run_calls_p gops hops gfuel d n bad) (fun _ => hinv Y).
Proof.
  intros Y d n. induction n as [|n IH]; intros bad Hd; cbn [run_calls_p].
  - apply fo_gret. auto.
  - eapply fo_gbind; [apply h_fuzz_one_p; exact Hd|]. intros rc. cbv beta.
    apply mspec_fo_pure. intros Hrc.
    eapply fo_gbind; [apply h_out; exact Hrc|]. intros u. apply IH. exact Hd.
Qed.

(** The patched run: [h_target_run]'s proof over [h_run_calls_p]. *)
Lemma h_target_run_p : forall X d cfg FS, gz_fs_ok FS -> Forall (fun b => 0 <= b < 256) d ->
  mspec_fo (fun s mo => lownA own_g X s mo /\ ghost_is md_fds0 FS s) (target_run_p gops hops gfuel d cfg)
           (fun _ => lownA own_w X).
Proof.
  intros X d cfg FS Hfs Hd. unfold target_run_p. cbv zeta.
  apply mspec_fo_pointwise. intros s0 mo0 [(Y & Ho) [Ef Efs]].
  eapply fo_gbind with (Q1 := fun a s mo => match a with
                                            | None => own_g (Y ++ X) s mo
                                            | Some None => hinv (Y ++ X) s mo
                                            | Some (Some q) => hinv (fst q :: Y ++ X) s mo
                                            end).
  - destruct (zlen d =? 0); cbv iota.
    + apply fo_gret. intros s mo [-> ->]. split; [exact Ho| split; [exact Ef| rewrite Efs; exact Hfs]].
    + eapply fo_gbind.
      { eapply mspec_fo_pre; [apply mspec_fo_of; apply (h_malloc_k (Y ++ X) (zlen d) md_fds0 FS);
                              unfold zlen; lia|].
        intros s mo [-> ->]. split; [exact Ho| split; assumption]. }
      intros [q|]; cbv beta iota; apply fo_gret; intros s mo [H [E1 E2]].
      * split; [exact H| split; [exact E1| rewrite E2; exact Hfs]].
      * exact H.
  - intros [[q|]|]; cbv beta iota.
    + eapply fo_gbind; [apply h_run_calls_p; exact Hd|]. intros bad.
      eapply fo_gbind; [eapply mspec_fo_pre; [apply mspec_fo_of, (g_free_spec (Y ++ X) q)| intros s mo [H _]; exact H]|].
      intros u. apply fo_gret. intros s mo H. exists Y. apply own_g_w. exact H.
    + eapply fo_gbind; [apply h_run_calls_p; exact Hd|]. intros bad.
      eapply fo_gbind; [apply mspec_fo_of, g_free_none_spec|]. intros u.
      apply fo_gret. intros s mo (H & _). exists Y. apply own_g_w. exact H.
    + apply fo_gret. intros s mo H. exists Y. apply own_g_w. exact H.
Qed.

(** MDriver's [Hrun] at the instance, under GzSt's two named premises: GzProg's [run_g], which on the patched tree
 is [target_run_p] ([h_target_run_p]); on the
    issued plain image it was the issued [target_run]. *)
Theorem gz_hrun : forall X cfg payload FS, gzio_name_ok FS /\ gzio_name_canon FS ->
  Forall (fun b => 0 <= b < 256) payload ->
  mspec_fo (fun s mo => lownA own_g X s mo /\ ghost_is md_fds0 FS s) (run_g gops hops gfuel cfg payload)
           (fun _ => lownA own_w X).
Proof. intros X cfg payload FS Hfs Hd. unfold run_g. exact (h_target_run_p X payload [cfg] FS Hfs Hd). Qed.

End Harn.
