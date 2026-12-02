(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import MState ITree Nodes Decode RelSpec RelSpecF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioNodes GzioNodesFO.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzH Require Import GzioNodesMF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzM Require Import MRel MSoundW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzEq Require Import GzRef PDW PDNodes PDPaths PDSound PDSoundF.
Import ListNotations.
Import OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.ITree.Exc.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* The stack cells                                                           *)
(* ------------------------------------------------------------------------- *)

(** A cell of at least one byte is [v_size] bytes long (GzM/MHarness's [vla_len_eq]). *)
Lemma vla_len_eq_h : forall v, 1 <= v_size v -> length (vla_bytes v []) = Z.to_nat (v_size v).
Proof.
  intros v H. unfold vla_bytes. cbv zeta. rewrite length_app.
  replace (1 <=? v_size v) with true by (symmetry; apply Z.leb_le; lia). cbn [length].
  rewrite firstn_length_le; [lia|]. rewrite !length_app, repeat_length. lia.
Qed.

Lemma RMi_vla_zero : forall v,
  RMi (fun s1 s2 => s1 = s2 /\ (1 <= v_size v -> zlen s1 = v_size v)) (g_vla_open (VZero v)) (r_vla_open (VZero v)).
Proof.
  intros v. change (RMi (fun s1 s2 => s1 = s2 /\ (1 <= v_size v -> zlen s1 = v_size v))
                        (mret (vla_bytes v [])) (mret (vla_bytes v []))).
  apply RMi_ret. split; [reflexivity|]. intros H. unfold zlen. rewrite vla_len_eq_h by exact H. lia.
Qed.

Lemma RMi_vla_none : forall n, RMi (fun _ _ => True) (g_vla_open (VNone n)) (r_vla_open (VNone n)).
Proof.
  intros n s mo w rs tr a s' mo' w' HS Hp. cbn in Hp.
  destruct Hp as [bs (E & -> & -> & ->)]. injection E as <- <-.
  exists (repeat 0 (Z.to_nat n)), rs. split; [reflexivity|]. split; [exact I|].
  split; [reflexivity|]. split; [reflexivity| exact HS].
Qed.

Lemma RMi_vla_close : RMi (fun (_ : unit) (_ : unit) => True) g_vla_close (mret tt).
Proof. change (RMi (fun (_ : unit) (_ : unit) => True) (mret tt) (mret tt)). apply RMi_ret. exact I. Qed.

(* ------------------------------------------------------------------------- *)
(* unlinkat of the temp file's name                                          *)
(* ------------------------------------------------------------------------- *)

(** The reference's unlinkat, case by case. *)
Lemma rpure_unlinkat : forall path flags rs, rpure (r_unlinkat path flags) rs =
  (let p := bytes_of path in let rmdir := flags =? AT_REMOVEDIR in
   if fs_under (r_fs rs) p then
     (if rmdir then (if fs_entry_under (r_fs rs) p then Some (- ENOTEMPTY, rs) else None) else Some (- EISDIR_N, rs))
   else match fs_lookup (r_fs rs) p with
        | None => Some (- ENOENT, rs)
        | Some _ =>
            if rmdir then Some (- ENOTDIR, rs)
            else if fd_names_path (r_fds rs) p then None
            else match r_w rs with
                 | true :: w0 => Some (- ENOMEM, rs_w w0 rs)
                 | [] => Some (0, rs_fs (fs_remove (r_fs rs) p) rs)
                 | false :: w0 => Some (0, rs_fs (fs_remove (r_fs (rs_w w0 rs)) p) (rs_w w0 rs))
                 end
        end).
Proof.
  intros path flags rs. unfold r_unlinkat, rpure. cbv beta iota zeta delta [mbind mget ebind bind r_bit fst snd].
  destruct (fs_under (r_fs rs) (bytes_of path)); destruct (flags =? AT_REMOVEDIR);
    try destruct (fs_entry_under (r_fs rs) (bytes_of path)); try destruct (fs_lookup (r_fs rs) (bytes_of path));
    try destruct (fd_names_path (r_fds rs) (bytes_of path)); try destruct (r_w rs) as [|[|] w0]; reflexivity.
Qed.

Lemma unlinkat_errnos_not_eisdir : forall e, In e unlinkat_errnos -> - e <> - EISDIR_N.
Proof.
  intros e He. unfold unlinkat_errnos, ENOMEM, EACCES, EPERM, EROFS, EBUSY, EISDIR_N in *.
  repeat (destruct He as [<- | He]; [discriminate|]). destruct He.
Qed.

(** A key's removal adds no directory. *)
Lemma fsu_remove_le : forall fs p q, fs_under (fs_remove fs p) q = true -> fs_under fs q = true.
Proof.
  induction fs as [|[k d] r IH]; intros p q H; cbn [fs_remove] in H; [discriminate H|]. cbn [fs_under].
  destruct (path_eqb p k).
  - rewrite H, orb_true_r. reflexivity.
  - cbn [fs_under] in H. apply orb_true_iff in H as [H|H]; [rewrite H; reflexivity|].
    rewrite (IH p q H), orb_true_r. reflexivity.
Qed.

Lemma names_remove : forall FS p, fs_under FS (bytes_of GZIO_NAME) = false ->
  gzio_name_ok (fs_remove FS p) /\ gzio_name_canon (fs_remove FS p).
Proof.
  intros FS p Hu. unfold gzio_name_ok, gzio_name_canon.
  split; intros H; rewrite (fsu_remove_le _ _ _ H) in Hu; discriminate Hu.
Qed.

(** unlinkat(name, 0): -EISDIR on both sides or on neither. *)
Lemma RMi_unlink0 : RMi (fun r1 r2 => r1 <> - EISDIR_N /\ (r1 = - EISDIR_N <-> r2 = - EISDIR_N))
  (g_unlinkat GZIO_NAME 0) (r_unlinkat GZIO_NAME 0).
Proof.
  intros s mo w rs tr a s' mo' w' HS Hp. unfold g_unlinkat in Hp. apply wpathP_mget_bind in Hp. cbv zeta in Hp.
  replace (0 =? AT_REMOVEDIR) with false in Hp by reflexivity.
  destruct (unlink_guard s (bytes_of GZIO_NAME) false) eqn:Eg; [destruct (wpathP_munr _ _ _ _ _ _ _ _ Hp)|].
  destruct (wpathP_msys_bind _ _ _ _ _ _ _ _ _ _ _ Hp) as (rsp & v & mo1 & evs & tr' & _ & Hst & Hd & -> & Hk).
  pose proof HS as ((Hfd & Hfs & Hok & Hcn) & Hrfd & Hrfs & Hrw).
  unfold unlink_guard in Eg. cbv beta iota in Eg. rewrite Hfd in Eg.
  rewrite rpure_unlinkat. cbv zeta. replace (0 =? AT_REMOVEDIR) with false by reflexivity.
  rewrite Hrfs, Hrfd.
  destruct (fs_under (m_fs mo) (bytes_of GZIO_NAME)) eqn:Hu.
  - (* an implied directory: the model leaves it unmodeled (fail closed), so the model step is not Ok here *)
    cbn [nstep] in Hst. unfold unlink_res in Hst. cbv zeta in Hst. rewrite Hu in Hst. cbv beta iota in Hst.
    discriminate Hst.
  - destruct (fs_lookup (m_fs mo) (bytes_of GZIO_NAME)) as [d|] eqn:El.
    + (* the file: refused, or removed *)
      first [ rewrite Eg | rewrite (proj2 (proj1 (Bool.orb_false_iff _ _) Eg)) ].
      rewrite Hrw.
      assert (Hr : fs_refusable (NUnlinkat (bytes_of GZIO_NAME) false) mo = true)
        by (cbn [fs_refusable]; rewrite Hu, El; first [rewrite Eg | rewrite (proj2 (proj1 (Bool.orb_false_iff _ _) Eg)) | idtac]; reflexivity).
      rewrite Hr in Hk. destruct Hk as [Hb Hk].
      destruct (refused (NUnlinkat (bytes_of GZIO_NAME) false) mo rsp) eqn:Ef.
      * destruct (refused_refusal _ _ _ _ _ Hst Ef) as (e & Hin & -> & -> & ->).
        cbn [fs_errs fs_node_errnos] in Hin. pose proof (unlinkat_errnos_range e Hin) as He.
        rewrite dec_rz_err in Hd by exact He. injection Hd as <-.
        replace (- e =? 0) with false in Hk by (symmetry; apply Z.eqb_neq; lia).
        destruct (wpathP_mret _ _ _ _ _ _ _ _ _ Hk) as (-> & -> & -> & -> & ->).
        destruct w as [|b0 w0]; [discriminate Hb|]. cbn [hd tl] in Hb |- *. subst b0.
        eexists _, _. split; [reflexivity|].
        split; [split; [exact (unlinkat_errnos_not_eisdir e Hin)|]; split; intros H; exfalso;
                [exact (unlinkat_errnos_not_eisdir e Hin H) | unfold ENOMEM, EISDIR_N in H; discriminate H]|].
        split; [reflexivity|]. split; [reflexivity| apply SR_w with (w := true :: w0); exact HS].
      * apply (unrefused_fo _ _ _ _ _ Hst) in Ef. apply nstep_fo_unlinkat in Ef.
        unfold unlink_res_fo in Ef. cbv zeta in Ef. rewrite Hu, El in Ef. first [rewrite Eg in Ef | rewrite (proj2 (proj1 (Bool.orb_false_iff _ _) Eg)) in Ef | idtac]. cbv beta iota in Ef.
        apply Ok_inj in Ef as (-> & -> & ->).
        change (mkEffect (Z_to_bv 64 0) [] []) with (eff0 (Z_to_bv 64 0)) in Hd.
        rewrite dec_rz_val in Hd by (try lia; reflexivity). injection Hd as <-.
        cbn [Z.eqb] in Hk. apply wpathP_mupd_bind in Hk.
        destruct (wpathP_mret _ _ _ _ _ _ _ _ _ Hk) as (-> & -> & -> & -> & ->).
        destruct (names_remove (m_fs mo) (bytes_of GZIO_NAME) Hu) as [N1 N2].
        destruct w as [|b0 w0]; [| cbn [hd] in Hb; subst b0];
          (eexists _, _; split; [reflexivity|];
           split; [split; [first [unfold EISDIR_N; lia | intros H; unfold EISDIR_N in H; discriminate H]
                          | split; intros; assumption]|];
           split; [reflexivity|]; split; [reflexivity|];
           unfold SR, call_pre_g, unlink_fs, rs_fs, rs_w; cbn [gs_fds gs_fs set_ghost r_fds r_fs r_w tl];
           rewrite ?m_fds_with_fs, ?m_fs_with_fs, ?Hfd, ?Hfs, ?Hrfd, ?Hrfs;
           repeat split; first [reflexivity | assumption]).
    + (* no such file: -ENOENT on both sides *)
      cbn [nstep] in Hst. unfold unlink_res in Hst. cbv zeta in Hst. rewrite Hu, El in Hst. cbv beta iota in Hst.
      apply Ok_inj in Hst as (-> & -> & ->).
      cbn [fs_refusable] in Hk. rewrite Hu, El in Hk. cbn [negb andb] in Hk.
      change (mkEffect (errno_ret ENOENT) [] []) with (efferr ENOENT) in Hd.
      rewrite dec_rz_err in Hd by (unfold ENOENT; lia). injection Hd as <-.
      replace (- ENOENT =? 0) with false in Hk by reflexivity.
      destruct (wpathP_mret _ _ _ _ _ _ _ _ _ Hk) as (-> & -> & -> & -> & ->).
      eexists _, _. split; [reflexivity|].
      split; [split; [first [unfold ENOENT, EISDIR_N; lia | intros H; unfold ENOENT, EISDIR_N in H; discriminate H]
                     | split; intros; assumption]|].
      split; [reflexivity|]. split; [reflexivity| exact HS].
Qed.

(** musl's remove of the temp file's name (GzioHarness's [remove_path] at [gzops] / [refops]). *)
Lemma RMi_remove : RMi (fun (_ : Z) (_ : Z) => True)
  (mbind (g_unlinkat GZIO_NAME 0)
         (fun r => if r =? - EISDIR_N then g_unlinkat GZIO_NAME AT_REMOVEDIR else mret r))
  (mbind (r_unlinkat GZIO_NAME 0)
         (fun r => if r =? - EISDIR_N then r_unlinkat GZIO_NAME AT_REMOVEDIR else mret r)).
Proof.
  eapply RMi_bind; [exact RMi_unlink0|]. intros a b [Hna Hab].
  destruct (a =? - EISDIR_N) eqn:Ea, (b =? - EISDIR_N) eqn:Eb.
  - (* the plain side never answers -EISDIR (RMi_unlink0), so the rmdir is never run *)
    exfalso. apply Z.eqb_eq in Ea. exact (Hna Ea).
  - exfalso. apply Z.eqb_eq in Ea. apply Hab in Ea. apply Z.eqb_neq in Eb. exact (Eb Ea).
  - exfalso. apply Z.eqb_eq in Eb. apply Hab in Eb. apply Z.eqb_neq in Ea. exact (Ea Eb).
  - apply RMi_ret. exact I.
Qed.
