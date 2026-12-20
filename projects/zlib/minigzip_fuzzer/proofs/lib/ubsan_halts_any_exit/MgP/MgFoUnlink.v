(** * MgP.MgFoUnlink — at forced_only, unlink(IN_NAME) removes the name (2026-11-24, NEW)

    MgS3C's TD_unlink asks, beside the two facts MgT.TdNodes.tdW_unlink gives on every path, that a name whose read
    open bound a file binds nothing after the unlink.  That holds at [Run.forced_only_cfg] only: at the full relation
    an injected ENOMEM keeps the name.  Here it is a partial fact over [GzH.GzioNodesFO.nstep_fo]:
    - Run.valid_input's [Fs.standard_root_present] makes "/" and "/tmp" folders; with both folders, the unlink's
      parent walk of IN_NAME follows no link ([Mg3.MgFsFacts.pwalk_tmp_dir]), so the walk adds only ENOMEM and
      EACCES ([Mg3.MgFsFacts.uerrs_tmp_dir]); with the arm's errnos ([unlinkat_errnos]) they are injected, and a
      safe unlinkat at forced_only answers none of them ([GzioNodesFO.nstep_fo_unlinkat_no_refusal]);
    - a read open of IN_NAME that binds a file found a file or a link under "                        "
      ([ot_rd_in_file]); the unlink arm's only other answer there is 0, which removes that key;
    - after the removal the read open binds nothing ([ot_rd_in_gone]).
    [unlinkW_in_fo] is the partial fact (MgP.MgTdF's [mpart_fo]).  No Axiom, no Admitted. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState ITree Nodes Decode RelSpec RelSpecF Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad MSafe Prog KStep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes GzioNodesFO.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require GzioHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzGhost GzStW GzOpenMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MOwn MFile.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgFsFacts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgT Require TdNodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgP Require Import MgTdF.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Local Notation pIN := (bytes_of (sealZ IN_NAME)).

(** IN_NAME's last component, "minigzip_fuzzer.out", and its key. *)
Definition cIN : path := last (path_split pIN) [].
Definition kIN : path := child_key tmp_dir cIN.

Lemma in_abs : path_absolute pIN = true. Proof. vm_compute. reflexivity. Qed.
Lemma in_start : resolve_start root pIN = root. Proof. vm_compute. reflexivity. Qed.
Lemma in_split : path_split pIN = [[]; cTMP; cIN]. Proof. vm_compute. reflexivity. Qed.
Lemma in_ne : comp_nonempty cIN = true. Proof. vm_compute. reflexivity. Qed.
Lemma in_kind : comp_kind cIN = LastNorm. Proof. vm_compute. reflexivity. Qed.
Lemma in_out : at_outside tmp_dir cIN = false. Proof. vm_compute. reflexivity. Qed.
Lemma in_long : norm_too_long cIN = false. Proof. vm_compute. reflexivity. Qed.
Lemma in_last : path_last_kind pIN = LastNorm. Proof. vm_compute. reflexivity. Qed.
Lemma in_tmp : RelSpecT.tmp_okp pIN = true. Proof. vm_compute. reflexivity. Qed.
Lemma in_ne_root : path_eqb root kIN = false. Proof. vm_compute. reflexivity. Qed.
Lemma in_ne_tmp : path_eqb tmp_dir kIN = false. Proof. vm_compute. reflexivity. Qed.

(** The read walk of IN_NAME, when the entry under its key is no link. *)
Lemma rwalk_in : forall fs, fs_lookup fs root = Some EDir -> fs_lookup fs tmp_dir = Some EDir ->
  (forall b, fs_lookup fs kIN <> Some (ELink b)) ->
  gres (WalkFull true false) fs pIN = match fs_lookup fs kIN with Some e => RFound kIN e | None => RMissing tmp_dir cIN end.
Proof. intros fs Hr Ht Hl. exact (rwalk_tmp_dir fs pIN cIN in_start in_split in_ne in_kind in_out Hr Ht Hl). Qed.

(** A read open of IN_NAME that binds a file found a file or a link under IN_NAME's key. *)
Lemma ot_rd_in_file : forall fs i fs', fs_lookup fs root = Some EDir -> fs_lookup fs tmp_dir = Some EDir ->
  open_target fs pIN 0 = Some (FdFile i (Z_to_bv 64 0), fs') ->
  fs_lookup fs kIN = Some (EFile i) \/ exists b, fs_lookup fs kIN = Some (ELink b).
Proof.
  intros fs i fs' Hr Ht H.
  destruct (fs_lookup fs kIN) as [[i'| |dk|b]|] eqn:E; [| | | right; exists b; reflexivity|].
  all: assert (NL : forall b0, fs_lookup fs kIN <> Some (ELink b0)) by (intros b0; rewrite E; discriminate).
  all: unfold open_target, open_res in H; rewrite md0 in H; cbn [Z.eqb] in H; rewrite (rwalk_in fs Hr Ht NL), E in H.
  - injection H as -> _. left. reflexivity.
  - discriminate H.
  - destruct dk; discriminate H.
  - discriminate H.
Qed.

(** With nothing under IN_NAME's key, a read open of IN_NAME binds nothing. *)
Lemma ot_rd_in_gone : forall fs, fs_lookup fs root = Some EDir -> fs_lookup fs tmp_dir = Some EDir ->
  fs_lookup fs kIN = None -> open_target fs pIN 0 = None.
Proof.
  intros fs Hr Ht E.
  assert (NL : forall b0, fs_lookup fs kIN <> Some (ELink b0)) by (intros b0; rewrite E; discriminate).
  unfold open_target, open_res. rewrite md0. cbn [Z.eqb]. rewrite (rwalk_in fs Hr Ht NL), E. reflexivity.
Qed.

(** An injected errno of the unlink arm is refused by the filter. *)
Lemma unlinkat_errnos_in : forall er, In er unlinkat_errnos ->
  ret_in_errnos unlinkat_errnos (eff_ret (efferr_r er)) = true.
Proof.
  intros er H. unfold unlinkat_errnos in H. cbn [In] in H.
  repeat (destruct H as [<- | H]; [vm_compute; reflexivity|]). destruct H.
Qed.

Section WithCeiling.
Context {CE__ : Ceiling}.

(** THE PARTIAL FACT: at forced_only, after unlink(IN_NAME), a name whose read open bound a file binds nothing. *)
Lemma unlinkW_in_fo : forall X s0,
  fs_lookup (gs_fs s0) root = Some EDir -> fs_lookup (gs_fs s0) tmp_dir = Some EDir -> fs_sorted (gs_fs s0) = true ->
  mpart_fo (fun s mo => s = s0 /\ own_g X s mo) (g_unlinkatW (sealZ IN_NAME) 0)
    (fun _ s _ => forall i, open_target (gs_fs s0) pIN 0 = Some (FdFile i (Z_to_bv 64 0), gs_fs s0) ->
                  open_target (gs_fs s) pIN 0 = None).
Proof.
  intros X s0 Hr Ht Hso. unfold g_unlinkatW, unlink_guardW.
  eapply mpart_fo_bind; [apply mpart_fo_get|]. intros s1.
  apply mpart_fo_pointwise. intros s2 mo2 [-> (-> & Ho)].
  cbv zeta. replace (0 =? GzioHarness.AT_REMOVEDIR) with false by reflexivity.
  destruct (unlink_guard s0 pIN false) eqn:Hg.
  { intros s mo _. exact I. }
  destruct (own_g_ghost _ _ _ Ho) as [EF EFS].
  pose proof (gres_parent_tmp_dir (gs_fs s0) pIN cIN in_start in_split in_ne in_kind in_out Hr Ht) as GP.
  fold kIN in GP.
  eapply mpart_fo_bind with (Q1 := fun v s mo => s = s0 /\
      ((exists i, open_target (gs_fs s0) pIN 0 = Some (FdFile i (Z_to_bv 64 0), gs_fs s0)) -> v = 0)).
  - apply mpart_fo_sys. intros s mo [-> ->] rsp mo' evs Hst.
    destruct (dec_rz zero_ok rsp) as [v|] eqn:Hd; [|exact I]. split; [reflexivity|]. intros (i & Hi).
    assert (Hsafe : nsafe (NUnlinkat pIN false) mo2).
    { cbn [nsafe]. pose proof Hg as Hg'. unfold unlink_guard in Hg'.
      apply orb_false_iff in Hg' as [Hg' Hm]. apply orb_false_iff in Hg' as [Hr0 _].
      split; [exact Hr0|]. split; [exact (RelSpecT.tmp_okp_nonempty _ in_tmp)|].
      split; [exact (RelSpecT.tmp_okp_len _ in_tmp)|].
      rewrite (ures_of_abs mo2 pIN in_abs), EFS.
      destruct (gres_parent (gs_fs s0) pIN) as [[r lk] ts].
      destruct r as [k [i0| |d|lb]| | | | | |]; cbn in Hm |- *; try exact I; discriminate Hm. }
    pose proof (nstep_fo_unlinkat_no_refusal _ _ _ _ _ _ Hsafe Hst) as Hnr.
    apply nstep_fo_sub in Hst. cbn [nstep unlink_res] in Hst. destruct Hst as [_ Hst]. unfold urel in Hst.
    destruct Hst as [(e & Hin & Hrs & _) | Harm].
    + exfalso.
      rewrite (uerrs_tmp_dir mo2 pIN cIN in_abs in_split in_ne in_last in_long) in Hin by (rewrite EFS; assumption).
      destruct Hin as [<- | [<- | []]]; subst rsp; vm_compute in Hnr; discriminate Hnr.
    + rewrite (ures_of_abs mo2 pIN in_abs), EFS, GP in Harm. cbv beta iota zeta in Harm.
      destruct (ot_rd_in_file _ _ _ Hr Ht Hi) as [Ef | (b & Eb)].
      * rewrite Ef in Harm. cbn [unlink_arm_rel unlink_nonnorm_errno last_slash comps_done comps_trailing forallb andb] in Harm.
        destruct Harm as [(er & Her & Hrs & _) | (Hrs & _)].
        -- exfalso. subst rsp. rewrite (unlinkat_errnos_in er Her) in Hnr. discriminate Hnr.
        -- subst rsp. vm_compute in Hd. injection Hd as <-. reflexivity.
      * rewrite Eb in Harm. cbn [unlink_arm_rel unlink_nonnorm_errno last_slash comps_done comps_trailing forallb andb] in Harm.
        destruct Harm as [(er & Her & Hrs & _) | (Hrs & _)].
        -- exfalso. subst rsp. rewrite (unlinkat_errnos_in er Her) in Hnr. discriminate Hnr.
        -- subst rsp. vm_compute in Hd. injection Hd as <-. reflexivity.
  - intros v. apply mpart_fo_pointwise. intros s mo [-> Hv].
    destruct (v =? 0) eqn:E0.
    + eapply mpart_fo_bind.
      { apply (mpart_fo_upd' _ (fun _ s' _ => s' = set_ghost (gs_fds s0) (unlink_fs (gs_fs s0) pIN false) s0)).
        intros s' mo' [-> _]. reflexivity. }
      intros u. apply mpart_fo_ret. intros s' mo' -> i Hi. cbn [gs_fs set_ghost].
      unfold unlink_fs. rewrite GP.
      assert (Hrk : forall fs', (forall q, path_eqb q kIN = false -> fs_lookup fs' q = fs_lookup (gs_fs s0) q) ->
                    fs_lookup fs' kIN = None -> open_target fs' pIN 0 = None).
      { intros fs' Hq Hk. apply ot_rd_in_gone; [rewrite (Hq _ in_ne_root); exact Hr| rewrite (Hq _ in_ne_tmp); exact Ht| exact Hk]. }
      destruct (ot_rd_in_file _ _ _ Hr Ht Hi) as [Ef | (b & Eb)]; [rewrite Ef| rewrite Eb]; cbv beta iota.
      * apply Hrk.
        -- intros q Hq. rewrite fs_lookup_unlink_file. exact (fs_lookup_remove_neq _ _ _ Hq).
        -- rewrite fs_lookup_unlink_file. exact (TdNodes.fs_lookup_remove_same _ _ Hso).
      * apply Hrk.
        -- intros q Hq. exact (fs_lookup_remove_neq _ _ _ Hq).
        -- exact (TdNodes.fs_lookup_remove_same _ _ Hso).
    + apply mpart_fo_ret. intros s' mo' [-> _] i Hi. exfalso.
      pose proof (Hv (ex_intro _ i Hi)) as ->. discriminate E0.
Qed.

End WithCeiling.

Section WithCeilingT.
Context {CE__ : Ceiling}.

(** MgS3C's TD_unlink at IN_NAME, at forced_only ([MgP.MgTdF.tdoF]): the two facts of every path
    ([MgT.TdNodes.tdW_unlink]: names shrink, a file still named keeps its bytes; the fd table and the program state
    kept) and the removal ([unlinkW_in_fo]).  Premises: no live fd holds a file, "/" and "/tmp" are folders, no
    device under IN_NAME's key (Run.valid_image keeps every device in the /dev subtree). *)
Lemma tdoF_unlink_in : forall s0, MgS3U.nolive s0 pIN ->
  fs_lookup (gs_fs s0) root = Some EDir -> fs_lookup (gs_fs s0) tmp_dir = Some EDir ->
  (forall dk, fs_lookup (gs_fs s0) kIN <> Some (EDev dk)) ->
  tdoF [] (fun s => s = s0) (g_unlinkatW (sealZ IN_NAME) 0) (fun _ => [])
       (fun _ s => ((forall q x, fs_lookup (gs_fs s) q = Some x -> fs_lookup (gs_fs s0) q = Some x)
                    /\ (forall q j, fs_lookup (gs_fs s) q = Some (EFile j) ->
                                    fs_ino_data (gs_fs s) j = fs_ino_data (gs_fs s0) j)
                    /\ gs_fds s = gs_fds s0 /\ gs_p s = gs_p s0)
                   /\ (forall i, open_target (gs_fs s0) pIN 0 = Some (FdFile i (Z_to_bv 64 0), gs_fs s0) ->
                                 open_target (gs_fs s) pIN 0 = None)).
Proof.
  intros s0 Hl Hr Ht Hd. apply tdoF_part.
  - apply tdoF_of_W. apply (proj2 (TdW.tdoW_td _ _ _)). apply (TdNodes.tdW_unlink s0 (sealZ IN_NAME) in_tmp Hl).
    rewrite (gres_parent_tmp_dir (gs_fs s0) pIN cIN in_start in_split in_ne in_kind in_out Hr Ht).
    fold kIN. cbn [fst].
    destruct (fs_lookup (gs_fs s0) kIN) as [[i| |dk|b]|] eqn:E; cbn; try exact I. exact (Hd dk eq_refl).
  - intros X. apply mpart_fo_pointwise. intros s mo [-> [Ho Hw]].
    eapply mpart_fo_conseq; [exact (unlinkW_in_fo X s0 Hr Ht (proj1 (proj2 Hw)))| |].
    + intros s' mo' [-> ->]. split; [reflexivity| exact Ho].
    + intros a s' mo' H. exact H.
Qed.

End WithCeilingT.
