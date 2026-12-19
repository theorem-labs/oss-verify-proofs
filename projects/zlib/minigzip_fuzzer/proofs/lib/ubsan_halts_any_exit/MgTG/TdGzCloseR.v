(** * MgTG.TdGzCloseR —         (minigzip (b), 2026-11-03, TL 12:07Z item 2): S3's TD_gzclose_r at minigzip's
      instance, at        's [MgT.TdW.tdoW]

    [td_gzclose_r]: gzclose on a read handle at [gzopsMg] (= GzOblMg's [gr_opsMg vsnprintf]) is defined, frees every
    block the handle owns ([MHandle.hblk] at GzModelsRS's footprints: the state, the buffers, the path, the message,
    inflate's blocks) and leaves no lps entry at the handle's fd.  The proof is GzM/MRead's [gzclose_r_m] walk (which
    stays at gzio's empty-file instance), at the W record, with [GR]:
    - [gi_end_k]: IRealS's inflateEnd frees the window, then the state block;
    - [gz_error_none_kM]: MRead's [gz_error_none_k] at [gzopsMg], word for word;
    - [perm_close_bigM]: MRead's [perm_close_big], word for word;
    - TdGzKit's [g_sys_close_gone] for the fd.
    Its premises beyond        's 12:3xZ text (                          ): the fd in range, [msg_ok], and the
    stream: nothing allocated and no stream state, or buffers with inflate's state (whose check passes). NEW. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState ITree Nodes Decode RelSpecF Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad MSafe Prog KStep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import InflateState Inflate.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRead GzClose GzContracts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import IRealS.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzGhost GzStW GzModelsRS GzOpenMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require GzStrerrorW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MOwn MFile MReadG MHandle MApi.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgT Require Import TdW TdNodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgTG Require Import TdGzKit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).

(** GzM/MRead's [perm_close_big], word for word. *)
Lemma perm_close_bigM : forall (I bi bo M Y : list bptr) sf pa,
  Permutation ((sf :: (bi ++ bo) ++ pa :: M ++ I) ++ Y) (I ++ bo ++ bi ++ sf :: pa :: M ++ Y).
Proof.
  intros I bi bo M Y sf pa.
  replace ((sf :: (bi ++ bo) ++ pa :: M ++ I) ++ Y) with ((sf :: bi ++ bo ++ pa :: M) ++ I ++ Y)
    by (cbn [app]; rewrite <- ?app_assoc; cbn [app]; rewrite <- ?app_assoc; reflexivity).
  eapply perm_trans; [apply Permutation_app_swap_app|]. apply Permutation_app_head.
  cbn [app]. rewrite <- ?app_assoc. cbn [app].
  rewrite (app_assoc bo bi). apply Permutation_cons_app.
  rewrite app_assoc. apply Permutation_app_tail, Permutation_app_comm.
Qed.

Section CloseR.
Context {CE__ : Ceiling}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Local Notation gops := (gzopsMg GzStrerrorW.gm_strerrorW vsnprintf gr_d_init2 gr_d_deflate gr_d_reset gr_d_params
                          gr_d_end gr_i_init2 gr_i_inflate gr_i_reset gr_i_end).
Local Notation G := (gzst gptr GDS GISR).

(** IRealS's inflateEnd, its state checked: the window if any, then the state block. *)
Lemma gi_end_k : forall X (i : GISR) F FS, inflateStateCheck (ii_x i) = false ->
  mspec (own_k (iblk gr_iblocks i ++ X) F FS) (gr_i_end i) (fun _ => own_k X F FS).
Proof.
  intros X i F FS Hc. unfold gr_i_end, gi_end_of. rewrite Hc.
  unfold iblk, gr_iblocks, IRealS.iblocks. destruct (ii_w i) as [w|]; cbn [map app ablk fst].
  - eapply mspec_seq.
    { eapply mspec_pre; [apply (g_free_spec_k (fst (ii_s i) :: X) w F FS)|].
      intros s mo H. eapply own_k_perm; [| exact H]. apply perm_swap. }
    intros _. eapply mspec_seq; [apply (g_free_spec_k X (ii_s i) F FS)|]. intros _. apply mspec_ret. auto.
  - eapply mspec_seq; [apply mspec_ret; intros s mo H; exact H|]. intros _.
    eapply mspec_seq; [apply (g_free_spec_k X (ii_s i) F FS)|]. intros _. apply mspec_ret. auto.
Qed.

(** GzM/MRead's [gz_error_none_k] at [gzopsMg], word for word. *)
Lemma gz_error_none_kM : forall X (g : G) err F FS, msg_ok g ->
  mspec (own_k (oblk (option_map fst (g_msg g)) ++ X) F FS) (gz_error gops g err None)
        (fun g' s mo => own_k X F FS s mo /\ g_self g' = g_self g /\ g_path g' = g_path g /\ g_fd g' = g_fd g).
Proof.
  intros X g err F FS Hmo. unfold gz_error. cbn [gbind gret gfree gmalloc gzopsMg].
  eapply mspec_bind with (Q1 := fun g1 s mo => own_k X F FS s mo /\ g1 = set_msg None g).
  - destruct (g_msg g) as [[p bs]|] eqn:Em.
    + assert (Hne : g_err g <> Z_MEM_ERROR) by (intros E; pose proof (proj1 Hmo E) as E'; congruence).
      replace (negb (g_err g =? Z_MEM_ERROR)) with true by (rewrite (proj2 (Z.eqb_neq _ _) Hne); reflexivity).
      cbv iota. eapply mspec_seq; [apply (g_free_spec_k X p F FS)|].
      intros _. apply mspec_ret. intros s mo H. split; [exact H| reflexivity].
    + apply mspec_ret. intros s mo H. split; [exact H|]. rewrite <- Em. symmetry. apply set_msg_same.
  - intros g1. apply mspec_pure. intros ->. cbv zeta. apply mspec_ret. intros s mo H.
    split; [exact H|]. destruct ((err =? Z_OK) || (err =? Z_BUF_ERROR)); repeat split.
Qed.

(** S3's TD_gzclose_r, with the premises of                             *)
Theorem td_gzclose_r : forall (g : G) (s0 : GSt),
  g_mode g = GZ_READ -> fd_rangeb (g_fd g) = true -> msg_ok g ->
  ((g_size g = 0 /\ s_z (g_strm g) = ZNone)
   \/ (g_size g <> 0 /\ exists i, s_z (g_strm g) = ZInf i /\ inflateStateCheck (ii_x i) = false)) ->
  tdoW (hblk gr_dblocks gr_iblocks (Some g)) (fun s => s = s0) (gzclose gops gfuel (Some g)) (fun _ => [])
       (fun _ s => fd_lookup (gs_fds s) (wz (g_fd g)) = None).
Proof.
  intros g s0 Hm Hfd Hmo Hz X.
  unfold gzclose. replace (g_mode g =? GZ_READ) with true by (rewrite Hm; reflexivity).
  unfold gzclose_r. cbn [gret gbind gfree gzopsMg gi_end].
  replace (negb (g_mode g =? GZ_READ)) with false by (rewrite Hm; reflexivity). cbv iota.
  apply mspec_pointwise. intros s1 mo1 [-> [Ho Hw]].
  set (F := gs_fds s0). set (FS := gs_fs s0).
  (* inflate's state and the buffers *)
  eapply mspec_seq with
    (R := own_k (fst (g_self g) :: fst (fst (g_path g)) :: oblk (option_map fst (g_msg g)) ++ X) F FS).
  { destruct Hz as [(Es & Ez) | (Es & i & Ez & Hc)].
    - replace (negb (g_size g =? 0)) with false by (rewrite Es; reflexivity). apply mspec_ret. intros s mo [-> ->].
      eapply own_k_perm; [| apply own_k_intro; exact Ho].
      rewrite hblk_eq, Es, Ez. cbn [Z.eqb zblk app]. rewrite app_nil_r. apply Permutation_refl.
    - replace (negb (g_size g =? 0)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; exact Es).
      rewrite Ez. cbv iota.
      eapply mspec_seq.
      { eapply mspec_seq.
        { eapply mspec_pre; [apply (gi_end_k (oblk (b_ptr (g_out g)) ++ oblk (b_ptr (g_in g))
                                               ++ fst (g_self g) :: fst (fst (g_path g))
                                               :: oblk (option_map fst (g_msg g)) ++ X) i F FS Hc)|].
          intros s mo [-> ->]. eapply own_k_perm; [| apply own_k_intro; exact Ho].
          rewrite hblk_eq. replace (g_size g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Es).
          rewrite Ez. cbn [zblk]. apply perm_close_bigM. }
        intros _. apply mspec_ret. intros s mo H. exact H. }
      intros _. eapply mspec_seq; [apply g_free_o_spec_k|]. intros _. apply g_free_o_spec_k. }
  intros _. cbv zeta.
  (* gz_error(state, Z_OK, NULL): the message *)
  eapply mspec_bind with (Q1 := fun g1 s mo => own_k (fst (g_self g) :: fst (fst (g_path g)) :: X) F FS s mo
                                               /\ g_self g1 = g_self g /\ g_path g1 = g_path g /\ g_fd g1 = g_fd g).
  { eapply mspec_pre; [apply (gz_error_none_kM (fst (g_self g) :: fst (fst (g_path g)) :: X) g Z_OK F FS Hmo)|].
    intros s mo Hk. eapply own_k_perm; [| exact Hk].
    exact (Permutation_app_swap_app [fst (g_self g); fst (fst (g_path g))] (oblk (option_map fst (g_msg g))) X). }
  intros g1. apply mspec_pointwise. intros s2 mo2 ((Hk2 & E1 & E2) & Esf & Epa & Efd).
  rewrite Epa, Efd, Esf.
  (* the path *)
  eapply mspec_seq; [eapply mspec_pre; [apply (g_free_spec_k (fst (g_self g) :: X) (fst (g_path g)) F FS)|]|].
  { intros s mo [-> ->]. eapply own_k_perm; [apply perm_swap|]. split; [exact Hk2| split; assumption]. }
  intros _.
  (* close(fd) *)
  unfold c_close. cbn [gbind gret gzopsMg gsys_close].
  eapply mspec_bind with (Q1 := fun _ s mo => own_g (fst (g_self g) :: X) s mo /\ gwf s
                                              /\ fd_lookup (gs_fds s) (wz (g_fd g)) = None).
  { apply mspec_pointwise. intros s3 mo3 (Hk3 & E31 & E32).
    eapply mspec_bind; [eapply mspec_pre; [apply (g_sys_close_gone (fst (g_self g) :: X) (g_fd g) s3 Hfd)|]|].
    - intros s mo [-> ->]. split; [reflexivity|]. split; [exact Hk3|].
      unfold gwf, chan012 in Hw |- *. rewrite E31, E32. exact Hw.
    - intros v. apply mspec_ret. intros s mo ((Ho' & Hw') & L & _). split; [exact Ho'|]. split; [exact Hw'| exact L]. }
  (* the handle *)
  intros rc. apply mspec_pointwise. intros s4 mo4 (Hk4 & Hw4 & L4).
  eapply mspec_bind; [eapply mspec_pre; [apply (g_free_spec_k X (g_self g) (gs_fds s4) (gs_fs s4))|]|].
  { intros s mo [-> ->]. apply own_k_intro. exact Hk4. }
  intros u5. apply mspec_ret. intros s mo (Ho5 & E51 & E52). split.
  - rewrite E51. exact L4.
  - split; [exact Ho5|]. unfold gwf, chan012 in Hw4 |- *. rewrite E51, E52. exact Hw4.
Qed.

End CloseR.
