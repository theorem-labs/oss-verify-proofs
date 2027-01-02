(** * MgTG.TdGzCloseRS —         (minigzip (b), 2026-11-03): S3's TD_gzclose_r at S3's own text (road (B) of
              13:28Z), at        's [MgT.TdW.tdoW]

    [td_gzclose_r_s3]: gzclose on a read handle, from S3's premises only (mode READ, the fd in lps's range, and
    MgRInv's [rzok]: no buffers, or inflate's stream), is defined, leaves no lps entry at the fd, and leaves the
    caller owning none of the handle's blocks.  My TdGzCloseR's [td_gzclose_r] needed three more premises; each only
    chose which blocks get freed, so here the blocks the model does not free leave the account instead (lps's OWN is
    affine;        's [tdoW_weak]):
    - no [msg_ok]: a message gz_error keeps after an earlier Z_MEM_ERROR ([TdGzCloseW.gz_error_none_kD]);
    - no [s_z = ZNone] at size 0: gzclose_r frees no stream then;
    - no inflateStateCheck: IRealS's inflateEnd frees nothing on a failed check ([gi_end_kD]).
    [rzok] is written out ([g_size g = 0 \/ exists i, s_z (g_strm g) = ZInf i], MgRInv's definition). NEW. *)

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
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgTG Require Import TdGzKit TdGzCloseR TdGzCloseW.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).

Section CloseRS.
Context {CE__ : Ceiling}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Local Notation gops := (gzopsMg GzStrerrorW.gm_strerrorW vsnprintf gr_d_init2 gr_d_deflate gr_d_reset gr_d_params
                          gr_d_end gr_i_init2 gr_i_inflate gr_i_reset gr_i_end).
Local Notation G := (gzst gptr GDS GISR).
Local Notation hb g := (MHandle.hblk gr_dblocks gr_iblocks (Some g)).

(** IRealS's inflateEnd at any state: a failed check frees nothing, and inflate's blocks leave the account. *)
Lemma gi_end_kD : forall X (i : GISR) F FS,
  mspec (own_k (iblk gr_iblocks i ++ X) F FS) (gr_i_end i) (fun _ => own_k X F FS).
Proof.
  intros X i F FS. destruct (inflateStateCheck (ii_x i)) eqn:Hc.
  - unfold gr_i_end, gi_end_of. rewrite Hc. apply mspec_ret. intros s mo H.
    exact (own_k_sub _ X (iblk gr_iblocks i) F FS s mo (Permutation_app_comm _ _) H).
  - exact (gi_end_k X i F FS Hc).
Qed.

(** S3's TD_gzclose_r, at S3's premises. *)
Theorem td_gzclose_r_s3 : forall (g : G) (s0 : GSt),
  g_mode g = GZ_READ -> fd_rangeb (g_fd g) = true -> (g_size g = 0 \/ exists i, s_z (g_strm g) = ZInf i) ->
  tdoW (hb g) (fun s => s = s0) (gzclose gops gfuel (Some g)) (fun _ => [])
       (fun _ s => fd_lookup (gs_fds s) (wz (g_fd g)) = None).
Proof.
  intros g s0 Hm Hfd Hz X.
  unfold gzclose. replace (g_mode g =? GZ_READ) with true by (rewrite Hm; reflexivity).
  unfold gzclose_r. cbn [gret gbind gfree gzopsMg gi_end].
  replace (negb (g_mode g =? GZ_READ)) with false by (rewrite Hm; reflexivity). cbv iota.
  apply mspec_pointwise. intros s1 mo1 [-> [Ho Hw]].
  set (F := gs_fds s0). set (FS := gs_fs s0).
  (* inflate's state and the buffers *)
  eapply mspec_seq with
    (R := own_k (fst (g_self g) :: fst (fst (g_path g)) :: oblk (option_map fst (g_msg g)) ++ X) F FS).
  { destruct (Z.eq_dec (g_size g) 0) as [Es | Es].
    - replace (negb (g_size g =? 0)) with false by (rewrite Es; reflexivity). apply mspec_ret. intros s mo [-> ->].
      apply (own_k_sub (hb g ++ X) _ (MHandle.zblk gr_dblocks gr_iblocks (s_z (g_strm g))));
        [| apply own_k_intro; exact Ho].
      rewrite hblk_eq, Es. cbn [Z.eqb app]. apply perm_skip, perm_skip. rewrite <- !app_assoc.
      apply Permutation_app_head, Permutation_app_comm.
    - destruct Hz as [E0 | (i & Ez)]; [contradiction|].
      replace (negb (g_size g =? 0)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; exact Es).
      rewrite Ez. cbv iota.
      eapply mspec_seq.
      { eapply mspec_seq.
        { eapply mspec_pre; [apply (gi_end_kD (oblk (b_ptr (g_out g)) ++ oblk (b_ptr (g_in g))
                                                ++ fst (g_self g) :: fst (fst (g_path g))
                                                :: oblk (option_map fst (g_msg g)) ++ X) i F FS)|].
          intros s mo [-> ->]. eapply own_k_perm; [| apply own_k_intro; exact Ho].
          rewrite hblk_eq. replace (g_size g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Es).
          rewrite Ez. cbn [zblk]. apply perm_close_bigM. }
        intros _. apply mspec_ret. intros s mo H. exact H. }
      intros _. eapply mspec_seq; [apply g_free_o_spec_k|]. intros _. apply g_free_o_spec_k. }
  intros _. cbv zeta.
  (* gz_error(state, Z_OK, NULL): the message *)
  eapply mspec_bind with (Q1 := fun g1 s mo => own_k (fst (g_self g) :: fst (fst (g_path g)) :: X) F FS s mo
                                               /\ g_self g1 = g_self g /\ g_path g1 = g_path g /\ g_fd g1 = g_fd g).
  { eapply mspec_pre; [apply (gz_error_none_kD vsnprintf (fst (g_self g) :: fst (fst (g_path g)) :: X) g Z_OK F FS)|].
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

End CloseRS.
