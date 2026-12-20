(** * Mg3W.MgS3UW — file_uncompress from a start where IN_NAME may still bind a file (mgz-ag1, 2026-11-25)

    Mg3/MgS3U's [td_file_uncompress] with its start premise [IU] dropped, and [IU] claimed only when it returns 0.
    Over lps's full relation an unlink of IN_NAME may fail, so file_compress can end with IN_NAME still bound, to
    the file holding the input or (when OUT_NAME's write open bound the same inode) to the gzip stream; neither is a
    prefix of the input in general.  The fixed harness (internal commit 20a1fa55) reads IN_NAME back only after
    file_uncompress returned 0, and on that path IN_NAME's write open has bound and emptied the inode it reads back,
    so [IU] holds there whatever IN_NAME bound at the start.  [FUW]: Mg3/MgS3U's [FU] less [IU].  The proof is
    Mg3/MgS3U's, with the -1 branches no longer carrying [IU].  No Axiom, no Admitted. NEW. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Exec ITree Nodes Ceiling RelSpec RelSpecF.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad Stdio Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzLib GzRead GzClose GzWrite.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzGhost GzStW GzModelsRS GzOpenMg GzOpsMg GzStdioMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require MFile.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgSAll MgWFile MgWLoop MgWInit MgGzLemmas
  MgRFile MgRLoad MgRInv MgRLook MgRDecomp MgRRead MgROpen MgRClose MgStdioF MgStdioR MgS3TD MgFsFacts MgS3U.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section S3UW.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Variable strerror : Z -> list Z.
Local Notation gops := (gr_opsMg vsnprintf).
Local Notation G := (gzst gptr GDS GISR).
Variable T : TDOI.
Local Notation TDO := (tdo T).
Local Notation pIN := (bytes_of (sealZ IN_NAME)).
Local Notation pOUT := (bytes_of (sealZ OUT_NAME)).
Local Notation fb f := (fst (mf_ptr f)).
Local Notation FLW := (Z.lor FOPEN_W O_LARGEFILE).
Hypothesis SE : forall e, zlen (strerror e) < 2 ^ 62.

Variable hblk : G -> list bptr.

Hypothesis TD_fwrite : forall (f : mfile) (s0 : GSt) (i : Fs.ino) (C bs : list Z),
  wfF s0 f i C -> fd_rangeb (mf_fd f) = true -> zlen bs <= 0x7ffff000 - FBUFSIZ ->
  TDO [] (fun s => s = s0) (mg_fwrite f bs) (fun _ => []) (fun _ _ => True).
Hypothesis TD_error : forall (msg : option (list Z)) (s0 : GSt), (forall l, msg = Some l -> zlen l < 2 ^ 62) ->
  TDO [] (fun s => s = s0) (mg_error msg) (fun _ => []) (fun _ _ => True).
Hypothesis TD_stderr : forall (ps : list (list Z)) (s0 : GSt), Forall (fun p => zlen p < 2 ^ 62) ps ->
  TDO [] (fun s => s = s0) (stderr_fprintf ps) (fun _ => []) (fun _ _ => True).
Hypothesis TD_perror : forall (msg : list Z) (e : Z) (s0 : GSt), zlen msg < 2 ^ 62 -> zlen (strerror e) < 2 ^ 62 ->
  TDO [] (fun s => s = s0) (mg_perror strerror msg e) (fun _ => []) (fun _ _ => True).
Hypothesis TD_fclose_w : forall (f : mfile) (s0 : GSt) (i : Fs.ino) (C : list Z),
  wfF s0 f i C -> fd_rangeb (mf_fd f) = true ->
  TDO [fb f] (fun s => s = s0) (mg_fclose f) (fun _ => []) (fun r _ => r = 0).
Hypothesis TD_gzclose_r : forall (g : G) (s0 : GSt),
  g_mode g = GZ_READ -> fd_rangeb (g_fd g) = true -> rzok g ->
  TDO (hblk g) (fun s => s = s0) (gzclose gops gfuel (Some g)) (fun _ => [])
      (fun _ s => fd_lookup (gs_fds s) (Z_to_bv 64 (g_fd g)) = None).

Variable F x : list Z.
Hypothesis FM : fmagic F.
Hypothesis R2 : F <> [] -> r2_fit F x.
Hypothesis IS : F <> [] -> istep_fit F.
Hypothesis XL : zlen x < 2 ^ 62.
Variable Y : list Z.
Hypothesis XY : exists t, Y = x ++ t.

Hypothesis TD_gzread : forall (i : Fs.ino) (g : G) (s0 : GSt) (fd off : Z) (R : list Z),
  rfile s0 fd i F off -> fd_rangeb fd = true -> rph fd F x g off R ->
  TDO (hblk g) (fun s => s = s0) (gzread gops gfuel (Some g) MG_BUFLENW) (fun r => oblk hblk (fst (fst r)))
      (fun _ _ => True).
Hypothesis TD_gzread0 : forall (i : Fs.ino) (g : G) (s0 : GSt) (fd off : Z) (R : list Z),
  rfile s0 fd i [] off -> fd_rangeb fd = true -> rph fd [] [] g off R ->
  TDO (hblk g) (fun s => s = s0) (gzread gops gfuel (Some g) MG_BUFLENW) (fun r => oblk hblk (fst (fst r)))
      (fun _ _ => True).
Hypothesis TD_gzopen_r : forall (s0 : GSt), nolive s0 pOUT ->
  (forall e fs', open_target (gs_fs s0) pOUT 0 = Some (e, fs') ->
     exists i F, e = FdFile i (Z_to_bv 64 0) /\ fs_ino_data (gs_fs s0) i = gz_bytes F /\ zlen F < 2 ^ 62
                 /\ Forall (fun b => 0 <= b < 256) F) ->
  TDO [] (fun s => s = s0) (gzopen gops OUT_NAME [114; 98]) (oblk hblk)
      (fun r _ => forall g, r = Some g -> fd_rangeb (g_fd g) = true).
Hypothesis TD_fopen_w : forall (s0 : GSt) (k0 : word), nolive_but k0 s0 pIN ->
  TDO [] (fun s => s = s0) (mg_fopen (sealZ IN_NAME) true) (fun r => match r with inl f => [fb f] | inr _ => [] end)
      (fun r s => (forall f, r = inl f -> fd_rangeb (mf_fd f) = true)
                  /\ (forall e, r = inr e -> forall k, fd_lookup (gs_fds s) k = fd_lookup (gs_fds s0) k)).
Hypothesis TD_unlink : forall (s0 : GSt), nolive s0 pOUT ->
  TDO [] (fun s => s = s0) (g_unlinkatW (sealZ OUT_NAME) 0) (fun _ => [])
      (fun _ s => (forall q e, fs_lookup (gs_fs s) q = Some e -> fs_lookup (gs_fs s0) q = Some e)
                  /\ (forall q j, fs_lookup (gs_fs s) q = Some (EFile j) -> fs_ino_data (gs_fs s) j = fs_ino_data (gs_fs s0) j)).

(** Mg3/MgS3U's [FU] less [IU]. *)
Definition FUW (s : GSt) : Prop :=
  ((exists iO, open_target (gs_fs s) pOUT 0 = Some (FdFile iO (Z_to_bv 64 0), gs_fs s)
               /\ fs_ino_data (gs_fs s) iO = gz_bytes F)
   \/ open_target (gs_fs s) pOUT 0 = None)
  /\ WFILE s /\ nolive s pIN /\ nolive s pOUT.

Theorem td_file_uncompress_w : forall (fuel : nat),
  zlen x < Z.of_nat fuel -> zlen F < 2 ^ 62 -> Forall (fun b => 0 <= b < 256) F ->
  TDO [] FUW (mg_file_uncompress gops gfuel strerror fuel) (fun _ => [])
      (fun r s => ((r = 0 /\ IU Y s) \/ r = -1) /\ nolive s pIN).
Proof.
  intros fuel Hfu HFL HFB. apply TDO_point. intros s0 (Ho0 & Hwf0 & Hni0 & Hno0).
  unfold mg_file_uncompress.
  destruct flw_facts as (Fw & Fa & Fe & Fm).
  destruct Ho0 as [(iO & Ho0 & Hd0) | Ho0].
  2:{ (* OUT_NAME's read open binds nothing: gzopen returns NULL, the "can't gzopen" line *)
      eapply TDO_bind.
      { exact (tdo_sall T _ _ _ _ _ _ (TD_gzopen_r s0 Hno0 ltac:(intros e fs' E; rewrite Ho0 in E; discriminate E))
                 (SALL_pre _ _ _ _ (fun s E => eq_ind_r (fun s' => gq s0 s') (gq_refl s0) E)
                    (gzopen_rd_none vsnprintf OUT_NAME s0 Ho0))). }
      intros r1. cbv beta. apply TDO_point. intros s1 (_ & -> & Fd1 & Fs1).
      cbv iota. cbn [oblk].
      eapply TDO_bind; [apply TDO_call; [apply TDO_frame0, TD_stderr, pieces_cant_ok| apply stderr_fprintf_keep]|].
      intros []. apply TDO_ret. intros s ->. split; [right; reflexivity|].
      intros k e E; rewrite Fd1 in E; exact (Hni0 k e E). }
  eapply TDO_bind.
  { exact (tdo_sall T _ _ _ _ _ _ (TD_gzopen_r s0 Hno0 ltac:(intros e fs' E; rewrite Ho0 in E; injection E as <- _;
                                                              exists iO, F; exact (conj eq_refl (conj Hd0 (conj HFL HFB)))))
             (SALL_pre _ _ _ _ (fun s E => eq_ind_r (fun s' => gq s0 s') (gq_refl s0) E)
                (gzopen_rd vsnprintf F x OUT_NAME iO s0 Ho0 Hd0 HFL HFB))). }
  intros r1. cbv beta. apply TDO_point. intros s1 (Hrg1 & Fs1 & Hc1).
  destruct Hc1 as [(-> & Fd1) | (g & fd & -> & Hfree1 & Kp1 & Hrf1 & Hph1 & Hfr1)].
  - (* gzopen failed: the "can't gzopen" line *)
    cbv iota. cbn [oblk].
    eapply TDO_bind; [apply TDO_call; [apply TDO_frame0, TD_stderr, pieces_cant_ok| apply stderr_fprintf_keep]|].
    intros []. apply TDO_ret. intros s ->. split; [right; reflexivity|].
    intros k e E; rewrite Fd1 in E; exact (Hni0 k e E).
  - cbv iota. cbn [oblk].
    pose proof (Hrg1 g eq_refl) as Hrng. pose proof (rph_rcommon fd F x g 0 [] Hph1) as (Hm & Hfd & _).
    rewrite Hfd in Hrng. assert (Hfrg : fd_rangeb fd = true) by exact Hrng.
    pose proof (fd_rangeb_bounds _ Hfrg) as Hfdb.
    assert (Hnb1 : nolive_but (Z_to_bv 64 fd) s1 pIN) by (intros k e Hk E; rewrite (Kp1 k Hk) in E; exact (Hno0 k e E)).
    eapply TDO_bind.
    { exact (tdo_sall T _ _ _ _ _ _ (TDO_frame T _ (hblk g) _ _ _ _ (TD_fopen_w s1 (Z_to_bv 64 fd) Hnb1))
               (mg_fopen_wf s1 (sealZ IN_NAME))). }
    intros o. cbv beta. apply TDO_point. intros s2 ((Hok2 & Herr2) & Hc2).
    destruct o as [out | er]; cbv iota.
    + (* fopen succeeded: gz_uncompress, then unlink *)
      destruct Hc2 as (e & Ht2 & Ge2 & Hwr2 & Hbuf2 & Hwf2 & Hofd0 & Hfree2 & Dq2).
      rewrite Fs1 in Ht2.
      destruct (Hwf0 e (gs_fs s2) Ht2) as (iI & offI & ->).
      pose proof (Hwf2 iI offI eq_refl) as Hw2.
      destruct (fw_target_w _ _ _ _ _ Ht2) as [Hd2 _].
      pose proof (Hok2 out eq_refl) as Hrg2. pose proof (fd_rangeb_bounds _ Hrg2) as Hr34.
      assert (Hne : mf_fd out <> fd).
      { intros E. destruct Hrf1 as (G1 & _). unfold gfd in G1. rewrite E, G1 in Hfree2. discriminate Hfree2. }
      assert (Hfk : Z_to_bv 64 fd <> Z_to_bv 64 (mf_fd out)).
      { intros E. apply Hne. symmetry. exact (Z_to_bv_inj64 fd (mf_fd out) Hfdb Hr34 E). }
      assert (Gr2 : gfd s2 fd = gfd s1 fd) by (unfold gfd; apply Dq2; exact Hfk).
      pose proof (ot_wr_rd _ _ _ _ _ _ Fw Fa Fe Fm Ht2) as Hrd2.
      assert (Hnl2 : NL fd (mf_fd out) s2).
      { intros k e0 Hk1 Hk2 E. rewrite (Dq2 k (fun E' => Hk2 E')), (Kp1 k Hk1) in E.
        exact (fe_names_false _ _ (Hni0 k e0 E)). }
      set (nm := fs_lookup (gs_fs s2)).
      assert (Hnm2 : NM nm s2) by (intros q; reflexivity).
      assert (Hgz : TDO (hblk g ++ [fb out]) (fun s => s = s2) (mg_gz_uncompress gops gfuel fuel (Some g) out)
                      (fun _ => [])
                      (fun _ s => (exists R, (exists t, Y = R ++ t) /\ fs_ino_data (gs_fs s) iI = gz_bytes R)
                                  /\ nolive s pIN /\ nolive s pOUT /\ NM nm s)).
      { destruct (Z.eq_dec iO iI) as [EIO | NIO].
        - subst iI.
          assert (Hrf2 : rfile s2 fd iO [] 0).
          { destruct Hrf1 as (G1 & _ & _ & _ & _). split; [rewrite Gr2; exact G1|].
            split; [rewrite Hd2; reflexivity|]. split; [unfold zlen; cbn; lia|]. split; [unfold zlen; cbn; lia| constructor]. }
          assert (Hph2 : rph fd [] [] g 0 []).
          { destruct Hph1 as (Hc & He & _). split; [exact Hc| split; [exact He| left; exact Hfr1]]. }
          eapply TDO_mono.
          { apply (TDO_pre T _ (UI [] [] iO iO nm fd (mf_fd out) g out [])).
            { intros s ->. split; [exists 0; split; [exact Hrf2| exact Hph2]|].
              split; [exact Hw2|]. split; [reflexivity|]. split; [exact Hfrg|]. split; [exact Hrg2|].
              split; [exact Hne|]. split; [exact Hnl2| exact Hnm2]. }
            apply (td_gz_uncompress vsnprintf gfuel T hblk TD_fwrite TD_error TD_fclose_w TD_gzclose_r
                     [] [] iO iO nm (fun H => False_ind _ (H eq_refl)) (fun H => False_ind _ (H eq_refl))
                     (fun H => False_ind _ (H eq_refl)) ltac:(change (zlen (@nil Z)) with 0; lia) (or_intror eq_refl)
                     (fun g0 s3 fd0 off R => TD_gzread0 iO g0 s3 fd0 off R)).
            change (zlen (@nil Z)) with 0. unfold zlen in Hfu. lia. }
          intros [] s ((R & (t & Et) & HR) & Hni & Hno & Hnm).
          split; [exists R; split; [exists (t ++ Y); rewrite app_assoc, <- Et; reflexivity| exact HR]|].
          split; [exact Hni| split; [exact Hno| exact Hnm]].
        - assert (Hrf2 : rfile s2 fd iO F 0).
          { apply (rfile_frame s1); [exact Hrf1| | exact Gr2].
            rewrite (ot_wr_other _ _ _ _ _ _ Fw Fa Fe Ht2 iO NIO), Fs1. reflexivity. }
          eapply TDO_mono.
          { apply (TDO_pre T _ (UI F x iO iI nm fd (mf_fd out) g out [])).
            { intros s ->. split; [exists 0; split; [exact Hrf2| exact Hph1]|].
              split; [exact Hw2|]. split; [reflexivity|]. split; [exact Hfrg|]. split; [exact Hrg2|].
              split; [exact Hne|]. split; [exact Hnl2| exact Hnm2]. }
            exact (td_gz_uncompress vsnprintf gfuel T hblk TD_fwrite TD_error TD_fclose_w TD_gzclose_r
                     F x iO iI nm FM R2 IS XL (or_introl NIO)
                     (fun g0 s3 fd0 off R => TD_gzread iO g0 s3 fd0 off R) fuel fd (mf_fd out) g out Hfu). }
          intros [] s ((R & (t & Et) & HR) & Hni & Hno & Hnm).
          destruct XY as (t2 & EY).
          split; [exists R; split; [exists (t ++ t2); rewrite EY, Et, app_assoc; reflexivity| exact HR]|].
          split; [exact Hni| split; [exact Hno| exact Hnm]]. }
      eapply TDO_bind.
      { apply (TDO_permO T (hblk g ++ [fb out])); [apply Permutation_app_comm|]. exact Hgz. }
      intros []. apply TDO_point. intros s3 ((R & HR & E3) & Hni3 & Hno3 & Hnm3).
      assert (Hrd3 : open_target (gs_fs s3) pIN 0 = Some (FdFile iI (Z_to_bv 64 0), gs_fs s3))
        by exact (ot_rd_ext _ _ _ _ Hnm3 Hrd2).
      eapply TDO_bind.
      { exact (tdo_sall T _ _ _ _ _ _ (TD_unlink s3 Hno3)
                 (unlink_keep s3 (sealZ OUT_NAME))). }
      intros r4. apply TDO_ret. intros s ((Sub4 & Dat4) & Fd4 & _).
      split.
      { left. split; [reflexivity|].
        destruct (rd_after_unlink _ _ _ _ _ Sub4 Dat4 Hrd3 E3) as [N4 | (O4 & D4)].
        - left. exact N4.
        - right. exists iI, R. split; [exact HR| split; [exact O4| exact D4]]. }
      intros k e0 E; rewrite Fd4 in E; exact (Hni3 k e0 E).
    + (* fopen failed: perror, then gzclose(in), its result ignored; -1 *)
      cbn [app].
      eapply TDO_bind.
      { apply TDO_call; [apply TDO_frame0, TD_perror; [vm_compute; reflexivity| apply SE]| apply mg_perror_keep]. }
      intros []. cbv beta.
      eapply TDO_bind.
      { exact (tdo_sall T _ _ _ _ _ _ (TD_gzclose_r g s2 Hm ltac:(rewrite Hfd; exact Hfrg) (rph_rzok _ _ _ _ _ _ Hph1))
                 (SALL_pre _ _ _ _ (fun s E => eq_ind_r (fun s' => gq s2 s') (gq_refl s2) E)
                    (gzclose_rd vsnprintf gfuel g s2 Hm ltac:(rewrite Hfd; lia)))). }
      intros [r1 rc]. cbv beta iota. apply TDO_point. intros s3 (Erm3 & _ & Fs3 & Kq3). cbn [fst snd] in *.
      rewrite Hfd in Erm3, Kq3.
      apply TDO_ret. intros s ->. split; [right; reflexivity|].
      intros k e E. destruct (bv_eqb k (Z_to_bv 64 fd)) eqn:Ekf.
      * apply bv_eqb_eq in Ekf. subst k. rewrite Erm3 in E. discriminate E.
      * apply bv_neq_of in Ekf. rewrite (Kq3 k Ekf), (Herr2 er eq_refl k), (Kp1 k Ekf) in E. exact (Hni0 k e E).
Qed.

End S3UW.
