(** * Mg3W.MgS3CW — file_compress over a TD record whose IN_NAME unlink may fail (mgz-ag1, 2026-11-25)

    Mg3/MgS3C's [td_file_compress] with ONE change: TD_unlink's post no longer says that IN_NAME's read open binds
    nothing after the unlink.  On lps's full relation an unlink may answer an injected errno (Sys/Fs/Namei.v
    unlink_file_spec offers unlinkat_errnos beside the removal), so only the four other facts hold on every path:
    the names after are some of the names before, a file still named keeps its bytes, and "/" and "/tmp" stay.
    [FCpostW]: Mg3/MgS3C's [FCpost] less the 0 branch's "IN_NAME's read open binds nothing".  Every other definition
    and lemma is Mg3/MgS3C's.  No Axiom, no Admitted. NEW. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Fs Require Import Open.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Exec ITree Nodes Ceiling RelSpec RelSpecF.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad Stdio Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Deflate DeflateSafe.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzDA Require Import Br_qz.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzW Require Import DInstance DInit2c.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzLib GzRead GzClose GzWrite.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzGhost GzStW GzModelsRS GzOpenMg GzOpsMg GzStdioMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require MFile.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgSAll MgWFile MgWLoop MgWInit MgS5Sess MgS5Call MgGzLemmas
  MgWSess MgWWrite MgWFirst MgWClose MgWFail MgWFail2 MgWOpen MgWHok MgWFrame MgRFile MgStdioF MgStdioR MgS3TD MgS3U
  MgFsFacts MgS3C.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section S3CW.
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
Hypothesis SE : forall e, zlen (strerror e) < 2 ^ 62.
Variable hblk : G -> list bptr.
Local Notation ob := (oblk hblk).
Hypothesis FIN1 : FIN1T.
Hypothesis FIN2 : FIN2T.

Hypothesis TD_fread : forall (f : mfile) (s0 : GSt) (p : Fs.ino) (F : list Z) (pos : Z),
  rfF s0 f p F pos -> fd_rangeb (mf_fd f) = true ->
  TDO [] (fun s => s = s0) (mg_fread f MG_BUFLEN) (fun _ => []) (fun _ _ => True).
Hypothesis TD_gzwrite : forall (g : G) (s0 : GSt) (iW : Fs.ino) (lv st : Z) (fed bs : list Z),
  0 <= lv <= 9 -> 0 <= st <= Z_FIXED -> WP iW lv st g s0 fed -> bytes_ok bs -> 0 < zlen bs < 2 ^ 31 ->
  zlen fed + zlen bs <= MG_MAXSIZE ->
  TDO (hblk g) (fun s => s = s0) (gzwrite gops gfuel (Some g) bs (zlen bs)) (fun r => ob (fst r)) (fun _ _ => True).
Hypothesis TD_error : forall (msg : option (list Z)) (s0 : GSt), (forall l, msg = Some l -> zlen l < 2 ^ 62) ->
  TDO [] (fun s => s = s0) (mg_error msg) (fun _ => []) (fun _ _ => True).
Hypothesis TD_fclose_r : forall (f : mfile) (s0 : GSt) (p : Fs.ino) (F : list Z) (pos : Z),
  rfF s0 f p F pos -> fd_rangeb (mf_fd f) = true -> mf_buf f = [] ->
  TDO [fb f] (fun s => s = s0) (mg_fclose f) (fun _ => []) (fun r _ => r = 0).
Hypothesis TD_gzclose_w : forall (g : G) (s0 : GSt) (iW : Fs.ino) (lv st : Z) (fed : list Z),
  0 <= lv <= 9 -> 0 <= st <= Z_FIXED -> bytes_ok fed -> WP iW lv st g s0 fed -> zlen fed <= MG_MAXSIZE ->
  TDO (hblk g) (fun s => s = s0) (gzclose gops gfuel (Some g)) (fun _ => [])
      (fun _ s => fd_lookup (gs_fds s) (Z_to_bv 64 (g_fd g)) = None).

Variable D : list Z.
Hypothesis DB : bytes_ok D.
Hypothesis DL : zlen D < 2 ^ 62.
Hypothesis DM : zlen D <= MG_MAXSIZE.

Variable Kp : Fs.Fs -> Prop.
Hypothesis Kp_sub : forall fs fs', (forall q x, fs_lookup fs' q = Some x -> fs_lookup fs q = Some x) ->
  fs_lookup fs' root = fs_lookup fs root -> fs_lookup fs' tmp_dir = fs_lookup fs tmp_dir -> Kp fs -> Kp fs'.
Hypothesis Kp_open : forall fs e fs', Kp fs -> open_target fs pOUT FLW = Some (e, fs') ->
  Kp fs' /\ exists i off, e = FdFileW i off.

Hypothesis TD_stderr : forall (ps : list (list Z)) (s0 : GSt), Forall (fun p => zlen p < 2 ^ 62) ps ->
  TDO [] (fun s => s = s0) (stderr_fprintf ps) (fun _ => []) (fun _ _ => True).
Hypothesis TD_perror : forall (msg : list Z) (e : Z) (s0 : GSt), zlen msg < 2 ^ 62 -> zlen (strerror e) < 2 ^ 62 ->
  TDO [] (fun s => s = s0) (mg_perror strerror msg e) (fun _ => []) (fun _ _ => True).
Hypothesis TD_fopen_r : forall (s0 : GSt), nolive s0 pIN -> Kp (gs_fs s0) ->
  (forall e fs', open_target (gs_fs s0) pIN 0 = Some (e, fs') -> exists i, e = FdFile i (Z_to_bv 64 0)) ->
  TDO [] (fun s => s = s0) (mg_fopen (sealZ IN_NAME) false) (fun r => match r with inl f => [fb f] | inr _ => [] end)
      (fun r s => (forall f, r = inl f -> fd_rangeb (mf_fd f) = true)
                  /\ (forall e, r = inr e -> forall k, fd_lookup (gs_fds s) k = fd_lookup (gs_fds s0) k)).
Hypothesis TD_gzopen_w : forall (s0 : GSt) (k0 : word) (mode : list Z) (pm : gzmode),
  parse_mode mode mode0 = Some pm -> wmode_ok pm -> nolive_but k0 s0 pOUT -> Kp (gs_fs s0) ->
  TDO [] (fun s => s = s0) (gzopen gops OUT_NAME mode) ob
      (fun r _ => forall g, r = Some g -> fd_rangeb (g_fd g) = true).
(** THE CHANGE: no removal conjunct. *)
Hypothesis TD_unlink : forall (s0 : GSt), nolive s0 pIN -> Kp (gs_fs s0) ->
  TDO [] (fun s => s = s0) (g_unlinkatW (sealZ IN_NAME) 0) (fun _ => [])
      (fun _ s => (forall q e, fs_lookup (gs_fs s) q = Some e -> fs_lookup (gs_fs s0) q = Some e)
                  /\ (forall q j, fs_lookup (gs_fs s) q = Some (EFile j) -> fs_ino_data (gs_fs s) j = fs_ino_data (gs_fs s0) j)
                  /\ fs_lookup (gs_fs s) root = fs_lookup (gs_fs s0) root
                  /\ fs_lookup (gs_fs s) tmp_dir = fs_lookup (gs_fs s0) tmp_dir).

(** Mg3/MgS3C's [FCpost] less the 0 branch's "IN_NAME's read open binds nothing". *)
Definition FCpostW (r : Z) (s : GSt) : Prop :=
  (r = 0 /\ nolive s pIN /\ nolive s pOUT /\ Kp (gs_fs s)
   /\ exists lv st x, 0 <= lv <= 9 /\ 0 <= st <= Z_FIXED /\ (x = D \/ x = [])
      /\ (open_target (gs_fs s) pOUT 0 = None
          \/ exists iO, open_target (gs_fs s) pOUT 0 = Some (FdFile iO (Z_to_bv 64 0), gs_fs s) /\ SESS iO lv st s x))
  \/ (r <> 0 /\ (exists iR, open_target (gs_fs s) pIN 0 = Some (FdFile iR (Z_to_bv 64 0), gs_fs s)
                             /\ fs_ino_data (gs_fs s) iR = gz_bytes D)
      /\ nolive s pIN /\ Kp (gs_fs s)).

Theorem td_file_compress_w : forall (fuel : nat) (mode : list Z) (pm : gzmode),
  parse_mode mode mode0 = Some pm -> wmode_ok pm -> zlen D < Z.of_nat fuel ->
  TDO [] (FCpre D Kp) (mg_file_compress gops gfuel strerror fuel mode) (fun _ => []) FCpostW.
Proof.
  intros fuel mode pm Hpm Hwm Hfu. apply TDO_point. intros s0 ((iR & Hr0 & Hd0) & Hni0 & Hno0 & HK0).
  destruct gflw_facts as (Gw & Ga & Ge & Gm).
  unfold mg_file_compress.
  eapply TDO_bind.
  { exact (tdo_sall T _ _ _ _ _ _ (TD_fopen_r s0 Hni0 HK0 ltac:(intros e fs' E; rewrite Hr0 in E; injection E as <- _; eexists; reflexivity))
             (mg_fopen_rf s0 (sealZ IN_NAME) iR D Hr0 Hd0 DL DB)). }
  intros o. cbv beta. apply TDO_point. intros s1 ((Hok1 & Herr1) & Fs1 & Hc1).
  destruct o as [fin | er]; cbv iota.
  2:{ (* fopen failed: perror, -1 *)
    eapply TDO_bind; [apply TDO_call; [apply TDO_frame0, TD_perror; [vm_compute; reflexivity| apply SE]| apply mg_perror_keep]|].
    intros []. apply TDO_ret. intros s ->. right. split; [lia|].
    split; [exists iR; rewrite Fs1; exact (conj Hr0 Hd0)|].
    split; [intros k e E; rewrite (Herr1 er eq_refl k) in E; exact (Hni0 k e E)| rewrite Fs1; exact HK0]. }
  destruct Hc1 as (Hrf1 & Hbuf & Hfd0 & Hfree1 & Dq1).
  pose proof (Hok1 fin eq_refl) as Hrg1. pose proof (fd_rangeb_bounds _ Hrg1) as Hr12.
  assert (HK1 : Kp (gs_fs s1)) by (rewrite Fs1; exact HK0).
  assert (Hnl1 : nolive_but (Z_to_bv 64 (mf_fd fin)) s1 pOUT).
  { intros k e Hk E. rewrite (Dq1 k Hk) in E. exact (Hno0 k e E). }
  eapply TDO_bind.
  { exact (tdo_sall T _ _ _ _ _ _ (TDO_frame T _ [fb fin] _ _ _ _ (TD_gzopen_w s1 (Z_to_bv 64 (mf_fd fin)) mode pm Hpm Hwm Hnl1 HK1))
             (SALL_pre _ _ _ _ (fun s E => eq_ind_r (fun s' => gq s1 s') (gq_refl s1) E)
                (gzopen_wr vsnprintf OUT_NAME s1 mode pm Hpm Hwm))). }
  intros out. cbv beta. apply TDO_point. intros s2 (Hrg2 & Hc2).
  destruct Hc2 as [(-> & Hq2) | (g & en & -> & Elv & Hfree2 & Hg0 & Dq2 & Ht2 & Ge2 & Hfr2)]; cbv iota; cbn [oblk app].
  - (* gzopen failed: the "can't gzopen" line, fclose(in), -1 *)
    eapply TDO_bind; [apply TDO_call; [apply TDO_frame0, TD_stderr, pieces_cant_ok| apply stderr_fprintf_keep]|].
    intros [].
    destruct Hq2 as [Ed2 Ef2].
    assert (Hrf2 : rfF s2 fin iR D 0)
      by (apply (rfF_frame s1); [exact Hrf1| rewrite Ef2; reflexivity| unfold gfd; rewrite Ed2; reflexivity]).
    eapply TDO_bind.
    { exact (tdo_sall T _ _ _ _ _ _ (TD_fclose_r fin s2 iR D 0 Hrf2 Hrg1 Hbuf) (mg_fclose_rf s2 fin Hbuf Hfd0)). }
    intros r. apply TDO_ret. intros s (-> & Fs3 & Dq3 & Hrm). specialize (Hrm eq_refl).
    right. split; [lia|].
    split; [exists iR; rewrite Fs3, Ef2, Fs1; exact (conj Hr0 Hd0)|].
    split; [| rewrite Fs3, Ef2; exact HK1].
    intros k e E. destruct (bv_eqb k (Z_to_bv 64 (mf_fd fin))) eqn:Ek.
    + apply bv_eqb_eq in Ek. subst k. rewrite Hrm in E. discriminate E.
    + apply bv_neq_of in Ek. rewrite (Dq3 k Ek), Ed2 in E. exact (Hnl1 k e Ek E).
  - (* gz_compress, then unlink(IN_NAME) *)
    destruct (Kp_open (gs_fs s1) en (gs_fs s2) HK1 Ht2) as (HK2 & iW & offW & ->).
    destruct (flw_target_w _ _ _ _ _ Ht2) as [Hd2 ->].
    pose proof (Hfr2 iW (Z_to_bv 64 0) eq_refl (Hrg2 g eq_refl)) as Hf2.
    destruct Hwm as (_ & _ & _ & _ & _ & Hlv).
    assert (Hfk : Z_to_bv 64 (g_fd g) <> Z_to_bv 64 (mf_fd fin)).
    { intros E. destruct Hrf1 as (_ & off & (G1 & _) & _). unfold gfd in G1. rewrite <- E, Hfree2 in G1.
      discriminate G1. }
    assert (Gr2 : gfd s2 (mf_fd fin) = gfd s1 (mf_fd fin))
      by (unfold gfd; apply Dq2; intros E; apply Hfk; symmetry; exact E).
    set (nm := fs_lookup (gs_fs s2)).
    assert (Hnm2 : NM nm s2) by (intros q; reflexivity).
    assert (Hrd2 : open_target (gs_fs s2) pIN 0 = Some (FdFile iR (Z_to_bv 64 0), gs_fs s2)).
    { apply (ot_rd_sub (gs_fs s2) (gs_fs s1)); [exact (ot_wr_names _ _ _ _ _ _ Gw Ga Ge Ht2)| rewrite Fs1; exact Hr0]. }
    assert (Hro2 : open_target (gs_fs s2) pOUT 0 = Some (FdFile iW (Z_to_bv 64 0), gs_fs s2))
      by exact (ot_wr_rd _ _ _ _ _ _ Gw Ga Ge Gm Ht2).
    assert (HDr : exists Dr, rfF s2 fin iR Dr 0 /\ (iW <> iR \/ Dr = []) /\ (Dr = D \/ Dr = [])).
    { destruct (Z.eq_dec iW iR) as [EWR | NWR].
      - exists []. split; [| split; [right; reflexivity| right; reflexivity]].
        subst iW. exact (rfF_empty s1 s2 fin iR D Hrf1 Hbuf Hd2 Gr2).
      - exists D. split; [| split; [left; exact NWR| left; reflexivity]].
        apply (rfF_frame s1); [exact Hrf1| | exact Gr2].
        exact (ot_wr_other _ _ _ _ _ _ Gw Ga Ge Ht2 iR (not_eq_sym NWR)). }
    destruct HDr as (Dr & Hrf2 & HIR & HDD).
    assert (DBr : bytes_ok Dr) by (destruct HDD as [-> | ->]; [exact DB| constructor]).
    assert (DMr : zlen Dr <= MG_MAXSIZE)
      by (destruct HDD as [-> | ->]; [exact DM| change (zlen (@nil Z)) with 0; unfold MG_MAXSIZE; lia]).
    assert (Hfur : zlen Dr < Z.of_nat fuel)
      by (destruct HDD as [-> | ->]; [exact Hfu| change (zlen (@nil Z)) with 0; unfold zlen in Hfu; lia]).
    assert (HCI : CI iW iR Dr nm (lv_of (g_level g)) (g_strategy g) (mf_fd fin) fin g 0 s2).
    { split; [exact Hrf2|]. split; [reflexivity|].
      split; [left; split; [reflexivity| split; [exact Hf2| split; reflexivity]]|].
      split; [exact Hrg1|].
      split; [| split; [exact HIR| exact Hnm2]].
      intros k e Hk1 Hk2 E. rewrite (Dq2 k Hk2) in E. exact (fe_names_false _ _ (Hnl1 k e Hk1 E)). }
    eapply TDO_bind.
    { apply (TDO_pre T _ (CI iW iR Dr nm (lv_of (g_level g)) (g_strategy g) (mf_fd fin) fin g 0));
        [intros s ->; exact HCI|].
      apply (td_gz_compress vsnprintf gfuel T hblk FIN1 FIN2 TD_fread TD_gzwrite TD_error TD_fclose_r TD_gzclose_w
               iW iR Dr nm DBr DMr);
        [exact Hfur
        | unfold lv_of; rewrite Elv; destruct (Z.eqb_spec (pm_level pm) Z_DEFAULT_COMPRESSION); lia
        | destruct Hf2 as (_ & _ & _ & _ & _ & _ & _ & _ & Hst); exact (proj1 Hst)]. }
    intros []. apply TDO_point. intros s3 (Hni3 & Hno3 & Hnm3 & Hx3).
    assert (Hro3 : open_target (gs_fs s3) pOUT 0 = Some (FdFile iW (Z_to_bv 64 0), gs_fs s3))
      by exact (ot_rd_ext _ _ _ _ Hnm3 Hro2).
    assert (HK3 : Kp (gs_fs s3))
      by (apply (Kp_sub (gs_fs s2)); [intros q x E; rewrite Hnm3 in E; exact E| rewrite Hnm3; reflexivity| rewrite Hnm3; reflexivity| exact HK2]).
    eapply TDO_bind.
    { exact (tdo_sall T _ _ _ _ _ _ (TD_unlink s3 Hni3 HK3)
               (unlink_keep s3 (sealZ IN_NAME))). }
    intros r4. apply TDO_ret. intros s ((Sub4 & Dat4 & Er4 & Et4) & Fd4 & _).
    left. split; [reflexivity|].
    split; [intros k e E; rewrite Fd4 in E; exact (Hni3 k e E)|].
    split; [intros k e E; rewrite Fd4 in E; exact (Hno3 k e E)|].
    split; [exact (Kp_sub _ _ Sub4 Er4 Et4 HK3)|].
    destruct Hx3 as (x & Hx & Hss). exists (lv_of (g_level g)), (g_strategy g), x.
    split; [unfold lv_of; rewrite Elv; destruct (Z.eqb_spec (pm_level pm) Z_DEFAULT_COMPRESSION); lia|].
    split; [destruct Hf2 as (_ & _ & _ & _ & _ & _ & _ & _ & Hst); exact (proj1 Hst)|].
    split; [destruct Hx as [-> | ->]; [destruct HDD as [-> | ->]; [left| right]; reflexivity| right; reflexivity]|].
    destruct (rd_after_unlink _ _ _ _ _ Sub4 Dat4 Hro3 eq_refl) as [N4 | (O4 & D4)]; [left; exact N4|].
    right. exists iW. split; [exact O4|].
    apply (SESS_frame _ _ _ s3); [exact Hss| exact D4].
Qed.

End S3CW.
