(** * MgT.TdOpen —         (minigzip S3's TD facts, 2026-11-03): fopen and fclose, with the FILE block's ownership
    ([TdW.tdoW],        's [tdo]).

    - [alloc_fd_ge3]: with the three channels bound ([TdW.chan012]), open's lowest free fd is 3 .. 4096;
    - [g_sys_openW_spec]: GzStW's open ([GzM.MFile.g_sys_open_spec]'s walk at the W guard): an errno and the ghost
      as it was, or lps's lowest free fd and [open_ghost].  #2049: it is [MgTG.TdGzKit.g_sys_openW_spec] (a /tmp
      name, [GzM.MFile.open_hubb], the lowest fd free);
    - [g_sys_ioctlFW_spec], [g_malloc_GR], [g_sys_close_bound]: __fdopen's ioctl (lps's answer, never 0), the
      allocator at a fixed ghost, and a close of a bound fd (0, the fd removed);
    - [tdoW_fopen]: S3's TD_fopen, giving the FILE's block; [tdoW_fclose_w] / [tdoW_fclose_r]: S3's TD_fclose_*,
      taking it (a read FILE closed with its buffer empty, as the harness does).  #2049: [tdoW_fopen] takes a /tmp
      name whose walk lps models ([TdNodes.open_held_false]), [open_hubb] and a free lowest fd, in place of the old
      model's name test and [MgS3U.nolive]; its post no longer reads the name's key. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.Fs Require Open.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState ITree Nodes Decode RelSpec RelSpecF Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad MSafe Prog KStep Stdio.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzRel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzGhost GzStW GzStdioMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MOwn MFile MDriver.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgS3U MgWFile MgRLoad MgRFile MgStdioF MgStdioR.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgT Require Import TdW TdNodes TdWrite TdRead.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgTG Require TdGzKit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).

(* ------------------------------------------------------------------------- *)
(* open's lowest free fd                                                     *)
(* ------------------------------------------------------------------------- *)

Lemma alloc_aux_S : forall fds c f,
  alloc_fd_aux fds c (S f) = match fd_lookup fds c with None => c | Some _ => alloc_fd_aux fds (c + Z_to_bv 64 1)%bv f end.
Proof. reflexivity. Qed.

Lemma alloc_aux_ge : forall fuel fds c, bv_unsigned c + Z.of_nat fuel < 2 ^ 64 ->
  bv_unsigned c <= bv_unsigned (alloc_fd_aux fds c fuel).
Proof.
  induction fuel as [|f IH]; intros fds c H; [cbn [alloc_fd_aux]; lia|].
  pose proof (bv_unsigned_in_range 64 c) as Rc. unfold bv_modulus in Rc. change (2 ^ Z.of_N 64) with (2 ^ 64) in Rc.
  rewrite alloc_aux_S. destruct (fd_lookup fds c); [|lia].
  assert (E : bv_unsigned (c + Z_to_bv 64 1)%bv = bv_unsigned c + 1).
  { rewrite bv_add_unsigned, unsigned_lit by lia. apply bv_wrap_small. unfold bv_modulus.
    change (2 ^ Z.of_N 64) with (2 ^ 64). lia. }
  pose proof (IH fds (c + Z_to_bv 64 1)%bv ltac:(rewrite E; lia)) as H2. rewrite E in H2. lia.
Qed.

Lemma alloc_fd_ge3 : forall s, chan012 s -> 3 <= bv_unsigned (alloc_fd (gs_fds s)) <= 4096.
Proof.
  intros s (H0 & H1 & H2). split; [| apply LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.Fs.Open.alloc_fd_le].
  unfold alloc_fd. rewrite alloc_aux_S. destruct (fd_lookup (gs_fds s) (wz 0)); [|contradiction].
  replace (wz 0 + Z_to_bv 64 1)%bv with (wz 1) by (apply bv_eq; reflexivity).
  rewrite alloc_aux_S. destruct (fd_lookup (gs_fds s) (wz 1)); [|contradiction].
  replace (wz 1 + Z_to_bv 64 1)%bv with (wz 2) by (apply bv_eq; reflexivity).
  rewrite alloc_aux_S. destruct (fd_lookup (gs_fds s) (wz 2)); [|contradiction].
  replace (wz 2 + Z_to_bv 64 1)%bv with (wz 3) by (apply bv_eq; reflexivity).
  pose proof (alloc_aux_ge 4093 (gs_fds s) (wz 3) ltac:(rewrite unsigned_lit by lia; lia)) as H.
  rewrite unsigned_lit in H by lia. exact H.
Qed.

Section WithCeiling.
Context {CE__ : Ceiling}.

(* ------------------------------------------------------------------------- *)
(* open (W)                                                                  *)
(* ------------------------------------------------------------------------- *)

Lemma g_sys_openW_spec : forall X path fl mode s0,
  tmp_okp (bytes_of path) = true -> oflags_okb (Z.lor fl O_LARGEFILE) = true ->
  open_guardW s0 (bytes_of path) (Z.lor fl O_LARGEFILE) = false ->
  open_hubb s0 (bytes_of path) (Z.lor fl O_LARGEFILE) = true ->
  3 <= bv_unsigned (alloc_fd (gs_fds s0)) <= 4096 ->
  fd_lookup (gs_fds s0) (alloc_fd (gs_fds s0)) = None ->
  mspec (fun s mo => s = s0 /\ own_g X s mo) (g_sys_openW path fl mode)
        (fun v s mo => own_g X s mo
           /\ ((v = bv_unsigned (alloc_fd (gs_fds s0)) /\ open_okb s0 (bytes_of path) (Z.lor fl O_LARGEFILE) = true
                /\ fd_lookup (gs_fds s0) (alloc_fd (gs_fds s0)) = None
                /\ s = open_ghost (bytes_of path) (Z.lor fl O_LARGEFILE) v s0)
               \/ (- 4095 <= v < 0 /\ s = s0))).
Proof. intros X path fl mode s0. exact (TdGzKit.g_sys_openW_spec X path fl mode s0). Qed.

(* ------------------------------------------------------------------------- *)
(* ioctl, malloc, close                                                      *)
(* ------------------------------------------------------------------------- *)

Lemma g_sys_ioctlFW_spec : forall X fd s0, fd_rangeb fd = true ->
  (forall a b, gfd s0 fd <> Some (FdUrandom a b)) ->
  mspec (fun s mo => s = s0 /\ own_g X s mo) (g_sys_ioctlFW fd)
        (fun r s mo => own_g X s mo /\ s = s0 /\ r = ioctl_resW s0 fd).
Proof.
  intros X fd s0 Hr Hu. unfold g_sys_ioctlFW.
  eapply mspec_bind; [apply mspec_get|]. intros s1.
  apply mspec_pointwise. intros s2 mo2 [-> (-> & Ho)]. rewrite Hr.
  destruct (own_g_ghost _ _ _ Ho) as [EF EFS].
  apply mspec_sys. intros s mo [-> ->]. split.
  { (* #2049: no ioctl node on a /dev/urandom fd *)
    cbn [nsafe]. rewrite EF. unfold gfd in Hu.
    destruct (fd_lookup (gs_fds s0) (Z_to_bv 64 fd)) as [e|] eqn:Ef; [|exact I].
    destruct e; try exact I. exact (Hu _ _ eq_refl). }
  intros rsp mo' evs Hst.
  cbn [nstep] in Hst. destruct Hst as (_ & -> & ->). rewrite EF.
  exists (ioctl_resW s0 fd). split; [| split; [exact Ho| split; reflexivity]].
  unfold ioctl_resW, gfd. destruct (fd_lookup (gs_fds s0) (wz fd)).
  - apply dec_isW_err. unfold ENOTTY. lia.
  - apply dec_isW_err. unfold EBADF. lia.
Qed.

Lemma gwf_same : forall s s', gs_fds s' = gs_fds s -> gs_fs s' = gs_fs s -> gwf s -> gwf s'.
Proof. intros s s' E1 E2 H. unfold gwf, chan012 in *. rewrite E1, E2. exact H. Qed.

Lemma g_malloc_k : forall X n F FS, 0 <= n ->
  mspec (own_k X F FS) (g_malloc n)
        (fun r s mo => match r with Some p => own_k (fst p :: X) F FS s mo | None => own_k X F FS s mo end).
Proof.
  intros X n F FS Hn. unfold g_malloc.
  eapply (mspec_bind _ _ _ _
            (fun r s mo => match r with Some p => own_k (fst p :: X) F FS s mo | None => own_k X F FS s mo end));
    [exact (g_raw_malloc_spec_k X n F FS Hn)|].
  intros [b|]; cbn beta iota.
  - eapply mspec_bind with (Q1 := fun _ s mo => own_k (b :: X) F FS s mo); [eapply mspec_conseq; [apply pick_z_spec| |]|].
    { intros s1 mo1 [H _]. exact H. } { intros a s1 mo1 H. exact H. }
    intros a. apply mspec_ret. intros s1 mo1 H. exact H.
  - apply mspec_ret. intros s1 mo1 H. exact H.
Qed.

Lemma g_malloc_GR : forall X n F FS, 0 <= n -> (forall s, ghost_is F FS s -> gwf s) ->
  mspec (fun s mo => GR X s mo /\ ghost_is F FS s) (g_malloc n)
        (fun r s mo => GR (match r with Some p => fst p :: X | None => X end) s mo /\ ghost_is F FS s).
Proof.
  intros X n F FS Hn HW. eapply mspec_conseq; [exact (g_malloc_k X n F FS Hn)| intros s mo [[Ho _] HG]; split; [exact Ho| exact HG]|].
  intros [p|] s mo [Ho' HG']; (split; [split; [exact Ho'| exact (HW s HG')]| exact HG']).
Qed.

Lemma g_sys_close_bound : forall X fd s0 e, fd_rangeb fd = true -> gfd s0 fd = Some e ->
  mspec (fun s mo => s = s0 /\ own_g X s mo) (g_sys_close fd)
        (fun r s mo => own_g X s mo /\ r = 0 /\ s = close_ghost fd s0).
Proof.
  intros X fd s0 e Hr Hg. unfold g_sys_close. cbv zeta.
  assert (Hn1 : (fd =? -1) = false) by (apply Z.eqb_neq; unfold fd_rangeb in Hr; apply andb_true_iff in Hr as [Hr _];
                                        apply Z.leb_le in Hr; lia).
  rewrite Hn1, Hr. cbn [orb].
  eapply mspec_bind with (Q1 := fun v s mo => s = s0 /\ v = 0
                                 /\ OWN X (Gg (fd_remove (gs_fds s0) (wz fd)) (gs_fs s0)) (gs_p s0) mo).
  - apply mspec_sys. intros s mo [-> Ho]. split; [exact I|]. intros rsp mo' evs Hst.
    destruct (own_g_ghost _ _ _ Ho) as [EF EFS].
    pose proof Hst as (_ & _ & Hc). rewrite EF in Hc. unfold gfd in Hg. rewrite Hg in Hc. destruct Hc as [-> Emo].
    exists 0. split; [apply dec_rz_val; [lia| reflexivity]|]. split; [reflexivity|]. split; [reflexivity|].
    eapply own_g_node; [exact Ho| exact Hst| exact I| subst mo'; reflexivity| |].
    + subst mo'. cbn [m_fds with_fds]. try rewrite EF. reflexivity.
    + subst mo'. cbn [m_fs with_fds]. exact EFS.
  - intros v. apply mspec_pointwise. intros s mo (-> & -> & H). cbn [Z.eqb].
    eapply mspec_bind with (Q1 := fun _ s' mo' => s' = close_ghost fd s0 /\ mo' = mo).
    + apply mspec_upd'. intros s' mo' [-> ->]. split; reflexivity.
    + intros u. apply mspec_ret. intros s' mo' [-> ->]. split; [exact H| split; reflexivity].
Qed.

(* ------------------------------------------------------------------------- *)
(* fopen                                                                     *)
(* ------------------------------------------------------------------------- *)

Definition fopen_blk (r : mfile + Z) : list bptr := match r with inl f => [fst (mf_ptr f)] | inr _ => [] end.

Lemma gwf_open : forall p fl v s, gwf s -> (open_word fl =? 0) || negb (open_appendb fl) = true ->
  gwf (open_ghost p fl v s).
Proof. intros p fl v s Hw _. exact (TdGzKit.gwf_open p fl v s Hw). Qed.

Lemma gwf_close : forall fd s, 3 <= fd < 2 ^ 32 -> gwf s -> gwf (close_ghost fd s).
Proof.
  intros fd s Hfd (Hn & Hs & Hc). unfold close_ghost. split; [cbn [gs_fds set_ghost]; apply nodup_remove; exact Hn|].
  split; [exact Hs| apply chan_remove; [exact Hfd| exact Hc]].
Qed.

Lemma fd_rangeb_bounds : forall fd, fd_rangeb fd = true -> 3 <= fd < 2 ^ 32.
Proof. intros fd H. unfold fd_rangeb in H. apply andb_true_iff in H as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2. lia. Qed.

(** The open's guard at an absolute name is GzSt's [open_unmodeledb] alone; a walk lps models gives it
    false, and so does a create walk that does not end in [Fs.ROutside] (a create that ends in [Fs.RParent] is
    answered: -EISDIR). *)
Lemma open_held_false_u : forall s p fl, Fs.path_absolute p = true -> open_unmodeledb (gs_fs s) p fl = false ->
  open_held s p fl = false.
Proof. intros s p fl Ha Hu. unfold open_held. rewrite Ha, Hu. reflexivity. Qed.

Lemma unmod_of_res : forall fs p fl, res_modeled (open_res fs p fl) -> open_unmodeledb fs p fl = false.
Proof.
  intros fs p fl H. unfold open_unmodeledb.
  destruct (open_res fs p fl); cbn in H |- *; first [reflexivity| contradiction].
Qed.

Lemma unmod_of_cres : forall fs p fl, cres_modeled (open_res fs p fl) -> (open_word fl =? 0) = false ->
  open_unmodeledb fs p fl = false.
Proof.
  intros fs p fl H Hw. unfold open_unmodeledb.
  destruct (open_res fs p fl); cbn in H |- *; first [reflexivity| contradiction| exact Hw].
Qed.

(** S3's TD_fopen, giving the FILE's block.  #2049: a /tmp name whose walk at fopen's flags lps models, which the
    hub answers ([open_hubb]), and a free lowest fd.  The walk premise is GzSt's [open_unmodeledb] (false
    also at a create walk that ends in [Fs.RParent], which the hub now answers). *)
Lemma tdoW_fopen : forall (s0 : GSt) (path : list Z) (wr : bool),
  tmp_okp (bytes_of path) = true ->
  open_unmodeledb (gs_fs s0) (bytes_of path) (Z.lor (if wr then FOPEN_W else FOPEN_R) O_LARGEFILE) = false ->
  open_hubb s0 (bytes_of path) (Z.lor (if wr then FOPEN_W else FOPEN_R) O_LARGEFILE) = true ->
  fd_lookup (gs_fds s0) (alloc_fd (gs_fds s0)) = None ->
  tdoW [] (fun s => s = s0) (mg_fopen path wr) fopen_blk
     (fun r s => (forall f, r = inl f -> fd_rangeb (mf_fd f) = true)
                 /\ (forall e, r = inr e -> forall k, fd_lookup (gs_fds s) k = fd_lookup (gs_fds s0) k)).
Proof.
  intros s0 path wr Hn Hm Hh Hfree X. cbn [app]. unfold mg_fopen.
  (* #2049: a write FILE's fd is no urandom fd: the hub's write open finds no device ([open_hubb]) *)
  assert (Hnu : wr = true -> forall a b,
             open_entry (gs_fs s0) (bytes_of path) (Z.lor (if wr then FOPEN_W else FOPEN_R) O_LARGEFILE)
             <> FdUrandom a b).
  { intros -> a b. unfold open_hubb in Hh. unfold open_entry, open_target.
    replace (open_word (Z.lor FOPEN_W O_LARGEFILE) =? 0) with false in * by (vm_compute; reflexivity).
    replace (open_exclb (Z.lor FOPEN_W O_LARGEFILE)) with false by (vm_compute; reflexivity).
    replace (open_appendb (Z.lor FOPEN_W O_LARGEFILE)) with false by (vm_compute; reflexivity).
    cbn [orb] in Hh.
    destruct (open_res (gs_fs s0) (bytes_of path) (Z.lor FOPEN_W O_LARGEFILE)) as [k [i| |[|]|lb]|par nm|kn|pre| | |dp nm];
      cbn in Hh |- *; first [discriminate | congruence]. }
  set (fl := if wr then FOPEN_W else FOPEN_R) in *.
  assert (Hf : oflags_okb (Z.lor fl O_LARGEFILE) = true) by (unfold fl; destruct wr; vm_compute; reflexivity).
  assert (Hap : (open_word (Z.lor fl O_LARGEFILE) =? 0) || negb (open_appendb (Z.lor fl O_LARGEFILE)) = true)
    by (unfold fl; destruct wr; vm_compute; reflexivity).
  apply mspec_pointwise. intros s mo [-> [Ho Hw]].
  assert (Hg : open_guardW s0 (bytes_of path) (Z.lor fl O_LARGEFILE) = false)
    by (unfold open_guardW; exact (open_held_false_u s0 _ _ (tmp_okp_abs _ Hn) Hm)).
  pose proof (alloc_fd_ge3 s0 (proj2 (proj2 Hw))) as Ha.
  eapply mspec_bind with (Q1 := fun v s1 mo1 => own_g X s1 mo1
           /\ ((v = bv_unsigned (alloc_fd (gs_fds s0)) /\ open_okb s0 (bytes_of path) (Z.lor fl O_LARGEFILE) = true
                /\ fd_lookup (gs_fds s0) (alloc_fd (gs_fds s0)) = None
                /\ s1 = open_ghost (bytes_of path) (Z.lor fl O_LARGEFILE) v s0)
               \/ (- 4095 <= v < 0 /\ s1 = s0))).
  { eapply mspec_pre; [exact (g_sys_openW_spec X path fl FOPEN_MODE s0 Hn Hf Hg Hh Ha Hfree)|].
    intros s1 mo1 [-> ->]. split; [reflexivity| exact Ho]. }
  intros v. apply mspec_pointwise. intros s1 mo1 (Ho1 & [(Ev & Hok & Hlk & Es1) | (Hv & Es1)]).
  2:{ replace (v <? 0) with true by (symmetry; apply Z.ltb_lt; lia).
      apply mspec_ret. intros s' mo' [-> ->]. subst s1. cbn [fopen_blk app].
      split; [split; [intros f Ef; discriminate Ef| intros e _ k; reflexivity]|]. split; [exact Ho1| exact Hw]. }
  replace (v <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
  assert (Hw1 : gwf s1) by (rewrite Es1; apply gwf_open; [exact Hw| exact Hap]).
  assert (Hrv : fd_rangeb v = true)
    by (unfold fd_rangeb; apply andb_true_iff; split; [apply Z.leb_le| apply Z.ltb_lt]; lia).
  assert (Hb1 : gfd s1 v = Some (open_entry (gs_fs s0) (bytes_of path) (Z.lor fl O_LARGEFILE)))
    by (rewrite Es1; apply open_ghost_fd).
  eapply mspec_bind with (Q1 := fun o s2 mo2 =>
      GR (match o with Some pb => fst pb :: X | None => X end) s2 mo2 /\ ghost_is (gs_fds s1) (gs_fs s1) s2).
  { unfold mg_fdopen.
    eapply mspec_bind; [eapply mspec_pre; [apply (g_malloc_GR X FILE_BLOCK (gs_fds s1) (gs_fs s1));
                                            [unfold FILE_BLOCK; lia| intros s' [E1 E2]; exact (gwf_same s1 s' E1 E2 Hw1)]|]|].
    { intros s' mo' [-> ->]. split; [split; [exact Ho1| exact Hw1]| split; reflexivity]. }
    intros [pb|]; [| apply mspec_ret; intros s' mo' H; exact H].
    apply mspec_pointwise. intros s2 mo2 [[Ho2 Hw2] HG2].
    assert (Hb2 : gfd s2 v = Some (open_entry (gs_fs s0) (bytes_of path) (Z.lor fl O_LARGEFILE)))
      by (unfold gfd; destruct HG2 as [E21 _]; rewrite E21; exact Hb1).
    eapply mspec_bind with (Q1 := fun _ s mo => GR (fst pb :: X) s mo /\ ghost_is (gs_fds s1) (gs_fs s1) s).
    - destruct wr.
      + eapply mspec_bind with (Q1 := fun r s mo => own_g (fst pb :: X) s mo /\ s = s2 /\ r = ioctl_resW s2 v).
        { assert (Hu2 : forall a b, gfd s2 v <> Some (FdUrandom a b))
            by (intros a b E; rewrite Hb2 in E; injection E as E; exact (Hnu eq_refl a b E)).
          eapply mspec_pre; [exact (g_sys_ioctlFW_spec (fst pb :: X) v s2 Hrv Hu2)|].
          intros s' mo' [-> ->]. split; [reflexivity| exact Ho2]. }
        intros r. apply mspec_pointwise. intros s3 mo3 (Ho3 & -> & ->).
        assert (Er : (ioctl_resW s2 v =? 0) = false) by (unfold ioctl_resW; rewrite Hb2; reflexivity).
        rewrite Er. apply mspec_ret. intros s' mo' [-> ->]. split; [split; [exact Ho3| exact Hw2]| exact HG2].
      + apply mspec_ret. intros s' mo' [-> ->]. split; [split; [exact Ho2| exact Hw2]| exact HG2].
    - intros u. apply mspec_ret. intros s' mo' H. exact H. }
  intros [pb|].
  - (* the FILE *)
    apply mspec_ret. intros s2 mo2 [HGR HG2]. cbn [fopen_blk app]. split; [| exact HGR]. split.
    + intros f Ef. injection Ef as <-. cbn [mf_fd]. exact Hrv.
    + intros e Ee. discriminate Ee.
  - (* malloc failed: close the fd, then an errno the model does not know *)
    apply mspec_pointwise. intros s2 mo2 [[Ho2 Hw2] HG2].
    assert (Hb2 : gfd s2 v = Some (open_entry (gs_fs s0) (bytes_of path) (Z.lor fl O_LARGEFILE)))
      by (unfold gfd; destruct HG2 as [E21 _]; rewrite E21; exact Hb1).
    eapply mspec_bind with (Q1 := fun r s mo => own_g X s mo /\ r = 0 /\ s = close_ghost v s2).
    { eapply mspec_pre; [exact (g_sys_close_bound X v s2 _ Hrv Hb2)|]. intros s' mo' [-> ->]. split; [reflexivity| exact Ho2]. }
    intros r. apply mspec_pointwise. intros s3 mo3 (Ho3 & _ & Es3).
    assert (Hw3 : gwf s3) by (rewrite Es3; apply gwf_close; [apply fd_rangeb_bounds; exact Hrv| exact Hw2]).
    assert (Ef3 : gs_fds s3 = gs_fds s0).
    { rewrite Es3. unfold close_ghost. cbn [gs_fds set_ghost]. destruct HG2 as [E21 _]. rewrite E21, Es1.
      unfold open_ghost. cbn [gs_fds set_ghost]. rewrite Ev, Z_to_bv_bv_unsigned. apply md_remove_insert. exact Hlk. }
    eapply mspec_bind with (Q1 := fun _ s mo => s = s3 /\ GR X s mo).
    { eapply mspec_pre; [apply (pick_z_spec (fun s mo => s = s3 /\ GR X s mo))|]. intros s' mo' [-> ->].
      split; [reflexivity| split; [exact Ho3| exact Hw3]]. }
    intros e. apply mspec_ret. intros s4 mo4 [-> HGR]. cbn [fopen_blk app]. split; [| exact HGR]. split.
    + intros f Ef. discriminate Ef.
    + intros e' _ k. rewrite Ef3. reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* fclose                                                                    *)
(* ------------------------------------------------------------------------- *)

(* #2049: the write fd names an inode, and [write_ghost] reads no key (was: a premise on the key's lookup). *)
Lemma gfd_write_ghost : forall s fd (p : Fs.ino) off bs, gfd s fd = Some (FdFileW p off) ->
  gfd (write_ghost fd bs s) fd = Some (FdFileW p (off + len_word bs)%bv).
Proof.
  intros s fd p off bs Hg. unfold write_ghost. unfold gfd in Hg |- *. rewrite Hg.
  cbn [gs_fds set_ghost]. rewrite fd_lookup_insert, (proj2 (Fs.bv_eqb_eq _ _) eq_refl). reflexivity.
Qed.

(** The close and the free after the flush, on a bound fd at 3 or above. *)
Lemma fclose_tail : forall X (f : mfile) s1 e, fd_rangeb (mf_fd f) = true -> gfd s1 (mf_fd f) = Some e ->
  mspec (fun s mo => s = s1 /\ GR (fst (mf_ptr f) :: X) s mo)
        (r <- g_sys_close (mf_fd f) ;; _ <- g_free (Some (mf_ptr f)) ;; mret (if r =? 0 then 0 else -1))
        (fun r s mo => r = 0 /\ GR X s mo).
Proof.
  intros X f s1 e Hr He. apply mspec_pointwise. intros s mo [-> [Ho1 Hw1]].
  eapply mspec_bind with (Q1 := fun r s2 mo2 => own_g (fst (mf_ptr f) :: X) s2 mo2 /\ r = 0 /\ s2 = close_ghost (mf_fd f) s1).
  { eapply mspec_pre; [exact (g_sys_close_bound _ (mf_fd f) s1 e Hr He)|]. intros s2 mo2 [-> ->]. split; [reflexivity| exact Ho1]. }
  intros r. apply mspec_pointwise. intros s2 mo2 (Ho2 & -> & Es2).
  assert (Hw2 : gwf s2) by (rewrite Es2; apply gwf_close; [apply fd_rangeb_bounds; exact Hr| exact Hw1]).
  eapply mspec_bind with (Q1 := fun _ s3 mo3 => own_k X (gs_fds s2) (gs_fs s2) s3 mo3).
  { unfold g_free. eapply mspec_pre; [apply (g_raw_free_spec_k X (fst (mf_ptr f)) (gs_fds s2) (gs_fs s2))|].
    intros s3 mo3 [-> ->]. split; [exact Ho2| split; reflexivity]. }
  intros u. apply mspec_ret. intros s3 mo3 [Ho3 [E1 E2]]. split; [reflexivity|].
  split; [exact Ho3| apply (gwf_same s2); [exact E1| exact E2| exact Hw2]].
Qed.

(** S3's TD_fclose_w: a write FILE ([wfF]) whose fd is in range, taking its block; close answers 0. *)
Lemma tdoW_fclose_w : forall (f : mfile) (s0 : GSt) (p : Fs.ino) (C : list Z),
  wfF s0 f p C -> fd_rangeb (mf_fd f) = true ->
  tdoW [fst (mf_ptr f)] (fun s => s = s0) (mg_fclose f) (fun _ => []) (fun r _ => r = 0).
Proof.
  intros f s0 p C (Hwr & C1 & Hwf & EC & Hb) Hr X. cbn [app]. unfold mg_fclose.
  apply mspec_pointwise. intros s mo [-> [Ho Hw]].
  pose proof Hwf as (Hg & _ & HC).
  eapply mspec_bind with (Q1 := fun _ s1 mo1 => GR (fst (mf_ptr f) :: X) s1 mo1 /\ exists e, gfd s1 (mf_fd f) = Some e).
  - destruct (Z.eqb_spec (zlen (mf_buf f)) 0) as [E0|E0].
    + apply mspec_ret. intros s1 mo1 [-> ->]. split; [split; [exact Ho| exact Hw]| eexists; exact Hg].
    + rewrite Hwr. eapply mspec_conseq; [apply (mg_wvF_spec (fst (mf_ptr f) :: X) (mf_fd f) (mf_buf f) [] s0 p C1 Hr Hwf)| |].
      * unfold zlen in *. cbn [length Z.of_nat]. unfold FBUFSIZ in Hb. lia.
      * intros s1 mo1 [-> ->]. split; [reflexivity| split; [exact Ho| exact Hw]].
      * intros u s1 mo1 [HG ->]. split; [exact HG| eexists; exact (gfd_write_ghost s0 (mf_fd f) p _ _ Hg)].
  - intros u. apply mspec_pointwise. intros s1 mo1 [HG [e He]].
    eapply mspec_conseq; [exact (fclose_tail X f s1 e Hr He)| intros s' mo' [-> ->]; split; [reflexivity| exact HG]|].
    intros r s' mo' [Er H]. split; [exact Er| exact H].
Qed.

(** S3's TD_fclose_r: a read FILE ([rfF]) with its buffer empty (the harness closes it at end of file), its fd in
    range, taking its block. *)
Lemma tdoW_fclose_r : forall (f : mfile) (s0 : GSt) (p : Fs.ino) (F : list Z) (pos : Z),
  rfF s0 f p F pos -> fd_rangeb (mf_fd f) = true -> mf_buf f = [] ->
  tdoW [fst (mf_ptr f)] (fun s => s = s0) (mg_fclose f) (fun _ => []) (fun r _ => r = 0).
Proof.
  intros f s0 p F pos (Hwr & off & Hrf & _) Hr Hb X. cbn [app]. unfold mg_fclose.
  rewrite Hb. replace (zlen (@nil Z) =? 0) with true by reflexivity.
  apply mspec_pointwise. intros s mo [-> HG].
  pose proof Hrf as (Hg & _).
  eapply mspec_bind with (Q1 := fun _ s1 mo1 => s1 = s0 /\ GR (fst (mf_ptr f) :: X) s1 mo1).
  { apply mspec_ret. intros s1 mo1 [-> ->]. split; [reflexivity| exact HG]. }
  intros u. eapply mspec_conseq; [exact (fclose_tail X f s0 _ Hr Hg)| intros s' mo' H; exact H|].
  intros r s' mo' [Er H]. split; [exact Er| exact H].
Qed.

End WithCeiling.
