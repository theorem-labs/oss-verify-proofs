(** * Mg3.MgROpen — gzopen(path, "rb") at minigzip's instance gives the read side's fresh handle (       , minigzip
      S3, 2026-11-03)

    [gzopen_rd]: when the sealed name [p] holds [F], gzopen(path, "rb") returns NULL with the ghost unchanged (a malloc
    failed, or the open was refused), or a handle in Mg3.MgRInv's fresh phase whose fd [fd] was free and now reads
    [F] at offset 0, every other fd and every file kept.  On the way: [rd_open] (a read open answers an errno or lps's
    lowest free fd, on the file at offset 0), [rd_lseek0] (lseek(fd, 0, SEEK_CUR) on it answers 0 and keeps it) and
    [gz_reset_rd] (gz_reset of a read handle). NEW.
           m29 (#2049): [rd_open]'s fd case also gives lps's verdict ([open_okb]); [open_post]'s handle case also
    states the fresh phase [rfresh] (so a caller may re-read the fd's inode as another file, as when a later open
    empties it); NEW [gzopen_rd_none]: a name whose read open binds nothing gives NULL. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Exec ITree Nodes Ceiling RelSpec RelSpecF.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzLib.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzGhost GzStW GzModelsRS GzOpenMg GzOpsMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgSAll MgWFile MgWLoop MgWInit MgWClose MgRFile MgRLoad MgRInv
  MgRDecomp.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Lemma SALL_point : forall {A} (I : GSt -> Prop) (m : @M GSt A) (P : A -> GSt -> Prop),
  (forall s1, I s1 -> SALL (fun s => s = s1) m P) -> SALL I m P.
Proof. intros A I m P H s Hs. exact (H s Hs s eq_refl). Qed.

Lemma SALL_bind_ret : forall {A B} (I : GSt -> Prop) (a : A) (k : A -> @M GSt B) (P : B -> GSt -> Prop),
  SALL I (k a) P -> SALL I (mbind (mret a) k) P.
Proof. intros A B I a k P H s Hs. exact (H s Hs). Qed.

Section ROpen.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Local Notation gops := (gr_opsMg vsnprintf).
Local Notation G := (gzst gptr GDS GISR).
Variable F x : list Z.
Variable path : list Z.
Local Notation p := (bytes_of (sealZ path)).
(**        m16 (#2049): the inode the name resolves to for a read open (an fd holds an inode, not a name). *)
Variable i : Fs.ino.

Definition FLR : Z := Z.lor (gz_oflag GZ_READ false false false) O_LARGEFILE.

Lemma flr_word : open_word FLR = 0. Proof. vm_compute. reflexivity. Qed.

(**        m16: the read open's word is 0, so it binds what a plain read open of the name binds. *)
Lemma flr_target : forall fs, open_target fs p FLR = open_target fs p 0.
Proof. intros fs. unfold open_target, open_res. rewrite flr_word. reflexivity. Qed.

(** A read open: an errno, or lps's lowest free fd, bound as [open_ghost] says.         m16: no premise on the
    name (the old one, a lookup of the name, was never read by the proof). *)
Lemma rd_open : forall (s1 : GSt) (md : Z),
  SALL (fun s => s = s1) (g_sys_openW (sealZ path) (gz_oflag GZ_READ false false false) md)
    (fun v s => (v < 0 /\ sys_failed v = true /\ s = s1)
             \/ (0 <= v /\ open_okb s1 p FLR = true /\ fd_lookup (gs_fds s1) (Z_to_bv 64 v) = None
                 /\ s = open_ghost p FLR v s1)).
Proof.
  intros s1 md. unfold g_sys_openW. apply SALL_get. intros s2.
  eapply SALL_pre with (Inv := fun s => s = s1 /\ s2 = s1); [intros s [-> ->]; split; reflexivity|].
  intros s [-> ->]. cbv zeta. fold FLR.
  destruct (open_guardW s1 p FLR); [exact I|].
  eapply (SALL_bind (fun s => s = s1)) with
    (Q := fun v s => s = s1 /\ ((v < 0 /\ sys_failed v = true)
                                 \/ (0 <= v /\ open_okb s1 p FLR = true
                                     /\ fd_lookup (gs_fds s1) (Z_to_bv 64 v) = None))); [| | reflexivity].
  - apply SALL_sys. intros s rsp v -> E. split; [reflexivity|]. unfold dec_open_g in E.
    destruct (dec_rz fd_ok rsp) as [v0|] eqn:Er; [| discriminate E].
    destruct (v0 <? 0) eqn:Hn.
    + injection E as <-. left. apply Z.ltb_lt in Hn. split; [exact Hn|].
      destruct (dec_rz_Some fd_ok rsp v0 Er) as [(e & _ & -> & He)| (_ & _ & Hv)]; [| lia].
      unfold sys_failed. apply andb_true_iff. split; [apply Z.leb_le| apply Z.ltb_lt]; lia.
    + destruct (open_okb s1 p FLR && (v0 =? bv_unsigned (alloc_fd (gs_fds s1)))
                && match fd_lookup (gs_fds s1) (alloc_fd (gs_fds s1)) with None => true | Some _ => false end)
        eqn:Eo; [| discriminate E].
      injection E as <-. right. apply Z.ltb_ge in Hn. split; [exact Hn|].
      apply andb_true_iff in Eo as [Eo Ef]. apply andb_true_iff in Eo as [Eok Ev]. apply Z.eqb_eq in Ev.
      split; [exact Eok|].
      rewrite Ev, Z_to_bv_bv_unsigned. destruct (fd_lookup (gs_fds s1) (alloc_fd (gs_fds s1))); [discriminate Ef|].
      reflexivity.
  - intros v. apply SALL_hypC. intros [(Hn & Hf) | (Hv & Hok & Hfree)].
    + replace (0 <=? v) with false by (symmetry; apply Z.leb_gt; lia). apply SALL_ret. intros s ->.
      left. split; [exact Hn| split; [exact Hf| reflexivity]].
    + replace (0 <=? v) with true by (symmetry; apply Z.leb_le; lia).
      eapply SALL_bind with (Q := fun _ s => s = open_ghost p FLR v s1); [apply SALL_upd; intros s ->; reflexivity|].
      intros []. apply SALL_ret. intros s ->. right.
      split; [exact Hv| split; [exact Hok| split; [exact Hfree| reflexivity]]].
Qed.

(** What lseek keeps of a read fd at offset 0. *)
Definition lk_post (s1 : GSt) (fd : Z) (s : GSt) : Prop :=
  gs_fs s = gs_fs s1 /\ gfd s fd = Some (FdFile i (Z_to_bv 64 0))
  /\ forall k, k <> Z_to_bv 64 fd -> fd_lookup (gs_fds s) k = fd_lookup (gs_fds s1) k.

(** lseek(fd, 0, SEEK_CUR) on a read fd at offset 0: 0, the fd unchanged.         m16: the fd holds the inode [i];
    no premise on the file (SEEK_CUR does not read its size). *)
Lemma rd_lseek0 : forall (s1 : GSt) (fd : Z),
  gfd s1 fd = Some (FdFile i (Z_to_bv 64 0)) ->
  SALL (fun s => s = s1) (c_lseek gops fd 0 SEEK_CUR) (fun r s => r = inl 0 /\ lk_post s1 fd s).
Proof.
  intros s1 fd Gf. unfold c_lseek. cbn [gsys_lseek gbind gret gr_opsMg gzopsMg].
  assert (Esk : seek_ghost s1 fd 0 SEEK_CUR = SkTo (Z_to_bv 64 0) (FdFile i (Z_to_bv 64 0))).
  { unfold seek_ghost. rewrite Gf. cbn [fe_file].
    replace (lseek_base (Z_to_bv 64 SEEK_CUR) (Z_to_bv 64 0) (len_word (fs_ino_data (gs_fs s1) i)))
      with (Some (Z_to_bv 64 0)) by reflexivity.
    replace (lseek_dest (Z_to_bv 64 0) (Z_to_bv 64 0)) with (Some (Z_to_bv 64 0)) by reflexivity.
    reflexivity. }
  eapply SALL_bind with (Q := fun v s => v = 0 /\ lk_post s1 fd s).
  - unfold g_sys_lseekW. apply SALL_get. intros s2.
    eapply SALL_pre with (Inv := fun s => s = s1 /\ s2 = s1); [intros s [-> ->]; split; reflexivity|].
    intros s [-> ->]. destruct (negb (fd_rangeb fd)); [exact I|]. rewrite Esk.
    eapply (SALL_bind (fun s => s = s1)) with (Q := fun v s => v = 0 /\ s = s1); [| | reflexivity].
    + apply SALL_sys. intros s rsp v -> Hd. destruct (dec_isW_Some _ _ _ _ Hd) as [-> _].
      split; reflexivity.
    + intros v. apply SALL_pure_l. intros ->.
      eapply SALL_bind with
        (Q := fun _ s => s = set_ghost (fd_insert (gs_fds s1) (Z_to_bv 64 fd) (FdFile i (Z_to_bv 64 0))) (gs_fs s1) s1).
      { apply SALL_put. intros s _. reflexivity. }
      intros []. apply SALL_ret. intros s ->. split; [reflexivity|]. split; [reflexivity|]. split.
      * rewrite gfd_set_ghost, fd_lookup_insert, bv_eqb_refl. reflexivity.
      * intros k Hk. cbn [gs_fds set_ghost]. rewrite fd_lookup_insert.
        destruct (bv_eqb (Z_to_bv 64 fd) k) eqn:E; [apply bv_eqb_eq in E; congruence| reflexivity].
  - intros v. apply SALL_pure_l. intros ->. apply SALL_ret. intros s H. split; [reflexivity| exact H].
Qed.

(** gz_error(Z_OK, NULL): err Z_OK, the message freed, nothing else. *)
Lemma gz_error_okE : forall (s0 : GSt) (g : G),
  SALL (gq s0) (gz_error gops g Z_OK None) (fun g' s => gq s0 s /\ gkE g' = gkE g /\ g_err g' = Z_OK).
Proof.
  intros s0 g. unfold gz_error. cbn [gbind gret gr_opsMg gzopsMg].
  eapply SALL_bind with (Q := fun g1 s => gq s0 s /\ gkE g1 = gkE g).
  - destruct (g_msg g) as [[q bs]|].
    + eapply SALL_bind with (Q := fun _ s => gq s0 s).
      * destruct (negb (g_err g =? Z_MEM_ERROR)); [apply g_free_gq| apply ret_gq].
      * intros []. apply SALL_ret. intros s Hs. split; [exact Hs| reflexivity].
    + apply SALL_ret. intros s Hs. split; [exact Hs| reflexivity].
  - (* zlib 1.4: gz_error has no x.have branch *)
    intros g1. cbv beta iota zeta.
    apply SALL_ret. intros s (Hs & Ek). split; [exact Hs|]. split; [exact Ek| reflexivity].
Qed.

(** gz_reset of a read handle.  zlib 1.4 (s2, 2026-11-12): the post gives [g_skip g' = 0] (was [g_seek g' = 0]) and,
    APPENDED, what gz_look and the reading entries test: junk -1, again 0, direct as it was. *)
Lemma gz_reset_rd : forall (s3 : GSt) (g : G), g_mode g = GZ_READ ->
  SALL (gq s3) (gz_reset gops g)
    (fun g' s => gq s3 s /\ g_mode g' = g_mode g /\ g_fd g' = g_fd g /\ g_want g' = g_want g
                 /\ g_size g' = g_size g /\ x_next (g_x g') = x_next (g_x g) /\ x_have (g_x g') = 0
                 /\ g_how g' = LOOK /\ g_eof g' = 0 /\ g_skip g' = 0 /\ g_err g' = Z_OK /\ s_ain (g_strm g') = 0
                 /\ g_junk g' = -1 /\ g_again g' = 0 /\ g_direct g' = g_direct g).
Proof.
  intros s3 g Hm. unfold gz_reset. cbv zeta. cbn [gbind gret gr_opsMg gzopsMg].
  replace (g_mode (set_past 0 (set_have 0 g)) =? GZ_READ) with true
    by (cbn [g_mode set_have set_past set_x]; rewrite Hm; reflexivity).  (* 1.4: gz_reset sets past first *)
  cbv iota.
  eapply SALL_bind; [apply gz_error_okE|]. intros g4. cbv beta. apply SALL_hypC. intros (Ek & Ee).
  destruct (gkE_inv _ _ Ek) as (Ex & Em & Efd & Esz & Ew & Ein & Eo & Eh & Esk & Es & Eeof & Ej & Eag & Edr).
  apply SALL_ret. intros s Hs. split; [exact Hs|].
  cbn [g_mode g_fd g_want g_size g_x g_how g_eof g_skip g_junk g_again g_direct g_err g_strm set_ain set_pos set_x
       set_strm s_ain x_next x_have].
  rewrite Em, Efd, Ew, Esz, Ex, Eh, Esk, Ee, Eeof, Ej, Eag, Edr.
  cbn. repeat split.
Qed.

Definition open_post (s0 : GSt) (r : option G) (s : GSt) : Prop :=
  gs_fs s = gs_fs s0 /\
  ((r = None /\ gs_fds s = gs_fds s0)
   \/ exists g fd, r = Some g /\ fd_lookup (gs_fds s0) (Z_to_bv 64 fd) = None
      /\ (forall k, k <> Z_to_bv 64 fd -> fd_lookup (gs_fds s) k = fd_lookup (gs_fds s0) k)
      /\ rfile s fd i F 0 /\ rph fd F x g 0 [] /\ rfresh g 0 []).

(** gzopen(path, "rb").         m16 (#2049): the name's read open binds the inode [i] and leaves the file system
    ([open_target]), and [i] holds [F]'s bytes. *)
Theorem gzopen_rd : forall (s0 : GSt),
  open_target (gs_fs s0) p 0 = Some (FdFile i (Z_to_bv 64 0), gs_fs s0) ->
  fs_ino_data (gs_fs s0) i = gz_bytes F -> zlen F < 2 ^ 62 -> Forall (fun b => 0 <= b < 256) F ->
  SALL (gq s0) (gzopen gops path [114; 98]) (open_post s0).
Proof.
  intros s0 HT HF HL HB. unfold gzopen, gz_open. cbn [gbind gret gunr gr_opsMg gzopsMg].
  eapply SALL_bind; [apply g_malloc_gq|]. intros [p0|]; cbv iota.
  2:{ apply SALL_ret. intros s [E1 E2]. split; [exact E2| left; split; [reflexivity| exact E1]]. }
  replace (parse_mode [114; 98] mode0) with (Some (pm_set_mode GZ_READ mode0)) by reflexivity. cbv iota.
  replace (pm_mode (pm_set_mode GZ_READ mode0) =? GZ_NONE) with false by reflexivity.
  (* 1.4 (O4): the two refused pairs (READ with T, not READ with G) *)
  replace ((pm_mode (pm_set_mode GZ_READ mode0) =? GZ_READ) && (pm_direct (pm_set_mode GZ_READ mode0) =? 1))
    with false by reflexivity.
  replace (negb (pm_mode (pm_set_mode GZ_READ mode0) =? GZ_READ) && (pm_direct (pm_set_mode GZ_READ mode0) =? -1))
    with false by reflexivity.
  cbv iota zeta.
  eapply SALL_bind; [apply g_malloc_gq|]. intros [q|]; cbv iota.
  2:{ eapply SALL_bind; [apply g_free_gq|]. intros []. apply SALL_ret. intros s [E1 E2].
      split; [exact E2| left; split; [reflexivity| exact E1]]. }
  replace (-1 =? -1) with true by reflexivity. cbv iota.  (* 1.4: gz_open tests fd == -1 *)
  change (pm_mode (pm_set_mode GZ_READ mode0)) with GZ_READ.
  change (pm_cloexec (pm_set_mode GZ_READ mode0)) with false.
  change (pm_excl (pm_set_mode GZ_READ mode0)) with false.
  change (pm_nonblock (pm_set_mode GZ_READ mode0)) with false.
  (* the open *)
  unfold c_open. cbn [gsys_open gsys_fcntl gbind gret gr_opsMg gzopsMg].
  replace (negb (Z.land (gz_oflag GZ_READ false false false) O_CLOEXEC =? 0)) with false by reflexivity.
  eapply SALL_bind with (Q := fun r s => match r with
      | inr _ => gq s0 s
      | inl fd' => exists s1, gq s0 s1 /\ 0 <= fd' /\ fd_lookup (gs_fds s1) (Z_to_bv 64 fd') = None
                              /\ s = open_ghost p FLR fd' s1
      end).
  { apply SALL_point. intros s1 Hq1.
    eapply SALL_bind; [exact (rd_open s1 _)|].
    intros v. rewrite andb_false_r. cbv beta iota. apply SALL_or.
    - apply SALL_pure_l. intros Hn. apply SALL_pure_l. intros Hf.
      apply SALL_bind_ret. apply SALL_ret. intros s ->. rewrite Hf. exact Hq1.
    - apply SALL_pure_l. intros Hv. apply SALL_pure_l. intros _. apply SALL_pure_l. intros Hfree.
      apply SALL_bind_ret. apply SALL_ret. intros s ->.
      replace (sys_failed v) with false by (symmetry; unfold sys_failed; apply andb_false_iff; right; apply Z.ltb_ge; lia).
      exists s1. split; [exact Hq1| split; [exact Hv| split; [exact Hfree| reflexivity]]]. }
  intros [fd'|e]; cbv iota.
  2:{ eapply SALL_bind; [apply g_free_gq|]. intros []. eapply SALL_bind; [apply g_free_gq|]. intros [].
      apply SALL_ret. intros s [E1 E2]. split; [exact E2| left; split; [reflexivity| exact E1]]. }
  apply SALL_ex_pre. intros s1. apply SALL_pure_l. intros Hq1. apply SALL_pure_l. intros Hv.
  apply SALL_pure_l. intros Hfree.
  set (s2 := open_ghost p FLR fd' s1).
  assert (Gf2 : gfd s2 fd' = Some (FdFile i (Z_to_bv 64 0))).
  { unfold s2, open_ghost. rewrite gfd_set_ghost, fd_lookup_insert, bv_eqb_refl. unfold open_entry.
    rewrite flr_target, (proj2 Hq1), HT. reflexivity. }
  assert (Fs2 : gs_fs s2 = gs_fs s0).
  { unfold s2, open_ghost. cbn [gs_fs set_ghost]. unfold open_fs. rewrite flr_target, (proj2 Hq1), HT.
    reflexivity. }
  replace (GZ_READ =? GZ_APPEND) with false by reflexivity. cbv iota.
  apply SALL_bind_ret. cbv beta. cbn [g_mode]. replace (GZ_READ =? GZ_READ) with true by reflexivity. cbv iota.
  (* zlib 1.4 (s2): "rb" opens with direct 1 (auto-detect); gz_look's header test needs it, with junk -1 *)
  eapply SALL_bind with (Q := fun g2 s => g_mode g2 = GZ_READ /\ g_fd g2 = fd' /\ g_want g2 = GZBUFSIZE
                                          /\ g_size g2 = 0 /\ x_next (g_x g2) = 0 /\ g_direct g2 = 1
                                          /\ lk_post s2 fd' s).
  { eapply SALL_bind; [eapply rd_lseek0; exact Gf2|].
    intros r. apply SALL_pure_l. intros ->. cbv iota. apply SALL_ret. intros s H.
    split; [reflexivity| split; [reflexivity| split; [reflexivity| split; [reflexivity| split; [reflexivity|
      split; [reflexivity| exact H]]]]]]. }
  intros g2. apply SALL_pure_l. intros Hm2. apply SALL_pure_l. intros Hfd2. apply SALL_pure_l. intros Hw2.
  apply SALL_pure_l. intros Hsz2. apply SALL_pure_l. intros Hxn2. apply SALL_pure_l. intros Hdr2.
  eapply SALL_bind.
  { apply (SALL_gq_stable _ _ (fun g' _ => g_mode g' = g_mode g2 /\ g_fd g' = g_fd g2 /\ g_want g' = g_want g2
                 /\ g_size g' = g_size g2 /\ x_next (g_x g') = x_next (g_x g2) /\ x_have (g_x g') = 0
                 /\ g_how g' = LOOK /\ g_eof g' = 0 /\ g_skip g' = 0 /\ g_err g' = Z_OK /\ s_ain (g_strm g') = 0
                 /\ g_junk g' = -1 /\ g_again g' = 0 /\ g_direct g' = g_direct g2)).
    - intros s s' [E1 E2] (Efs & Gf & Hk). split; [rewrite E2; exact Efs|]. split.
      + unfold gfd in *. rewrite E1. exact Gf.
      + intros k Hk'. rewrite E1. exact (Hk k Hk').
    - intros s3. apply gz_reset_rd. exact Hm2. }
  intros g3. cbv beta. apply SALL_hypC.
  intros (Em & Efd & Ew & Esz & Exn & Exh & Eh & Ee & Esk & Eer & Ea & Ej & Eag & Edr).
  apply SALL_ret. intros s (Efs & Gf & Hk). split; [rewrite Efs; exact Fs2|]. right.
  exists g3, fd'. split; [reflexivity|].
  split; [rewrite <- (proj1 Hq1); exact Hfree|].
  split.
  { intros k Hk'. rewrite (Hk k Hk'). unfold s2, open_ghost. cbn [gs_fds set_ghost]. rewrite fd_lookup_insert.
    destruct (bv_eqb (Z_to_bv 64 fd') k) eqn:E; [apply bv_eqb_eq in E; congruence|]. rewrite (proj1 Hq1). reflexivity. }
  split.
  { split; [exact Gf|]. split; [rewrite Efs, Fs2; exact HF|]. split; [unfold zlen; lia|]. split; [exact HL| exact HB]. }
  assert (Hfr : rfresh g3 0 []).
  { unfold rfresh. rewrite Esz, Hsz2, Eh, Ea, Exh, Ee, Exn, Hxn2, Ej, Edr, Hdr2. repeat split; lia. }
  split; [| exact Hfr].
  split; [unfold rcommon; rewrite Em, Efd, Ew, Esk, Eag, Hm2, Hfd2, Hw2; repeat split|].
  split; [left; exact Eer|].
  left. exact Hfr.
Qed.

(** gzopen(path, "rb") of a name whose read open binds nothing ([open_target] is [None], the ghost's [open_okb]
    is false): NULL, the ghost unchanged.         m29 (NEW). *)
Theorem gzopen_rd_none : forall (s0 : GSt),
  open_target (gs_fs s0) p 0 = None ->
  SALL (gq s0) (gzopen gops path [114; 98]) (fun r s => r = None /\ gq s0 s).
Proof.
  intros s0 HT. unfold gzopen, gz_open. cbn [gbind gret gunr gr_opsMg gzopsMg].
  eapply SALL_bind; [apply g_malloc_gq|]. intros [p0|]; cbv iota.
  2:{ apply SALL_ret. intros s Hq. split; [reflexivity| exact Hq]. }
  replace (parse_mode [114; 98] mode0) with (Some (pm_set_mode GZ_READ mode0)) by reflexivity. cbv iota.
  replace (pm_mode (pm_set_mode GZ_READ mode0) =? GZ_NONE) with false by reflexivity.
  replace ((pm_mode (pm_set_mode GZ_READ mode0) =? GZ_READ) && (pm_direct (pm_set_mode GZ_READ mode0) =? 1))
    with false by reflexivity.
  replace (negb (pm_mode (pm_set_mode GZ_READ mode0) =? GZ_READ) && (pm_direct (pm_set_mode GZ_READ mode0) =? -1))
    with false by reflexivity.
  cbv iota zeta.
  eapply SALL_bind; [apply g_malloc_gq|]. intros [q|]; cbv iota.
  2:{ eapply SALL_bind; [apply g_free_gq|]. intros []. apply SALL_ret. intros s Hq. split; [reflexivity| exact Hq]. }
  replace (-1 =? -1) with true by reflexivity. cbv iota.
  change (pm_mode (pm_set_mode GZ_READ mode0)) with GZ_READ.
  change (pm_cloexec (pm_set_mode GZ_READ mode0)) with false.
  change (pm_excl (pm_set_mode GZ_READ mode0)) with false.
  change (pm_nonblock (pm_set_mode GZ_READ mode0)) with false.
  unfold c_open. cbn [gsys_open gsys_fcntl gbind gret gr_opsMg gzopsMg].
  replace (negb (Z.land (gz_oflag GZ_READ false false false) O_CLOEXEC =? 0)) with false by reflexivity.
  eapply SALL_bind with (Q := fun r s => match r with
      | inr _ => gq s0 s
      | inl _ => False
      end).
  { apply SALL_point. intros s1 Hq1.
    eapply SALL_bind; [exact (rd_open s1 _)|].
    intros v. rewrite andb_false_r. cbv beta iota. apply SALL_or.
    - apply SALL_pure_l. intros Hn. apply SALL_pure_l. intros Hf.
      apply SALL_bind_ret. apply SALL_ret. intros s ->. rewrite Hf. exact Hq1.
    - apply SALL_pure_l. intros Hv. apply SALL_pure_l. intros Hok. exfalso.
      unfold open_okb in Hok. rewrite flr_target, (proj2 Hq1), HT in Hok. discriminate Hok. }
  intros [fd'|e]; cbv iota.
  2:{ eapply SALL_bind; [apply g_free_gq|]. intros []. eapply SALL_bind; [apply g_free_gq|]. intros [].
      apply SALL_ret. intros s Hq. split; [reflexivity| exact Hq]. }
  intros s [].
Qed.

End ROpen.
