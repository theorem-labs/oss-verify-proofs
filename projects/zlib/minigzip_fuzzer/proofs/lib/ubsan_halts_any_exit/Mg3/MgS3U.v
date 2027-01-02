(** * Mg3.MgS3U — S3's assembly, the read-back half: gz_uncompress's loop never fails a massert (       , minigzip S3,
      2026-11-03)

    In TD form with ownership (Mg3.MgS3TD's [TDOI],        's [tdo]), over        's MgHarness (01319a26, copied
    unchanged): [td_uncompress_loop] — from a read handle in R1's invariant on a file [F] (which decodes to [x]) and
    a write FILE holding the bytes returned so far [R], the caller owning the handle's blocks and the FILE's block,
    [mg_uncompress_loop] is defined and ends with the FILE holding some [R'] that is a prefix of [x].  Its two
    masserts hold: a negative gzread leaves err at Z_MEM_ERROR, and a positive one returns at most MG_BUFLENW bytes
    (R1's [gzread_ok]).  The fuel suffices: each round that goes on returns at least one byte of [x].
    The callees' TD facts are Section hypotheses (       's texts of 12:08Z / 12:12Z: length bounds on what stderr
    prints, the FILE's fd in lps's range, fwrite's size cap, unlink may fail, and the blocks each call takes and gives;
    a gz handle's blocks are [hblk], a Section variable until         names his); their SALL facts are R1's and
    Mg3.MgStdioF's. NEW.

           m31 (lps #2049, 2026-11-24): an fd holds an INODE, never a name, so the session is stated by inode.
    - The read fd holds OUT_NAME's inode [iO] at the read open ([GzSt.open_target]), the write FILE holds the inode
      [iI] IN_NAME's write open binds.  The two may be ONE inode (two names of one file, team-lead 08:22Z decision 2,
      route (b); or IN_NAME's unlink in file_compress failed): then the write open empties the file the gz handle
      reads, and the handle, still fresh ([MgROpen.open_post]'s [rfresh]), reads the empty file: the loop runs on
      [[]] and [[]] ([td_uncompress_loop] takes the file, the inodes and [iO <> iI \/ x = []] as premises).
    - [nolive s p]: no live fd holds a file ([State.entry_ino]); the ghost declines an unlink only of a held file
      ([GzSt.unlink_guard]), and every fd of the session is closed before its unlinks.  The name [p] stays an
      argument so that the users of [nolive s pIN] / [nolive s pOUT] keep their form (both now say the same).  The
      loop's [NL]: no fd but the read fd and the write FILE's holds a file.
    - [FU]: OUT_NAME's read open binds a file holding [F], or nothing (then gzopen returns NULL,
      [MgROpen.gzopen_rd_none]); IN_NAME's write open binds a file when it binds anything ([WFILE]; a device is
      excluded by the launch clause LC-devlink, which the caller carries); [IU]: IN_NAME's read open binds nothing or
      a file holding a prefix of [Y].
    - TD_fopen_w and TD_unlink are stated at IN_NAME and OUT_NAME, the two names the harness opens and unlinks.
      TD_fopen_w takes [nolive_but k0 s0 pIN] (no live fd but [k0] holds a file), from which the instance reads the
      free lowest fd the #2049 hub asks for; TD_unlink's post gives what the unlink leaves (names that are some of
      the names before; a file still named keeps its bytes).
    - [PNE] (the names differ) is no longer used. *)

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
  MgRFile MgRLoad MgRInv MgRLook MgRDecomp MgRRead MgROpen MgRClose MgStdioF MgStdioR MgS3TD MgFsFacts.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Lemma Z_to_bv_inj64 : forall a b, 0 <= a < 2 ^ 64 -> 0 <= b < 2 ^ 64 -> Z_to_bv 64 a = Z_to_bv 64 b -> a = b.
Proof. intros a b Ha Hb E. rewrite <- (unsigned_lit a Ha), <- (unsigned_lit b Hb), E. reflexivity. Qed.

Lemma fd_rangeb_bounds : forall fd, fd_rangeb fd = true -> 0 <= fd < 2 ^ 64.
Proof. intros fd H. unfold fd_rangeb in H. apply andb_prop in H as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2. lia. Qed.

(** A file read through a read fd, or written through a write fd, under a change elsewhere: the inode's bytes and
    the fd kept (       m31: by inode). *)
Lemma rfile_frame : forall s s' fd (p : Fs.ino) F off, rfile s fd p F off ->
  fs_ino_data (gs_fs s') p = fs_ino_data (gs_fs s) p -> gfd s' fd = gfd s fd -> rfile s' fd p F off.
Proof. intros s s' fd p F off (G & Fp & R) E1 E2. split; [rewrite E2; exact G| split; [rewrite E1; exact Fp| exact R]]. Qed.

Lemma wfF_frame : forall s s' f (i : Fs.ino) C, wfF s f i C ->
  fs_ino_data (gs_fs s') i = fs_ino_data (gs_fs s) i -> gfd s' (mf_fd f) = gfd s (mf_fd f) -> wfF s' f i C.
Proof.
  intros s s' f i C (Hw & C1 & (G & Fp & L) & EC & Hb) E1 E2. split; [exact Hw|]. exists C1.
  split; [split; [rewrite E2; exact G| split; [rewrite E1; exact Fp| exact L]]| split; [exact EC| exact Hb]].
Qed.

(**        m31: [fe_names e p]: the entry holds a file (an inode), whatever [p] is; [nolive s p]: no live fd holds a
    file; [nolive_but k0 s p]: no live fd but [k0] holds one. *)
Definition fe_names (e : FdEntry) (p : path) : bool :=
  match entry_ino e with Some _ => true | None => false end.
Definition nolive_but (k0 : word) (s : GSt) (p : path) : Prop :=
  forall k e, k <> k0 -> fd_lookup (gs_fds s) k = Some e -> fe_names e p = false.
Definition nolive (s : GSt) (p : path) : Prop :=
  forall k e, fd_lookup (gs_fds s) k = Some e -> fe_names e p = false.

Lemma fe_names_false : forall e p, fe_names e p = false -> entry_ino e = None.
Proof. intros e p. unfold fe_names. destruct (entry_ino e); [discriminate| reflexivity]. Qed.

Lemma fe_names_none : forall e p, entry_ino e = None -> fe_names e p = false.
Proof. intros e p H. unfold fe_names. rewrite H. reflexivity. Qed.

Lemma nolive_but_step : forall k0 s s' p, nolive_but k0 s p ->
  (forall k, k <> k0 -> fd_lookup (gs_fds s') k = fd_lookup (gs_fds s) k
                        \/ (forall e, fd_lookup (gs_fds s') k = Some e -> fe_names e p = false)) ->
  nolive_but k0 s' p.
Proof.
  intros k0 s s' p H K k e Hk E. destruct (K k Hk) as [E'|E']; [rewrite E' in E; exact (H k e Hk E)| exact (E' e E)].
Qed.

Lemma bv_neq_of : forall (k k' : word), bv_eqb k k' = false -> k <> k'.
Proof. intros k k' E ->. rewrite bv_eqb_refl in E. discriminate E. Qed.

(** What stderr prints is short. *)
Lemma msg_oom_len : zlen msg_out_of_memory < 2 ^ 62.
Proof. vm_compute. reflexivity. Qed.

Lemma pieces_cant_ok : Forall (fun p => zlen p < 2 ^ 62) (pieces_cant_gzopen OUT_NAME).
Proof.
  apply Forall_forall. intros p Hp. vm_compute in Hp.
  repeat (destruct Hp as [<- | Hp]; [vm_compute; reflexivity|]). contradiction.
Qed.

Ltac msgb := let l := fresh "l" in let E := fresh "E" in intros l E; injection E as <-; vm_compute; reflexivity.

(** fopen's write word: an open that creates, neither appending nor exclusive, walking in the create mode that
    follows the last link. *)
Lemma flw_facts : (open_word (Z.lor FOPEN_W O_LARGEFILE) =? 0) = false /\ open_appendb (Z.lor FOPEN_W O_LARGEFILE) = false
  /\ open_exclb (Z.lor FOPEN_W O_LARGEFILE) = false /\ oword_md (open_word (Z.lor FOPEN_W O_LARGEFILE)) = WalkCreate true.
Proof. split; [| split; [| split]]; vm_compute; reflexivity. Qed.

(** A gz handle's heap blocks (       's to name). *)
Definition oblk (hblk : gzst gptr GDS GISR -> list bptr) (o : option (gzst gptr GDS GISR)) : list bptr :=
  match o with Some g => hblk g | None => [] end.

Section S3U.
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

(** The callees' TD facts (the FILE's by the inode it holds). *)
Hypothesis TD_fwrite : forall (f : mfile) (s0 : GSt) (i : Fs.ino) (C bs : list Z),
  wfF s0 f i C -> fd_rangeb (mf_fd f) = true -> zlen bs <= 0x7ffff000 - FBUFSIZ ->
  TDO [] (fun s => s = s0) (mg_fwrite f bs) (fun _ => []) (fun _ _ => True).
Hypothesis TD_error : forall (msg : option (list Z)) (s0 : GSt), (forall l, msg = Some l -> zlen l < 2 ^ 62) ->
  TDO [] (fun s => s = s0) (mg_error msg) (fun _ => []) (fun _ _ => True).
Hypothesis TD_stderr : forall (ps : list (list Z)) (s0 : GSt), Forall (fun p => zlen p < 2 ^ 62) ps ->
  TDO [] (fun s => s = s0) (stderr_fprintf ps) (fun _ => []) (fun _ _ => True).
Hypothesis TD_perror : forall (msg : list Z) (e : Z) (s0 : GSt), zlen msg < 2 ^ 62 -> zlen (strerror e) < 2 ^ 62 ->
  TDO [] (fun s => s = s0) (mg_perror strerror msg e) (fun _ => []) (fun _ _ => True).
(** lps closes a fd it gave: the FILE's close answers 0, gzclose's close removes the fd; both free their blocks. *)
Hypothesis TD_fclose_w : forall (f : mfile) (s0 : GSt) (i : Fs.ino) (C : list Z),
  wfF s0 f i C -> fd_rangeb (mf_fd f) = true ->
  TDO [fb f] (fun s => s = s0) (mg_fclose f) (fun _ => []) (fun r _ => r = 0).
Hypothesis TD_gzclose_r : forall (g : G) (s0 : GSt),
  g_mode g = GZ_READ -> fd_rangeb (g_fd g) = true -> rzok g ->
  TDO (hblk g) (fun s => s = s0) (gzclose gops gfuel (Some g)) (fun _ => [])
      (fun _ s => fd_lookup (gs_fds s) (Z_to_bv 64 (g_fd g)) = None).

(** The names of the file system ([fs_lookup]) are [nm]. *)
Definition NM (nm : path -> option Entry) (s : GSt) : Prop := forall q, fs_lookup (gs_fs s) q = nm q.

(** No live fd but the read fd [fd] and the write FILE's [ofd] holds a file. *)
Definition NL (fd ofd : Z) (s : GSt) : Prop :=
  forall k e, k <> Z_to_bv 64 fd -> k <> Z_to_bv 64 ofd -> fd_lookup (gs_fds s) k = Some e -> entry_ino e = None.

(** The loop's invariant: the read handle on the inode [iO] holding [Fr], the write FILE on the inode [iI] holding the
    bytes returned, the names kept. *)
Definition UI (Fr xr : list Z) (iO iI : Fs.ino) (nm : path -> option Entry) (fd ofd : Z) (g : G) (out : mfile)
    (R : list Z) (s : GSt) : Prop :=
  (exists off, rfile s fd iO Fr off /\ rph fd Fr xr g off R) /\ wfF s out iI R /\ mf_fd out = ofd
  /\ fd_rangeb fd = true /\ fd_rangeb ofd = true /\ ofd <> fd /\ NL fd ofd s /\ NM nm s.

Definition UO (Fr xr : list Z) (iO iI : Fs.ino) (nm : path -> option Entry) (fd ofd : Z) (r : option G * mfile)
    (s : GSt) : Prop :=
  exists g R, fst r = Some g /\ rcommon fd g /\ rzok g /\ (exists t, xr = R ++ t) /\ wfF s (snd r) iI R
  /\ mf_fd (snd r) = ofd /\ (exists off, rfile s fd iO Fr off) /\ NL fd ofd s /\ NM nm s.

Theorem td_uncompress_loop : forall (Fr xr : list Z) (iO iI : Fs.ino) (nm : path -> option Entry),
  fmagic Fr -> (Fr <> [] -> r2_fit Fr xr) -> (Fr <> [] -> istep_fit Fr) -> zlen xr < 2 ^ 62 ->
  (iO <> iI \/ xr = []) ->
  (forall (g : G) (s0 : GSt) (fd off : Z) (R : list Z),
     rfile s0 fd iO Fr off -> fd_rangeb fd = true -> rph fd Fr xr g off R ->
     TDO (hblk g) (fun s => s = s0) (gzread gops gfuel (Some g) MG_BUFLENW) (fun r => oblk hblk (fst (fst r)))
         (fun _ _ => True)) ->
  forall (fuel : nat) (fd ofd : Z) (g : G) (out : mfile) (R : list Z),
  zlen xr - zlen R < Z.of_nat fuel ->
  TDO (hblk g ++ [fb out]) (UI Fr xr iO iI nm fd ofd g out R) (mg_uncompress_loop gops gfuel fuel (Some g) out)
      (fun r => oblk hblk (fst r) ++ [fb (snd r)]) (UO Fr xr iO iI nm fd ofd).
Proof.
  intros Fr xr iO iI nm FMr R2r ISr XLr DNE TDG.
  induction fuel as [|fuel IH]; intros fd ofd g out R Hfu.
  { apply (TDO_pre T _ (fun _ => False)); [| apply TDO_false].
    intros s ((off & _ & Hph) & _). destruct (rph_prefix fd Fr xr g off R Hph) as (t & Ex).
    rewrite Ex, zlen_app' in Hfu. unfold zlen in Hfu. cbn in Hfu. lia. }
  cbn [mg_uncompress_loop].
  apply TDO_point. intros s1 ((off & Hrf & Hph) & Hw & Hofd & Hfdr & Hrg & Hne & Hn & Hnm).
  pose proof (fd_rangeb_bounds _ Hrg) as Hofr.
  pose proof (fd_rangeb_bounds _ Hfdr) as Hfdb.
  assert (Hfdk : Z_to_bv 64 fd <> Z_to_bv 64 ofd) by (intros E; apply Hne; symmetry; exact (Z_to_bv_inj64 fd ofd Hfdb Hofr E)).
  eapply TDO_bind.
  { apply TDO_call; [exact (TDO_frame T _ [fb out] _ _ _ _ (TDG g s1 fd off R Hrf Hfdr Hph))|].
    apply (SALL_pre (rst fd iO Fr s1 off)); [intros s ->; split; [exact Hrf| apply rq_refl]|].
    exact (gzread_ok vsnprintf gfuel fd iO Fr xr FMr R2r ISr g s1 off R MG_BUFLENW Hph
             ltac:(unfold MG_BUFLENW, INT_MAX; lia)). }
  intros [[fin' len] bs]. cbv beta iota. cbn [fst snd].
  apply TDO_ex. intros off'. apply TDO_ex. intros g'.
  apply TDO_point. intros s2 ((Hrf2 & Hq2) & -> & Hcase). cbn [oblk].
  (* the write FILE is kept by the read *)
  assert (Hw2 : forall C, wfF s1 out iI C -> wfF s2 out iI C).
  { intros C HC. apply (wfF_frame s1); [exact HC| destruct Hq2 as [E _]; rewrite E; reflexivity|].
    destruct Hq2 as [_ E]. unfold gfd. rewrite Hofd. apply E. intros E'. apply Hfdk. symmetry. exact E'. }
  assert (Hn12 : NL fd ofd s2).
  { destruct Hq2 as [_ Ek]. intros k e Hk1 Hk2 E. rewrite (Ek k Hk1) in E. exact (Hn k e Hk1 Hk2 E). }
  assert (Hnm2 : NM nm s2) by (destruct Hq2 as [E _]; intros q; rewrite E; exact (Hnm q)).
  destruct Hcase as [(-> & Hc2 & He2 & Hz2) | (-> & Hbs & Hph2)].
  - (* -1: err is Z_MEM_ERROR *)
    replace (-1 <? 0) with true by reflexivity. cbv iota.
    assert (Hnr : not_rw g' = false) by (unfold not_rw; destruct Hc2 as (Hm & _); rewrite Hm; reflexivity).
    unfold gzerror. rewrite Hnr. cbv iota zeta. rewrite He2.
    replace ((Z_MEM_ERROR =? Z_ERRNO) || (Z_MEM_ERROR =? Z_MEM_ERROR)) with true by reflexivity.
    rewrite Z.eqb_refl.
    eapply TDO_bind; [apply TDO_massert; reflexivity|]. intros [].
    eapply TDO_bind.
    { apply TDO_call; [apply TDO_frame0, TD_error; intros l E; injection E as <-; exact msg_oom_len|].
      unfold mg_error. apply stderr_fprintf_keep. }
    intros []. apply (TDO_ret' T); [reflexivity|]. intros s ->. exists g', R. cbn [fst snd].
    split; [reflexivity|]. split; [exact Hc2|]. split; [exact Hz2|].
    split; [exact (rph_prefix fd Fr xr g off R Hph)|].
    split; [exact (Hw2 R Hw)|]. split; [exact Hofd|]. split; [exists off'; exact Hrf2|].
    split; [exact Hn12| exact Hnm2].
  - (* len >= 0 *)
    assert (Hz : 0 <= zlen bs) by (unfold zlen; lia).
    replace (zlen bs <? 0) with false by (symmetry; apply Z.ltb_ge; lia). cbv iota.
    destruct (rph_prefix fd Fr xr g' off' (R ++ bs) Hph2) as (t & Ex).
    destruct (zlen bs =? 0) eqn:E0; cbv iota.
    + apply Z.eqb_eq in E0. destruct bs as [|b0 bs0]; [| unfold zlen in E0; cbn in E0; lia].
      apply (TDO_ret' T); [reflexivity|]. intros s ->. exists g', R. cbn [fst snd].
      split; [reflexivity|]. split; [exact (rph_rcommon fd Fr xr g' off' _ Hph2)|].
      split; [exact (rph_rzok fd Fr xr g' off' _ Hph2)|].
      split; [exists t; rewrite app_nil_r in Ex; exact Ex|].
      split; [exact (Hw2 R Hw)|]. split; [exact Hofd|]. split; [exists off'; exact Hrf2|].
      split; [exact Hn12| exact Hnm2].
    + apply Z.eqb_neq in E0.
      (* bytes were read, so [xr] is not empty and the two inodes differ *)
      assert (HIO : iO <> iI).
      { destruct DNE as [D| D]; [exact D|]. exfalso. rewrite D in Ex.
        destruct R as [|r0 R0]; [destruct bs as [|b0 bs0]; [apply E0; reflexivity| discriminate Ex]| discriminate Ex]. }
      replace (zlen bs <=? MG_BUFLENW) with true by (symmetry; apply Z.leb_le; exact Hbs).
      eapply TDO_bind; [apply TDO_massert; reflexivity|]. intros [].
      assert (HL : zlen (R ++ bs) < 2 ^ 62) by (rewrite Ex, !zlen_app' in XLr; rewrite zlen_app'; unfold zlen in *; lia).
      eapply TDO_bind.
      { apply TDO_call; [apply TDO_frame0; exact (TD_fwrite out s2 iI R bs (Hw2 R Hw) ltac:(rewrite Hofd; exact Hrg)
                                                     ltac:(unfold MG_BUFLENW, FBUFSIZ in *; lia))|].
        exact (mg_fwrite_wf s2 out iI R bs (Hw2 R Hw) HL). }
      intros [w out']. cbv beta iota. cbn [fst snd].
      apply TDO_point. intros s3 (-> & Hw3 & Efd3 & Ept3 & Fq3 & Dq3 & _).
      rewrite Z.eqb_refl. cbv iota.
      assert (Hn3 : NL fd ofd s3).
      { intros k e Hk1 Hk2 E. rewrite (Dq3 k ltac:(rewrite Hofd; exact Hk2)) in E. exact (Hn12 k e Hk1 Hk2 E). }
      assert (Hnm3 : NM nm s3) by (intros q; rewrite (proj1 Fq3 q); exact (Hnm2 q)).
      rewrite <- Ept3.
      apply (TDO_pre T _ (UI Fr xr iO iI nm fd ofd g' out' (R ++ bs))); [| apply IH; rewrite zlen_app'; lia].
      intros s ->. split.
      * exists off'. split; [| exact Hph2].
        apply (rfile_frame s2); [exact Hrf2| exact (proj2 Fq3 iO HIO)|].
        unfold gfd. apply Dq3. rewrite Hofd. exact Hfdk.
      * split; [exact Hw3|]. split; [rewrite Efd3; exact Hofd|]. split; [exact Hfdr|]. split; [exact Hrg|].
        split; [exact Hne|]. split; [exact Hn3| exact Hnm3].
Qed.

(** What the read-back half leaves: the inode [iI] holds a prefix of [xr], no live fd holds a file, the names kept. *)
Definition UP (xr : list Z) (iI : Fs.ino) (nm : path -> option Entry) (s : GSt) : Prop :=
  (exists R, (exists t, xr = R ++ t) /\ fs_ino_data (gs_fs s) iI = gz_bytes R) /\ nolive s pIN /\ nolive s pOUT
  /\ NM nm s.

(** gz_uncompress(in, out): the loop, fclose(out), gzclose(in). *)
Theorem td_gz_uncompress : forall (Fr xr : list Z) (iO iI : Fs.ino) (nm : path -> option Entry),
  fmagic Fr -> (Fr <> [] -> r2_fit Fr xr) -> (Fr <> [] -> istep_fit Fr) -> zlen xr < 2 ^ 62 ->
  (iO <> iI \/ xr = []) ->
  (forall (g : G) (s0 : GSt) (fd off : Z) (R : list Z),
     rfile s0 fd iO Fr off -> fd_rangeb fd = true -> rph fd Fr xr g off R ->
     TDO (hblk g) (fun s => s = s0) (gzread gops gfuel (Some g) MG_BUFLENW) (fun r => oblk hblk (fst (fst r)))
         (fun _ _ => True)) ->
  forall (fuel : nat) (fd ofd : Z) (g : G) (out : mfile),
  zlen xr < Z.of_nat fuel ->
  TDO (hblk g ++ [fb out]) (UI Fr xr iO iI nm fd ofd g out []) (mg_gz_uncompress gops gfuel fuel (Some g) out)
      (fun _ => []) (fun _ s => UP xr iI nm s).
Proof.
  intros Fr xr iO iI nm FMr R2r ISr XLr DNE TDG fuel fd ofd g out Hfu. apply TDO_point. intros s0 HU.
  pose proof HU as (_ & _ & _ & Hfdr & Hrg & Hne & _).
  unfold mg_gz_uncompress.
  eapply TDO_bind.
  { apply (TDO_pre T _ (UI Fr xr iO iI nm fd ofd g out [])); [intros s ->; exact HU|].
    apply (td_uncompress_loop Fr xr iO iI nm FMr R2r ISr XLr DNE TDG).
    change (zlen (@nil Z)) with 0. lia. }
  intros [fin' out']. cbv beta iota. cbn [fst snd]. apply TDO_ex. intros g'. apply TDO_ex. intros R.
  apply TDO_point. intros s1 (Efin & Hc & Hzc & (t & Ex) & Hw1 & Hofd & (off & Hrf1) & Hn1 & Hnm1).
  cbn [fst snd] in *. subst fin'. cbn [oblk].
  pose proof Hc as (Hm & Hfd & _).
  assert (HR : zlen R < 2 ^ 62) by (rewrite Ex, zlen_app' in XLr; unfold zlen in *; lia).
  unfold mg_gzu_tail.
  eapply TDO_bind.
  { apply (TDO_permO T ([fb out'] ++ hblk g')); [apply Permutation_app_comm|].
    exact (tdo_sall T _ _ _ _ _ _ (TDO_frame T _ (hblk g') _ _ _ _ (TD_fclose_w out' s1 iI R Hw1 ltac:(rewrite Hofd; exact Hrg)))
             (mg_fclose_wf s1 out' iI R Hw1 ltac:(rewrite Hofd; pose proof (fd_rangeb_bounds _ Hrg); lia) HR)). }
  intros r. cbv beta. cbn [app]. apply TDO_point. intros s2 (-> & Fs2 & Fq2 & Dq2 & Hrm).
  specialize (Hrm eq_refl). rewrite Hofd in Hrm, Dq2.
  rewrite Z.eqb_refl. cbv iota.
  eapply (TDO_bind T _ _ _ _ _ (fun (_ : unit) s => s = s2)); [apply TDO_ret; intros s Hs; exact Hs|]. intros [].
  unfold mg_gzu_end.
  eapply TDO_bind.
  { exact (tdo_sall T _ _ _ _ _ _ (TD_gzclose_r g' s2 Hm ltac:(rewrite Hfd; exact Hfdr) Hzc)
             (SALL_pre _ _ _ _ (fun s E => eq_ind_r (fun s' => gq s2 s') (gq_refl s2) E)
                (gzclose_rd vsnprintf gfuel g' s2 Hm ltac:(rewrite Hfd; pose proof (fd_rangeb_bounds _ Hfdr); lia)))). }
  intros [r1 rc]. cbv beta iota. apply TDO_point. intros s3 (Erm3 & _ & Fs3 & Kq3). cbn [fst snd] in *.
  rewrite Hfd in Erm3, Kq3.
  assert (HUP : UP xr iI nm s3).
  { assert (NO : forall p, nolive s3 p).
    { intros p k e E. apply fe_names_none.
      destruct (bv_eqb k (Z_to_bv 64 fd)) eqn:Ekf; [apply bv_eqb_eq in Ekf; subst k; rewrite Erm3 in E; discriminate E|].
      apply bv_neq_of in Ekf. rewrite (Kq3 k Ekf) in E.
      destruct (bv_eqb k (Z_to_bv 64 ofd)) eqn:Eko; [apply bv_eqb_eq in Eko; subst k; rewrite Hrm in E; discriminate E|].
      apply bv_neq_of in Eko. rewrite (Dq2 k Eko) in E. exact (Hn1 k e Ekf Eko E). }
    split; [exists R; split; [exists t; exact Ex| rewrite Fs3; exact Fs2]|].
    split; [exact (NO pIN)|]. split; [exact (NO pOUT)|].
    intros q. rewrite Fs3, (proj1 Fq2 q). exact (Hnm1 q). }
  destruct (rc =? Z_OK); cbv iota.
  - apply TDO_ret. intros s ->. exact HUP.
  - eapply TDO_mono; [apply TDO_call; [apply TDO_frame0, TD_error; msgb| unfold mg_error; apply stderr_fprintf_keep]|].
    intros [] s ->. exact HUP.
Qed.

(** OUT_NAME's bytes and what they decode to, with R2's facts. *)
Variable F x : list Z.
Hypothesis FM : fmagic F.
Hypothesis R2 : F <> [] -> r2_fit F x.
Hypothesis IS : F <> [] -> istep_fit F.
Hypothesis XL : zlen x < 2 ^ 62.

(** IN_NAME before and after the read-back half: its read open binds nothing, or a file holding a prefix of [Y]
    (which [x] is a prefix of). *)
Variable Y : list Z.
Hypothesis XY : exists t, Y = x ++ t.

(** gzread's TD fact, on a read fd of any inode holding [F] (decoding to [x]), or holding nothing. *)
Hypothesis TD_gzread : forall (i : Fs.ino) (g : G) (s0 : GSt) (fd off : Z) (R : list Z),
  rfile s0 fd i F off -> fd_rangeb fd = true -> rph fd F x g off R ->
  TDO (hblk g) (fun s => s = s0) (gzread gops gfuel (Some g) MG_BUFLENW) (fun r => oblk hblk (fst (fst r)))
      (fun _ _ => True).
Hypothesis TD_gzread0 : forall (i : Fs.ino) (g : G) (s0 : GSt) (fd off : Z) (R : list Z),
  rfile s0 fd i [] off -> fd_rangeb fd = true -> rph fd [] [] g off R ->
  TDO (hblk g) (fun s => s = s0) (gzread gops gfuel (Some g) MG_BUFLENW) (fun r => oblk hblk (fst (fst r)))
      (fun _ _ => True).
(** The opens and the unlink: defined; a fd an open gives is in lps's range; a failed fopen leaves no fd; an unlink
    leaves names that are some of the names before, and every file still named keeps its bytes.  gzopen
    "rb" takes OUT_NAME's read binding to be nothing or a file holding bytes (fewer than 2 ^ 62). *)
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

(** IN_NAME's write open binds a file when it binds anything. *)
Definition WFILE (s : GSt) : Prop :=
  forall e fs', open_target (gs_fs s) pIN FLW = Some (e, fs') -> exists i off, e = FdFileW i off.

Definition IU (s : GSt) : Prop :=
  open_target (gs_fs s) pIN 0 = None
  \/ exists i R, (exists t, Y = R ++ t) /\ open_target (gs_fs s) pIN 0 = Some (FdFile i (Z_to_bv 64 0), gs_fs s)
                 /\ fs_ino_data (gs_fs s) i = gz_bytes R.

Lemma IU_fs : forall s s', gs_fs s' = gs_fs s -> IU s -> IU s'.
Proof. intros s s' E H. unfold IU in *. rewrite E. exact H. Qed.

Definition FU (s : GSt) : Prop :=
  ((exists iO, open_target (gs_fs s) pOUT 0 = Some (FdFile iO (Z_to_bv 64 0), gs_fs s)
               /\ fs_ino_data (gs_fs s) iO = gz_bytes F)
   \/ open_target (gs_fs s) pOUT 0 = None)
  /\ WFILE s /\ nolive s pIN /\ nolive s pOUT /\ IU s.

(** file_uncompress(OUT_NAME): gzopen "rb", fopen IN_NAME "wb", gz_uncompress, unlink OUT_NAME; 0.  A failed gzopen
    prints the "can't gzopen" line; a failed fopen prints perror(OUT_NAME), then closes the gz handle (gzclose(in)) and
    leaves IN_NAME as it was, or emptied (its write open bound a file and the FILE was not made); both return -1. *)
Theorem td_file_uncompress : forall (fuel : nat),
  zlen x < Z.of_nat fuel -> zlen F < 2 ^ 62 -> Forall (fun b => 0 <= b < 256) F ->
  TDO [] FU (mg_file_uncompress gops gfuel strerror fuel) (fun _ => [])
      (fun r s => (r = 0 \/ r = -1) /\ nolive s pIN /\ IU s).
Proof.
  intros fuel Hfu HFL HFB. apply TDO_point. intros s0 (Ho0 & Hwf0 & Hni0 & Hno0 & Hiu0).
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
      split; [intros k e E; rewrite Fd1 in E; exact (Hni0 k e E)|].
      exact (IU_fs s0 s1 Fs1 Hiu0). }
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
    split; [intros k e E; rewrite Fd1 in E; exact (Hni0 k e E)|].
    exact (IU_fs s0 s1 Fs1 Hiu0).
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
      (* the read file: OUT_NAME's bytes, or the empty file when IN_NAME's write open emptied OUT_NAME's inode *)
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
            apply (td_gz_uncompress [] [] iO iO nm (fun H => False_ind _ (H eq_refl)) (fun H => False_ind _ (H eq_refl))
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
            exact (td_gz_uncompress F x iO iI nm FM R2 IS XL (or_introl NIO)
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
      intros r4. apply TDO_ret. intros s ((Sub4 & Dat4) & Fd4 & _). split; [left; reflexivity|].
      split; [intros k e0 E; rewrite Fd4 in E; exact (Hni3 k e0 E)|].
      destruct (rd_after_unlink _ _ _ _ _ Sub4 Dat4 Hrd3 E3) as [N4 | (O4 & D4)].
      * left. exact N4.
      * right. exists iI, R. split; [exact HR| split; [exact O4| exact D4]].
    + (* fopen failed: perror, then gzclose(in), its result ignored; -1 *)
      destruct Hc2 as (Hin2 & _). cbn [app].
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
      split.
      { intros k e E. destruct (bv_eqb k (Z_to_bv 64 fd)) eqn:Ekf.
        - apply bv_eqb_eq in Ekf. subst k. rewrite Erm3 in E. discriminate E.
        - apply bv_neq_of in Ekf. rewrite (Kq3 k Ekf), (Herr2 er eq_refl k), (Kp1 k Ekf) in E. exact (Hni0 k e E). }
      apply (IU_fs s2 s3 Fs3).
      destruct Hin2 as [E2 | (e & E2)].
      * rewrite Fs1 in E2. exact (IU_fs s0 s2 E2 Hiu0).
      * rewrite Fs1 in E2. destruct (Hwf0 e (gs_fs s2) E2) as (iI & offI & ->).
        destruct (fw_target_w _ _ _ _ _ E2) as [Hd2 _].
        right. exists iI, []. split; [exists Y; reflexivity|].
        split; [exact (ot_wr_rd _ _ _ _ _ _ Fw Fa Fe Fm E2)| rewrite Hd2; reflexivity].
Qed.

End S3U.
