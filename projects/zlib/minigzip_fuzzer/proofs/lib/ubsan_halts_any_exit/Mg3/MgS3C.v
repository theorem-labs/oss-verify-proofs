(** * Mg3.MgS3C — S3's assembly, the write half: gz_compress and file_compress never fail a massert (       ,
      minigzip S3, 2026-11-03)

    In TD form (Mg3.MgS3TD), over        's MgHarness (01319a26, copied unchanged).  The write handle is in one of
    three phases ([WP]): W1's fresh handle (nothing written), a live S5 session fed the bytes so far, or a handle
    whose first gz_init failed (it takes nothing more).  [td_compress_loop]: from a read FILE (which holds [Dr]) at
    [pos] and a handle in a phase fed [Dr]'s first [pos] bytes, [mg_compress_loop] is defined and ends with the whole
    of [Dr] read and the handle in a phase fed [Dr].  Its massert holds after every gzwrite (W1's handle shapes,
    Mg3.MgWHok).  The read FILE stays as it is while the loop writes (Mg3.MgWFrame's walk at [RI]).
    [td_gz_compress] / [td_file_compress]: OUT_NAME then holds an ended S5 session fed IN_NAME's bytes or nothing
    ([SESS]), and no live fd holds a file.  The callees' TD facts are Section hypotheses; their SALL facts are W1's,
    Mg3.MgWOpen's and Mg3.MgStdioR's. NEW.

    By inode (an fd holds an inode, State.FdFile / State.FdFileW, never a name):
    - the read FILE holds the inode [iR] IN_NAME's read open binds, the write handle the inode [iW] OUT_NAME's write
      open binds ([GzSt.open_target]).  The two may be one inode (two names of one file): then the write open empties
      the file the read FILE reads, the read FILE reads the empty file ([rfF_empty]) and the loop runs on [[]];
    - [WP], [SESS] name the write inode; [RI] keeps the read fd, the read inode's bytes and that no other fd holds the
      read inode; [NM] (Mg3.MgS3U) keeps the names, so IN_NAME's and OUT_NAME's read opens bind as before;
    - [Kp]: a property of the file system the caller carries (kept when the names shrink and by OUT_NAME's write
      open, which then binds a file); the opens and the unlink take it, so their TD facts may rest on it;
    - TD_unlink's post: the names after are some of the names before, a file still named keeps its bytes, and a
      name whose read open bound a file binds nothing after (the removal, when no refusal is forced). *)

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
  MgFsFacts.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(** ** Frames *)

Lemma wfile_frame : forall s s' fd (i : Fs.ino) file, wfile s fd i file ->
  fs_ino_data (gs_fs s') i = fs_ino_data (gs_fs s) i -> gfd s' fd = gfd s fd -> wfile s' fd i file.
Proof. intros s s' fd i file (G & Fp & L) E1 E2. split; [rewrite E2; exact G| split; [rewrite E1; exact Fp| exact L]]. Qed.

Lemma wfile_w_frame : forall s s' fd (i : Fs.ino), wfile_w s fd i -> gfd s' fd = gfd s fd -> wfile_w s' fd i.
Proof.
  intros s s' fd i (o & dt & G & _) E2. exists o, (fs_ino_data (gs_fs s') i). split; [rewrite E2; exact G| reflexivity].
Qed.

Lemma rfF_frame : forall s s' f (i : Fs.ino) F pos, rfF s f i F pos ->
  fs_ino_data (gs_fs s') i = fs_ino_data (gs_fs s) i -> gfd s' (mf_fd f) = gfd s (mf_fd f) -> rfF s' f i F pos.
Proof.
  intros s s' f i F pos (Hw & off & Hrf & H1 & H2 & H3) E1 E2. split; [exact Hw|]. exists off.
  split; [exact (rfile_frame s s' (mf_fd f) i F off Hrf E1 E2)| exact (conj H1 (conj H2 H3))].
Qed.

(** A read FILE just opened (nothing buffered) on an inode a write open then empties reads the empty file. *)
Lemma rfF_empty : forall s s' f (i : Fs.ino) F, rfF s f i F 0 -> mf_buf f = [] ->
  fs_ino_data (gs_fs s') i = [] -> gfd s' (mf_fd f) = gfd s (mf_fd f) -> rfF s' f i [] 0.
Proof.
  intros s s' f i F (Hw & off & (G & _ & Ho & _ & _) & Hp & Hb & _) Hb0 E1 E2.
  assert (Hoff : off = 0).
  { pose proof (lsub_len F 0 (off - 0) ltac:(lia) ltac:(lia) ltac:(lia)) as HL.
    rewrite <- Hb, Hb0 in HL. change (zlen (@nil Z)) with 0 in HL. lia. }
  subst off. split; [exact Hw|]. exists 0. split.
  - split; [rewrite E2; exact G|]. split; [rewrite E1; reflexivity|].
    split; [change (zlen (@nil Z)) with 0; lia|]. split; [change (zlen (@nil Z)) with 0; lia| constructor].
  - split; [lia|]. split; [rewrite Hb0; reflexivity|]. intros _. reflexivity.
Qed.

Lemma entry_ino_pathf : forall e, entry_ino e = fe_pathf e.
Proof. intros []; reflexivity. Qed.

Lemma fe_names_pathf : forall e e0 p, fe_pathf e = fe_pathf e0 -> fe_names e p = fe_names e0 p.
Proof. intros e e0 p H. unfold fe_names. rewrite !entry_ino_pathf, H. reflexivity. Qed.

Lemma nolive_but_fk : forall k0 s s' p, fk s s' -> nolive_but k0 s p -> nolive_but k0 s' p.
Proof.
  intros k0 s s' p Hk H k e Hne E. destruct (Hk k e E) as (e0 & E0 & Pe).
  rewrite (fe_names_pathf e e0 p Pe). exact (H k e0 Hne E0).
Qed.

Lemma lsub_all : forall l, lsub l 0 (zlen l) = l.
Proof. intros l. unfold lsub, zlen. cbn [Z.to_nat skipn]. rewrite Nat2Z.id. apply firstn_all. Qed.

(** gzopen's write word: an open that creates, neither appending nor exclusive, walking in the create mode that
    follows the last link. *)
Lemma gflw_facts : (open_word FLW =? 0) = false /\ open_appendb FLW = false /\ open_exclb FLW = false
  /\ oword_md (open_word FLW) = WalkCreate true.
Proof. split; [| split; [| split]]; vm_compute; reflexivity. Qed.

(** A write open (a word that creates, neither appending nor exclusive) that binds a file keeps every name: on a
    file it empties the inode, and a create makes a name the create walk found missing ([Fs.walk_runs_missing]). *)
Lemma ot_wr_names : forall fs p fl i off fs',
  (open_word fl =? 0) = false -> open_appendb fl = false -> open_exclb fl = false ->
  open_target fs p fl = Some (FdFileW i off, fs') -> forall q x, fs_lookup fs q = Some x -> fs_lookup fs' q = Some x.
Proof.
  intros fs p fl i off fs' Hw Ha He H q x Hq. unfold open_target in H. rewrite Hw, Ha, He in H.
  destruct (open_res fs p fl) as [k [i0| |[|]|b]|par nm|k|k| | |dp nm] eqn:Er; cbv iota beta in H; try discriminate H.
  - injection H as E1 _ E3. subst fs'. rewrite fs_lookup_set_ino_data. exact Hq.
  - injection H as E1 _ E3. subst fs'.
    change (fs_lookup (create_file_fs fs (child_key par nm)) q)
      with (fs_lookup (fs_set fs (child_key par nm) (EFile (create_file_ino fs))) q).
    destruct (path_eqb q (child_key par nm)) eqn:Eq.
    + exfalso. apply path_eqb_eq in Eq. subst q.
      unfold open_res, gres in Er. pose proof (gres_runs (oword_md (open_word fl)) fs p) as R.
      destruct (walk_runs_missing _ _ _ _ R par nm Er) as (_ & Hm & _). rewrite Hm in Hq. discriminate Hq.
    + rewrite fs_lookup_set_neq by exact Eq. exact Hq.
Qed.

Section S3C.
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

(** A gz handle's heap blocks (       's to name; Mg3.MgS3U's [oblk] reads them off an optional handle). *)
Variable hblk : G -> list bptr.
Local Notation ob := (oblk hblk).

(** S5's Z_FINISH facts (Mg3.MgWClose's and Mg3.MgWFail2's hypotheses), in session form (       , B6). *)
Hypothesis FIN1 : FIN1T.
Hypothesis FIN2 : FIN2T.

(** ** The write handle's phases, on the write inode [iW] *)

Definition WP (iW : Fs.ino) (lv st : Z) (g : G) (s : GSt) (fed : list Z) : Prop :=
  (fed = [] /\ wfresh iW g s /\ lv_of (g_level g) = lv /\ g_strategy g = st)
  \/ (exists Gj, wstate iW (dinitG2_of Gj cs0 lv st) g s fed)
  \/ (wfresh_any iW g s /\ g_err g = Z_MEM_ERROR /\ lv_of (g_level g) = lv /\ g_strategy g = st).

Lemma WP_fd : forall iW lv st g s fed, WP iW lv st g s fed ->
  fd_rangeb (g_fd g) = true /\ wfile_w s (g_fd g) iW /\ g_mode g = GZ_WRITE.
Proof.
  intros iW lv st g s fed [(_ & (_ & _ & (Hm & _) & _ & _ & _ & Hr & Hw & _) & _) | [(Gj & Hs & (Hm & _) & _) | (Ha & _)]].
  - split; [exact Hr| split; [exact (wfile_wfile_w _ _ _ _ Hw)| exact Hm]].
  - destruct Hs as (d & ops & u & codes & outs & added & _ & _ & _ & _ & _ & _ & _ & _ & Hsh & Hw & _).
    destruct Hsh as (_ & _ & _ & _ & _ & Hr & _). split; [exact Hr| split; [exact Hw| exact Hm]].
  - destruct Ha as (_ & _ & Hm & _ & _ & _ & _ & _ & _ & Hr & Hw & _).
    split; [exact Hr| split; [exact (wfile_wfile_w _ _ _ _ Hw)| exact Hm]].
Qed.

Lemma WP_frame : forall iW lv st g s s' fed, WP iW lv st g s fed ->
  fs_ino_data (gs_fs s') iW = fs_ino_data (gs_fs s) iW -> gfd s' (g_fd g) = gfd s (g_fd g) -> WP iW lv st g s' fed.
Proof.
  intros iW lv st g s s' fed [(H0 & Hf & Hlv & Hst) | [(Gj & Hs & Hm & Hi & Hw) | (Ha & He & Hlv & Hst)]] E1 E2.
  - left. split; [exact H0|]. split; [| exact (conj Hlv Hst)].
    destruct Hf as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9).
    repeat (split; [assumption|]). split; [exact (wfile_frame _ _ _ _ _ H8 E1 E2)| exact H9].
  - right. left. exists Gj. split; [| exact (conj Hm (conj Hi Hw))].
    destruct Hs as (d & ops & u & codes & outs & added & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11).
    exists d, ops, u, codes, outs, added. repeat (split; [assumption|]).
    split; [exact (wfile_w_frame _ _ _ _ H10 E2)|].
    intros HL. destruct (H11 HL) as (file & Ef & Hwf). exists file. split; [exact Ef| exact (wfile_frame _ _ _ _ _ Hwf E1 E2)].
  - right. right. split; [| exact (conj He (conj Hlv Hst))].
    destruct Ha as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12).
    repeat (split; [assumption|]). split; [exact (wfile_frame _ _ _ _ _ H11 E1 E2)| exact H12].
Qed.

(** gzwrite in each phase: the handle back is in a phase fed the bytes too, and holds nothing of the caller's. *)
Lemma gzwrite_wp : forall (iW : Fs.ino) (lv st : Z) (g : G) (s0 : GSt) (fed bs : list Z),
  0 <= lv <= 9 -> 0 <= st <= Z_FIXED ->
  WP iW lv st g s0 fed -> bytes_ok bs -> 0 < zlen bs < 2 ^ 31 -> zlen fed + zlen bs <= MG_MAXSIZE ->
  SALL (fun s => s = s0) (gzwrite gops gfuel (Some g) bs (zlen bs))
    (fun r s => exists g', fst r = Some g' /\ whok g' = true /\ (snd r = zlen bs \/ g_err g' = Z_MEM_ERROR)
                           /\ WP iW lv st g' s (fed ++ bs)).
Proof.
  intros iW lv st g s0 fed bs Hlvr Hstr [(-> & Hf & Hlv & Hst) | [(Gj & Hw) | (Ha & He & Hlv & Hst)]] Hb Hl HL.
  - eapply SALL_mono; [exact (gzwrite_first_ok vsnprintf gfuel iW g s0 bs Hf ltac:(rewrite Hlv; exact Hlvr) Hb Hl
                                 ltac:(change (zlen (@nil Z)) with 0 in HL; unfold MG_MAXSIZE in HL; lia))|].
    intros r s [(Er & g' & Gj & E' & Hw') | (_ & g' & E' & Hfl & Hq)]; exists g'; (split; [exact E'|]).
    + split; [destruct Hw' as (_ & _ & Hi & Hs); exact (whok_shape g' Hi Hs)|]. split; [left; exact Er|].
      right. left. exists Gj. rewrite <- Hlv, <- Hst. exact Hw'.
    + (* zlib 1.4 (s2): wfail ends with [g_again g = 0] *)
      pose proof Hfl as ((K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10) & Herr & Hag').
      split; [apply whok_ain0; rewrite K10; destruct Hf as (_ & _ & _ & Ha0 & _); exact Ha0|].
      split; [right; exact Herr|].
      right. right. split; [exact (wfresh_any_fail iW g g' s0 s Hf Hfl Hq)|].
      split; [exact Herr|]. rewrite K8, K9. exact (conj Hlv Hst).
  - assert (HX0 : exists (Gj' : N -> Z -> Z) (lv' st' : Z),
              0 <= lv' <= 9 /\ 0 <= st' <= Z_FIXED /\ dinitG2_of Gj cs0 lv st = dinitG2_of Gj' cs0 lv' st')
      by (exists Gj, lv, st; split; [exact Hlvr|]; split; [exact Hstr| reflexivity]).
    eapply SALL_mono; [exact (gzwrite_ok vsnprintf gfuel iW (dinitG2_of Gj cs0 lv st) HX0 g s0 fed bs Hw Hb Hl
                                 ltac:(rewrite zlen_app'; unfold MG_MAXSIZE in HL; lia))|].
    intros r s (Er & g' & E' & Hw'). exists g'. split; [exact E'|].
    split; [destruct Hw' as (_ & _ & Hi & Hs); exact (whok_shape g' Hi Hs)|]. split; [left; exact Er|].
    right. left. exists Gj. exact Hw'.
  - pose proof Ha as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hag0).
    assert (Hwf : wfail g g) by (split; [repeat split| split; [exact He| exact Hag0]]).
    eapply SALL_mono; [exact (gzwrite_failed vsnprintf gfuel g g s0 bs (zlen bs) Hwf)|].
    intros r s (-> & ->). exists g. split; [reflexivity|].
    split; [apply whok_ain0; destruct Ha as (_ & _ & _ & _ & _ & _ & Ha0 & _); exact Ha0|].
    split; [right; exact He|].
    right. right. exact (conj Ha (conj He (conj Hlv Hst))).
Qed.

(** What the write inode holds after gzclose: an ended S5 session fed [x] (W1's facts, J2's premises), or nothing. *)
Definition SESS (iW : Fs.ino) (lv st : Z) (s : GSt) (x : list Z) : Prop :=
  (exists (Gj : N -> Z -> Z) (ops : list s5op) (xe : deflate_state) (u codes outs : list Z),
     s5_run (dinitG2_of Gj cs0 lv st) [] ops = (xe, u, codes, outs) /\ last codes Z_OK = Z_STREAM_END
     /\ Forall (fun o => 0 < op_ao o < 2 ^ 31 /\ (op_flush o = Z_NO_FLUSH \/ op_flush o = Z_FINISH)) ops
     /\ fin_tail ops /\ x = s5_fed ops
     /\ (zlen outs < 2 ^ 62 -> fs_ino_data (gs_fs s) iW = gz_bytes outs))
  \/ (x = [] /\ fs_ino_data (gs_fs s) iW = gz_bytes []).

Lemma SESS_frame : forall iW lv st s s' x, SESS iW lv st s x ->
  fs_ino_data (gs_fs s') iW = fs_ino_data (gs_fs s) iW -> SESS iW lv st s' x.
Proof.
  intros iW lv st s s' x [(Gj & ops & xe & u & codes & outs & H1 & H2 & H3 & H4 & H5 & H6) | (H1 & H2)] E.
  - left. exists Gj, ops, xe, u, codes, outs. repeat (split; [assumption|]). intros HL. rewrite E. exact (H6 HL).
  - right. split; [exact H1| rewrite E; exact H2].
Qed.

Lemma gzclose_wp : forall (iW : Fs.ino) (lv st : Z) (g : G) (s0 : GSt) (fed : list Z),
  0 <= lv <= 9 -> 0 <= st <= Z_FIXED -> bytes_ok fed -> zlen fed <= MG_MAXSIZE ->
  WP iW lv st g s0 fed ->
  SALL (fun s => s = s0) (gzclose gops gfuel (Some g)) (fun _ s => exists x, (x = fed \/ x = []) /\ SESS iW lv st s x).
Proof.
  intros iW lv st g s0 fed Hlvr Hstr HB HL
    [(-> & Hf & Hlv & Hst) | [(Gj & Hs & (Hm1 & _ & Hd & Hr & Hk) & _ & _) | (Ha & He & Hlv & Hst)]].
  - eapply SALL_mono; [exact (gzclose_fresh vsnprintf gfuel iW FIN1 FIN2 g s0 (wfresh_any_of iW g s0 Hf)
                                ltac:(rewrite Hlv; exact Hlvr))|].
    intros r s (_ & H). exists []. split; [left; reflexivity|]. rewrite <- Hlv, <- Hst.
    destruct H as [(Gj & ops & xe & u & codes & outs & H) | H]; [left; exists Gj, ops, xe, u, codes, outs; exact H|].
    right. split; [reflexivity| exact H].
  - assert (HX0 : exists (Gj' : N -> Z -> Z) (lv' st' : Z),
              0 <= lv' <= 9 /\ 0 <= st' <= Z_FIXED /\ dinitG2_of Gj cs0 lv st = dinitG2_of Gj' cs0 lv' st')
      by (exists Gj, lv, st; split; [exact Hlvr|]; split; [exact Hstr| reflexivity]).
    eapply SALL_mono; [exact (gzclose_ok vsnprintf gfuel iW (dinitG2_of Gj cs0 lv st) FIN1 FIN2 HX0 g s0 fed HB HL
                                Hs Hm1 Hd Hr Hk)|].
    intros r s (_ & ops & xe & u & codes & outs & H). exists fed. split; [left; reflexivity|].
    left. exists Gj, ops, xe, u, codes, outs. exact H.
  - eapply SALL_mono; [exact (gzclose_fresh vsnprintf gfuel iW FIN1 FIN2 g s0 Ha ltac:(rewrite Hlv; exact Hlvr))|].
    intros r s (_ & H). exists []. split; [right; reflexivity|]. rewrite <- Hlv, <- Hst.
    destruct H as [(Gj & ops & xe & u & codes & outs & H) | H]; [left; exists Gj, ops, xe, u, codes, outs; exact H|].
    right. split; [reflexivity| exact H].
Qed.

(** ** The read fd, the read inode and the names while the loop writes *)

(** The read fd [ifd] keeps its entry, the read inode [iR] its bytes, and no other fd holds [iR] (so a write through
    any other fd writes another inode). *)
Definition RI (ifd : Z) (e0 : FdEntry) (iR : Fs.ino) (c0 : list byte) (s : GSt) : Prop :=
  gfd s ifd = Some e0 /\ fs_ino_data (gs_fs s) iR = c0
  /\ (forall k e, k <> Z_to_bv 64 ifd -> fd_lookup (gs_fds s) k = Some e -> entry_ino e <> Some iR).

Lemma write_ghost_RI : forall ifd iR off0 c0 s fd bs,
  RI ifd (FdFile iR off0) iR c0 s -> RI ifd (FdFile iR off0) iR c0 (write_ghost fd bs s).
Proof.
  intros ifd iR off0 c0 s fd bs (G0 & F0 & H0). unfold write_ghost.
  destruct (fd_lookup (gs_fds s) (Z_to_bv 64 fd)) as [e|] eqn:E; [| exact (conj G0 (conj F0 H0))].
  destruct e as [ch|i o|i o|i o|i o|dp|sk|pi w|r w|ur uw|si ss st|ctx|fam]; try exact (conj G0 (conj F0 H0));
  (assert (Hk : Z_to_bv 64 fd <> Z_to_bv 64 ifd)
     by (intros Ek; unfold gfd in G0; rewrite <- Ek, E in G0; discriminate G0));
  pose proof (H0 _ _ Hk E) as Hn; cbn [entry_ino] in Hn;
  (assert (Hi : (iR =? i) = false) by (apply Z.eqb_neq; intros Ei; apply Hn; rewrite Ei; reflexivity));
  ((split; [| split]);
   [ unfold gfd; cbn [gs_fds set_ghost]; rewrite fd_lookup_insert;
     destruct (bv_eqb (Z_to_bv 64 fd) (Z_to_bv 64 ifd)) eqn:Eb; [apply bv_eqb_eq in Eb; contradiction| exact G0]
   | cbn [gs_fs set_ghost]; rewrite fs_ino_data_set_neq by exact Hi; exact F0
   | intros k e' Hk' E'; cbn [gs_fds set_ghost] in E'; rewrite fd_lookup_insert in E';
     destruct (bv_eqb (Z_to_bv 64 fd) k) eqn:Eb;
     [injection E' as <-; cbn [entry_ino]; exact Hn | exact (H0 k e' Hk' E')] ]).
Qed.

Lemma write_resW_RI : forall ifd iR off0 c0 s fd bs r s', write_resW s fd bs = Some (r, s') ->
  RI ifd (FdFile iR off0) iR c0 s -> RI ifd (FdFile iR off0) iR c0 s'.
Proof.
  intros ifd iR off0 c0 s fd bs r s' E H. unfold write_resW in E.
  destruct (gfd s fd) as [e|]; [| discriminate E].
  destruct e; try discriminate E;
    destruct (rw_pos_einvalb _ _); try discriminate E; injection E as _ <-;
    first [exact H | apply write_ghost_RI; exact H].
Qed.

Lemma gzwrite_RI : forall ifd iR off0 c0 (g : G) bs len,
  SALL (RI ifd (FdFile iR off0) iR c0) (gzwrite gops gfuel (Some g) bs len) (fun _ => RI ifd (FdFile iR off0) iR c0).
Proof.
  intros ifd iR off0 c0 g bs len. apply (gzwrite_is vsnprintf gfuel (RI ifd (FdFile iR off0) iR c0)).
  - intros s s' [E1 E2] (G0 & F0 & H0). split; [unfold gfd; rewrite E1; exact G0|]. split; [rewrite E2; exact F0|].
    intros k e Hk E. rewrite E1 in E. exact (H0 k e Hk E).
  - intros s fd bs' r s' E H. exact (write_resW_RI _ _ _ _ _ _ _ _ _ E H).
Qed.

(** The names: a write changes an inode's bytes only. *)
Lemma write_ghost_NM : forall nm s fd bs, NM nm s -> NM nm (write_ghost fd bs s).
Proof.
  intros nm s fd bs H q. unfold write_ghost.
  destruct (fd_lookup (gs_fds s) (Z_to_bv 64 fd)) as [[ch|i o|i o|i o|i o|dp|sk|pi w|r w|ur uw|si ss st|ctx|fam]|];
    try exact (H q); cbn [gs_fs set_ghost]; rewrite fs_lookup_set_ino_data; exact (H q).
Qed.

Lemma write_resW_NM : forall nm s fd bs r s', write_resW s fd bs = Some (r, s') -> NM nm s -> NM nm s'.
Proof.
  intros nm s fd bs r s' E H. unfold write_resW in E.
  destruct (gfd s fd) as [e|]; [| discriminate E].
  destruct e; try discriminate E;
    destruct (rw_pos_einvalb _ _); try discriminate E; injection E as _ <-;
    first [exact H | apply write_ghost_NM; exact H].
Qed.

Lemma gzwrite_NM : forall nm (g : G) bs len, SALL (NM nm) (gzwrite gops gfuel (Some g) bs len) (fun _ => NM nm).
Proof.
  intros nm g bs len. apply (gzwrite_is vsnprintf gfuel (NM nm)).
  - intros s s' [_ E2] H q. rewrite E2. exact (H q).
  - intros s fd bs' r s' E H. exact (write_resW_NM _ _ _ _ _ _ E H).
Qed.

Lemma gzclose_NM : forall nm (g : G), g_mode g <> GZ_READ ->
  SALL (NM nm) (gzclose gops gfuel (Some g)) (fun _ => NM nm).
Proof.
  intros nm g Hm. unfold gzclose. replace (g_mode g =? GZ_READ) with false by (symmetry; apply Z.eqb_neq; exact Hm).
  apply (gzclose_w_is vsnprintf gfuel (NM nm)).
  - intros s s' [_ E2] H q. rewrite E2. exact (H q).
  - intros s fd bs r s' E H. exact (write_resW_NM _ _ _ _ _ _ E H).
  - intros k s H q. unfold close_ghost. cbn [gs_fs set_ghost]. exact (H q).
Qed.

(** ** The callees' TD facts *)

Hypothesis TD_fread : forall (f : mfile) (s0 : GSt) (p : Fs.ino) (F : list Z) (pos : Z),
  rfF s0 f p F pos -> fd_rangeb (mf_fd f) = true ->
  TDO [] (fun s => s = s0) (mg_fread f MG_BUFLEN) (fun _ => []) (fun _ _ => True).
Hypothesis TD_gzwrite : forall (g : G) (s0 : GSt) (iW : Fs.ino) (lv st : Z) (fed bs : list Z),
  0 <= lv <= 9 -> 0 <= st <= Z_FIXED -> WP iW lv st g s0 fed -> bytes_ok bs -> 0 < zlen bs < 2 ^ 31 ->
  zlen fed + zlen bs <= MG_MAXSIZE ->
  TDO (hblk g) (fun s => s = s0) (gzwrite gops gfuel (Some g) bs (zlen bs)) (fun r => ob (fst r)) (fun _ _ => True).
Hypothesis TD_error : forall (msg : option (list Z)) (s0 : GSt), (forall l, msg = Some l -> zlen l < 2 ^ 62) ->
  TDO [] (fun s => s = s0) (mg_error msg) (fun _ => []) (fun _ _ => True).

(** ** The fread / gzwrite loop *)

(** The read FILE on [iR] (holding [Dr]) at [pos], the handle on [iW] fed [Dr]'s first [pos] bytes, no fd but the
    two holds a file, the two inodes differ unless [Dr] is empty, the names [nm]. *)
Definition CI (iW iR : Fs.ino) (Dr : list Z) (nm : path -> option Entry) (lv st ifd : Z) (fin : mfile) (g : G)
    (pos : Z) (s : GSt) : Prop :=
  rfF s fin iR Dr pos /\ mf_fd fin = ifd /\ WP iW lv st g s (lsub Dr 0 pos) /\ fd_rangeb ifd = true
  /\ NL ifd (g_fd g) s /\ (iW <> iR \/ Dr = []) /\ NM nm s.

Definition CO (iW iR : Fs.ino) (Dr : list Z) (nm : path -> option Entry) (lv st ifd : Z) (r : mfile * option G)
    (s : GSt) : Prop :=
  exists g, snd r = Some g /\ CI iW iR Dr nm lv st ifd (fst r) g (zlen Dr) s.

Lemma ci_fd_ne : forall iW iR Dr nm lv st ifd fin g pos s, CI iW iR Dr nm lv st ifd fin g pos s ->
  Z_to_bv 64 (g_fd g) <> Z_to_bv 64 ifd.
Proof.
  intros iW iR Dr nm lv st ifd fin g pos s (Hrf & Hifd & Hwp & _) E.
  destruct (WP_fd _ _ _ _ _ _ Hwp) as (_ & (o & dt & Gw & _) & _).
  destruct Hrf as (_ & off & (Gr & _) & _). rewrite Hifd in Gr. unfold gfd in Gw, Gr. rewrite E, Gr in Gw.
  discriminate Gw.
Qed.

Theorem td_compress_loop : forall (iW iR : Fs.ino) (Dr : list Z) (nm : path -> option Entry),
  bytes_ok Dr -> zlen Dr <= MG_MAXSIZE ->
  forall (fuel : nat) (lv st ifd : Z) (fin : mfile) (g : G) (pos : Z),
  0 <= lv <= 9 -> 0 <= st <= Z_FIXED -> zlen Dr - pos < Z.of_nat fuel ->
  TDO (hblk g ++ [fb fin]) (CI iW iR Dr nm lv st ifd fin g pos) (mg_compress_loop gops gfuel fuel fin (Some g))
      (fun r => ob (snd r) ++ [fb (fst r)]) (CO iW iR Dr nm lv st ifd).
Proof.
  intros iW iR Dr nm DB DM.
  induction fuel as [|fuel IH]; intros lv st ifd fin g pos Hlv Hst Hfu.
  { apply (TDO_pre T _ (fun _ => False)); [| apply TDO_false].
    intros s (Hrf & _). pose proof (rfF_off _ _ _ _ _ Hrf). cbn [Z.of_nat] in Hfu. lia. }
  rewrite Nat2Z.inj_succ in Hfu. rewrite mg_compress_loop_S.
  apply TDO_point. intros s1 HC. pose proof (ci_fd_ne _ _ _ _ _ _ _ _ _ _ _ HC) as Hgk.
  destruct HC as (Hrf & Hifd & Hwp & Hir & Hnl & HIR & Hnm).
  pose proof (rfF_off _ _ _ _ _ Hrf) as Hpos.
  eapply TDO_bind.
  { apply TDO_call; [apply TDO_frame0; exact (TD_fread fin s1 iR Dr pos Hrf ltac:(rewrite Hifd; exact Hir))|].
    exact (mg_fread_rf s1 fin iR Dr pos MG_BUFLEN Hrf ltac:(unfold MG_BUFLEN, FBUFSIZ; lia)). }
  intros [bs fin']. cbv beta iota. apply TDO_point. intros s2 (Ebs & Hrf2 & (Efd2 & Ept2 & _ & (Fs2 & Kq2))).
  cbn [fst snd] in Ebs, Hrf2, Efd2, Ept2.
  remember (Z.min MG_BUFLEN (zlen Dr - pos)) as k eqn:Ek.
  assert (Hk : 0 <= k <= MG_BUFLEN /\ pos + k <= zlen Dr /\ (k = 0 -> pos = zlen Dr))
    by (unfold MG_BUFLEN in *; lia).
  rewrite Hifd in Kq2.
  assert (Hifd2 : mf_fd fin' = ifd) by (rewrite Efd2; exact Hifd).
  assert (Hwp2 : WP iW lv st g s2 (lsub Dr 0 pos)).
  { apply (WP_frame _ _ _ _ s1); [exact Hwp| rewrite Fs2; reflexivity| unfold gfd; apply Kq2; exact Hgk]. }
  assert (Hnl2 : NL ifd (g_fd g) s2)
    by (intros k' e Hk1 Hk2 E; rewrite (Kq2 k' Hk1) in E; exact (Hnl k' e Hk1 Hk2 E)).
  assert (Hnm2 : NM nm s2) by (intros q; rewrite Fs2; exact (Hnm q)).
  assert (Hzb : zlen bs = k) by (rewrite Ebs; apply lsub_len; lia).
  rewrite <- Ept2.
  unfold mg_compress_body.
  destruct (zlen bs =? 0) eqn:E0; cbv iota.
  - (* the end of the read file *)
    apply Z.eqb_eq in E0. assert (Hpz : pos = zlen Dr) by (apply (proj2 (proj2 Hk)); lia).
    apply (TDO_ret' T); [reflexivity|]. intros s ->. exists g. split; [reflexivity|]. cbn [fst]. rewrite <- Hpz.
    split; [replace (pos + k) with pos in Hrf2 by lia; exact Hrf2|].
    split; [exact Hifd2|]. split; [exact Hwp2|]. split; [exact Hir|]. split; [exact Hnl2|].
    split; [exact HIR| exact Hnm2].
  - (* a chunk: gzwrite it *)
    apply Z.eqb_neq in E0.
    (* bytes were read, so [Dr] is not empty and the two inodes differ *)
    assert (HIO : iW <> iR).
    { destruct HIR as [H| H]; [exact H|]. exfalso. rewrite H in Hk, Hpos. unfold zlen in Hk, Hpos. cbn in Hk, Hpos.
      lia. }
    assert (Hbb : bytes_ok bs) by (rewrite Ebs; apply lsub_bytes; exact DB).
    pose proof Hrf2 as (_ & off2 & (G2 & F2 & _) & _). rewrite Hifd2 in G2.
    (* only the read fd holds the read inode *)
    assert (Hso : forall k' e, k' <> Z_to_bv 64 ifd -> fd_lookup (gs_fds s2) k' = Some e -> entry_ino e <> Some iR).
    { intros k' e Hk1 E. destruct (bv_eqb k' (Z_to_bv 64 (g_fd g))) eqn:Ekg.
      - apply bv_eqb_eq in Ekg. subst k'. destruct (WP_fd _ _ _ _ _ _ Hwp2) as (_ & (o & dt & Gw & _) & _).
        unfold gfd in Gw. rewrite Gw in E. injection E as <-. cbn [entry_ino]. intros Ei. injection Ei as Ei.
        exact (HIO Ei).
      - rewrite (Hnl2 k' e Hk1 (bv_neq_of _ _ Ekg) E). discriminate. }
    eapply TDO_bind.
    { apply TDO_call;
        [exact (TDO_frame T _ [fb fin'] _ _ _ _ (TD_gzwrite g s2 iW lv st (lsub Dr 0 pos) bs Hlv Hst Hwp2 Hbb
                                                    ltac:(unfold MG_BUFLEN in *; lia)
                                                    ltac:(rewrite Hzb, lsub_len by lia; lia)))|].
      apply SALL_conj; [apply SALL_conj; [apply SALL_conj|]|].
      - exact (gzwrite_wp iW lv st g s2 (lsub Dr 0 pos) bs Hlv Hst Hwp2 Hbb ltac:(unfold MG_BUFLEN in *; lia)
                 ltac:(rewrite Hzb, lsub_len by lia; lia)).
      - apply (SALL_pre (RI ifd (FdFile iR (Z_to_bv 64 off2)) iR (gz_bytes Dr)));
          [intros s ->; exact (conj G2 (conj F2 Hso))|].
        apply gzwrite_RI.
      - apply (SALL_pre (NM nm)); [intros s ->; exact Hnm2| apply gzwrite_NM].
      - exact (gzwrite_fk vsnprintf gfuel s2 (Some g) bs (zlen bs)). }
    intros [out' w]. cbv beta iota. cbn [fst snd].
    apply TDO_point. intros s3 ((((g' & Eo & Hwh & Hrw & Hwp3) & (G3 & F3 & _)) & Hnm3) & Hfk3).
    cbn [fst snd] in Eo, Hrw. subst out'. cbn [oblk].
    eapply TDO_bind; [apply TDO_massert; exact Hwh|]. intros [].
    eapply (TDO_bind T _ _ _ _ _ (fun (_ : unit) s => s = s3)).
    { destruct (w =? zlen bs) eqn:Ew.
      - apply TDO_ret. intros s Hs. exact Hs.
      - apply Z.eqb_neq in Ew. destruct Hrw as [Hrw| Herr]; [contradiction|].
        destruct (WP_fd _ _ _ _ _ _ Hwp3) as (_ & _ & Hm3).
        assert (Hnr : not_rw g' = false) by (unfold not_rw; rewrite Hm3; reflexivity).
        eapply TDO_mono; [apply TDO_call; [apply TDO_frame0, TD_error| unfold mg_error; apply stderr_fprintf_keep]|].
        + unfold gzerror. rewrite Hnr, Herr, Z.eqb_refl. intros l E. cbn in E. injection E as <-. exact msg_oom_len.
        + intros [] s ->. reflexivity. }
    intros [].
    (* the handle back writes through the same fd *)
    assert (Egk : Z_to_bv 64 (g_fd g') = Z_to_bv 64 (g_fd g)).
    { destruct (WP_fd _ _ _ _ _ _ Hwp3) as (_ & (o & dt & Gw & _) & _). unfold gfd in Gw.
      destruct (Hfk3 _ _ Gw) as (e0 & L0 & P0).
      destruct (bv_eqb (Z_to_bv 64 (g_fd g')) (Z_to_bv 64 (g_fd g))) eqn:Eb; [apply bv_eqb_eq; exact Eb|].
      exfalso. apply bv_neq_of in Eb.
      destruct (bv_eqb (Z_to_bv 64 (g_fd g')) (Z_to_bv 64 ifd)) eqn:Ei.
      - apply bv_eqb_eq in Ei. rewrite Ei in L0. unfold gfd in G2. rewrite G2 in L0. injection L0 as <-.
        cbn [fe_pathf fe_file] in P0. injection P0 as P0. exact (HIO P0).
      - apply bv_neq_of in Ei. pose proof (Hnl2 _ _ Ei Eb L0) as Hn0.
        rewrite <- (entry_ino_pathf e0), Hn0 in P0. cbn in P0. discriminate P0. }
    apply (TDO_pre T _ (CI iW iR Dr nm lv st ifd fin' g' (pos + k))); [| apply IH; [exact Hlv| exact Hst| lia]].
    intros s ->.
    split; [apply (rfF_frame s2); [exact Hrf2| rewrite F3, F2; reflexivity| rewrite Hifd2, G3, G2; reflexivity]|].
    split; [exact Hifd2|].
    split; [rewrite <- (lsub_split Dr 0 pos k) by lia; rewrite Z.add_0_l, <- Ebs; exact Hwp3|].
    split; [exact Hir|].
    split.
    { intros k' e Hk1 Hk2 E. rewrite Egk in Hk2. destruct (Hfk3 k' e E) as (e0 & L0 & P0).
      rewrite entry_ino_pathf, P0, <- entry_ino_pathf. exact (Hnl2 k' e0 Hk1 Hk2 L0). }
    split; [exact HIR| exact Hnm3].
Qed.

Lemma nolive_fk : forall s s' p, fk s s' -> nolive s p -> nolive s' p.
Proof.
  intros s s' p Hk H k e E. destruct (Hk k e E) as (e0 & E0 & Pe).
  rewrite (fe_names_pathf e e0 p Pe). exact (H k e0 E0).
Qed.

(** ** gz_compress: the loop, fclose(in), gzclose(out) *)

(** lps closes a fd it gave: the read FILE's close answers 0, gzclose's close removes the fd; both free their
    blocks. *)
Hypothesis TD_fclose_r : forall (f : mfile) (s0 : GSt) (p : Fs.ino) (F : list Z) (pos : Z),
  rfF s0 f p F pos -> fd_rangeb (mf_fd f) = true -> mf_buf f = [] ->
  TDO [fb f] (fun s => s = s0) (mg_fclose f) (fun _ => []) (fun r _ => r = 0).
Hypothesis TD_gzclose_w : forall (g : G) (s0 : GSt) (iW : Fs.ino) (lv st : Z) (fed : list Z),
  0 <= lv <= 9 -> 0 <= st <= Z_FIXED -> bytes_ok fed -> WP iW lv st g s0 fed -> zlen fed <= MG_MAXSIZE ->
  TDO (hblk g) (fun s => s = s0) (gzclose gops gfuel (Some g)) (fun _ => [])
      (fun _ s => fd_lookup (gs_fds s) (Z_to_bv 64 (g_fd g)) = None).

(** What the write half leaves: no live fd holds a file, the names [nm], and the write inode holds a session fed
    [Dr] or nothing. *)
Definition GO (iW : Fs.ino) (nm : path -> option Entry) (lv st : Z) (Dr : list Z) (s : GSt) : Prop :=
  nolive s pIN /\ nolive s pOUT /\ NM nm s /\ exists x, (x = Dr \/ x = []) /\ SESS iW lv st s x.

Theorem td_gz_compress : forall (iW iR : Fs.ino) (Dr : list Z) (nm : path -> option Entry),
  bytes_ok Dr -> zlen Dr <= MG_MAXSIZE ->
  forall (fuel : nat) (lv st ifd : Z) (fin : mfile) (g : G),
  zlen Dr < Z.of_nat fuel -> 0 <= lv <= 9 -> 0 <= st <= Z_FIXED ->
  TDO (hblk g ++ [fb fin]) (CI iW iR Dr nm lv st ifd fin g 0) (mg_gz_compress gops gfuel fuel fin (Some g)) (fun _ => [])
      (fun _ s => GO iW nm lv st Dr s).
Proof.
  intros iW iR Dr nm DB DM fuel lv st ifd fin g Hfu Hlvr Hstr. unfold mg_gz_compress.
  eapply TDO_bind; [apply (td_compress_loop iW iR Dr nm DB DM); [exact Hlvr| exact Hstr| lia]|].
  intros [fin' out']. cbv beta iota. cbn [fst snd]. apply TDO_ex. intros g'. apply TDO_point. intros s1 (Eo & HC).
  cbn [fst snd] in Eo, HC. subst out'. cbn [oblk].
  pose proof (ci_fd_ne _ _ _ _ _ _ _ _ _ _ _ HC) as Hgk.
  destruct HC as (Hrf & Hifd & Hwp & Hir & Hnl & HIR & Hnm). rewrite lsub_all in Hwp.
  assert (Hbuf : mf_buf fin' = []).
  { destruct Hrf as (_ & off & (_ & _ & Ho & _) & Hp & Eb & _). rewrite Eb.
    replace (off - zlen Dr) with 0 by lia. apply lsub_zero. }
  eapply TDO_bind.
  { apply (TDO_permO T ([fb fin'] ++ hblk g')); [apply Permutation_app_comm|].
    exact (tdo_sall T _ _ _ _ _ _ (TDO_frame T _ (hblk g') _ _ _ _
                                     (TD_fclose_r fin' s1 iR Dr (zlen Dr) Hrf ltac:(rewrite Hifd; exact Hir) Hbuf))
             (mg_fclose_rf s1 fin' Hbuf ltac:(rewrite Hifd; pose proof (fd_rangeb_bounds _ Hir); lia))). }
  intros r. cbv beta. cbn [app]. apply TDO_point. intros s2 (-> & Fs2 & Dq2 & Hrm).
  specialize (Hrm eq_refl). rewrite Hifd in Dq2, Hrm.
  assert (Hwp2 : WP iW lv st g' s2 Dr).
  { apply (WP_frame _ _ _ _ s1); [exact Hwp| rewrite Fs2; reflexivity| unfold gfd; apply Dq2; exact Hgk]. }
  (* no fd but the gz fd holds a file *)
  assert (Hno2 : nolive_but (Z_to_bv 64 (g_fd g')) s2 pOUT).
  { intros k e Hk E. destruct (bv_eqb k (Z_to_bv 64 ifd)) eqn:Ek.
    - apply bv_eqb_eq in Ek. subst k. rewrite Hrm in E. discriminate E.
    - apply bv_neq_of in Ek. rewrite (Dq2 k Ek) in E. apply fe_names_none. exact (Hnl k e Ek Hk E). }
  assert (Hm2 : g_mode g' <> GZ_READ)
    by (destruct (WP_fd _ _ _ _ _ _ Hwp2) as (_ & _ & Hm); rewrite Hm; unfold GZ_WRITE, GZ_READ; lia).
  assert (Hnm2 : NM nm s2) by (intros q; rewrite Fs2; exact (Hnm q)).
  eapply TDO_bind.
  { exact (tdo_sall T _ _ _ _ _ _ (TD_gzclose_w g' s2 iW lv st Dr Hlvr Hstr DB Hwp2 DM)
             (SALL_conj _ _ _ _ (SALL_conj _ _ _ _ (gzclose_wp iW lv st g' s2 Dr Hlvr Hstr DB DM Hwp2)
                                                   (gzclose_wr_fk vsnprintf gfuel s2 g' Hm2))
                (SALL_pre _ _ _ _ (fun s E => eq_ind_r (fun s' => NM nm s') Hnm2 E)
                   (gzclose_NM nm g' Hm2)))). }
  intros [r1 rc]. cbv beta iota. apply TDO_point. intros s3 (Erm3 & (Hx3 & Hfk3) & Hnm3).
  assert (Hno3 : forall p, nolive s3 p).
  { intros p k e E. destruct (bv_eqb k (Z_to_bv 64 (g_fd g'))) eqn:Ek.
    - apply bv_eqb_eq in Ek. subst k. rewrite Erm3 in E. discriminate E.
    - apply bv_neq_of in Ek. exact (nolive_but_fk _ _ _ _ Hfk3 Hno2 k e Ek E). }
  assert (HGO : GO iW nm lv st Dr s3).
  { split; [exact (Hno3 pIN)|]. split; [exact (Hno3 pOUT)|]. split; [exact Hnm3| exact Hx3]. }
  destruct (rc =? Z_OK); cbv iota.
  - apply TDO_ret. intros s ->. exact HGO.
  - eapply TDO_mono; [apply TDO_call; [apply TDO_frame0, TD_error; msgb| unfold mg_error; apply stderr_fprintf_keep]|].
    intros [] s ->. exact HGO.
Qed.

(** ** file_compress(IN_NAME, mode): fopen "rb", gzopen, gz_compress, unlink IN_NAME *)

(** IN_NAME's bytes. *)
Variable D : list Z.
Hypothesis DB : bytes_ok D.
Hypothesis DL : zlen D < 2 ^ 62.
Hypothesis DM : zlen D <= MG_MAXSIZE.

(** The caller's property of the file system: kept when the names shrink and "/" and "/tmp" stay (an unlink of
    IN_NAME; a write, which keeps every name), and by OUT_NAME's write open, which then binds a file. *)
Variable Kp : Fs.Fs -> Prop.
Hypothesis Kp_sub : forall fs fs', (forall q x, fs_lookup fs' q = Some x -> fs_lookup fs q = Some x) ->
  fs_lookup fs' root = fs_lookup fs root -> fs_lookup fs' tmp_dir = fs_lookup fs tmp_dir -> Kp fs -> Kp fs'.
Hypothesis Kp_open : forall fs e fs', Kp fs -> open_target fs pOUT FLW = Some (e, fs') ->
  Kp fs' /\ exists i off, e = FdFileW i off.

Hypothesis TD_stderr : forall (ps : list (list Z)) (s0 : GSt), Forall (fun p => zlen p < 2 ^ 62) ps ->
  TDO [] (fun s => s = s0) (stderr_fprintf ps) (fun _ => []) (fun _ _ => True).
Hypothesis TD_perror : forall (msg : list Z) (e : Z) (s0 : GSt), zlen msg < 2 ^ 62 -> zlen (strerror e) < 2 ^ 62 ->
  TDO [] (fun s => s = s0) (mg_perror strerror msg e) (fun _ => []) (fun _ _ => True).
(** The opens and the unlink, at IN_NAME and OUT_NAME (the names the harness uses): defined; a fd an open gives is
    in lps's range, its block is the caller's; a failed fopen leaves no fd; an unlink leaves names that are some of
    the names before, every file still named keeps its bytes, a name whose read open bound a file binds nothing
    after, and "/" and "/tmp" stay.  The read open takes IN_NAME's read binding to be a file or nothing (so the
    fd it may give holds a file).  gzopen takes [nolive_but k0 s0 pOUT] (no live fd but [k0] holds a file), from
    which the instance reads the free lowest fd the #2049 hub asks for, and a mode that parses to a write mode
    (Mg3.MgWOpen's [wmode_ok], as file_compress's). *)
Hypothesis TD_fopen_r : forall (s0 : GSt), nolive s0 pIN -> Kp (gs_fs s0) ->
  (forall e fs', open_target (gs_fs s0) pIN 0 = Some (e, fs') -> exists i, e = FdFile i (Z_to_bv 64 0)) ->
  TDO [] (fun s => s = s0) (mg_fopen (sealZ IN_NAME) false) (fun r => match r with inl f => [fb f] | inr _ => [] end)
      (fun r s => (forall f, r = inl f -> fd_rangeb (mf_fd f) = true)
                  /\ (forall e, r = inr e -> forall k, fd_lookup (gs_fds s) k = fd_lookup (gs_fds s0) k)).
Hypothesis TD_gzopen_w : forall (s0 : GSt) (k0 : word) (mode : list Z) (pm : gzmode),
  parse_mode mode mode0 = Some pm -> wmode_ok pm -> nolive_but k0 s0 pOUT -> Kp (gs_fs s0) ->
  TDO [] (fun s => s = s0) (gzopen gops OUT_NAME mode) ob
      (fun r _ => forall g, r = Some g -> fd_rangeb (g_fd g) = true).
Hypothesis TD_unlink : forall (s0 : GSt), nolive s0 pIN -> Kp (gs_fs s0) ->
  TDO [] (fun s => s = s0) (g_unlinkatW (sealZ IN_NAME) 0) (fun _ => [])
      (fun _ s => (forall q e, fs_lookup (gs_fs s) q = Some e -> fs_lookup (gs_fs s0) q = Some e)
                  /\ (forall q j, fs_lookup (gs_fs s) q = Some (EFile j) -> fs_ino_data (gs_fs s) j = fs_ino_data (gs_fs s0) j)
                  /\ (forall i, open_target (gs_fs s0) pIN 0 = Some (FdFile i (Z_to_bv 64 0), gs_fs s0) ->
                      open_target (gs_fs s) pIN 0 = None)
                  /\ fs_lookup (gs_fs s) root = fs_lookup (gs_fs s0) root
                  /\ fs_lookup (gs_fs s) tmp_dir = fs_lookup (gs_fs s0) tmp_dir).

(** IN_NAME's read open binds a file holding [D]; no live fd holds a file; the caller's property. *)
Definition FCpre (s : GSt) : Prop :=
  (exists iR, open_target (gs_fs s) pIN 0 = Some (FdFile iR (Z_to_bv 64 0), gs_fs s)
              /\ fs_ino_data (gs_fs s) iR = gz_bytes D)
  /\ nolive s pIN /\ nolive s pOUT /\ Kp (gs_fs s).

(** 0: IN_NAME's read open binds nothing, no live fd holds a file, and OUT_NAME's read open binds nothing or a file
    holding a session fed [D] or nothing; otherwise IN_NAME as before. *)
Definition FCpost (r : Z) (s : GSt) : Prop :=
  (r = 0 /\ open_target (gs_fs s) pIN 0 = None /\ nolive s pIN /\ nolive s pOUT /\ Kp (gs_fs s)
   /\ exists lv st x, 0 <= lv <= 9 /\ 0 <= st <= Z_FIXED /\ (x = D \/ x = [])
      /\ (open_target (gs_fs s) pOUT 0 = None
          \/ exists iO, open_target (gs_fs s) pOUT 0 = Some (FdFile iO (Z_to_bv 64 0), gs_fs s) /\ SESS iO lv st s x))
  \/ (r <> 0 /\ (exists iR, open_target (gs_fs s) pIN 0 = Some (FdFile iR (Z_to_bv 64 0), gs_fs s)
                             /\ fs_ino_data (gs_fs s) iR = gz_bytes D)
      /\ nolive s pIN /\ Kp (gs_fs s)).

Theorem td_file_compress : forall (fuel : nat) (mode : list Z) (pm : gzmode),
  parse_mode mode mode0 = Some pm -> wmode_ok pm -> zlen D < Z.of_nat fuel ->
  TDO [] FCpre (mg_file_compress gops gfuel strerror fuel mode) (fun _ => []) FCpost.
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
    (* IN_NAME's read open binds [iR] after the write open, which keeps every name *)
    assert (Hrd2 : open_target (gs_fs s2) pIN 0 = Some (FdFile iR (Z_to_bv 64 0), gs_fs s2)).
    { apply (ot_rd_sub (gs_fs s2) (gs_fs s1)); [exact (ot_wr_names _ _ _ _ _ _ Gw Ga Ge Ht2)| rewrite Fs1; exact Hr0]. }
    assert (Hro2 : open_target (gs_fs s2) pOUT 0 = Some (FdFile iW (Z_to_bv 64 0), gs_fs s2))
      by exact (ot_wr_rd _ _ _ _ _ _ Gw Ga Ge Gm Ht2).
    (* the read file: IN_NAME's bytes, or the emptied file when OUT_NAME's write open bound [iR] *)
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
      apply (td_gz_compress iW iR Dr nm DBr DMr);
        [exact Hfur
        | unfold lv_of; rewrite Elv; destruct (Z.eqb_spec (pm_level pm) Z_DEFAULT_COMPRESSION); lia
        | destruct Hf2 as (_ & _ & _ & _ & _ & _ & _ & _ & Hst); exact (proj1 Hst)]. }
    intros []. apply TDO_point. intros s3 (Hni3 & Hno3 & Hnm3 & Hx3).
    assert (Hrd3 : open_target (gs_fs s3) pIN 0 = Some (FdFile iR (Z_to_bv 64 0), gs_fs s3))
      by exact (ot_rd_ext _ _ _ _ Hnm3 Hrd2).
    assert (Hro3 : open_target (gs_fs s3) pOUT 0 = Some (FdFile iW (Z_to_bv 64 0), gs_fs s3))
      by exact (ot_rd_ext _ _ _ _ Hnm3 Hro2).
    assert (HK3 : Kp (gs_fs s3))
      by (apply (Kp_sub (gs_fs s2)); [intros q x E; rewrite Hnm3 in E; exact E| rewrite Hnm3; reflexivity| rewrite Hnm3; reflexivity| exact HK2]).
    eapply TDO_bind.
    { exact (tdo_sall T _ _ _ _ _ _ (TD_unlink s3 Hni3 HK3)
               (unlink_keep s3 (sealZ IN_NAME))). }
    intros r4. apply TDO_ret. intros s ((Sub4 & Dat4 & Gone4 & Er4 & Et4) & Fd4 & _).
    left. split; [reflexivity|].
    split; [exact (Gone4 iR Hrd3)|].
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

End S3C.
