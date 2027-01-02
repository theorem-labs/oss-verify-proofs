(** * GzInst.GzSt — the gzio instance's model state, pointers and effects (port-small, 2026-10-20)

    The concrete [St] and [ptr] the gz layer and the harness are generic over, and the memory and file part of
    their effect records [gz_ops] / [h_ops] (the zlib calls, strerror and vsnprintf are parameters: the deflate
    side is t1-uncompress's [GzW.DInstance], the inflate side pc-inflate's, vsnprintf the printf kit's).

    - [GSt]: submission 5's [PState] (allocator, brk, fa, stdout) and a ghost of lps's fd table and file system.
      The model side keeps [gs_fds s = m_fds mo] and [gs_fs s = m_fs mo]: every file action below changes the
      ghost exactly as lps changes the model ([Lib.Nodes.nstep], [Lib.RelSpecF]).  Submission 5's allocator
      actions run on [gs_p] ([lift]).
    - [gptr]: mallocng's handle and the block's address.  The address is not a function of the model state
      ([MallocP.RMalloc_iface.rmalloc_post] fixes it only under [raddr_exposed]), so [g_malloc] picks it and the
      refinement answers the pick with the machine's a0.  The gz layer never reads an address, so the model is
      right for every pick.  A fresh block's bytes and a stack cell's are picks too, answered by memory.
    - Each file action admits only lps's answer for the ghost (any errno where lps may refuse), and is [munr]
      in the states the gzio harness never reaches, which the model side shows unreachable: a call on a fd
      outside 3..2^32, a 0-byte read or write (lps's file nodes take none: [Lib.Nodes.at_node]); a read that is not
      on an empty file ([rd_emptyb]); a write on a fd that is not a proper write fd with room ([wr_roomb]); an
      open of a name that is not absolute or that lps does not model, an open whose file some fd already holds,
      a read open of a nonempty file, an append open of a file of 2^62 bytes or more ([open_guard]); a seek that
      leaves a write fd improper; an unlinkat of a name that is not absolute, that lps does not model, or whose
      file some fd holds, and every rmdir ([unlink_guard]).
    - [rd_eof] / [wr_ok], the gz contracts' file predicates: every read fd of [fd] reads an empty file; a write
      fd of [fd] is proper.  Both hold of a closed fd, so a close keeps them ([ghost_keep]).

    #2049 (lps e8396b0b;          edition p6g1, team-lead ruling (c) of 2026-11-24): a descriptor holds an INODE
    ([State.FdFile] and its kin), a file's bytes are its inode's ([Fs.fs_ino_data]), and a name is resolved by the
    walk ([Fs.resolve_res], [Fs.resolve_parent]).  So the ghost is keyed by the inode the fd table holds, and a name
    is resolved by lps's own lookup.  The walk starts at the working folder only for a RELATIVE name
    ([Fs.resolve_start]); every name the gz layer is handed is absolute (minigzip_fuzzer.c l.456-457, and the
    ".gz" name built from it), and an absolute name resolves alike from every working folder ([resolve_res_abs]),
    so the ghost resolves it from the root, holds no working folder, and leaves a relative name to [munr].  On
    the model side the model's lookup at the model state's own working folder ([RelSpecF.ores_of],
    [RelSpecF.ures_of], which read [m_cwd]) equals the ghost's ([ores_of_abs], [ures_of_abs]).

             e3 (team-lead decision 2, route (b), 08:22Z): one inode may be held by several fds, each with its own
    offset and mode, as the model does.  [wr_roomb] / [wr_ok] read the fd's entry and its inode only (no "only
    one fd holds it"); GzSt's write keeps "no other fd holds the writer's inode" in its own guard ([wr_soleb]);
    the open frame takes "no WRITE fd holds the inode the open reaches" ([open_wheldb]). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Fs Require Import Open Namei.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Exec ITree Nodes Decode RelSpecF Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioDecode GzioNodes GzioHarness.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Section WithCeiling.
Context {CE__ : Ceiling}.

(* ------------------------------------------------------------------------- *)
(* State and pointers                                                        *)
(* ------------------------------------------------------------------------- *)

Record GSt := mkGSt {
  gs_p : PState;
  gs_fds : list (word * FdEntry);
  gs_fs : Fs.Fs
}.

Definition set_p (p : PState) (s : GSt) : GSt := mkGSt p (gs_fds s) (gs_fs s).
Definition set_ghost (fds : list (word * FdEntry)) (fs : Fs.Fs) (s : GSt) : GSt := mkGSt (gs_p s) fds fs.

(** Submission 5's actions on [PState], run on [gs_p]. *)
Definition lift {A} (c : M PState A) : M GSt A :=
  fun s => ebind (c (gs_p s)) (fun p => Ret (Ok (fst p, set_p (snd p) s))).

(** A number the machine determines (an address). *)
Definition pick_z : M GSt Z := mbind (mpick 1) (fun bs => mret (hd 0 bs)).

Definition byte_of (z : Z) : Z := z mod 256.

Definition gptr : Type := (bptr * Z)%type.
Definition gaddr (p : gptr) : Z := snd p.

Definition g_malloc (n : Z) : M GSt (option gptr) :=
  mbind (lift (raw_malloc n)) (fun r =>
    match r with
    | None => mret None
    | Some b => mbind pick_z (fun a => mret (Some (b, a)))
    end).

Definition g_free (o : option gptr) : M GSt unit :=
  match o with None => mret tt | Some p => lift (raw_free (fst p)) end.

Definition g_fresh (p : gptr) (n : Z) : M GSt (list Z) := mbind (mpick n) (fun bs => mret (map byte_of bs)).

(* ------------------------------------------------------------------------- *)
(* Names (#2049): lps's lookup of an absolute name                           *)
(* ------------------------------------------------------------------------- *)

(** An absolute name resolves alike from every working folder: the walk starts at the root
    ([Fs.resolve_start]). *)
Lemma resolve_res_abs : forall md fs c p, Fs.path_absolute p = true ->
  Fs.resolve_res md fs c p = Fs.resolve_res md fs Fs.root p.
Proof. intros md fs c p H. unfold Fs.resolve_res, Fs.resolve_start. rewrite H. reflexivity. Qed.

Lemma resolve_parent_abs : forall fs c p, Fs.path_absolute p = true ->
  Fs.resolve_parent fs c p = Fs.resolve_parent fs Fs.root p.
Proof. intros fs c p H. unfold Fs.resolve_parent, Fs.resolve. rewrite (resolve_res_abs _ _ c p H). reflexivity. Qed.

(** The ghost's resolution of a name for an open of word [fl] and for an unlink. *)
Definition gres (md : Fs.WalkMode) (fs : Fs.Fs) (p : path) : Fs.Resolved :=
  Fs.wr_res (Fs.resolve_res md fs Fs.root p).

Definition gres_parent (fs : Fs.Fs) (p : path) : Fs.Resolved * Fs.LastKind * bool :=
  Fs.resolve_parent fs Fs.root p.

(** The model's lookup at the model state's working folder is the ghost's, for an absolute name. *)
Lemma ores_of_abs : forall fl m p, Fs.path_absolute p = true -> ores_of fl m p = gres (oword_md fl) (m_fs m) p.
Proof. intros fl m p H. unfold ores_of, gres. rewrite (resolve_res_abs _ _ (m_cwd m) p H). reflexivity. Qed.

Lemma oerrs_abs : forall fl m p, Fs.path_absolute p = true ->
  oerrs fl m p = walk_errnos (Fs.path_last_kind p) (Fs.resolve_res (oword_md fl) (m_fs m) Fs.root p).
Proof. intros fl m p H. unfold oerrs. rewrite (resolve_res_abs _ _ (m_cwd m) p H). reflexivity. Qed.

Lemma ures_of_abs : forall m p, Fs.path_absolute p = true -> ures_of m p = gres_parent (m_fs m) p.
Proof. intros m p H. unfold ures_of, gres_parent. apply resolve_parent_abs. exact H. Qed.

Lemma uerrs_abs : forall m p, Fs.path_absolute p = true ->
  uerrs m p = walk_errnos (Fs.path_last_kind p) (Fs.resolve_res Fs.WalkParent (m_fs m) Fs.root p).
Proof. intros m p H. unfold uerrs. rewrite (resolve_res_abs _ _ (m_cwd m) p H). reflexivity. Qed.

(* ------------------------------------------------------------------------- *)
(* The ghost's file predicates                                               *)
(* ------------------------------------------------------------------------- *)

Definition gfd (s : GSt) (fd : Z) : option FdEntry := fd_lookup (gs_fds s) (Z_to_bv 64 fd).

(** [fd] reads an empty file. *)
Definition rd_emptyb (s : GSt) (fd : Z) : bool :=
  match gfd s fd with
  | Some (FdFile i _) => match fs_ino_data (gs_fs s) i with [] => true | _ => false end
  | _ => false
  end.

(** No fd but [fd] holds the inode [i]. *)
Definition only_fd (fds : list (word * FdEntry)) (fd : Z) (i : Fs.ino) : bool :=
  negb (ino_held (fd_remove fds (Z_to_bv 64 fd)) i).

(** The ghost files stay below this size (the harness writes a few KiB to its one file). *)
Definition WFILE_MAX : Z := 2 ^ 62.

(** [fd] is a write fd at its file's end (an append fd writes at the end wherever it is, so at or before it),
    and its file has room for [n] more bytes below [WFILE_MAX]: a write of [n] bytes writes them all.
             e3 (team-lead decision 2, route (b), 08:22Z): one inode may be held by several fds, each with its own
    offset and mode, so this is a fact of the fd's entry and its INODE only; it no longer asks that no other fd
    holds the inode (the old third conjunct [only_fd]).  The write itself still asks that ([wr_soleb]). *)
Definition wr_roomb (s : GSt) (fd n : Z) : bool :=
  match gfd s fd with
  | Some (FdFileW i off) =>
      (bv_unsigned off =? Z.of_nat (length (fs_ino_data (gs_fs s) i)))
      && (Z.of_nat (length (fs_ino_data (gs_fs s) i)) + n <? WFILE_MAX)
  | Some (FdFileA i off) =>
      (bv_unsigned off <=? Z.of_nat (length (fs_ino_data (gs_fs s) i)))
      && (Z.of_nat (length (fs_ino_data (gs_fs s) i)) + n <? WFILE_MAX)
  | _ => false
  end.

(**          e3: the write fd [fd] is the only fd that holds its inode, so a write of it changes no other fd's view
    (a read fd at the end of the empty inode, or another write fd at its end, would see the inode grow).  GzSt's
    write takes it in its guard ([g_sys_write]); the frame facts [wr_roomb] / [wr_ok] do not. *)
Definition wr_soleb (s : GSt) (fd : Z) : bool :=
  match gfd s fd with
  | Some (FdFileW i _) | Some (FdFileA i _) => only_fd (gs_fds s) fd i
  | _ => false
  end.

Definition is_wfd (s : GSt) (fd : Z) : bool :=
  match gfd s fd with Some (FdFileW _ _) | Some (FdFileA _ _) => true | _ => false end.

(** The gz contracts' [rd_eof] and [wr_ok].           e3 (decision 2): both read the INODE the fd holds as it is
    now ([fs_ino_data] of the current file system: [rd_eof] its current length, zero), so when several fds hold
    one inode they all see one byte list, and a truncating open, which empties the inode, leaves every read fd
    that holds it at the end of an empty inode. *)
Definition rd_eof (s : GSt) (fd : Z) : Prop :=
  forall i off, gfd s fd = Some (FdFile i off) -> fs_ino_data (gs_fs s) i = [].

Definition wr_ok (s : GSt) (fd : Z) : Prop := is_wfd s fd = true -> wr_roomb s fd 0 = true.

(** What every call keeps of the ghost (the file part of the instance's [frame]). *)
Definition ghost_keep (s s' : GSt) : Prop :=
  (forall fd, rd_eof s fd -> rd_eof s' fd) /\ (forall fd, wr_ok s fd -> wr_ok s' fd).

Lemma ghost_keep_refl : forall s, ghost_keep s s.
Proof. intros s. split; auto. Qed.

Lemma ghost_keep_trans : forall s1 s2 s3, ghost_keep s1 s2 -> ghost_keep s2 s3 -> ghost_keep s1 s3.
Proof. intros s1 s2 s3 [R1 W1] [R2 W2]. split; auto. Qed.

(** A call that leaves the ghost alone keeps it. *)
Lemma ghost_keep_same : forall s s', gs_fds s' = gs_fds s -> gs_fs s' = gs_fs s -> ghost_keep s s'.
Proof.
  intros s s' E1 E2. unfold ghost_keep, rd_eof, wr_ok, is_wfd, wr_roomb, gfd. rewrite E1, E2. split; auto.
Qed.

(** The ghost's fd facts for every fd, which [GzEnv.genv] carries: a read-only fd reads an empty file, a write
    fd is at its file's end.  They hold wherever the gz layer runs (the driver's input file, the one file read
    open nonempty, is closed before), and every call keeps them. *)
Definition gfd_ok (s : GSt) : Prop := (forall fd, rd_eof s fd) /\ (forall fd, wr_ok s fd).

Lemma gfd_ok_keep : forall s s', ghost_keep s s' -> gfd_ok s -> gfd_ok s'.
Proof. intros s s' [R W] [R0 W0]. split; intros fd; [apply R, R0 | apply W, W0]. Qed.

Lemma gfd_ok_same : forall s s', gs_fds s' = gs_fds s -> gs_fs s' = gs_fs s -> gfd_ok s -> gfd_ok s'.
Proof. intros s s' E1 E2. apply gfd_ok_keep. exact (ghost_keep_same s s' E1 E2). Qed.

(** With no file open (lps's initial table holds only the three channels), the fd facts hold. *)
Lemma gfd_ok_nofile : forall s,
  (forall w p off, fd_lookup (gs_fds s) w <> Some (FdFile p off) /\ fd_lookup (gs_fds s) w <> Some (FdFileW p off)
                   /\ fd_lookup (gs_fds s) w <> Some (FdFileA p off)) ->
  gfd_ok s.
Proof.
  intros s H. split; intros fd.
  - intros p off E. exfalso. exact (proj1 (H (Z_to_bv 64 fd) p off) E).
  - unfold wr_ok, is_wfd. pose proof (H (Z_to_bv 64 fd)) as Hf. unfold gfd.
    (* #2049: FdEntry has 13 kinds *)
    destruct (fd_lookup (gs_fds s) (Z_to_bv 64 fd)) as [[ch|p o|p o|p o|p o|dp|sk|i w|r w|ur uw|si ss st|ctx|fam]|] eqn:E;
      intros W; try discriminate W; exfalso.
    + exact (proj1 (proj2 (Hf p o)) eq_refl).
    + exact (proj2 (proj2 (Hf p o)) eq_refl).
Qed.

Lemma ghost_keep_set_p : forall p s, ghost_keep s (set_p p s).
Proof. intros p s. apply ghost_keep_same; reflexivity. Qed.

(* ------------------------------------------------------------------------- *)
(* The file actions                                                          *)
(* ------------------------------------------------------------------------- *)

(** A raw answer, only if it is [v]. *)
Definition dec_exact (v : Z) (rsp : resp) : option Z :=
  match dec_ret rsp with Some v' => if v' =? v then Some v' else None | None => None end.

(** write(fd, bs): lps's update for a write fd ([Lib.Nodes.write_res]): the inode's bytes. *)
Definition write_ghost (fd : Z) (bs : list byte) (s : GSt) : GSt :=
  let k := Z_to_bv 64 fd in
  match fd_lookup (gs_fds s) k with
  | Some (FdFileW i off) =>
      set_ghost (fd_insert (gs_fds s) k (FdFileW i (off + len_word bs)%bv))
                (fs_set_ino_data (gs_fs s) i (file_write (fs_ino_data (gs_fs s) i) off bs)) s
  | Some (FdFileA i off) =>
      set_ghost (fd_insert (gs_fds s) k (FdFileA i (append_new_pos (fs_ino_data (gs_fs s) i) bs off)))
                (fs_set_ino_data (gs_fs s) i
                   (file_write (fs_ino_data (gs_fs s) i) (len_word (fs_ino_data (gs_fs s) i)) bs)) s
  | _ => s
  end.

(** The fds lps's file nodes take ([Lib.Nodes.at_node]); open hands out 3..4096. *)
Definition fd_rangeb (fd : Z) : bool := (3 <=? fd) && (fd <? 2 ^ 32).

Definition g_sys_write (fd : Z) (bs : list Z) : M GSt Z :=
  mbind mget (fun s =>
    if fd_rangeb fd && (1 <=? zlen bs) && wr_roomb s fd (zlen bs) && wr_soleb s fd
    then mbind (msys (NWriteF fd (bytes_of bs)) (dec_exact (zlen bs)))
               (fun r => mbind (mupd (write_ghost fd (bytes_of bs))) (fun _ => mret r))
    else munr).

(** read(fd, buf, n) at the end of an empty file: 0, nothing written. *)
Definition dec_eof (buf count : Z) (rsp : resp) : option unit :=
  match dec_read buf count rsp with Some (RdData []) => Some tt | _ => None end.

Definition read_ghost (fd : Z) (s : GSt) : GSt :=
  let k := Z_to_bv 64 fd in
  match fd_lookup (gs_fds s) k with
  | Some (FdFile p off) => set_ghost (fd_insert (gs_fds s) k (FdFile p (off + len_word (@nil byte))%bv)) (gs_fs s) s
  | _ => s
  end.

(** The gz layer hands no buffer address: it is a pick, answered by a1. *)
Definition g_sys_read (fd n : Z) : M GSt (Z * list Z) :=
  mbind mget (fun s =>
    if fd_rangeb fd && (0 <? n) && (n <=? 0x7ffff000) && rd_emptyb s fd
    then mbind pick_z (fun B =>
           mbind (msys (NRead fd B n) (dec_eof B n))
                 (fun _ => mbind (mupd (read_ghost fd)) (fun _ => mret (0, []))))
    else munr).

(** lseek(fd, off, whence): lps's answer in the ghost ([Lib.Nodes.lseek_res]): the inode's size. *)
Inductive seek_ans : Type := SkTo (r : word) (e' : FdEntry) | SkErr (e : Z) | SkNone.

Definition seek_ghost (s : GSt) (fd off whence : Z) : seek_ans :=
  match gfd s fd with
  | None => SkErr EBADF
  | Some e =>
      match fe_file e with
      | Some (i, cur) =>
          match lseek_base (Z_to_bv 64 whence) cur (len_word (fs_ino_data (gs_fs s) i)) with
          | Some base =>
              match lseek_dest base (Z_to_bv 64 off) with
              | None => SkErr EINVAL
              | Some r => SkTo r (fe_at e r)
              end
          | None => SkNone
          end
      | None => SkNone
      end
  end.

Definition g_sys_lseek (fd off whence : Z) : M GSt Z :=
  mbind mget (fun s =>
    if negb (fd_rangeb fd) then munr else
    match seek_ghost s fd off whence with
    | SkNone => munr
    | SkErr e => msys (NLseek fd off whence) (dec_exact (- e))
    | SkTo r e' =>
        let s' := set_ghost (fd_insert (gs_fds s) (Z_to_bv 64 fd) e') (gs_fs s) s in
        if negb (is_wfd s fd) || wr_roomb s' fd 0
        then mbind (msys (NLseek fd off whence) (dec_exact (bv_unsigned r))) (fun v => mbind (mput s') (fun _ => mret v))
        else munr
    end).

(** open(path, fl, mode): musl adds O_LARGEFILE; the fd lps binds and the file system it leaves
    ([Lib.Nodes.nstep] at [NOpen] / [NOpenF]: [RelSpecF.orel]'s arms [RelSpec.resolved_rel] and
    [RelSpecF.create_arm_rel]). *)
Definition open_word (fl : Z) : Z := Z.ldiff fl open_ignored_flags.
Definition open_appendb (fl : Z) : bool :=
  (open_word fl =? append_create_flags) || (open_word fl =? excl_append_create_flags).
Definition open_exclb (fl : Z) : bool :=
  is_excl_create (open_word fl) || (open_word fl =? excl_append_create_flags).

(** The name's resolution for the open's word ([RelSpecF.ores_of] at the root). *)
Definition open_res (fs : Fs.Fs) (p : path) (fl : Z) : Fs.Resolved := gres (oword_md (open_word fl)) fs p.

(** What lps binds and leaves when the open succeeds, or [None] where it only refuses: a read open binds the
    folder, the file's inode or the device it finds; a create makes a file where the name is missing, and on a
    file it finds (not with O_EXCL) binds its inode, emptied unless appending; a create on a device binds it. *)
Definition open_target (fs : Fs.Fs) (p : path) (fl : Z) : option (FdEntry * Fs.Fs) :=
  if open_word fl =? 0 then
    match open_res fs p fl with
    | Fs.RFound k Fs.EDir => Some (FdDir k, fs)
    | Fs.RFound _ (Fs.EFile i) => Some (FdFile i (Z_to_bv 64 0), fs)
    | Fs.RFound _ (Fs.EDev Fs.DevNull) => Some (FdDevNull true false, fs)
    | Fs.RFound _ (Fs.EDev Fs.DevUrandom) => Some (FdUrandom true false, fs)
    | _ => None
    end
  else
    match open_res fs p fl with
    | Fs.RMissing par nm =>
        Some (if open_appendb fl then FdFileA (create_file_ino fs) (Z_to_bv 64 0)
              else FdFileW (create_file_ino fs) (Z_to_bv 64 0),
              create_file_fs fs (Fs.child_key par nm))
    | Fs.RFound _ e =>
        if open_exclb fl then None
        else match e with
             | Fs.EFile i =>
                 if open_appendb fl then Some (FdFileA i (Z_to_bv 64 0), fs)
                 else Some (FdFileW i (Z_to_bv 64 0), Fs.fs_set_ino_data fs i [])
             | Fs.EDev Fs.DevNull => Some (FdDevNull false true, fs)
             | Fs.EDev Fs.DevUrandom => Some (FdUrandom false true, fs)
             | _ => None
             end
    | _ => None
    end.

(** The entry and the file system of a successful open (the read open's [FdFile 0 0] and [fs] where none). *)
Definition open_entry (fs : Fs.Fs) (p : path) (fl : Z) : FdEntry :=
  match open_target fs p fl with Some (e, _) => e | None => FdFile 0 (Z_to_bv 64 0) end.

Definition open_fs (fs : Fs.Fs) (p : path) (fl : Z) : Fs.Fs :=
  match open_target fs p fl with Some (_, fs') => fs' | None => fs end.

(** Whether lps lets the open succeed in the ghost. *)
Definition open_okb (s : GSt) (p : path) (fl : Z) : bool :=
  match open_target (gs_fs s) p fl with Some _ => true | None => false end.

(** An errno, or (when the open can succeed) lps's lowest fd, when it is free. *)
Definition dec_open_g (fds : list (word * FdEntry)) (ok : bool) (rsp : resp) : option Z :=
  match dec_rz fd_ok rsp with
  | Some v =>
      if v <? 0 then Some v
      else if ok && (v =? bv_unsigned (alloc_fd fds))
              && match fd_lookup fds (alloc_fd fds) with None => true | Some _ => false end
           then Some v else None
  | None => None
  end.

(** The resolutions lps does not model (it declines them): [ROutside] for every word, [RParent] for a read. *)
Definition open_unmodeledb (fs : Fs.Fs) (p : path) (fl : Z) : bool :=
  match open_res fs p fl with
  | Fs.ROutside => true
  | Fs.RParent _ _ => open_word fl =? 0
  | _ => false
  end.

(** The open [GzStW] keeps to [munr] as well: a name that is not absolute, a resolution lps does not model.
             g5 (team-lead 07:31Z / 07:33Z): an open of a file some fd already holds is NOT kept to [munr] any more:
    #2049's model declines no such open (one inode, two names; [Sys/Fs/Open.v]'s only held test,
    [ino_write_held], adds -ETXTBSY beside the answer), so the ghost takes it as the model does: the fd holds the
    inode the walk reaches, and a create truncates that inode ([open_target]: [Fs.fs_set_ino_data fs i []]), so
    every fd that holds it reads the emptied bytes.  The held test stays a definition of its own ([open_inheldb]):
    the gz frame's [GzGhost.ghost_keep_open] still takes it as a premise. *)
Definition open_held (s : GSt) (p : path) (fl : Z) : bool :=
  negb (Fs.path_absolute p) || open_unmodeledb (gs_fs s) p fl.

(**          g5: the open reaches an inode some fd already holds (the old third arm of [open_held]). *)
Definition open_inheldb (s : GSt) (p : path) (fl : Z) : bool :=
  match open_target (gs_fs s) p fl with
  | Some (e, _) => match entry_ino e with Some i => ino_held (gs_fds s) i | None => false end
  | None => false
  end.

(**          e3 (decision 2, route (b)): [e] holds the inode [i] for writing (write only, append or read-write). *)
Definition wnames_e (e : FdEntry) (i : Fs.ino) : bool :=
  match e with FdFileW j _ | FdFileA j _ | FdFileRW j _ => Z.eqb i j | _ => false end.

(**          e3: the open reaches an inode some fd holds FOR WRITING.  Read fds may hold it: a read open leaves the
    inode as it is, and a truncating create empties it for every fd that holds it, so a read fd then reads an
    empty inode.  Only a write fd at the inode's old end would be left past the new end; the gz frame's
    [GzGhost.ghost_keep_open] takes [open_wheldb s p fl = false] (was: no fd holds the inode at all). *)
Definition open_wheldb (s : GSt) (p : path) (fl : Z) : bool :=
  match open_target (gs_fs s) p fl with
  | Some (e, _) => match entry_ino e with
                   | Some i => existsb (fun ke => wnames_e (snd ke) i) (gs_fds s)
                   | None => false
                   end
  | None => false
  end.

(** [open_held], a read open of a nonempty file, an append open of a file too big to write. *)
Definition open_guard (s : GSt) (p : path) (fl : Z) : bool :=
  open_held s p fl
  || ((open_word fl =? 0)
      && match open_target (gs_fs s) p fl with
         | Some (FdFile i _, _) => match fs_ino_data (gs_fs s) i with _ :: _ => true | [] => false end
         | _ => false
         end)
  || (open_appendb fl
      && match open_target (gs_fs s) p fl with
         | Some (FdFileA i _, _) => WFILE_MAX <=? Z.of_nat (length (fs_ino_data (gs_fs s) i))
         | _ => false
         end).

(** gzio's one open premise (team lead's 19:47Z ruling): the temp file's name is not both a key and an implied
    directory of the initial file system, the image no Linux can hold, which lps's (c1) valid_fs fix rules out.
    The model side takes it on the initial file system; the theorem does not.  #2049: the image's keys are
    canonical and a folder is a key of its own, so the premise reads the image's tree. *)
Definition gzio_name_ok (FS : Fs.Fs) : Prop :=
  fs_under FS (bytes_of GZIO_NAME) = true -> fs_lookup FS (bytes_of GZIO_NAME) = None.

(** NOT lps's: these are gzio-side definitions, reconstructed from MNameReal / MHarness, and read by no
    model answer (gz-st, move297: the r30q2rw forms, kept so [gzio_name_canon] and the texts that name them keep
    their statements). *)

(** The first component of a path: its bytes up to the first "/". *)
Fixpoint path_first_component (p : path) : path :=
  match p with
  | [] => []
  | b :: r => if bv_eqb b slash_byte then [] else b :: path_first_component r
  end.

(** A path with its leading no-op components ("/" and "./") skipped. *)
Fixpoint path_skip_noop_components (p : path) : path :=
  match p with
  | [] => []
  | b :: r =>
      if bv_eqb b slash_byte then path_skip_noop_components r
      else if bv_eqb b (Z_to_bv 8 46) then
        match r with
        | b' :: r' => if bv_eqb b' slash_byte then path_skip_noop_components r' else p
        | [] => p
        end
      else p
  end.

(** Some key of the tree lives under [p] AND names an entry inside it: past "p/" and its no-op components, its
    first component is neither empty nor "..". *)
Fixpoint tree_entry_under (t : Fs.Tree) (p : path) : bool :=
  match t with
  | [] => false
  | (q, _) :: r =>
      match path_strip_prefix (p ++ [slash_byte]) q with
      | Some rest =>
          let c := path_first_component (path_skip_noop_components rest) in
          (negb (path_eqb c []) && negb (path_eqb c dotdot_path)) || tree_entry_under r p
      | None => tree_entry_under r p
      end
  end.

Definition fs_entry_under (fs : Fs.Fs) (p : path) : bool := tree_entry_under (Fs.fs_tree fs) p.

(** #2049: some fd holds what the key [k] names: the inode of the file there, or the folder. *)
Definition fd_holds_key (fs : Fs.Fs) (fds : list (word * FdEntry)) (k : path) : bool :=
  match fs_lookup fs k with
  | Some (Fs.EFile i) => ino_held fds i
  | _ => false
  end || fd_names_dir fds k.

(** Some fd holds a key that lives under [p]. *)
Definition fd_names_key_under (fds : list (word * FdEntry)) (fs : Fs.Fs) (p : path) : bool :=
  existsb (fun qd => dir_prefixb p (fst qd) && fd_holds_key fs fds (fst qd)) (Fs.fs_tree fs).

(** gzio's second open premise (team lead's 20:10Z (c1+) ruling, pc-inflate's): if the temp file's name is an
    implied directory of the initial file system, a key shows an entry inside it ([fs_entry_under]).  No proof
    reads it on #2049 (the guard [unlink_guard] below keeps every rmdir to [munr]); it stays a true premise of a
    valid input ([GzM.MNameReal.name_real_gzio]). *)
Definition gzio_name_canon (FS : Fs.Fs) : Prop :=
  fs_under FS (bytes_of GZIO_NAME) = true -> fs_entry_under FS (bytes_of GZIO_NAME) = true.

Definition open_ghost (p : path) (fl v : Z) (s : GSt) : GSt :=
  set_ghost (fd_insert (gs_fds s) (Z_to_bv 64 v) (open_entry (gs_fs s) p fl)) (open_fs (gs_fs s) p fl) s.

Definition g_sys_open (path : list Z) (fl mode : Z) : M GSt Z :=
  mbind mget (fun s =>
    let p := bytes_of path in
    let fl' := Z.lor fl O_LARGEFILE in
    if open_guard s p fl' then munr
    else mbind (msys (open_node p fl') (dec_open_g (gs_fds s) (open_okb s p fl')))
           (fun v => if 0 <=? v then mbind (mupd (open_ghost p fl' v)) (fun _ => mret v) else mret v)).

(** fcntl(fd, F_SETFD, FD_CLOEXEC), the only fcntl gzio makes. *)
Definition g_sys_fcntl (fd cmd arg : Z) : M GSt Z :=
  if (cmd =? F_SETFD) && fd_rangeb fd then msys (NFcntl fd) (dec_rz zero_ok) else munr.

(** close(fd); close(-1) is the int -1 the harness closes after a failed mkstemp. *)
Definition close_ghost (k : Z) (s : GSt) : GSt := set_ghost (fd_remove (gs_fds s) (Z_to_bv 64 k)) (gs_fs s) s.

Definition g_sys_close (fd : Z) : M GSt Z :=
  let neg := fd =? -1 in
  if neg || fd_rangeb fd then
    mbind (msys (if neg then NCloseNeg else NClose fd) (dec_rz zero_ok))
          (fun v => if v =? 0 then mbind (mupd (close_ghost (if neg then 2 ^ 32 - 1 else fd))) (fun _ => mret v)
                    else mret v)
  else munr.

(** Some fd is open on a file. *)
Definition has_file_fd (fds : list (word * FdEntry)) : bool :=
  existsb (fun ke => match fe_file (snd ke) with Some _ => true | None => false end) fds.

(** unlinkat(AT_FDCWD, path, flags) ([Lib.RelSpecF.unlink_res]): on #2049 AT_REMOVEDIR is no hub node, so every
    rmdir is [munr]; an unlink of a name that is not absolute, that lps declines ([RelSpecF.ures_modeled]: outside,
    a parent end, a device), or whose file some fd holds, is [munr] too. *)
Definition unlink_guard (s : GSt) (p : path) (rmdir : bool) : bool :=
  rmdir || negb (Fs.path_absolute p)
  || match gres_parent (gs_fs s) p with
     | (Fs.ROutside, _, _) | (Fs.RParent _ _, _, _) | (Fs.RFound _ (Fs.EDev _), _, _) => true
     | (Fs.RFound _ (Fs.EFile i), _, _) => ino_held (gs_fds s) i
     | _ => false
     end.

(** The file system a 0 leaves ([RelSpecF.unlink_arm_rel]): a file's name goes ([Fs.fs_unlink_file]; no fd holds
    it past [unlink_guard]), a link's key goes; no other answer is 0. *)
Definition unlink_fs (fs : Fs.Fs) (p : path) (rmdir : bool) : Fs.Fs :=
  if rmdir then fs
  else match gres_parent fs p with
       | (Fs.RFound k (Fs.EFile i), _, _) => Fs.fs_unlink_file fs k i false
       | (Fs.RFound k (Fs.ELink _), _, _) => fs_remove fs k
       | _ => fs
       end.

Definition g_unlinkat (path : list Z) (flags : Z) : M GSt Z :=
  mbind mget (fun s =>
    let p := bytes_of path in
    let rmdir := flags =? AT_REMOVEDIR in
    if unlink_guard s p rmdir then munr
    else mbind (msys (NUnlinkat p rmdir) (dec_rz zero_ok))
           (fun v => if v =? 0
                     then mbind (mupd (fun s0 => set_ghost (gs_fds s0) (unlink_fs (gs_fs s0) p rmdir) s0)) (fun _ => mret v)
                     else mret v)).

(* ------------------------------------------------------------------------- *)
(* Stack cells                                                               *)
(* ------------------------------------------------------------------------- *)

(** A copied cell's bytes are one pick of the whole cell: the pick itself when it has the cell's shape (the copy,
    then any bytes, then the NUL; the refinement picks the machine's), else the cell with zeros past the copy, so
    that every pick gives a cell of that shape. *)
Definition is_byte (c : Z) : bool := (0 <=? c) && (c <? 256).

Definition cell_okb (v : vla) (J : list Z) : bool :=
  if list_eq_dec Z.eq_dec J (vla_bytes v (skipn (length (v_copy v)) J)) then forallb is_byte J else false.

Definition g_vla_open (i : vla_init) : M GSt (list Z) :=
  match i with
  | VCopy v =>
      mbind (mpick (Z.of_nat (length (vla_bytes v []))))
            (fun J => mret (if cell_okb v J then J else vla_bytes v []))
  | VZero v => mret (vla_bytes v [])
  | VNone sz => mbind (mpick sz) (fun J => mret (map byte_of J))
  end.

Definition g_vla_close : M GSt unit := mret tt.

(* ------------------------------------------------------------------------- *)
(* The effect records                                                        *)
(* ------------------------------------------------------------------------- *)

Section Ops.
Context {DS IS : Type}.
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Z -> Z -> M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : DS -> M GSt Z.
Variable i_init2 : M GSt (IS + Z).
Variable i_inflate : IS -> list Z -> Z -> M GSt (IS * Z * list Z * Z * option (list Z)).
Variable i_reset : IS -> IS.
Variable i_end : IS -> M GSt Z.

Definition gzops : gz_ops (M GSt) gptr DS IS :=
  @mkGzOps (M GSt) gptr DS IS (@mret GSt) (@mbind GSt) (@munr GSt)
    g_malloc g_free g_fresh g_sys_write g_sys_read g_sys_lseek g_sys_close g_sys_open g_sys_fcntl
    strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end.

(** The harness's monad laws ([GzH.HarnessTop]'s GBIND / GRET). *)
Lemma gzops_bind : forall A B (m : M GSt A) (f : A -> M GSt B), gbind gzops m f = mbind m f.
Proof. reflexivity. Qed.

Lemma gzops_ret : forall A (a : A), gret gzops a = mret a.
Proof. reflexivity. Qed.

Lemma gzops_unr : forall A, gunr gzops (A := A) = munr.
Proof. reflexivity. Qed.

End Ops.

(** The harness's record; [out] is the adapter's line on stdout (the driver's). *)
Definition hzops (out : list Z -> M GSt unit) : h_ops (M GSt) :=
  @mkHOps (M GSt) out g_unlinkat g_vla_open g_vla_close.

(* ------------------------------------------------------------------------- *)
(* Refinement lemmas for the new pieces                                      *)
(* ------------------------------------------------------------------------- *)

Section Machine.
Variable segs : list Segment.

Lemma implM_lift : forall {A} (c : M PState A) s (Q : A -> GSt -> machine_state -> Prop) ms,
  implM segs c (gs_p s) (fun a p ms' => Q a (set_p p s) ms') ms -> implM segs (lift c) s Q ms.
Proof.
  intros A c s Q ms H. unfold implM, lift in *. eapply impl_ebind; [exact H|].
  intros [a p] ms' Hq. apply impl_ret_ok. apply evt_done. exact Hq.
Qed.

(** The same, for a caller that keeps a [PState] post: the action leaves the ghost alone. *)
Lemma implM_lift_keep : forall {A} (c : M PState A) s (Q : A -> PState -> machine_state -> Prop) ms,
  implM segs c (gs_p s) Q ms ->
  implM segs (lift c) s (fun a s' ms' => Q a (gs_p s') ms' /\ gs_fds s' = gs_fds s /\ gs_fs s' = gs_fs s) ms.
Proof.
  intros A c s Q ms H. apply implM_lift. eapply implM_mono; [exact H|].
  intros a p ms' Hq. cbn. split; [exact Hq| split; reflexivity].
Qed.

(** The refinement answers an address pick with the machine's value. *)
Lemma implM_pick_z : forall {B} (k : Z -> M GSt B) s Q ms a,
  implM segs (k a) s Q ms -> implM segs (mbind pick_z k) s Q ms.
Proof.
  intros B k s Q ms a H. unfold implM, pick_z, mbind, mpick, mret in *. cbn. exists [a]. exact H.
Qed.

End Machine.

End WithCeiling.
