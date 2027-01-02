(** * MgEq.MgRef — S2: minigzip's reference call (       , 2026-11-03; TL 19:53Z item 3,        's S1 MgEqStmt
      e3007285, plan                        )

    What one LLVMFuzzerTestOneInput of minigzip_fuzzer (0003 r2) does at the equivalence row's configuration
    (allocation forced, files may be refused), as a FUNCTION of the payload, lps's fd table and file system, and a
    refusal word of S1 ([rword]: per refusable node, [None] = not refused, [Some k] = refused with the k-th
    refusal, [errno_at]).  gzio's GzRef in minigzip's form:
    - the program is MgHarnessG's copy of        's harness (checked against it by [mgg_fuzz_one_is_mg]) at
      [r2 = true], run on a deterministic state [MSt] by [mrpure]: no action issues a node or a pick;
    - files: lps's answers as GzStW computes them from the ghost ([read_resW], [write_resW], [seek_ghost],
      [writev_resW], [ioctl_resW], [open_okb], [open_guardW], [unlink_guardW]), on a [GSt] the state carries (its
      [gs_p] is never read).  At the refusable nodes (MgRefuse's [fs_refusable], here [ms_refusable] on the state's
      fds / fs) the next letter decides; an exhausted word reads [None];
    - stdio is GzStdioMg's (fopen, __fdopen, __stdio_read, fread, fwrite, fclose, perror) at [MSt]; stderr's writes
      (perror, error(), "can't gzopen") go to the call's log, one chunk per writev;
    - the allocator fails only at a size that overflows (submission 5's malloc), else hands out counter addresses;
      fresh bytes are zeros; deflate is GzW/DInstance over it, deflateParams GzDP's, strerror GzStrerrorW's;
    - inflate is GzI/IRealS's ([gi_init2_of] / [gi_inflate_of] / [gi_reset_of] / [gi_end_of]) over the same allocator,
      as minigzip's plain instance has it (GzModelsRS); fresh bytes are zeros (        20:28Z: real inflate from the
      start).  The perror strerror, vsnprintf and the gz fuel are section variables;
    - every harness function has its [_r] twin (        20:28Z: S5's lockstep pairs [mg_X] with [mg_X_r]).
    The reference is [None] where GzStW's model is [munr] (a name a fd already names, a write or read no harness call
    makes) and where the program asserts ([massert]) a model fact that fails.  NEW.

             e2 (lps #2049 e8396b0b; team-lead ruling (a) of 2026-11-24, the MgEq redesign of p9e1): the refusable
    nodes, the refusals and the PRINCIPAL answer are MgRefuse's [fs_refusable_c] / [fs_errs_c] / [prin_c] on the
    state's fd table and file system, read at the root ([ms_refusable], [ms_errno], [ms_prin]): the gz layer hands
    the open and the unlink absolute names only (GzStW's [open_guardW] / [unlink_guardW] keep every other name to
    [munr]), and an absolute name resolves alike from every working folder ([ms_refusable_eq], [ms_errno_eq],
    [ms_prin_eq], each with the node's name absolute as premise).  An open or an unlink with a [None] letter, or at a
    node that is not refusable, takes the principal answer ([r_open_prin], [r_unlink_prin]): the lowest free
    descriptor (the ghost binds [open_entry] and takes [open_fs]) or the name removed ([unlink_fs]), or the
    principal errno.  [r_open_errno] (the c0dd863a errno of an open that cannot succeed) is gone. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import ITree Nodes RelSpecF Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad Prelim Prog Stdio.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Malloc.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioDecode GzioNodes GzioHarness GzioNodesFO.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzOpenMg GzStdioMg GzStrerrorW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzW Require DInstance.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzDP Require DP_Bridge.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require IRealS.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgEq Require Import MgRefuse MgEqStmt MgHarnessG.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.
Local Open Scope mspec_scope.

(* ------------------------------------------------------------------------- *)
(* State                                                                     *)
(* ------------------------------------------------------------------------- *)

Record MSt := mkMSt {
  ms_g : GSt;                     (* lps's fd table and file system, as GzStW's ghost *)
  ms_next : Z;                    (* the next address the allocator hands out *)
  ms_w : rword;                   (* the refusal word still to read *)
  ms_log : list (Z * list Z)      (* the call's writes to stdout / stderr, in order *)
}.

Definition ms_set_g (v : GSt) (s : MSt) : MSt := mkMSt v (ms_next s) (ms_w s) (ms_log s).
Definition ms_set_next (v : Z) (s : MSt) : MSt := mkMSt (ms_g s) v (ms_w s) (ms_log s).
Definition ms_set_w (v : rword) (s : MSt) : MSt := mkMSt (ms_g s) (ms_next s) v (ms_log s).
Definition ms_set_log (v : list (Z * list Z)) (s : MSt) : MSt := mkMSt (ms_g s) (ms_next s) (ms_w s) v.

Definition ms_fds (s : MSt) : list (word * FdEntry) := gs_fds (ms_g s).
Definition ms_fs (s : MSt) : Fs.Fs := gs_fs (ms_g s).

(** The next letter of the word ([None] once it is used up). *)
Definition r_letter : M MSt (option nat) :=
  fun s => match ms_w s with
           | [] => Ret (Ok (None, s))
           | c :: w => Ret (Ok (c, ms_set_w w s))
           end.

Definition r_log (fd : Z) (bs : list Z) : M MSt unit := mupd (fun s => ms_set_log (ms_log s ++ [(fd, bs)]) s).
Definition r_ghost (f : GSt -> GSt) : M MSt unit := mupd (fun s => ms_set_g (f (ms_g s)) s).

(* ------------------------------------------------------------------------- *)
(* Refusable nodes                                                           *)
(* ------------------------------------------------------------------------- *)

Definition ms_fd_free (s : MSt) : bool :=
  match fd_lookup (ms_fds s) (alloc_fd (ms_fds s)) with None => true | Some _ => false end.

(**          e2: MgRefuse's [fs_refusable_c], [fs_errs_c] and [prin_c] on the state's fd table and file system, at the
    root. *)
Definition ms_refusable (s : MSt) (n : node) : bool := fs_refusable_c (ms_fds s) (ms_fs s) Fs.root n.

Definition ms_errno (s : MSt) (n : node) (k : nat) : Z :=
  nth (Nat.modulo k (length (fs_errs_c (ms_fds s) (ms_fs s) Fs.root n))) (fs_errs_c (ms_fds s) (ms_fs s) Fs.root n) 0.

Definition ms_prin (s : MSt) (n : node) : prin := prin_c (ms_fds s) (ms_fs s) Fs.root n.

(** The node's name is absolute (every node without a name: true). *)
Definition node_abs (n : node) : bool :=
  match n with
  | NOpen p | NOpenF p _ | NUnlinkat p _ => Fs.path_absolute p
  | _ => true
  end.

Lemma open_errs_c_abs : forall fds fs cwd fl p, Fs.path_absolute p = true ->
  open_errs_c fds fs cwd fl p = open_errs_c fds fs Fs.root fl p.
Proof. intros fds fs cwd fl p H. unfold open_errs_c. rewrite (resolve_res_abs _ _ cwd p H). reflexivity. Qed.

Lemma open_ok_c_abs : forall fds fs cwd fl p, Fs.path_absolute p = true ->
  open_ok_c fds fs cwd fl p = open_ok_c fds fs Fs.root fl p.
Proof. intros fds fs cwd fl p H. unfold open_ok_c. rewrite (resolve_res_abs _ _ cwd p H). reflexivity. Qed.

Lemma unlink_errs_c_abs : forall fs cwd p, Fs.path_absolute p = true ->
  unlink_errs_c fs cwd p = unlink_errs_c fs Fs.root p.
Proof.
  intros fs cwd p H. unfold unlink_errs_c. rewrite (resolve_res_abs _ _ cwd p H), (resolve_parent_abs _ cwd p H).
  reflexivity.
Qed.

Lemma unlink_ok_c_abs : forall fs cwd p, Fs.path_absolute p = true -> unlink_ok_c fs cwd p = unlink_ok_c fs Fs.root p.
Proof. intros fs cwd p H. unfold unlink_ok_c. rewrite (resolve_parent_abs _ cwd p H). reflexivity. Qed.

Lemma node_errs_c_abs : forall fds fs cwd n, node_abs n = true ->
  node_errs_c fds fs cwd n = node_errs_c fds fs Fs.root n.
Proof.
  intros fds fs cwd n H. destruct n; cbn [node_abs] in H; cbn [node_errs_c]; try reflexivity.
  - rewrite (open_errs_c_abs fds fs cwd 0 path H). reflexivity.
  - rewrite (open_errs_c_abs fds fs cwd (Z.ldiff fl open_ignored_flags) path H). reflexivity.
  - rewrite (unlink_errs_c_abs fs cwd path H). reflexivity.
Qed.

Lemma node_ok_c_abs : forall fds fs cwd n, node_abs n = true -> node_ok_c fds fs cwd n = node_ok_c fds fs Fs.root n.
Proof.
  intros fds fs cwd n H. destruct n; cbn [node_abs] in H; cbn [node_ok_c]; try reflexivity.
  - rewrite (open_ok_c_abs fds fs cwd 0 path H). reflexivity.
  - rewrite (open_ok_c_abs fds fs cwd (Z.ldiff fl open_ignored_flags) path H). reflexivity.
  - rewrite (unlink_ok_c_abs fs cwd path H). reflexivity.
Qed.

Lemma prin_c_abs : forall fds fs cwd n, node_abs n = true -> prin_c fds fs cwd n = prin_c fds fs Fs.root n.
Proof.
  intros fds fs cwd n H. unfold prin_c. rewrite (node_ok_c_abs fds fs cwd n H), (node_errs_c_abs fds fs cwd n H).
  reflexivity.
Qed.

Lemma fs_errs_c_abs : forall fds fs cwd n, node_abs n = true -> fs_errs_c fds fs cwd n = fs_errs_c fds fs Fs.root n.
Proof.
  intros fds fs cwd n H. unfold fs_errs_c. rewrite (prin_c_abs fds fs cwd n H), (node_errs_c_abs fds fs cwd n H).
  reflexivity.
Qed.

(** At an absolute name the reference's refusable test, its refusals' errnos and its principal answer are the
    model's (         e2: the premise [node_abs n = true] is new). *)
Lemma ms_refusable_eq : forall (s : MSt) (mo : Model) (n : node),
  m_fds mo = ms_fds s -> m_fs mo = ms_fs s -> node_abs n = true -> fs_refusable n mo = ms_refusable s n.
Proof.
  intros s mo n E1 E2 H. unfold fs_refusable, ms_refusable, fs_refusable_c. rewrite E1, E2.
  rewrite (fs_errs_c_abs (ms_fds s) (ms_fs s) (m_cwd mo) n H). reflexivity.
Qed.

Lemma ms_errno_eq : forall (s : MSt) (mo : Model) (n : node) (k : nat),
  m_fds mo = ms_fds s -> m_fs mo = ms_fs s -> node_abs n = true -> errno_at n mo k = ms_errno s n k.
Proof.
  intros s mo n k E1 E2 H. unfold errno_at, ms_errno, fs_errs_at. rewrite E1, E2.
  rewrite (fs_errs_c_abs (ms_fds s) (ms_fs s) (m_cwd mo) n H). reflexivity.
Qed.

Lemma ms_prin_eq : forall (s : MSt) (mo : Model) (n : node),
  m_fds mo = ms_fds s -> m_fs mo = ms_fs s -> node_abs n = true ->
  prin_c (m_fds mo) (m_fs mo) (m_cwd mo) n = ms_prin s n.
Proof.
  intros s mo n E1 E2 H. unfold ms_prin. rewrite E1, E2. exact (prin_c_abs (ms_fds s) (ms_fs s) (m_cwd mo) n H).
Qed.

(* ------------------------------------------------------------------------- *)
(* The allocator                                                             *)
(* ------------------------------------------------------------------------- *)

Definition r_malloc (n : Z) : M MSt (option Z) :=
  fun s => if Malloc.size_overflows n then Ret (Ok (None, s))
           else Ret (Ok (Some (ms_next s), ms_set_next (ms_next s + Z.max n 0 + 16) s)).
Definition r_free (_ : option Z) : M MSt unit := mret tt.
Definition r_fresh (_ : Z) (n : Z) : M MSt (list Z) := mret (repeat 0 (Z.to_nat n)).

(* ------------------------------------------------------------------------- *)
(* The syscalls (GzStW's answers)                                            *)
(* ------------------------------------------------------------------------- *)

Definition r_sys_write (fd : Z) (bs : list Z) : M MSt Z :=
  mbind mget (fun s =>
    if fd_rangeb fd && (1 <=? zlen bs)
    then match write_resW (ms_g s) fd (bytes_of bs) with
         | Some (r, g') => mbind (mput (ms_set_g g' s)) (fun _ => mret r)
         | None => munr
         end
    else munr).

Definition r_sys_read (fd n : Z) : M MSt (Z * list Z) :=
  mbind mget (fun s =>
    if fd_rangeb fd && (0 <? n) && (n <=? 0x7ffff000)
    then match read_resW (ms_g s) fd n with
         | Some (r, bs, g') => mbind (mput (ms_set_g g' s)) (fun _ => mret (r, map bv_unsigned bs))
         | None => munr
         end
    else munr).

Definition r_sys_lseek (fd off whence : Z) : M MSt Z :=
  mbind mget (fun s =>
    if negb (fd_rangeb fd) then munr else
    match seek_ghost (ms_g s) fd off whence with
    | SkNone => munr
    | SkErr e => mret (- e)
    | SkTo r e' =>
        mbind (r_ghost (fun g => set_ghost (fd_insert (gs_fds g) (Z_to_bv 64 fd) e') (gs_fs g) g))
              (fun _ => mret (bv_unsigned r))
    end).

(** close(fd); close(-1) is the kernel's fd 2^32 - 1. *)
Definition r_sys_close (fd : Z) : M MSt Z :=
  let neg := fd =? -1 in
  if neg || fd_rangeb fd then
    mbind mget (fun s =>
      let k := if neg then 2 ^ 32 - 1 else fd in
      match fd_lookup (ms_fds s) (Z_to_bv 64 k) with
      | None => mret (- EBADF)
      | Some _ => mbind (r_ghost (close_ghost k)) (fun _ => mret 0)
      end)
  else munr.

Definition r_sys_fcntl (fd cmd _ : Z) : M MSt Z :=
  if (cmd =? F_SETFD) && fd_rangeb fd
  then mbind mget (fun s => mret (match gfd (ms_g s) fd with None => - EBADF | Some _ => 0 end))
  else munr.

(**          e2: the principal answer of an open at the state: the lowest free descriptor (the ghost binds
    [open_entry] and takes [open_fs], GzSt's [open_ghost]), or the principal errno. *)
Definition r_open_prin (s : MSt) (p : path) (fl : Z) (n : node) : M MSt Z :=
  match ms_prin s n with
  | PrOk => let v := bv_unsigned (alloc_fd (ms_fds s)) in mbind (r_ghost (open_ghost p fl v)) (fun _ => mret v)
  | PrErr e => mret (- e)
  | PrNone => munr
  end.

(** open(path, fl, mode) of the name as given (the callers seal it).  At a refusable node the next letter decides. *)
Definition r_sys_open (path : list Z) (fl mode : Z) : M MSt Z :=
  mbind mget (fun s =>
    let p := bytes_of path in
    let fl' := Z.lor fl O_LARGEFILE in
    let n := open_node p fl' in
    if open_guardW (ms_g s) p fl' then munr
    else if ms_refusable s n
    then mbind r_letter (fun c => match c with Some k => mret (- ms_errno s n k) | None => r_open_prin s p fl' n end)
    else r_open_prin s p fl' n).

(**          e2: the principal answer of an unlink at the state: the name removed ([unlink_fs]), or the principal
    errno. *)
Definition r_unlink_prin (s : MSt) (p : path) (rmdir : bool) (n : node) : M MSt Z :=
  match ms_prin s n with
  | PrOk => mbind (r_ghost (fun g => set_ghost (gs_fds g) (unlink_fs (gs_fs g) p rmdir) g)) (fun _ => mret 0)
  | PrErr e => mret (- e)
  | PrNone => munr
  end.

(** unlinkat(AT_FDCWD, path, flags) of the name as given.  At a refusable node the next letter decides. *)
Definition r_unlinkat (path : list Z) (flags : Z) : M MSt Z :=
  mbind mget (fun s =>
    let p := bytes_of path in
    let rmdir := flags =? AT_REMOVEDIR in
    let n := NUnlinkat p rmdir in
    if unlink_guardW (ms_g s) p rmdir then munr
    else if ms_refusable s n
    then mbind r_letter (fun c => match c with Some k => mret (- ms_errno s n k) | None => r_unlink_prin s p rmdir n end)
    else r_unlink_prin s p rmdir n).

(** The three stdio nodes: never refusable. *)
Definition r_ioctlF (fd : Z) : M MSt Z :=
  mbind mget (fun s => if fd_rangeb fd then mret (ioctl_resW (ms_g s) fd) else munr).

Definition r_readv2 (fd n0 n1 : Z) : M MSt (Z * list Z) :=
  mbind mget (fun s =>
    if fd_rangeb fd && (0 <? n0) && (0 <? n1) && (n0 + n1 <=? 0x7ffff000)
    then match read_resW (ms_g s) fd (n0 + n1) with
         | Some (r, bs, g') => mbind (mput (ms_set_g g' s)) (fun _ => mret (r, map bv_unsigned bs))
         | None => munr
         end
    else munr).

Definition r_writevF (fd : Z) (bufs : list (list Z)) : M MSt Z :=
  mbind mget (fun s =>
    if fd_rangeb fd && (1 <=? zlen (concat bufs)) && (zlen (concat bufs) <=? 0x7ffff000)
       && Nat.leb 1 (length bufs) && Nat.leb (length bufs) 1024
    then match writev_resW (ms_g s) fd (bytes_of (concat bufs)) with
         | Some (r, g') => mbind (mput (ms_set_g g' s)) (fun _ => mret r)
         | None => munr
         end
    else munr).

(* ------------------------------------------------------------------------- *)
(* stdio (GzStdioMg's, at MSt)                                               *)
(* ------------------------------------------------------------------------- *)

Record rfile := mkRFile { rf_fd : Z; rf_wr : bool; rf_buf : list Z; rf_eof : bool }.

Definition rf_with_buf (b : list Z) (f : rfile) : rfile := mkRFile (rf_fd f) (rf_wr f) b (rf_eof f).
Definition rf_with_eof (f : rfile) : rfile := mkRFile (rf_fd f) (rf_wr f) (rf_buf f) true.

Definition r_wvF (fd : Z) (b s : list Z) : M MSt unit :=
  r <- r_writevF fd (iov_start b s) ;;
  if r =? zlen b + zlen s then mret tt else munr.

Definition r_fdopen (fd : Z) (wr : bool) : M MSt (option Z) :=
  o <- r_malloc FILE_BLOCK ;;
  match o with
  | None => mret None
  | Some p =>
      (if wr then r <- r_ioctlF fd ;; (if r =? 0 then munr else mret tt) else mret tt) ;;;
      mret (Some p)
  end.

(** fopen; the FILE block's malloc never fails here (FILE_BLOCK does not overflow), so its errno pick is [munr]. *)
Definition r_fopen (path : list Z) (wr : bool) : M MSt (rfile + Z) :=
  fd <- r_sys_open path (if wr then FOPEN_W else FOPEN_R) FOPEN_MODE ;;
  if fd <? 0 then mret (inr (- fd)) else
  o <- r_fdopen fd wr ;;
  match o with
  | None => munr
  | Some _ => mret (inl (mkRFile fd wr [] false))
  end.

Definition r_stdio_read (f : rfile) (len : Z) : M MSt (list Z * rfile) :=
  '(r, bs) <- (if len =? 1 then r_sys_read (rf_fd f) FBUFSIZ else r_readv2 (rf_fd f) (len - 1) FBUFSIZ) ;;
  if r <? 0 then munr
  else if r =? 0 then mret ([], rf_with_eof f)
  else if r <=? len - 1 then mret (bs, f)
  else mret (firstn (Z.to_nat len) bs, rf_with_buf (skipn (Z.to_nat len) bs) f).

Fixpoint r_fread_loop (fuel : nat) (f : rfile) (len : Z) : M MSt (list Z * rfile) :=
  match fuel with
  | O => munr
  | S fuel' =>
      if len <=? 0 then mret ([], f)
      else if rf_eof f then mret ([], f)
      else '(bs, f') <- r_stdio_read f len ;;
           if zlen bs =? 0 then mret ([], f')
           else '(rest, f'') <- r_fread_loop fuel' f' (len - zlen bs) ;; mret (bs ++ rest, f'')
  end.

Definition r_fread (f : rfile) (n : Z) : M MSt (list Z * rfile) :=
  let k := Z.min (zlen (rf_buf f)) n in
  '(rest, f') <- r_fread_loop (S (Z.to_nat (n - k))) (rf_with_buf (skipn (Z.to_nat k) (rf_buf f)) f) (n - k) ;;
  mret (firstn (Z.to_nat k) (rf_buf f) ++ rest, f').

Definition r_fwrite (f : rfile) (s : list Z) : M MSt (Z * rfile) :=
  if FBUFSIZ - zlen (rf_buf f) <? zlen s then
    r_wvF (rf_fd f) (rf_buf f) s ;;; mret (zlen s, rf_with_buf [] f)
  else mret (zlen s, rf_with_buf (rf_buf f ++ s) f).

Definition r_fclose (f : rfile) : M MSt Z :=
  (if zlen (rf_buf f) =? 0 then mret tt
   else if rf_wr f then r_wvF (rf_fd f) (rf_buf f) []
   else munr) ;;;
  r <- r_sys_close (rf_fd f) ;;
  _ <- r_free None ;;
  mret (if r =? 0 then 0 else -1).

(** stderr is unbuffered: each fwrite / fputc is one writev, one chunk of the log. *)
Definition r_efwrite (s : list Z) : M MSt unit := if 0 <? zlength s then r_log 2 s else mret tt.

Definition r_perror (strerror : Z -> list Z) (msg : list Z) (e : Z) : M MSt unit :=
  (if zlen msg =? 0 then mret tt
   else r_efwrite msg ;;; r_efwrite [58] ;;; r_efwrite [32]) ;;;
  r_efwrite (strerror e) ;;; r_efwrite [10].

(** fprintf(stderr, ..): Spec/Stdio's [stderr_pieces] buffering, then the last writev. *)
Fixpoint r_epieces (buf : list Z) (ps : list (list Z)) : M MSt (list Z) :=
  match ps with
  | [] => mret buf
  | p :: ps' =>
      if INTERNAL_BUFSIZ - zlength buf <? zlength p
      then (r_efwrite (buf ++ p) ;;; r_epieces [] ps')
      else r_epieces (buf ++ p) ps'
  end.

Definition r_eprintf (pieces : list (list Z)) : M MSt unit :=
  buf <- r_epieces [] pieces ;; r_efwrite buf.

(**    's sealed wrappers. *)
Definition r_fopen_at (path : list Z) (wr : bool) : M MSt (rfile + Z) := r_fopen (sealZ path) wr.
Definition r_unlink (path : list Z) : M MSt Z := r_unlinkat (sealZ path) 0.

(* ------------------------------------------------------------------------- *)
(* The gz record and the call                                                *)
(* ------------------------------------------------------------------------- *)

Definition MRDS : Type := DInstance.dstate Z.
Definition MRIS : Type := IRealS.istate Z.

(** A run that issues no node and no pick: its result and final state; [None] for [munr]. *)
Definition mrpure {A} (m : M MSt A) (s : MSt) : option (A * MSt) :=
  match m s with Ret (Ok p) => Some p | _ => None end.

(** The state a call starts from. *)
Definition mg_ref_init (fds : list (word * FdEntry)) (fs : Fs.Fs) (w : rword) : MSt :=
  mkMSt (mkGSt (ps_init []) fds fs) 65536 w [].

Section Ref.
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.

(** GzOpenMg's [gzopsMg] at MSt: the gz layer opens the sealed name (   's __wrap_open). *)
Definition mrefops : gz_ops (M MSt) Z MRDS MRIS :=
  @mkGzOps (M MSt) Z MRDS MRIS (@mret MSt) (@mbind MSt) (@munr MSt)
    r_malloc r_free r_fresh r_sys_write r_sys_read r_sys_lseek r_sys_close
    (fun path fl md => r_sys_open (sealZ path) fl md) r_sys_fcntl
    gm_strerrorW vsnprintf
    (DInstance.gd_init2_of r_malloc r_free r_fresh) DInstance.gd_deflate_of DInstance.gd_reset_of
    DP_Bridge.gd_params_of (DInstance.gd_end_of r_free)
    (IRealS.gi_init2_of r_malloc r_fresh) (IRealS.gi_inflate_of r_malloc r_fresh) IRealS.gi_reset_of
    (IRealS.gi_end_of r_free).

Local Notation G := (gzst Z MRDS MRIS).

(** The harness at the reference (0003 r2): MgHarness's functions, one [_r] twin each. *)
Definition mg_error_r (msg : option (list Z)) : M MSt unit := mgg_error r_eprintf msg.
Definition mg_unlink_r (path : list Z) : M MSt Z := r_unlink path.
Definition mg_fopen_at_r (path : list Z) (wr : bool) : M MSt (rfile + Z) := r_fopen_at path wr.
Definition wr_handle_ok_r (f : option G) : bool := mgg_wr_handle_ok f.
Definition mg_compress_loop_r (fuel : nat) (fin : rfile) (out : option G) : M MSt (rfile * option G) :=
  mgg_compress_loop mrefops gfuel r_fread r_eprintf fuel fin out.
Definition mg_gz_compress_r (fuel : nat) (fin : rfile) (out : option G) : M MSt unit :=
  mgg_gz_compress mrefops gfuel r_fread r_fclose r_eprintf fuel fin out.
Definition mg_uncompress_loop_r (fuel : nat) (fin : option G) (out : rfile) : M MSt (option G * rfile) :=
  mgg_uncompress_loop mrefops gfuel r_fwrite r_eprintf fuel fin out.
Definition mg_gzu_end_r (fin : option G) : M MSt unit := mgg_gzu_end mrefops gfuel r_eprintf fin.
Definition mg_gzu_tail_r (fin : option G) (out : rfile) : M MSt unit :=
  mgg_gzu_tail mrefops gfuel r_fclose r_eprintf fin out.
Definition mg_gz_uncompress_r (fuel : nat) (fin : option G) (out : rfile) : M MSt unit :=
  mgg_gz_uncompress mrefops gfuel r_fwrite r_fclose r_eprintf fuel fin out.
Definition mg_file_compress_r (fuel : nat) (mode : list Z) : M MSt Z :=
  mgg_file_compress mrefops gfuel r_fopen_at r_fread r_fclose (r_perror strerror) r_unlink r_eprintf fuel mode.
Definition mg_file_uncompress_r (fuel : nat) : M MSt Z :=
  mgg_file_uncompress mrefops gfuel true r_fopen_at r_fwrite r_fclose (r_perror strerror) r_unlink r_eprintf fuel.
Definition mg_check_loop_r (fuel : nat) (d : list Z) (f : rfile) (off : Z) : M MSt rfile :=
  mgg_check_loop r_fread fuel d f off.
Definition mg_fuzz_one_r (d : list Z) : M MSt Z :=
  mgg_fuzz_one mrefops gfuel true r_fopen_at r_fread r_fwrite r_fclose (r_perror strerror) r_unlink r_eprintf d.

(** S1's [ref_call]: payload, fd table, file system, word -> the result, the call's writes, the fd table, the file
    system and the rest of the word. *)
Definition mg_ref_call (d : list Z) (fds : list (word * FdEntry)) (fs : Fs.Fs) (w : rword)
    : option (Z * list (Z * list Z) * list (word * FdEntry) * Fs.Fs * rword) :=
  match mrpure (mg_fuzz_one_r d) (mg_ref_init fds fs w) with
  | Some (r, s') => Some (r, ms_log s', ms_fds s', ms_fs s', ms_w s')
  | None => None
  end.

End Ref.
