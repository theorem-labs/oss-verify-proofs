(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import PropExec MState Exec ITree Nodes Decode RelSpecF Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Spec Require Import Monad Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzH Require Import GzioDecode GzioNodes GzioHarness.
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

(** The source's actions on [PState], run on [gs_p]. *)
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
(* The ghost's file predicates                                               *)
(* ------------------------------------------------------------------------- *)

Definition gfd (s : GSt) (fd : Z) : option FdEntry := fd_lookup (gs_fds s) (Z_to_bv 64 fd).

(** [fd] reads an empty file. *)
Definition rd_emptyb (s : GSt) (fd : Z) : bool :=
  match gfd s fd with
  | Some (FdFile p _) => match fs_lookup (gs_fs s) p with Some [] => true | _ => false end
  | _ => false
  end.

(** No fd but [fd] names [p]. *)
Definition only_fd (fds : list (word * FdEntry)) (fd : Z) (p : path) : bool :=
  negb (fd_names_path (fd_remove fds (Z_to_bv 64 fd)) p).

(** The ghost files stay below this size (the harness writes a few KiB to its one file). *)
Definition WFILE_MAX : Z := 2 ^ 62.

(** [fd] is a write fd at its file's end (an append fd writes at the end wherever it is, so at or before it),
    its file has room for [n] more bytes below [WFILE_MAX], and no other fd names the file: a write of [n]
    bytes writes them all and changes no other fd's view. *)
Definition wr_roomb (s : GSt) (fd n : Z) : bool :=
  match gfd s fd with
  | Some (FdFileW p off) =>
      match fs_lookup (gs_fs s) p with
      | Some data => (bv_unsigned off =? Z.of_nat (length data)) && (Z.of_nat (length data) + n <? WFILE_MAX)
                     && only_fd (gs_fds s) fd p
      | None => false
      end
  | Some (FdFileA p off) =>
      match fs_lookup (gs_fs s) p with
      | Some data => (bv_unsigned off <=? Z.of_nat (length data)) && (Z.of_nat (length data) + n <? WFILE_MAX)
                     && only_fd (gs_fds s) fd p
      | None => false
      end
  | _ => false
  end.

Definition is_wfd (s : GSt) (fd : Z) : bool :=
  match gfd s fd with Some (FdFileW _ _) | Some (FdFileA _ _) => true | _ => false end.

(** The gz contracts' [rd_eof] and [wr_ok]. *)
Definition rd_eof (s : GSt) (fd : Z) : Prop :=
  forall p off, gfd s fd = Some (FdFile p off) -> fs_lookup (gs_fs s) p = Some [].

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

(** The ghost's fd facts for every fd, which [genv] (projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzInst/GzEnv.v) carries: a read-only fd reads an empty file, a write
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
    (* FdEntry has 14 kinds *)
    destruct (fd_lookup (gs_fds s) (Z_to_bv 64 fd)) as [[ch|p o|p o|p o|p o| |sk|i w|r w| |si ss st|ctx|fam|ai af]|] eqn:E;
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

(** write(fd, bs): lps's update for a write fd ([Lib.Nodes.write_res]). *)
Definition write_ghost (fd : Z) (bs : list byte) (s : GSt) : GSt :=
  let k := Z_to_bv 64 fd in
  match fd_lookup (gs_fds s) k with
  | Some (FdFileW p off) =>
      match fs_lookup (gs_fs s) p with
      | Some data => set_ghost (fd_insert (gs_fds s) k (FdFileW p (off + len_word bs)%bv))
                               (fs_set (gs_fs s) p (file_write data off bs)) s
      | None => s
      end
  | Some (FdFileA p off) =>
      match fs_lookup (gs_fs s) p with
      | Some data => set_ghost (fd_insert (gs_fds s) k (FdFileA p (append_new_pos data bs off)))
                               (fs_set (gs_fs s) p (file_write data (len_word data) bs)) s
      | None => s
      end
  | _ => s
  end.

(** The fds lps's file nodes take ([Lib.Nodes.at_node]); open hands out 3..4096. *)
Definition fd_rangeb (fd : Z) : bool := (3 <=? fd) && (fd <? 2 ^ 32).

Definition g_sys_write (fd : Z) (bs : list Z) : M GSt Z :=
  mbind mget (fun s =>
    if fd_rangeb fd && (1 <=? zlen bs) && wr_roomb s fd (zlen bs)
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

(** lseek(fd, off, whence): lps's answer in the ghost ([Lib.Nodes.lseek_res]). *)
Inductive seek_ans : Type := SkTo (r : word) (e' : FdEntry) | SkErr (e : Z) | SkNone.

Definition seek_ghost (s : GSt) (fd off whence : Z) : seek_ans :=
  match gfd s fd with
  | None => SkErr EBADF
  | Some e =>
      match fe_file e with
      | Some (p, cur) =>
          match fs_lookup (gs_fs s) p with
          | Some data =>
              match lseek_base (Z_to_bv 64 whence) cur (len_word data) with
              | Some base =>
                  match lseek_dest base (Z_to_bv 64 off) with
                  | None => SkErr EINVAL
                  | Some r => SkTo r (fe_at e r)
                  end
              | None => SkNone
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
    ([Lib.Nodes.open_result], [Lib.RelSpecF.wcreate_res]). *)
Definition open_word (fl : Z) : Z := Z.ldiff fl open_ignored_flags.
Definition open_appendb (fl : Z) : bool :=
  (open_word fl =? append_create_flags) || (open_word fl =? excl_append_create_flags).

Definition open_entry (p : path) (fl : Z) : FdEntry :=
  if open_word fl =? 0 then FdFile p (Z_to_bv 64 0)
  else if open_appendb fl then FdFileA p (Z_to_bv 64 0) else FdFileW p (Z_to_bv 64 0).

Definition open_fs (fs : Fs.Fs) (p : path) (fl : Z) : Fs.Fs :=
  if open_word fl =? 0 then fs else if open_appendb fl then append_open_fs fs p else fs_set fs p [].

(** Whether lps lets the open succeed in the ghost ([Lib.Nodes.nstep] at [NOpen], [Lib.RelSpecF.wcreate_res]): a
    read open needs the file, a create a name that is no directory, and with O_EXCL a new one. *)
Definition open_okb (s : GSt) (p : path) (fl : Z) : bool :=
  if open_word fl =? 0 then match fs_lookup (gs_fs s) p with Some _ => true | None => false end
  else negb (fs_under (gs_fs s) p)
       && (if is_excl_create (open_word fl) || (open_word fl =? excl_append_create_flags)
           then match fs_lookup (gs_fs s) p with Some _ => false | None => true end
           else true).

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

(** A name a fd already names, a read open of a nonempty file, an append open of a file too big to write. *)
Definition open_guard (s : GSt) (p : path) (fl : Z) : bool :=
  fd_names_path (gs_fds s) p
  || ((open_word fl =? 0) && match fs_lookup (gs_fs s) p with Some (_ :: _) => true | _ => false end)
  || (open_appendb fl
      && match fs_lookup (gs_fs s) p with Some d => WFILE_MAX <=? Z.of_nat (length d) | None => false end).

Definition gzio_name_ok (FS : Fs.Fs) : Prop :=
  fs_under FS (bytes_of GZIO_NAME) = true -> fs_lookup FS (bytes_of GZIO_NAME) = None.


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

(** Some key of [fs] lives under [p] AND names an entry inside it: past "p/" and its no-op components, its first
    component is neither empty nor "..". *)
Fixpoint fs_entry_under (fs : Fs.Fs) (p : path) : bool :=
  match fs with
  | [] => false
  | (q, _) :: r =>
      match path_strip_prefix (p ++ [slash_byte]) q with
      | Some rest =>
          let c := path_first_component (path_skip_noop_components rest) in
          (negb (path_eqb c []) && negb (path_eqb c dotdot_path)) || fs_entry_under r p
      | None => fs_entry_under r p
      end
  end.

(** Some fd names a key that lives under [p]. *)
Definition fd_names_key_under (fds : list (word * FdEntry)) (fs : Fs.Fs) (p : path) : bool :=
  existsb (fun qd => dir_prefixb p (fst qd) && fd_names_path fds (fst qd)) fs.

Definition gzio_name_canon (FS : Fs.Fs) : Prop :=
  fs_under FS (bytes_of GZIO_NAME) = true -> fs_entry_under FS (bytes_of GZIO_NAME) = true.

Definition open_ghost (p : path) (fl v : Z) (s : GSt) : GSt :=
  set_ghost (fd_insert (gs_fds s) (Z_to_bv 64 v) (open_entry p fl)) (open_fs (gs_fs s) p fl) s.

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

(** unlinkat(AT_FDCWD, path, flags), flags 0 or AT_REMOVEDIR ([Lib.RelSpecF.unlink_res]): model declines
    an unlinkat of an implied directory for every flags value, so the name has no key under it; an
    unlink needs no fd on the name (lps declines otherwise); an rmdir is taken only while no fd is open on a file at
    all (the harness removes its file after closing every fd). *)
Definition unlink_guard (s : GSt) (p : path) (rmdir : bool) : bool :=
  fs_under (gs_fs s) p || (if rmdir then has_file_fd (gs_fds s) else fd_names_path (gs_fds s) p).

(** The file system a 0 leaves: an unlink removes the key; on an rmdir of a name no key lives under never
    answers 0 (-ENOTDIR or -ENOENT), so it changes nothing. *)
Definition unlink_fs (fs : Fs.Fs) (p : path) (rmdir : bool) : Fs.Fs :=
  if rmdir then fs else fs_remove fs p.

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

(** The harness's monad laws ([projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzH/HarnessTop.v]'s GBIND / GRET). *)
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
