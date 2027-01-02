(** * MgEq.MgRefuse — the refusable file nodes and the refusal bit, for minigzip's tree (       , 2026-11-03)

    The DEFINITIONS of lps-gzio-model's GzH/GzioNodesMF (       's             copy, md5 9b7b2187, l.33-69), copied
    word for word: [fs_errs], [fd_freeb], [wcreate_creates], [fs_refusable], [refusal], [refused].  GzioNodesMF's
    proofs (nstep_mf_iff, refused_exists, unrefused_exists, ...) destruct the node type with gzio's branches and do
    not build against minigzip's Lib/Nodes, which has the three stdio nodes more (NIoctlF / NReadvF / NWritevF); they
    are S5's (SIM_CALL_COMPLETE) to port.  The three new nodes inject nothing ([fs_node_errnos] is [None] on them), so
    [fs_refusable] is [false] there by its last arm, as on every node but NOpen / NOpenF / NUnlinkat.
    mgz-w (2026-11-19, model c0dd863a): [fs_errs] and the NUnlinkat arm of [fs_refusable] re-copied from
    GzH/GzioNodesMF e1bcc50f (gz-ab move297), word for word.

             e1 (lps #2049 e8396b0b; team-lead ruling (a) of 2026-11-24, the MgEq redesign): THE REFUSAL LIST
    DEPENDS ON THE STATE.  On #2049 the open and unlink relations ([OpenShort.orel0x], [RelSpecF.orel],
    [RelSpecF.urel]) admit, beside the resolved arm's answers, the walk's refusals ([Namei.walk_errnos]: -ENOMEM
    always, -EACCES on a last component that is not the root, ...), and some arms admit only PART of the node's
    injected list ([Namei.unlink_before_slashes_errnos]; no -EMFILE on a name the walk does not find).  So no fixed
    list per node is the set of refusals the node admits, and [fs_errs n] is gone.  More: the walk's -ELOOP beside
    a followed link and its -ENAMETOOLONG beside an over-long component are no injected errnos, so they stand beside
    the arm's answer at the forced-only configuration too, and a word must pick among them as well.  New:
    - [node_errs_c fds fs cwd n]: every errno the node answers (model unchanged, no event) at a state with that fd
      table, file system and working folder; [node_ok_c]: the node also has an answer that is no errno (the lowest
      free descriptor of an open, the 0 of an unlink);
    - [fs_inj n]: the node's injected list ([GzioNodesFO.fs_node_errnos]; [] where it has none);
    - [prin_c]: the node's PRINCIPAL answer, the one a [None] letter takes (the answer that is no errno, else the
      first errno that is not injected, else the first errno);
    - [fs_errs_c] / [fs_errs_at n mo]: the node's refusals there, every errno it answers but the principal one;
    - [fs_refusable_c] / [fs_refusable n mo]: the node has a refusal there;
    - [refused n mo rsp]: the node is refusable and the answer is one of [fs_errs_at n mo].
    The [_c] forms read only the fd table, the file system and the working folder, so the reference (MgRef) computes
    them on its ghost (at the root: the gz layer is handed absolute names only).  [fd_freeb] and [wcreate_creates]
    stay, unchanged, for their readers; [fs_refusable] no longer reads them. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Exec ITree Nodes RelSpecF.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes GzioNodesFO.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Local Open Scope Z_scope.

(** The lowest descriptor is free. *)
Definition fd_freeb (mo : Model) : bool :=
  match fd_lookup (m_fds mo) (alloc_fd (m_fds mo)) with None => true | Some _ => false end.

(** [RelSpecF.wcreate_res] reaches its create arm ([create_res]) at [p] (the same cascade of words). *)
Definition wcreate_creates (fl : Z) (p : path) (fs : Fs.Fs) : bool :=
  let nofile := match fs_lookup fs p with Some _ => false | None => true end in
  if Z.eqb fl excl_append_create_flags then negb (fs_under fs p) && nofile
  else if Z.eqb fl append_create_flags then negb (fs_under fs p)
  else if is_excl_create fl then negb (fs_under fs p) && nofile
  else negb (fs_under fs p).

(* ------------------------------------------------------------------------- *)
(*          e1: the errnos a file node answers on #2049                      *)
(* ------------------------------------------------------------------------- *)

(** [e] is one of [es]. *)
Definition zinb (e : Z) (es : list Z) : bool := existsb (Z.eqb e) es.

(** [fd_freeb] on an fd table. *)
Definition fd_free_c (fds : list (word * FdEntry)) : bool :=
  match fd_lookup fds (alloc_fd fds) with None => true | Some _ => false end.

(** The errnos of a read-word open's resolved arm ([RelSpec.resolved_rel]), and whether it has a descriptor. *)
Definition rd_arm_errs (r : Fs.Resolved) : list Z :=
  match r with
  | Fs.RFound _ (Fs.ELink _) => [ELOOP]
  | Fs.RFound _ _ => openat_errnos
  | Fs.RMissing _ _ | Fs.RAbsent _ => [ENOENT]
  | Fs.RNotDir _ => [ENOTDIR]
  | Fs.RLoop => [ELOOP]
  | Fs.ROutside | Fs.RParent _ _ => []
  end.

Definition rd_arm_ok (fds : list (word * FdEntry)) (r : Fs.Resolved) : bool :=
  match r with
  | Fs.RFound _ (Fs.ELink _) => false
  | Fs.RFound _ _ => fd_free_c fds
  | _ => false
  end.

(** ... of a write-create word's arm ([RelSpecF.create_arm_rel]; [excl] is [RelSpecF.wc_excl] of the word). *)
Definition cr_arm_errs (fds : list (word * FdEntry)) (excl : bool) (r : Fs.Resolved) : list Z :=
  match r with
  | Fs.RNotDir _ => [ENOTDIR]
  | Fs.RAbsent _ => [ENOENT]
  | Fs.RLoop => [ELOOP]
  | Fs.ROutside => []
  | Fs.RParent _ _ => [EISDIR]
  | Fs.RMissing _ _ => openat_errnos
  | Fs.RFound _ e =>
      if excl then [EEXIST]
      else match e with
           | Fs.EDir => [EISDIR]
           | Fs.EFile ino => (if ino_write_held fds ino then [] else [ETXTBSY]) ++ openat_errnos
           | Fs.EDev _ => openat_errnos
           | Fs.ELink _ => [ELOOP]
           end
  end.

Definition cr_arm_ok (fds : list (word * FdEntry)) (excl : bool) (r : Fs.Resolved) : bool :=
  match r with
  | Fs.RMissing _ _ => fd_free_c fds
  | Fs.RFound _ (Fs.EFile _) | Fs.RFound _ (Fs.EDev _) => negb excl && fd_free_c fds
  | _ => false
  end.

(** The arm [RelSpecF.oarm_rel] runs for the word [fl]. *)
Definition oarm_errs (fds : list (word * FdEntry)) (fl : Z) (r : Fs.Resolved) : list Z :=
  if Z.eqb fl 0 then rd_arm_errs r else cr_arm_errs fds (wc_excl fl) r.

Definition oarm_ok (fds : list (word * FdEntry)) (fl : Z) (r : Fs.Resolved) : bool :=
  if Z.eqb fl 0 then rd_arm_ok fds r else cr_arm_ok fds (wc_excl fl) r.

(** An open of word [fl] on [p] ([RelSpecF.orel]): the walk's refusals, then the arm's. *)
Definition open_errs_c (fds : list (word * FdEntry)) (fs : Fs.Fs) (cwd : Fs.path) (fl : Z) (p : path) : list Z :=
  walk_errnos (Fs.path_last_kind p) (Fs.resolve_res (oword_md fl) fs cwd p)
  ++ oarm_errs fds fl (Fs.wr_res (Fs.resolve_res (oword_md fl) fs cwd p)).

Definition open_ok_c (fds : list (word * FdEntry)) (fs : Fs.Fs) (cwd : Fs.path) (fl : Z) (p : path) : bool :=
  oarm_ok fds fl (Fs.wr_res (Fs.resolve_res (oword_md fl) fs cwd p)).

(** The errnos of [Namei.unlinkat_file_spec]'s arm on a resolved name ([RelSpecF.unlink_arm_rel]), and whether it
    removes the name. *)
Definition ul_arm_errs (r : Fs.Resolved) (lk : Fs.LastKind) (ts : bool) : list Z :=
  match r with
  | Fs.RNotDir _ => [ENOTDIR]
  | Fs.RAbsent _ => [ENOENT]
  | Fs.RLoop => [ELOOP]
  | Fs.RParent _ _ | Fs.ROutside => []
  | Fs.RMissing _ _ =>
      match unlink_nonnorm_errno lk with
      | Some e => [e]
      | None => unlink_before_slashes_errnos ++ [ENOENT]
      end
  | Fs.RFound _ e =>
      match unlink_nonnorm_errno lk with
      | Some er => [er]
      | None =>
          match e with
          | Fs.EDir => (if ts then unlink_before_slashes_errnos else unlink_before_type_errnos) ++ [EISDIR]
          | Fs.EDev _ => []
          | Fs.EFile _ | Fs.ELink _ => if ts then unlink_before_slashes_errnos ++ [ENOTDIR] else unlinkat_errnos
          end
      end
  end.

Definition ul_arm_ok (r : Fs.Resolved) (lk : Fs.LastKind) (ts : bool) : bool :=
  match r with
  | Fs.RFound _ (Fs.EFile _) | Fs.RFound _ (Fs.ELink _) =>
      match unlink_nonnorm_errno lk with Some _ => false | None => negb ts end
  | _ => false
  end.

(** unlinkat(AT_FDCWD, p, 0) ([RelSpecF.urel]): the parent walk's refusals, then the arm's. *)
Definition unlink_errs_c (fs : Fs.Fs) (cwd : Fs.path) (p : path) : list Z :=
  walk_errnos (Fs.path_last_kind p) (Fs.resolve_res Fs.WalkParent fs cwd p)
  ++ (let '(r, lk, ts) := Fs.resolve_parent fs cwd p in ul_arm_errs r lk ts).

Definition unlink_ok_c (fs : Fs.Fs) (cwd : Fs.path) (p : path) : bool :=
  let '(r, lk, ts) := Fs.resolve_parent fs cwd p in ul_arm_ok r lk ts.

(** Every errno the node answers, and whether it has an answer that is no errno ([Lib.Nodes.nstep] at NOpen
    ([OpenShort.orel0x]), NOpenF ([RelSpecF.wcreate_res]) and NUnlinkat ([RelSpecF.unlink_res]: AT_REMOVEDIR has
    no answer on #2049); nothing on every other node). *)
Definition node_errs_c (fds : list (word * FdEntry)) (fs : Fs.Fs) (cwd : Fs.path) (n : node) : list Z :=
  match n with
  | NOpen p =>
      if (path_max <=? length p)%nat then [ENAMETOOLONG; ENOMEM]
      else match p with [] => [ENOENT; ENOMEM] | _ :: _ => open_errs_c fds fs cwd 0 p end
  | NOpenF p fl => open_errs_c fds fs cwd (Z.ldiff fl open_ignored_flags) p
  | NUnlinkat p rmdir => if rmdir then [] else unlink_errs_c fs cwd p
  | _ => []
  end.

Definition node_ok_c (fds : list (word * FdEntry)) (fs : Fs.Fs) (cwd : Fs.path) (n : node) : bool :=
  match n with
  | NOpen p =>
      if (path_max <=? length p)%nat then false
      else match p with [] => false | _ :: _ => open_ok_c fds fs cwd 0 p end
  | NOpenF p fl => open_ok_c fds fs cwd (Z.ldiff fl open_ignored_flags) p
  | NUnlinkat p rmdir => if rmdir then false else unlink_ok_c fs cwd p
  | _ => false
  end.

(** The node's injected list ([Run.injected_table], read by [GzioNodesFO.fs_node_errnos]). *)
Definition fs_inj (n : node) : list Z :=
  match fs_node_errnos n with Some es => es | None => [] end.

(** THE PRINCIPAL ANSWER of a node, the one a [None] letter takes: the answer that is no errno where there is one
    ([PrOk]); else the first errno the node answers that is not injected; else the first errno it answers; [PrNone]
    where it answers nothing.  So the principal answer is a forced-only one ([GzioNodesFO.nstep_fo]) whenever the
    node has a forced-only answer that is no injected errno. *)
Inductive prin : Type := PrOk | PrErr (e : Z) | PrNone.

Definition prin_c (fds : list (word * FdEntry)) (fs : Fs.Fs) (cwd : Fs.path) (n : node) : prin :=
  if node_ok_c fds fs cwd n then PrOk
  else match List.find (fun e => negb (zinb e (fs_inj n))) (node_errs_c fds fs cwd n) with
       | Some e => PrErr e
       | None => match node_errs_c fds fs cwd n with e :: _ => PrErr e | [] => PrNone end
       end.

(** THE REFUSALS of a node at the state: every errno it answers but the principal one (all of them where the
    principal answer is no errno).           e1: on #2049 these are not only injected errnos: the walk's -ELOOP beside
    a followed link and its -ENAMETOOLONG beside an over-long component stand beside the arm's answer at the
    forced-only configuration too, so a word letter ranges over all of them. *)
Definition fs_errs_c (fds : list (word * FdEntry)) (fs : Fs.Fs) (cwd : Fs.path) (n : node) : list Z :=
  match prin_c fds fs cwd n with
  | PrErr p => List.filter (fun e => negb (Z.eqb e p)) (node_errs_c fds fs cwd n)
  | _ => node_errs_c fds fs cwd n
  end.

(** Refusable: the node has a refusal at the state. *)
Definition fs_refusable_c (fds : list (word * FdEntry)) (fs : Fs.Fs) (cwd : Fs.path) (n : node) : bool :=
  match fs_errs_c fds fs cwd n with [] => false | _ :: _ => true end.

Definition fs_errs_at (n : node) (mo : Model) : list Z := fs_errs_c (m_fds mo) (m_fs mo) (m_cwd mo) n.

Definition fs_refusable (n : node) (mo : Model) : bool := fs_refusable_c (m_fds mo) (m_fs mo) (m_cwd mo) n.

(** gzio's file nodes. *)
Definition file_nodeb (n : node) : bool :=
  match n with NOpen _ | NOpenF _ _ | NUnlinkat _ _ => true | _ => false end.

(** A refusal: one of [es], the model and the events unchanged. *)
Definition refusal (es : list Z) (mo : Model) (rsp : resp) (mo' : Model) (evs : list event) : Prop :=
  exists e, In e es /\ rsp = efferr e /\ mo' = mo /\ evs = [].

(** The refusal bit of a step at [n] from [mo] answering [rsp]. *)
Definition refused (n : node) (mo : Model) (rsp : resp) : bool :=
  fs_refusable n mo && ret_in_errnos (fs_errs_at n mo) (eff_ret rsp).
