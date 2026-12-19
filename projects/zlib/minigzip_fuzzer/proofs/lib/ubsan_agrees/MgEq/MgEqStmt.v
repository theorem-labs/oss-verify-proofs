(** * MgEq.MgEqStmt — minigzip's E0 statements (       , 2026-11-03; TL 19:53Z item 3, plan note mgz-eq-plan-1950 S1)

    Statements before proofs, in gzio's E0 shape (PlainE0/GzEq/GzEqStmt).  The plain-vs-sanitized equivalence rows of
    minigzip_fuzzer are stated at the forced-only entry's [SpuriousCfgM] = [mkSpuriousCfg false true true true true
    true] (allocation forced-only, files may be refused), which is [FOCore.alloc_forced_cfg] by definition.  They go
    through one canonical trace set, [canonM]:
    - [CANON_ROW segs pc ph lim]: the image's traces at that configuration are exactly canonM's, and it reaches no
      error.  The plain image and each sanitized image prove it; [eq_row_of_canon] then gives the graded row's shape
      ([strong_universal_error_free_T_scfg_budgets]) from two of them and the name premise of every valid input.
    - [SIM_CALL_SOUND] / [SIM_CALL_COMPLETE]: one call of the plain model ([MgHarness.mg_fuzz_one]), along any path
      whose answers at lps's refusable file nodes follow the refusal word ([wpathE]), with ANY picks, ends where the
      reference ([ref_call]) ends: result, stderr / stdout chunks, fd table, file system and the rest of the word; and
      every word has such a path.
    - [CANON_TOTAL]: the canonical trace function is defined on every argv, name-premised file system and word.
    What is new against gzio's E0:
    - THE WORD CARRIES AN ERRNO.  minigzip's perror prints strerror(errno) of a refused fopen, so the canonical set
      must range over the refusal's errno, not only over "refused or not".  A word letter is [None] (not refused) or
      [Some k] (refused with the k-th, mod its length, of the node's refusals at the state, MgRefuse's
      [fs_errs_at n mo];          e1, lps #2049: was GzioNodesMF's fixed [fs_errs n]); taking
      it mod the length makes every word realizable.  The refusable nodes and the refusal bit are lps-gzio-model's
      ([GzioNodesMF.fs_refusable] / [refused], whose definitions MgEq/MgRefuse copies; its proofs do not build at
      minigzip's three extra nodes).
    - The driver's own open of argv[1] is a refusable node like any other, so it is the word's first letter on that
      path (gzio carried it as a separate [ok] bit).
    - A call writes to stderr (perror, error(), "can't gzopen"), so the call's trace is the reference's chunks, not [].
    - A relative argv[1] resolves from the input's working folder, so [ctrace_of] and [canonM] take it
      ([CANON_ROW] reads [in_cwd]); the exit event carries [fs_observe] of the last file system ([cm_events]).
    The reference ([ref_call], S2 MgRef), the canonical trace function ([ctrace_of], S3 MgCanon), the plain gz record,
    strerror, the fuel, the heap invariant and minigzip's name premise are section variables: S2 / S3 / S9 fix them.
    DEFL_JUNK is gzio's GzEqStmt's (S6 reuses it), so it is not restated here.

    This file holds definitions and the two-line [canon_row_equiv] / [eq_row_of_canon]; nothing is assumed.
    WHICH HARNESS: the statements are the same for the 0003 build and for the fixed one (option (a), a gzclose(in) on
    file_uncompress's refused fopen).  On the 0003 build SIM_CALL_SOUND's [call_pre] cannot be kept (a refused fopen
    leaves a descriptor open) and the plain image's CANON_ROW is false (mgz-eq-plan-1950 item 1). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Exec ITree Nodes Decode RelSpecF Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad Prelim Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes GzioNodesFO.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgEq Require Import MgRefuse.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* Refusal words with an errno                                               *)
(* ------------------------------------------------------------------------- *)

(** A word letter: [None] = not refused, [Some k] = refused with the k-th (mod length) injected errno. *)
Definition rword : Type := list (option nat).

(** The errno a letter [Some k] names at node [n] from [mo].           e1 (lps #2049, team-lead ruling (a) of
    2026-11-24): the k-th, mod its length, of the node's refusals at [mo] (MgRefuse's [fs_errs_at n mo]: every errno
    the node answers there but its principal answer; was a fixed list per node, [fs_errs n]). *)
Definition errno_at (n : node) (mo : Model) (k : nat) : Z :=
  nth (Nat.modulo k (length (fs_errs_at n mo))) (fs_errs_at n mo) 0.

(** A step's answer [rsp] at [n] from [mo] matches the letter [c]. *)
Definition rmatch (n : node) (mo : Model) (rsp : resp) (c : option nat) : Prop :=
  match c with
  | None => refused n mo rsp = false
  | Some k => refused n mo rsp = true /\ rsp = efferr (errno_at n mo k)
  end.

(** A tree path at [nstep] whose answer at each refusable node matches the next letter of [w] ([w'] is what is
    left; an exhausted word reads [None]); any answer elsewhere; any pick.  GzEqStmt's [wpath] with errno letters. *)
Fixpoint wpathE {R} (t : itree node R) (mo : Model) (w : rword) (tr : list event) (r : R) (mo' : Model)
    (w' : rword) : Prop :=
  match t with
  | Ret r0 => r0 = r /\ mo' = mo /\ tr = [] /\ w' = w
  | Vis n k =>
      exists rsp mo1 evs tr', nstep n mo rsp mo1 evs /\ tr = evs ++ tr' /\
        (if fs_refusable n mo then rmatch n mo rsp (hd None w) /\ wpathE (k rsp) mo1 (tl w) tr' r mo' w'
         else wpathE (k rsp) mo1 w tr' r mo' w')
  | Pick k => exists bs, wpathE (k bs) mo w tr r mo' w'
  end.

(** The refusal bits of a word (gzio's bool words). *)
Definition rbits (w : rword) : list bool := map (fun c => match c with None => false | Some _ => true end) w.

(* ------------------------------------------------------------------------- *)
(* Canonical traces                                                          *)
(* ------------------------------------------------------------------------- *)

(** The events of writing [bs] to [fd] (one WriteEv per byte, as lps emits them). *)
Definition evw (fd : Z) (bs : list Z) : list event :=
  map (fun b => WriteEv (Z_to_bv 64 fd) (Z_to_bv 8 b)) bs.

Definition evws (cs : list (Z * list Z)) : list event := concat (map (fun c => evw (fst c) (snd c)) cs).

(** A canonical trace: the writes (fd, bytes) in order, the exit code, the file system at the exit.  The
    exit event carries what an observer sees of that file system ([Fs.fs_observe]). *)
Record ctraceM : Type := mkCTM { cm_out : list (Z * list Z); cm_code : Z; cm_fs : Fs.Fs }.

Definition cm_events (ct : ctraceM) : list event :=
  evws (cm_out ct) ++ [ExitEv (Z_to_bv 64 (cm_code ct)) (fs_observe (cm_fs ct))].

(* ------------------------------------------------------------------------- *)
(* The simulation, the totality and the row                                  *)
(* ------------------------------------------------------------------------- *)

Section Stmt.
Context {CE__ : Ceiling}.
Context {DS IS : Type}.

(** The plain instance's gz record (S9: GzOblMg's [gr_opsMg]), strerror (GzStrerrorW's [gm_strerrorW]), the gz fuel. *)
Variable pops : gz_ops (M GSt) gptr DS IS.
Variable strerror : Z -> list Z.
Variable gfuel : nat.
(** The heap invariant the halts kit carries between calls, on the plain state. *)
Variable ainv : GSt -> Model -> Prop.
(** minigzip's name premise on a file system (the shape of             's FSINV on IN_NAME / OUT_NAME); the row
    needs it of every valid input ([eq_row_of_canon]'s first premise). *)
Variable nameok : Fs.Fs -> Prop.
(** S2's reference call: payload, fd table, file system, word -> result, the call's (fd, bytes) writes, fd table,
    file system, the rest of the word ([None] where the reference is undefined). *)
Variable ref_call : list Z -> list (word * FdEntry) -> Fs.Fs -> rword ->
  option (Z * list (Z * list Z) * list (word * FdEntry) * Fs.Fs * rword).
(** S3's canonical trace function: argv, the working folder, file system, word.  The driver's open of a
    relative argv[1] resolves from the working folder ([Run.in_cwd] of the input). *)
Variable ctrace_of : list (list Z) -> Fs.path -> Fs.Fs -> rword -> option ctraceM.

(** THE CANONICAL SET: the traces minigzip_fuzzer may show on [argv], [cwd] and [fs] at the row's configuration. *)
Definition canonM (argv : list (list Z)) (cwd : Fs.path) (fs : Fs.Fs) : list event -> Prop :=
  fun tr => exists w ct, ctrace_of argv cwd fs w = Some ct /\ is_prefix tr (cm_events ct).

Lemma canonM_pclosed : forall argv cwd fs tr tr', canonM argv cwd fs tr -> is_prefix tr' tr -> canonM argv cwd fs tr'.
Proof.
  intros argv cwd fs tr tr' (w & ct & E & Hp) Hp'. exists w, ct. split; [exact E|].
  eapply is_prefix_trans; eassumption.
Qed.

(** A call's starting state: the ghost is lps's model, the heap invariant holds, the name premise holds. *)
Definition call_pre (s : GSt) (mo : Model) : Prop :=
  ainv s mo /\ gs_fds s = m_fds mo /\ gs_fs s = m_fs mo /\ nameok (m_fs mo).

(** Every word-following path of one call ends where the reference ends, whatever the picks; its trace is the
    reference's writes; and the call's starting state holds again. *)
Definition SIM_CALL_SOUND : Prop :=
  forall d s mo w tr r s' mo' w',
    call_pre s mo ->
    wpathE (mg_fuzz_one pops gfuel strerror d s) mo w tr (Ok (r, s')) mo' w' ->
    exists outs, ref_call d (m_fds mo) (m_fs mo) w = Some (r, outs, m_fds mo', m_fs mo', w')
                 /\ tr = evws outs /\ call_pre s' mo'.

(** Every word has such a path. *)
Definition SIM_CALL_COMPLETE : Prop :=
  forall d s mo w, call_pre s mo ->
    exists tr r s' mo' w', wpathE (mg_fuzz_one pops gfuel strerror d s) mo w tr (Ok (r, s')) mo' w'.

(** The canonical trace function is defined on every argv, name-premised file system and word. *)
Definition CANON_TOTAL : Prop :=
  forall argv cwd fs w, nameok fs -> ctrace_of argv cwd fs w <> None.

(** THE ROW'S SHAPE: an image's traces at the row's configuration are canonM's, and it reaches no error. *)
Definition CANON_ROW (segs : list Segment) (pc : N) (ph : PhdrInfo) (lim : Z) : Prop :=
  forall en inp, valid_entry (mkImage segs pc ph) en inp -> valid_input inp -> nameok (in_fs inp) ->
    (forall tr, bh_traces (run_scfg alloc_forced_cfg (mkImage segs pc ph) lim en inp) tr
                <-> canonM (argv_Z (in_argv inp)) (in_cwd inp) (in_fs inp) tr)
    /\ ~ bh_errors (run_scfg alloc_forced_cfg (mkImage segs pc ph) lim en inp).

(** Two images with the row's shape have the same traces at the row's configuration. *)
Lemma canon_row_equiv : forall segsS pcS phS limS segsT pcT phT limT,
  CANON_ROW segsS pcS phS limS -> CANON_ROW segsT pcT phT limT ->
  forall enS enT inp,
    valid_entry (mkImage segsS pcS phS) enS inp -> valid_entry (mkImage segsT pcT phT) enT inp -> valid_input inp ->
    nameok (in_fs inp) ->
    forall tr, bh_traces (run_scfg alloc_forced_cfg (mkImage segsS pcS phS) limS enS inp) tr
               <-> bh_traces (run_scfg alloc_forced_cfg (mkImage segsT pcT phT) limT enT inp) tr.
Proof.
  intros segsS pcS phS limS segsT pcT phT limT HS HT enS enT inp VS VT VI N tr.
  destruct (HS enS inp VS VI N) as [ES _]. destruct (HT enT inp VT VI N) as [ET _].
  split; intros H; [apply ET, ES, H | apply ES, ET, H].
Qed.

(** THE GRADED ROW'S SHAPE from two canonical rows: the source's and the target's images at their limits, at the
    row's configuration, with the name premise of every valid input.  The budget premise is not used. *)
Theorem eq_row_of_canon : forall segsS pcS phS limS segsT pcT phT limT,
  (forall inp, valid_input inp -> nameok (in_fs inp)) ->
  CANON_ROW segsS pcS phS limS -> CANON_ROW segsT pcT phT limT ->
  strong_universal_error_free_T_scfg_budgets alloc_forced_cfg limS limT (mkImage segsS pcS phS) (mkImage segsT pcT phT).
Proof.
  intros segsS pcS phS limS segsT pcT phT limT NAME HS HT.
  unfold strong_universal_error_free_T_scfg_budgets.
  intros enS enT inp VS VT VI _.
  destruct (HS enS inp VS VI (NAME inp VI)) as [ES NES].
  destruct (HT enT inp VT VI (NAME inp VI)) as [ET NET].
  unfold strong_equiv_error_free_budgets_scfg, error_free, trace_equiv.
  split; [exact NES|]. split; [exact NET|].
  intros tr. split; intros H; [apply ET, ES, H | apply ES, ET, H].
Qed.

End Stmt.
