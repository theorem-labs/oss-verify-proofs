(** * GzInst.GzProg — gzio_fuzzer's program model on the instance's state (port-small, 2026-10-20)

    Submission 5's program shape ([Spec.Prog.prog_with]: startup, [Spec.Driver.main_model], [exit_model]) at
    St = [GzSt.GSt].  [main_model]'s [run] shares its state type, and gzio's run is the harness's
    [GzioHarness.target_run], which needs the ghost; so the whole program runs on [GSt].  The driver's own
    actions are submission 5's on [gs_p] ([GzSt.lift]); [read_all]'s system calls keep the state (its open and
    close leave lps's fd table as it was, so the ghost matches lps's again when [target_run] starts).

    The initial state takes the ghost from lps's initial model: [gs_init segs mo] with [mo] the run's [mo0]. *)

From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import MState ITree Nodes Decode Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad Stdio Driver Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzOps.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MHarnessP.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Section Prog.
Context {CE__ : Ceiling}.
Context {DS IS : Type}.
Variable gops : gz_ops (M GSt) gptr DS IS.
Variable hops : h_ops (M GSt).
Variable gfuel : nat.

(** The driver's io: submission 5's stdio on the [PState] inside. *)
Definition io_g : IOStyle GSt := io_S (fun g => ps_so (gs_p g)) (fun so g => set_p (set_so_ps so (gs_p g)) g).

Definition drv_malloc_g (n : Z) : M GSt (option bptr) := lift (raw_malloc n).
Definition drv_free_g (p : bptr) : M GSt unit := lift (raw_free p).

(** The harness's adapter, called as [main_model] calls [run]: the config byte, then the payload. *)
(* the patched harness (gzr-plain-1's GzProg,         2026-11-08 at 1.4): gzio is graded with harness patches *)
Definition run_g (cfg : Z) (payload : list Z) : M GSt Z := target_run_p gops hops gfuel payload [cfg].

Definition startup_g : M GSt unit := mbind (msys NSetTid dec_set_tid) (fun _ => mret tt).

Definition prog_with_g (rstage : Z) (argv : list (list Z)) : M GSt Empty_set :=
  mbind startup_g (fun _ =>
  mbind (main_model io_g drv_malloc_g drv_free_g rstage (fun _ => mret tt) run_g (mret 0) argv) (fun code =>
  exit_model io_g code)).

(** The initial state: submission 5's [PState], and lps's initial fd table and file system. *)
Definition gs_init (segs : list Segment) (mo : Model) : GSt := mkGSt (ps_init (reservedZ segs)) (m_fds mo) (m_fs mo).

(** lps's initial fd table holds only the three channels, so the ghost's fd facts hold at the start. *)
Lemma gfd_ok_init : forall segs reserved brk0 mbase sp lim inp,
  gfd_ok (gs_init segs (init_model reserved brk0 mbase sp lim inp)).
Proof.
  intros. apply gfd_ok_nofile. intros w p off. unfold gs_init. cbn [gs_fds]. rewrite m_fds_init_model.
  cbn [fd_lookup].
  repeat split; intros E; repeat match type of E with context [if ?b then _ else _] => destruct b end;
    discriminate E.
Qed.

Definition prog_g (segs : list Segment) (rstage : Z) (mo : Model) (argv : list (list byte)) : itree node (exc unit) :=
  ebind (prog_with_g rstage (argv_Z argv) (gs_init segs mo)) (fun p => match fst p : Empty_set with end).

End Prog.
