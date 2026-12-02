(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad STree Malloc Stdio PState Driver Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts Require Import VmNoExit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

 
Ltac nxM :=
  repeat match goal with
  | |- noexitM (mret _) => apply noexitM_ret
  | |- noexitM munr => apply noexitM_unr
  | |- noexitM mget => apply noexitM_get
  | |- noexitM (mupd _) => apply noexitM_upd
  | |- noexitM (msys _ _) => apply noexitM_sys; exact I
  | |- noexitM (mbind _ _) => apply noexitM_bind; [| intros ?; cbv beta]
  | |- noexitM (match ?x with _ => _ end) => destruct x
  | |- noexitM (if ?b then _ else _) => destruct b
  end.

Section Stdio.
  Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).

  Lemma nx_stdio_write_loop : forall fuel fd iov, noexitM (St:=St) (stdio_write_loop fuel fd iov).
  Proof. induction fuel as [|f IH]; intros fd iov; cbn [stdio_write_loop]; nxM. all: apply IH. Qed.
  Lemma nx_stdio_write : forall fd buf s, noexitM (St:=St) (stdio_write fd buf s).
  Proof. intros. unfold stdio_write. destruct (_ <? _); [apply noexitM_unr| apply nx_stdio_write_loop]. Qed.
  Lemma nx_stderr_pieces : forall ps buf, noexitM (St:=St) (stderr_pieces buf ps).
  Proof.
    induction ps as [|p ps IH]; intros buf; cbn [stderr_pieces]; [apply noexitM_ret|].
    destruct (_ <? _); [apply noexitM_bind; [apply nx_stdio_write| intros; apply IH]| apply IH].
  Qed.
  Lemma nx_stderr_fprintf : forall ps, noexitM (St:=St) (stderr_fprintf ps).
  Proof. intros. unfold stderr_fprintf. apply noexitM_bind; [apply nx_stderr_pieces| intros; apply nx_stdio_write]. Qed.
  Lemma nx_stderr_fwrite : forall s, noexitM (St:=St) (stderr_fwrite s).
  Proof. intros. unfold stderr_fwrite. destruct (_ <? _); [apply nx_stdio_write| apply noexitM_ret]. Qed.
  Lemma nx_s_diag : forall d, noexitM (St:=St) (s_diag d).
  Proof. intros d. destruct d; cbn [s_diag]; first [apply nx_stderr_fprintf | apply nx_stderr_fwrite]. Qed.
  Lemma nx_stdout_writefn : forall s, noexitM (stdout_writefn get_so set_so s).
  Proof.
    intros s. unfold stdout_writefn, stdout_stdio_write, rd_so, upd_so. nxM.
    all: first [apply nx_stdio_write | idtac].
  Qed.
  Lemma nx_stdout_exit_flush : noexitM (stdout_exit_flush get_so set_so).
  Proof.
    unfold stdout_exit_flush. apply noexitM_bind; [unfold rd_so; nxM|]. intros so.
    destruct (_ <? _); [apply nx_stdout_writefn| apply noexitM_ret].
  Qed.
End Stdio.

Lemma nx_io_diag : forall d, noexitM (io_diag Prog.io d).
Proof. intros d. exact (nx_s_diag d). Qed.
Lemma nx_io_exit : noexitM (io_exit Prog.io).
Proof. exact (nx_stdout_exit_flush ps_so set_so_ps). Qed.

Section Alloc.
  Context {rc : runConstT}.
  Lemma nx_ev_step : forall atop e, noexitM (ev_step atop e).
  Proof. intros atop e. destruct e; cbn [ev_step]; nxM. Qed.
  Lemma nx_membed : forall {R} atop (t : stree ev Z R), noexitM (membed atop t).
  Proof.
    intros R atop t. induction t as [r|e k IH]; cbn [membed]; [apply noexitM_ret|].
    apply noexitM_bind; [apply nx_ev_step| exact IH].
  Qed.
  Lemma nx_raw_malloc : forall n, noexitM (raw_malloc n).
  Proof.
    intros n. unfold raw_malloc. apply noexitM_bind; [apply noexitM_get| intros s].
    apply noexitM_bind; [apply nx_membed| intros [st' p]]. nxM.
  Qed.
  Lemma nx_raw_free : forall p, noexitM (raw_free p).
  Proof.
    intros p. unfold raw_free. apply noexitM_bind; [apply noexitM_get| intros s].
    apply noexitM_bind; [apply nx_membed| intros st']. apply noexitM_upd.
  Qed.
  Lemma nx_startup : noexitM startup.
  Proof. unfold startup. nxM. Qed.

  Variable rs : Z.
  Lemma nx_read_loop_body : forall fd path st,
    noexitM (read_loop_body (St:=PState) Prog.io raw_malloc raw_free rs fd path st).
  Proof.
    intros fd path st. unfold read_loop_body. cbv zeta.
    apply noexitM_bind.
    - destruct (_ =? _); [destruct (_ <=? _)|]; nxM; first [apply nx_io_diag | apply nx_raw_malloc | apply nx_raw_free | idtac].
    - intros [st1|]; nxM; first [apply nx_io_diag | idtac].
  Qed.
  Lemma nx_read_all : forall path, noexitM (read_all (St:=PState) Prog.io raw_malloc raw_free rs path).
  Proof.
    intros path. unfold read_all. apply noexitM_bind; [apply noexitM_sys; exact I|]. intros [e|fd].
    - nxM. apply nx_io_diag.
    - apply noexitM_bind; [apply nx_raw_malloc|]. intros [buf|].
      + apply noexitM_bind; [apply noexitM_loop; intros y; apply nx_read_loop_body|]. intros [|b c]; nxM.
      + nxM. apply nx_io_diag.
  Qed.
End Alloc.
