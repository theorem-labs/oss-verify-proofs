(** * GzM.MPres — what every program the gz layer and the harness build keeps of their effects (lps-gzio-model,
    2026-10-21)

    The gz layer (Gz/GzOps .. GzClose) and the harness (GzH/GzioHarness, GzM/MHarnessP) are written over an
    abstract monad [M] and the records [gz_ops M ..] / [h_ops M].  So a property [P] of monadic actions that
    [gbind] / [gret] / [gunr] keep, and that every effect of the two records has, holds of every action they build:
    [P_fuzz_rest_p], [P_fuzz_one_p], [P_run_calls_p], [P_target_run_p] (and the issued harness's [P_fuzz_one]).
    Nothing here looks at an instance.  GzM/MNoExit uses it at the plain instance with [P] := "the tree issues no
    exit"; any other instance (the ASan one) can use it the same way. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzWrite GzRead GzClose.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MHarnessP.
Import ListNotations.
Local Open Scope Z_scope.

Create HintDb pres.

Section Pres.
Context {M : Type -> Type} {ptr DS IS : Type}.
Variable ops : gz_ops M ptr DS IS.
Variable hops : h_ops M.
Variable gfuel : nat.
Variable P : forall A : Type, M A -> Prop.

Hypothesis Pret : forall A (a : A), P A (gret ops a).
Hypothesis Pbind : forall A B (m : M A) (f : A -> M B), P A m -> (forall a, P B (f a)) -> P B (gbind ops m f).
Hypothesis Punr : forall A, P A (gunr ops).
Hypothesis Pmalloc : forall n, P _ (gmalloc ops n).
Hypothesis Pfree : forall p, P _ (gfree ops p).
Hypothesis Pfresh : forall p n, P _ (gfresh ops p n).
Hypothesis Pwrite : forall fd bs, P _ (gsys_write ops fd bs).
Hypothesis Pread : forall fd n, P _ (gsys_read ops fd n).
Hypothesis Plseek : forall fd off w, P _ (gsys_lseek ops fd off w).
Hypothesis Pclose : forall fd, P _ (gsys_close ops fd).
Hypothesis Popen : forall path fl md, P _ (gsys_open ops path fl md).
Hypothesis Pfcntl : forall fd c a, P _ (gsys_fcntl ops fd c a).
Hypothesis Pd_init2 : forall lv sg, P _ (gd_init2 ops lv sg).
Hypothesis Pd_end : forall d, P _ (gd_end ops d).
Hypothesis Pi_init2 : P _ (gi_init2 ops).
Hypothesis Pi_inflate : forall i inb ao, P _ (gi_inflate ops i inb ao).
Hypothesis Pi_end : forall i, P _ (gi_end ops i).
Hypothesis Pstdout : forall l, P _ (h_stdout hops l).
Hypothesis Punlinkat : forall path fl, P _ (h_unlinkat hops path fl).
Hypothesis Pvla_open : forall i, P _ (h_vla_open hops i).
Hypothesis Pvla_close : P _ (h_vla_close hops).

Local Ltac pres_step :=
  match goal with
  | |- P _ (gbind ops _ _) => apply Pbind; [| intro]
  | |- P _ (gret ops _) => apply Pret
  | |- P _ (gunr ops) => apply Punr
  | |- P _ (if ?b then _ else _) => destruct b
  | |- P _ (match ?x with _ => _ end) => destruct x
  | |- P _ (let _ := _ in _) => cbv zeta
  | |- _ => solve [eauto with pres]
  end.
Local Ltac pres := repeat pres_step.

(* GzOps *)
Lemma P_c_write : forall fd bs, P _ (c_write ops fd bs).
Proof. intros. unfold c_write. pres. Qed.
#[local] Hint Resolve P_c_write : pres.
Lemma P_c_read : forall fd n, P _ (c_read ops fd n).
Proof. intros. unfold c_read. pres. Qed.
#[local] Hint Resolve P_c_read : pres.
Lemma P_c_close : forall fd, P _ (c_close ops fd).
Proof. intros. unfold c_close. pres. Qed.
#[local] Hint Resolve P_c_close : pres.
Lemma P_c_open : forall path fl md, P _ (c_open ops path fl md).
Proof. intros. unfold c_open. pres. Qed.
#[local] Hint Resolve P_c_open : pres.
Lemma P_c_lseek : forall fd off w, P _ (c_lseek ops fd off w).
Proof. intros. unfold c_lseek. pres. Qed.
#[local] Hint Resolve P_c_lseek : pres.
Lemma P_gz_error : forall g err msg, P _ (gz_error ops g err msg).
Proof. intros. unfold gz_error. pres. Qed.
#[local] Hint Resolve P_gz_error : pres.
Lemma P_gz_reset : forall g, P _ (gz_reset ops g).
Proof. intros. unfold gz_reset. pres. Qed.
#[local] Hint Resolve P_gz_reset : pres.

(* GzLib *)
Lemma P_gz_open : forall path fd mode, P _ (gz_open ops path fd mode).
Proof. intros. unfold gz_open. pres. Qed.
#[local] Hint Resolve P_gz_open : pres.
Lemma P_gzopen : forall path mode, P _ (gzopen ops path mode).
Proof. intros. unfold gzopen. pres. Qed.
#[local] Hint Resolve P_gzopen : pres.
Lemma P_gzbuffer : forall f size, P _ (gzbuffer ops f size).
Proof. intros. unfold gzbuffer. pres. Qed.
#[local] Hint Resolve P_gzbuffer : pres.
Lemma P_gzrewind_st : forall g, P _ (gzrewind_st ops g).
Proof. intros. unfold gzrewind_st. pres. Qed.
#[local] Hint Resolve P_gzrewind_st : pres.
Lemma P_gzrewind : forall f, P _ (gzrewind ops f).
Proof. intros. unfold gzrewind. pres. Qed.
#[local] Hint Resolve P_gzrewind : pres.
Lemma P_gzseek64 : forall f off w, P _ (gzseek64 ops f off w).
Proof. intros. unfold gzseek64. pres. Qed.
#[local] Hint Resolve P_gzseek64 : pres.
Lemma P_gzseek : forall f off w, P _ (gzseek ops f off w).
Proof. intros. unfold gzseek. pres. Qed.
#[local] Hint Resolve P_gzseek : pres.
Lemma P_gzoffset64 : forall f, P _ (gzoffset64 ops f).
Proof. intros. unfold gzoffset64. pres. Qed.
#[local] Hint Resolve P_gzoffset64 : pres.
Lemma P_gzoffset : forall f, P _ (gzoffset ops f).
Proof. intros. unfold gzoffset. pres. Qed.
#[local] Hint Resolve P_gzoffset : pres.
Lemma P_gzclearerr : forall f, P _ (gzclearerr ops f).
Proof. intros. unfold gzclearerr. pres. Qed.
#[local] Hint Resolve P_gzclearerr : pres.

(* GzWrite *)
Lemma P_gz_init : forall g, P _ (gz_init ops g).
Proof. intros. unfold gz_init. pres. Qed.
#[local] Hint Resolve P_gz_init : pres.
Lemma P_gz_wloop : forall n g, P _ (gz_wloop ops n g).
Proof. induction n; intros; cbn [gz_wloop]; pres. Qed.
#[local] Hint Resolve P_gz_wloop : pres.
Lemma P_gz_direct_loop : forall n g, P _ (gz_direct_loop ops n g).
Proof. induction n; intros; cbn [gz_direct_loop]; unfold in_read; pres. Qed.
#[local] Hint Resolve P_gz_direct_loop : pres.
Lemma P_gz_dloop : forall n g flush prev, P _ (gz_dloop ops gfuel n g flush prev).
Proof. induction n; intros; cbn [gz_dloop]; unfold in_read; pres. Qed.
#[local] Hint Resolve P_gz_dloop : pres.
Lemma P_gz_comp : forall g flush, P _ (gz_comp ops gfuel g flush).
Proof. intros. unfold gz_comp. pres. Qed.
#[local] Hint Resolve P_gz_comp : pres.
Lemma P_gz_zero_loop : forall n g first, P _ (gz_zero_loop ops gfuel n g first).
Proof. induction n; intros; cbn [gz_zero_loop]; pres. Qed.
#[local] Hint Resolve P_gz_zero_loop : pres.
Lemma P_gz_zero : forall g, P _ (gz_zero ops gfuel g).
Proof. intros. unfold gz_zero. pres. Qed.
#[local] Hint Resolve P_gz_zero : pres.
Lemma P_gz_seek_pending : forall g, P _ (gz_seek_pending ops gfuel g).
Proof. intros. unfold gz_seek_pending. pres. Qed.
#[local] Hint Resolve P_gz_seek_pending : pres.
Lemma P_gz_wbuf_loop : forall n g buf len, P _ (gz_wbuf_loop ops gfuel n g buf len).
Proof. induction n; intros; cbn [gz_wbuf_loop]; pres. Qed.
#[local] Hint Resolve P_gz_wbuf_loop : pres.
Lemma P_gz_wdir_loop : forall n g len, P _ (gz_wdir_loop ops gfuel n g len).
Proof. induction n; intros; cbn [gz_wdir_loop]; pres. Qed.
#[local] Hint Resolve P_gz_wdir_loop : pres.
Lemma P_gz_write : forall g buf len, P _ (gz_write ops gfuel g buf len).
Proof. intros. unfold gz_write. pres. Qed.
#[local] Hint Resolve P_gz_write : pres.
Lemma P_gzwrite : forall f buf len, P _ (gzwrite ops gfuel f buf len).
Proof. intros. unfold gzwrite. pres. Qed.
#[local] Hint Resolve P_gzwrite : pres.
Lemma P_gzfwrite : forall buf size nitems f, P _ (gzfwrite ops gfuel buf size nitems f).
Proof. intros. unfold gzfwrite. pres. Qed.
#[local] Hint Resolve P_gzfwrite : pres.
Lemma P_gzputc : forall f c, P _ (gzputc ops gfuel f c).
Proof. intros. unfold gzputc. pres. Qed.
#[local] Hint Resolve P_gzputc : pres.
Lemma P_gzputs : forall f s, P _ (gzputs ops gfuel f s).
Proof. intros. unfold gzputs. pres. Qed.
#[local] Hint Resolve P_gzputs : pres.
(* 1.4: gzvprintf vacates [in]'s second half (gz_vacate) before and after formatting *)
Lemma P_gz_vacate : forall g, P _ (gz_vacate ops gfuel g).
Proof. intros. unfold gz_vacate. pres. Qed.
#[local] Hint Resolve P_gz_vacate : pres.
Lemma P_gzvprintf : forall f fmt args, P _ (gzvprintf ops gfuel f fmt args).
Proof. intros. unfold gzvprintf. pres. Qed.
#[local] Hint Resolve P_gzvprintf : pres.
Lemma P_gzprintf : forall f fmt args, P _ (gzprintf ops gfuel f fmt args).
Proof. intros. unfold gzprintf. pres. Qed.
#[local] Hint Resolve P_gzprintf : pres.
Lemma P_gzflush : forall f flush, P _ (gzflush ops gfuel f flush).
Proof. intros. unfold gzflush. pres. Qed.
#[local] Hint Resolve P_gzflush : pres.
Lemma P_gzsetparams : forall f level strategy, P _ (gzsetparams ops gfuel f level strategy).
Proof. intros. unfold gzsetparams. pres. Qed.
#[local] Hint Resolve P_gzsetparams : pres.
Lemma P_gzclose_w : forall f, P _ (gzclose_w ops gfuel f).
Proof. intros. unfold gzclose_w. pres. Qed.
#[local] Hint Resolve P_gzclose_w : pres.

(* GzRead *)
(* 1.4: past the read check, a stall is cleared (read_unstall: gz_error(Z_OK) when [again] is set) *)
Lemma P_read_unstall : forall g, P _ (read_unstall ops g).
Proof. intros. unfold read_unstall. pres. Qed.
#[local] Hint Resolve P_read_unstall : pres.
Lemma P_gz_load_loop : forall n g len acc, P _ (gz_load_loop ops n g len acc).
Proof. induction n; intros; cbn [gz_load_loop]; pres. Qed.
#[local] Hint Resolve P_gz_load_loop : pres.
Lemma P_gz_load : forall g len, P _ (gz_load ops gfuel g len).
Proof. intros. unfold gz_load. pres. Qed.
#[local] Hint Resolve P_gz_load : pres.
Lemma P_gz_avail : forall g, P _ (gz_avail ops gfuel g).
Proof. intros. unfold gz_avail. pres. Qed.
#[local] Hint Resolve P_gz_avail : pres.
Lemma P_gz_look : forall g, P _ (gz_look ops gfuel g).
Proof. intros. unfold gz_look. pres. Qed.
#[local] Hint Resolve P_gz_look : pres.
Lemma P_gz_decomp_loop : forall n g user acc had rprev, P _ (gz_decomp_loop ops gfuel n g user acc had rprev).
Proof. induction n; intros; cbn [gz_decomp_loop]; pres. Qed.
#[local] Hint Resolve P_gz_decomp_loop : pres.
Lemma P_gz_decomp : forall g user, P _ (gz_decomp ops gfuel g user).
Proof. intros. unfold gz_decomp. pres. Qed.
#[local] Hint Resolve P_gz_decomp : pres.
Lemma P_gz_fetch_loop : forall n g, P _ (gz_fetch_loop ops gfuel n g).
Proof. induction n; intros; cbn [gz_fetch_loop]; pres. Qed.
#[local] Hint Resolve P_gz_fetch_loop : pres.
Lemma P_gz_fetch : forall g, P _ (gz_fetch ops gfuel g).
Proof. intros. unfold gz_fetch. pres. Qed.
#[local] Hint Resolve P_gz_fetch : pres.
Lemma P_gz_skip_loop : forall n g, P _ (gz_skip_loop ops gfuel n g).
Proof. induction n; intros; cbn [gz_skip_loop]; pres. Qed.
#[local] Hint Resolve P_gz_skip_loop : pres.
Lemma P_gz_skip : forall g, P _ (gz_skip ops gfuel g).
Proof. intros. unfold gz_skip. pres. Qed.
#[local] Hint Resolve P_gz_skip : pres.
Lemma P_gz_skip_pending : forall g, P _ (gz_skip_pending ops gfuel g).
Proof. intros. unfold gz_skip_pending. pres. Qed.
#[local] Hint Resolve P_gz_skip_pending : pres.
Lemma P_gz_read_loop : forall n g len acc, P _ (gz_read_loop ops gfuel n g len acc).
Proof. induction n; intros; cbn [gz_read_loop]; pres. Qed.
#[local] Hint Resolve P_gz_read_loop : pres.
Lemma P_gz_read : forall g len, P _ (gz_read ops gfuel g len).
Proof. intros. unfold gz_read. pres. Qed.
#[local] Hint Resolve P_gz_read : pres.
Lemma P_gzread : forall f len, P _ (gzread ops gfuel f len).
Proof. intros. unfold gzread. pres. Qed.
#[local] Hint Resolve P_gzread : pres.
Lemma P_gzfread : forall size nitems f, P _ (gzfread ops gfuel size nitems f).
Proof. intros. unfold gzfread. pres. Qed.
#[local] Hint Resolve P_gzfread : pres.
Lemma P_gzgetc : forall f, P _ (gzgetc ops gfuel f).
Proof. intros. unfold gzgetc. pres. Qed.
#[local] Hint Resolve P_gzgetc : pres.
Lemma P_gzungetc : forall c f, P _ (gzungetc ops gfuel c f).
Proof. intros. unfold gzungetc. pres. Qed.
#[local] Hint Resolve P_gzungetc : pres.
Lemma P_gzgets_loop : forall n g left acc, P _ (gzgets_loop ops gfuel n g left acc).
Proof. induction n; intros; cbn [gzgets_loop]; pres. Qed.
#[local] Hint Resolve P_gzgets_loop : pres.
Lemma P_gzgets : forall f len, P _ (gzgets ops gfuel f len).
Proof. intros. unfold gzgets. pres. Qed.
#[local] Hint Resolve P_gzgets : pres.
Lemma P_gzdirect : forall f, P _ (gzdirect ops gfuel f).
Proof. intros. unfold gzdirect. pres. Qed.
#[local] Hint Resolve P_gzdirect : pres.
Lemma P_gzclose_r : forall f, P _ (gzclose_r ops f).
Proof. intros. unfold gzclose_r. pres. Qed.
#[local] Hint Resolve P_gzclose_r : pres.

(* GzClose *)
Lemma P_gzclose : forall f, P _ (gzclose ops gfuel f).
Proof. intros. unfold gzclose. pres. Qed.
#[local] Hint Resolve P_gzclose : pres.

(* The harness *)
Lemma P_run_op : forall f o, P _ (run_op ops hops gfuel f o).
Proof. intros. unfold run_op. pres. Qed.
#[local] Hint Resolve P_run_op : pres.
Lemma P_run_ops : forall os f, P _ (run_ops ops hops gfuel f os).
Proof. induction os; intros; cbn [run_ops]; pres. Qed.
#[local] Hint Resolve P_run_ops : pres.
Lemma P_remove_path : forall path, P _ (remove_path ops hops path).
Proof. intros. unfold remove_path. pres. Qed.
#[local] Hint Resolve P_remove_path : pres.
Lemma P_fuzz_one : forall d, P _ (fuzz_one ops hops gfuel d).
Proof. intros. unfold fuzz_one. pres. Qed.
#[local] Hint Resolve P_fuzz_one : pres.

(* The patched harness *)
Lemma P_run_op_p : forall f o, P _ (run_op_p ops hops gfuel f o).
Proof. intros. unfold run_op_p. pres. Qed.
#[local] Hint Resolve P_run_op_p : pres.
Lemma P_run_ops_p : forall os f, P _ (run_ops_p ops hops gfuel f os).
Proof. induction os; intros; cbn [run_ops_p]; pres. Qed.
#[local] Hint Resolve P_run_ops_p : pres.
Lemma P_fuzz_rest_p : forall d, P _ (fuzz_rest_p ops hops gfuel d).
Proof. intros. unfold fuzz_rest_p. pres. Qed.
#[local] Hint Resolve P_fuzz_rest_p : pres.
Lemma P_fuzz_one_p : forall d, P _ (fuzz_one_p ops hops gfuel d).
Proof. intros. unfold fuzz_one_p. pres. Qed.
#[local] Hint Resolve P_fuzz_one_p : pres.
Lemma P_run_calls_p : forall d n bad, P _ (run_calls_p ops hops gfuel d n bad).
Proof. induction n; intros; cbn [run_calls_p]; pres. Qed.
#[local] Hint Resolve P_run_calls_p : pres.
Lemma P_target_run_p : forall d cfg, P _ (target_run_p ops hops gfuel d cfg).
Proof. intros. unfold target_run_p. pres. Qed.

End Pres.
