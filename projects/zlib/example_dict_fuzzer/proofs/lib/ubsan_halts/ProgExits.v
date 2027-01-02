(* SPDX-License-Identifier: MIT *)
(** * ProgExits — the program of [Spec.Prog] exits only with status 0 or 2

    Every exit node of [Spec.Prog.prog] is the one [Driver.exit_model] makes, and the code it passes is the
    value of [Driver.main_model]: 2 when the driver refuses the input, else the value of [Prog.run] (the
    fuzz target's driver loop, [ZTargetD.target_runD]: 0, or 2 when it cannot allocate the payload) or the
    allocation count (always 0 in this model, [Prog.alloc_count]).  No other computation of the program
    makes an exit node.  Proved through [ExitsIn.mok]. *)

From Stdlib Require Import ZArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.PropExec
  asan_agrees_alloc_forced_only.Lib.MState asan_agrees_alloc_forced_only.Lib.Mem asan_agrees_alloc_forced_only.Lib.Exec
  asan_agrees_alloc_forced_only.Lib.ITree asan_agrees_alloc_forced_only.Lib.Nodes
  asan_agrees_alloc_forced_only.Lib.Decode.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Spec.Monad.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import STree Malloc MallocCtrl.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Spec.Stdio.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZApi.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZInst.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZTarget ZApiD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZInstD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZTargetD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Spec.Target
  asan_agrees_alloc_forced_only.Spec.Driver.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prog.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import plain_halts.ExitsIn.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Create HintDb mokdb_ubsan.

(* The specification monad, by its full name: another [M] is in scope after these imports. *)
Local Notation MM := OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad.M (only parsing).

Ltac mok_hint := apply mok_mono_t; [ solve [ eauto 2 with mokdb_ubsan ] | mok_true ].
Ltac mok_auto := repeat first [ mok_step | mok_hint ].

(** ** Standard output and standard error *)
Section StdioOk.
Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
Variable P : Z -> Prop.

Lemma stdio_writev_ok : forall fd buf s, mok P (fun _ => True) (@stdio_writev St fd buf s).
Proof. intros fd buf s. unfold stdio_writev, wv_body. mok_auto. Qed.
#[local] Hint Resolve stdio_writev_ok : mokdb_ubsan.

Lemma stdout_fwritex_ok : forall s, mok P (fun _ => True) (stdout_fwritex get_so set_so s).
Proof.
  intros s. unfold stdout_fwritex, stdout_towrite, stdout_writefn, stdout_stdio_write, upd_so, rd_so. mok_auto.
Qed.
#[local] Hint Resolve stdout_fwritex_ok : mokdb_ubsan.

Lemma out_pieces_ok : forall ps, mok P (fun _ => True) (out_pieces get_so set_so ps).
Proof. induction ps as [|p ps IH]; cbn [out_pieces]; mok_auto. Qed.
#[local] Hint Resolve out_pieces_ok : mokdb_ubsan.

Lemma stdout_vprintf_ok : forall ps, mok P (fun _ => True) (stdout_vprintf get_so set_so ps).
Proof. intros ps. unfold stdout_vprintf, stdout_towrite, upd_so. mok_auto. Qed.

Lemma stdout_exit_flush_ok : mok P (fun _ => True) (stdout_exit_flush get_so set_so).
Proof. unfold stdout_exit_flush, stdout_writefn, stdout_stdio_write, upd_so, rd_so. mok_auto. Qed.

Lemma stderr_pieces_ok : forall ps buf, mok P (fun _ => True) (@stderr_pieces St buf ps).
Proof. induction ps as [|p ps IH]; intros buf; cbn [stderr_pieces]; mok_auto. Qed.
#[local] Hint Resolve stderr_pieces_ok : mokdb_ubsan.

Lemma stderr_fprintf_ok : forall ps, mok P (fun _ => True) (@stderr_fprintf St ps).
Proof. intros ps. unfold stderr_fprintf. mok_auto. Qed.

Lemma stderr_fwrite_ok : forall s, mok P (fun _ => True) (@stderr_fwrite St s).
Proof. intros s. unfold stderr_fwrite. mok_auto. Qed.
#[local] Hint Resolve stderr_fprintf_ok stderr_fwrite_ok : mokdb_ubsan.

Lemma s_diag_ok : forall d, mok P (fun _ => True) (@s_diag St d).
Proof. intros d. unfold s_diag. mok_auto. Qed.

End StdioOk.
#[export] Hint Resolve stdio_writev_ok stdout_fwritex_ok out_pieces_ok stdout_vprintf_ok stdout_exit_flush_ok
  stderr_pieces_ok stderr_fprintf_ok stderr_fwrite_ok s_diag_ok : mokdb_ubsan.

(** ** The fuzz target's driver loop, over the operations [Target.ops] *)
Section TargetOk.
Context {St ptr : Type}.
Variable P : Z -> Prop.
Variable rmalloc : Z -> MM St (option ptr).
Variable rfree : ptr -> MM St unit.
Variable get_so : St -> stdout_st.
Variable set_so : stdout_st -> St -> St.
Hypothesis Hmalloc : forall n, mok P (fun _ => True) (rmalloc n).
Hypothesis Hfree : forall p, mok P (fun _ => True) (rfree p).
Local Notation OPS := (Target.ops rmalloc rfree get_so set_so).
Variable za : zapiD.

Lemma ok_obind_v : forall {A B} (Q1 : A -> Prop) (Q : B -> Prop) (m : MM St A) (f : A -> MM St B),
  mok P Q1 m -> (forall a, Q1 a -> mok P Q (f a)) -> mok P Q (@ZTarget.bind (MM St) ptr OPS A B m f).
Proof. intros A B Q1 Q m f Hm Hf. change (mok P Q (mbind m f)). exact (mok_bind P Q1 Q m f Hm Hf). Qed.

Lemma ok_obind : forall {A B} (Q : B -> Prop) (m : MM St A) (f : A -> MM St B),
  mok P (fun _ => True) m -> (forall a, mok P Q (f a)) -> mok P Q (@ZTarget.bind (MM St) ptr OPS A B m f).
Proof. intros A B Q m f Hm Hf. change (mok P Q (mbind m f)). exact (mok_bind_t P Q m f Hm Hf). Qed.

Lemma ok_oret : forall {A} (Q : A -> Prop) (a : A), Q a -> mok P Q (@ZTarget.ret (MM St) ptr OPS A a).
Proof. intros A Q a H. change (mok P Q (@mret St A a)). exact (mok_ret P Q a H). Qed.

Lemma ok_ounr : forall {A} (Q : A -> Prop), mok P Q (@ZTarget.unreachable (MM St) ptr OPS A).
Proof. intros A Q. change (mok P Q (@munr St A)). exact (mok_unr P Q). Qed.

Lemma ok_omalloc : forall n, mok P (fun _ => True) (@ZTarget.lib_malloc (MM St) ptr OPS n).
Proof. intros n. change (mok P (fun _ => True) (rmalloc n)). exact (Hmalloc n). Qed.

Lemma ok_ofree : forall p, mok P (fun _ => True) (@ZTarget.lib_free (MM St) ptr OPS p).
Proof.
  intros p. unfold Target.ops. cbn [ZTarget.lib_free]. unfold lib_free_opt.
  destruct p as [q|]; [exact (Hfree q) | exact (mok_ret P _ tt I)].
Qed.

Lemma ok_oerr : forall l, mok P (fun _ => True) (@ZTarget.out_stderr (MM St) ptr OPS l).
Proof. intros l. unfold Target.ops. cbn [ZTarget.out_stderr]. apply stderr_fprintf_ok. Qed.

Lemma ok_oout : forall l, mok P (fun _ => True) (@ZTarget.out_stdout (MM St) ptr OPS l).
Proof. intros l. unfold Target.ops. cbn [ZTarget.out_stdout]. apply stdout_vprintf_ok. Qed.

Lemma ok_ostore : forall l, mok P (fun _ => True) (@ZTarget.msg_store (MM St) ptr OPS l).
Proof. intros l. unfold Target.ops. cbn [ZTarget.msg_store]. exact (mok_ret P _ tt I). Qed.

Lemma ok_ofw : forall l, mok P (fun _ => True) (@ZTarget.out_stderr_fw (MM St) ptr OPS l).
Proof. intros l. unfold Target.ops. cbn [ZTarget.out_stderr_fw]. apply stderr_fwrite_ok. Qed.

Ltac tgt_step :=
  first [
    lazymatch goal with
    | |- mok _ _ ((fun _ => _) _) => cbv beta
    | |- mok _ _ (@ZTarget.bind _ _ _ _ _ _ _) => apply ok_obind; [ | intros ? ]
    | |- mok _ _ (@ZTarget.ret _ _ _ _ _) => apply ok_oret; mok_leaf
    | |- mok _ _ (@ZTarget.unreachable _ _ _ _) => apply ok_ounr
    | |- mok _ _ (@ZTarget.lib_malloc _ _ _ _) => apply ok_omalloc
    | |- mok _ _ (@ZTarget.lib_free _ _ _ _) => apply ok_ofree
    | |- mok _ _ (@ZTarget.out_stderr _ _ _ _) => apply ok_oerr
    | |- mok _ _ (@ZTarget.out_stdout _ _ _ _) => apply ok_oout
    | |- mok _ _ (@ZTarget.msg_store _ _ _ _) => apply ok_ostore
    | |- mok _ _ (@ZTarget.out_stderr_fw _ _ _ _) => apply ok_ofw
    | |- mok _ _ (match ?x with _ => _ end) => first [ progress (cbn beta iota) | destruct x ]
    end
  | progress (cbv zeta)
  | mok_hint ].
Ltac tgt_auto := repeat tgt_step.

Lemma must_malloc_ok : forall n, mok P (fun _ => True) (must_malloc OPS n).
Proof. intros n. unfold must_malloc. tgt_auto. Qed.
#[local] Hint Resolve must_malloc_ok : mokdb_ubsan.

Lemma deflate_init2D_ok : forall p, mok P (fun _ => True) (deflate_init2D OPS p).
Proof. intros p. unfold deflate_init2D. tgt_auto. Qed.

Lemma deflate_endD_ok : forall blk, mok P (fun _ => True) (deflate_endD OPS blk).
Proof. intros blk. unfold deflate_endD. tgt_auto. Qed.
#[local] Hint Resolve deflate_init2D_ok deflate_endD_ok : mokdb_ubsan.

Lemma test_dict_deflateD_ok : forall d8, mok P (fun _ => True) (test_dict_deflateD OPS za d8).
Proof. intros d8. unfold test_dict_deflateD. tgt_auto. Qed.

Lemma iloopD_ok : forall fuel dict dictId x w, mok P (fun _ => True) (iloopD OPS za fuel dict dictId x w).
Proof. induction fuel as [|f IH]; intros dict dictId x w; cbn [iloopD]; tgt_auto. Qed.
#[local] Hint Resolve test_dict_deflateD_ok iloopD_ok : mokdb_ubsan.

Lemma test_dict_inflateD_ok : forall d8 t, mok P (fun _ => True) (test_dict_inflateD OPS za d8 t).
Proof. intros d8 t. unfold test_dict_inflateD. tgt_auto. Qed.
#[local] Hint Resolve test_dict_inflateD_ok : mokdb_ubsan.

Lemma fuzz_oneD_ok : forall d, mok P (fun r => r = 0) (fuzz_oneD OPS za d).
Proof. intros d. unfold fuzz_oneD. tgt_auto. Qed.

Lemma run_callsD_ok : forall d n rc, rc = 0 -> mok P (fun r => r = 0) (run_callsD OPS za d n rc).
Proof.
  intros d n. induction n as [|n IH]; intros rc Hrc; cbn [run_callsD].
  - apply ok_oret. exact Hrc.
  - apply (ok_obind_v (fun r => r = 0)); [apply fuzz_oneD_ok | intros rc' Hrc'; cbv beta].
    apply ok_obind; [apply ok_oout | intros _; cbv beta]. exact (IH rc' Hrc').
Qed.

Lemma target_runD_ok : forall d cfg, mok P (fun r => r = 0 \/ r = 2) (target_runD OPS za d cfg).
Proof.
  intros d cfg. unfold target_runD. cbv zeta.
  apply ok_obind; [ tgt_auto | intros a; cbv beta ].
  destruct a as [owned|]; cbn beta iota.
  - apply (ok_obind_v (fun r => r = 0)); [apply run_callsD_ok; reflexivity | intros rc Hrc; cbv beta]. subst rc.
    apply ok_obind; [apply ok_ofree | intros _; cbv beta]. apply ok_oret. left. reflexivity.
  - apply ok_oret. right. reflexivity.
Qed.

End TargetOk.

(** ** The program of [Spec.Prog] *)
Section ProgOk.
Context {CE__ : Ceiling}.
Variable P : Z -> Prop.

Lemma ev_step_ok : forall e, mok P (fun _ => True) (ev_step e).
Proof. intros e. unfold ev_step. mok_auto. Qed.
#[local] Hint Resolve ev_step_ok : mokdb_ubsan.

Lemma membed_ok : forall {R} (t : stree ev Z R), mok P (fun _ => True) (membed t).
Proof. intros R t. induction t as [r|e k IH]; cbn [membed]; mok_auto. Qed.
#[local] Hint Resolve membed_ok : mokdb_ubsan.

Lemma raw_malloc_ok : forall n, mok P (fun _ => True) (raw_malloc n).
Proof. intros n. unfold raw_malloc. mok_auto. Qed.

Lemma raw_free_ok : forall p, mok P (fun _ => True) (raw_free p).
Proof. intros p. unfold raw_free. mok_auto. Qed.
#[local] Hint Resolve raw_malloc_ok raw_free_ok : mokdb_ubsan.

Lemma run_ok : forall cfg payload, mok P (fun r => r = 0 \/ r = 2) (Prog.run cfg payload).
Proof.
  intros cfg payload. unfold Prog.run, Target.target_run.
  apply target_runD_ok; [exact raw_malloc_ok | exact raw_free_ok].
Qed.

Lemma io_diag_ok : forall d, mok P (fun _ => True) (io_diag Prog.io d).
Proof. intros d. unfold Prog.io. cbn [io_diag io_S]. apply s_diag_ok. Qed.

Lemma io_exit_ok : mok P (fun _ => True) (io_exit Prog.io).
Proof. unfold Prog.io. cbn [io_exit io_S]. apply stdout_exit_flush_ok. Qed.
#[local] Hint Resolve io_diag_ok io_exit_ok : mokdb_ubsan.

Ltac main_step :=
  first [
    lazymatch goal with
    | |- mok _ _ (mbind (Prog.run _ _) _) =>
        apply (mok_bind P (fun r => r = 0 \/ r = 2)); [ apply run_ok | intros ? ? ]
    | |- mok _ (fun c => c = 0 \/ c = 2) (mbind (if _ then _ else _) _) =>
        apply (mok_bind P (fun r : Z => r = 0 \/ r = 2)); [ | intros ? ? ]
    end
  | mok_step
  | mok_hint ].

Lemma main_ok : forall rstage argv,
  mok P (fun c => c = 0 \/ c = 2)
      (main_model Prog.io raw_malloc raw_free rstage Prog.alloc_init Prog.run Prog.alloc_count argv).
Proof.
  intros rstage argv. unfold main_model, read_all, read_loop_body, Prog.alloc_init, Prog.alloc_count.
  repeat main_step.
Qed.

End ProgOk.

Section ProgOk2.
Context {CE__ : Ceiling}.

Lemma prog_with_ok : forall rstage argv, mok okr_code (fun _ => True) (prog_with rstage argv).
Proof.
  intros rstage argv. unfold prog_with.
  apply mok_bind_t; [ unfold startup; mok_auto | intros _; cbv beta ].
  apply (mok_bind okr_code (fun c => c = 0 \/ c = 2)); [ apply main_ok | intros c Hc; cbv beta ].
  unfold exit_model. apply mok_bind_t; [ apply io_exit_ok | intros _; cbv beta ].
  apply mok_sys; [ exact Hc | mok_true ].
Qed.

Theorem prog_exits_okr : forall segs rstage argv, texits_in okr_code (prog segs rstage argv).
Proof.
  intros segs rstage argv. unfold prog.
  apply (texits_ebind okr_code (fun _ => True)); [ apply prog_with_ok | ].
  intros [e s] _. destruct e.
Qed.

End ProgOk2.
