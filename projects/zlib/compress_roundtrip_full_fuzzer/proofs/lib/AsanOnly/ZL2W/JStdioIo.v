(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.JStdioIo (unit-d,           ; SHARED-SITES row JM_of_implM_io).  NEW.
    The I/O-node side condition of ZL2W/JLiftIo's lift, [all_io], for the model's stdio acts: every node the
    stdout / stderr models issue is a writev on fd 1 or 2, stdout's TIOCGWINSZ ioctl, or the exit.
    - [allM act]: every tree of [act] issues only the lift's I/O nodes; closed under the monad's combinators.
    - [allM_stdout_vprintf], [allM_s_diag], [allM_stderr_fwrite], [allM_exit_model]: the four callee models of
      VPR / FPR / FWR / EXIT. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Lib.Decode.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim Asan.Spec.Canon
  ubsan_halts.Spec.Stdio.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Driver.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5P.P.Driver_rt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.ZL2W.JLiftIo.
Import ListNotations.
Open Scope Z_scope.

Lemma all_io_bind : forall {R1 R2} (t : itree node R1) (h : R1 -> itree node R2),
  all_io t -> (forall r, all_io (h r)) -> all_io (bind node t h).
Proof.
  intros R1 R2 t h. induction t as [r|n k IH|k IH]; intros Ht Hh; cbn [bind all_io] in *.
  - apply Hh.
  - destruct Ht as (Hn & Hk). split; [exact Hn|]. intros rsp. apply IH; [apply Hk| exact Hh].
  - destruct Ht.
Qed.

Section AllM.
Context {St : Type}.

Definition allM {A} (m : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.M St A) : Prop
  := forall s, all_io (m s).

Lemma allM_mret : forall {A} (a : A), allM
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.mret a).
Proof. intros A a s. exact I. Qed.
Lemma allM_munr : forall {A}, allM
  (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.munr St A).
Proof. intros A s. exact I. Qed.
Lemma allM_mget : allM (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.mget St).
Proof. intros s. exact I. Qed.
Lemma allM_mput : forall s', allM (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.mput
  St s').
Proof. intros s' s. exact I. Qed.
Lemma allM_mupd : forall f, allM (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.mupd
  St f).
Proof. intros f s. exact I. Qed.

Lemma allM_mbind : forall {A B} (m : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.M
  St A) (f : A -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.M St B),
  allM m -> (forall a, allM (f a)) -> allM
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.mbind m f).
Proof.
  intros A B m f Hm Hf s. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.mbind,
    ebind. apply all_io_bind; [apply Hm|].
  intros [|[a s']]; [exact I| apply Hf].
Qed.

Lemma allM_msys : forall {A} n (dec : resp -> option A), io_ok n -> allM
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.msys (St := St) n dec).
Proof.
  intros A n dec Hn s. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.msys,
    enode. cbn [all_io]. split; [exact Hn|].
  intros rsp. destruct (dec rsp); exact I.
Qed.

Lemma allM_mloop : forall {X R} fuel (body : X ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.M St (X + R)) x,
  (forall x, allM (body x)) -> allM
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.mloop fuel body x).
Proof.
  intros X R fuel. induction fuel as [|fuel IH]; intros body x Hb; cbn
    [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.mloop]; [apply allM_munr|].
  apply allM_mbind; [apply Hb|]. intros [x'|r]; [apply IH; exact Hb| apply allM_mret].
Qed.

End AllM.

Ltac allM_step :=
  first [ apply allM_mbind; intros
        | apply allM_mret
        | apply allM_munr
        | apply allM_mget
        | apply allM_mupd
        | apply allM_mput
        | apply allM_mloop; intros
        | apply allM_msys; cbn [io_ok]; auto
        | match goal with
          | |- allM (if ?b then _ else _) => destruct b
          | |- allM (match ?x with _ => _ end) => destruct x
          end ].

Section Stdio.
Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).

Lemma allM_stdio_writev : forall fd buf s, (fd = 1 \/ fd = 2) -> allM (stdio_writev (St := St) fd buf s).
Proof.
  intros fd buf s Hfd. unfold stdio_writev. apply allM_mloop. intros iovs. unfold wv_body.
  apply allM_mbind; [apply allM_msys; cbn [io_ok]; exact I|]. intros k.
  destruct (k =? iov_total iovs); apply allM_mret.
Qed.

Lemma allM_stdout_writefn : forall s, allM (stdout_writefn get_so set_so s).
Proof.
  intros s. unfold stdout_writefn, stdout_stdio_write, rd_so, upd_so.
  repeat (first [ apply allM_stdio_writev; auto | allM_step ]).
Qed.

Lemma allM_stdout_fwritex : forall s, allM (stdout_fwritex get_so set_so s).
Proof.
  intros s. unfold stdout_fwritex, stdout_towrite, rd_so, upd_so.
  repeat (first [ apply allM_stdout_writefn | allM_step ]).
Qed.

Lemma allM_out_pieces : forall ps, allM (out_pieces get_so set_so ps).
Proof.
  induction ps as [|p ps IH]; cbn [out_pieces]; [apply allM_mret|].
  apply allM_mbind; [apply allM_stdout_fwritex|]. intros _. exact IH.
Qed.

Lemma allM_stdout_vprintf : forall ps, allM (stdout_vprintf get_so set_so ps).
Proof.
  intros ps. unfold stdout_vprintf, stdout_towrite, upd_so.
  apply allM_mbind; [apply allM_mupd|]. intros _. apply allM_out_pieces.
Qed.

Lemma allM_stdout_exit_flush : allM (stdout_exit_flush get_so set_so).
Proof.
  unfold stdout_exit_flush, rd_so. repeat (first [ apply allM_stdout_writefn | allM_step ]).
Qed.

Lemma allM_stderr_pieces : forall ps buf, allM (stderr_pieces (St := St) buf ps).
Proof.
  induction ps as [|p ps IH]; intros buf; cbn [stderr_pieces]; [apply allM_mret|].
  destruct (INTERNAL_BUFSIZ - zlength buf <? zlength p).
  - apply allM_mbind; [apply allM_stdio_writev; auto|]. intros _. apply IH.
  - apply IH.
Qed.

Lemma allM_stderr_fprintf : forall ps, allM (stderr_fprintf (St := St) ps).
Proof.
  intros ps. unfold stderr_fprintf. apply allM_mbind; [apply allM_stderr_pieces|]. intros buf.
  apply allM_stdio_writev. auto.
Qed.

Lemma allM_stderr_fwrite : forall s, allM (stderr_fwrite (St := St) s).
Proof.
  intros s. unfold stderr_fwrite. destruct (0 <? zlength s); [apply allM_stdio_writev; auto| apply allM_mret].
Qed.

Lemma allM_s_diag : forall d, allM
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.s_diag (St := St) d).
Proof.
  intros d. destruct d; cbn
    [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.s_diag];
    first [apply allM_stderr_fprintf| apply allM_stderr_fwrite].
Qed.

Lemma allM_exit_model : forall code,
  allM (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.exit_model
          (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.io_S get_so set_so) code).
Proof.
  intros code. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.exit_model.
  apply allM_mbind; [apply allM_stdout_exit_flush|]. intros _. apply allM_msys. cbn [io_ok]. exact I.
Qed.

End Stdio.
