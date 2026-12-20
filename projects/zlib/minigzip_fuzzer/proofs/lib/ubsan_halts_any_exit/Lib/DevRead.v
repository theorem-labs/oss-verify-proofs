(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: the answers of read and lseek on the /dev/null and /dev/urandom fds. *)

(** * DevRead: what lps answers a read or an lseek on a device fd ([FdDevNull], [FdUrandom]).
    - [read_devnull_outcome]: a readable /dev/null fd answers 0 and changes nothing; a write-only one -EBADF.
    - [read_dev_ebadf_outcome]: a write-only /dev/urandom fd answers -EBADF.
    - [read_urandom_outcome]: a readable /dev/urandom fd, on an infinite declared stream and a writable
      destination of the whole clamped count, answers [k] bytes from the front of the stream, where [k] is the
      clamped count or a page multiple below it, and advances the stream past them.
    - [lseek_dev_outcome]: lseek on either device answers 0 for every whence up to SEEK_MAX. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Monad Specs.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Fs Require Import Open Namei File ReadWrite.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import RelSpec.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Ltac sys_unfold_dev := unfold set_urandom in *; sys_unfold.

Lemma read_devnull_outcome : forall fd buf count i m o rd wr,
  fd_lookup (m_fds m) fd = Some (FdDevNull rd wr) ->
  access_okb buf (bv_unsigned count) = true ->
  read_spec fd buf count i m o <->
  o = Ok (mkEffect (if rd then Z_to_bv 64 0 else errno_ret EBADF) [] []) m [].
Proof.
  intros fd buf count i m o rd wr Hlk Hacc. unfold read_spec. sys_unfold_dev.
  split.
  - destruct o as [x m' evs|]; intros H; inv_sys; rewrite Hlk in *; destruct rd; cbn [negb] in *;
      rewrite ?Hacc in *; cbn [negb] in *; inv_sys; reflexivity.
  - intros ->. eexists _, _, _, _. split; [reflexivity|]. split; [|reflexivity].
    eexists _, _, _, _. split; [reflexivity|]. rewrite Hlk. destruct rd; cbn [negb]; [rewrite Hacc; cbn [negb]|];
      split; reflexivity.
Qed.

Lemma read_dev_ebadf_outcome : forall fd buf count i m o wr,
  fd_lookup (m_fds m) fd = Some (FdUrandom false wr) ->
  read_spec fd buf count i m o <-> o = Ok (mkEffect (errno_ret EBADF) [] []) m [].
Proof.
  intros fd buf count i m o wr Hlk. unfold read_spec. sys_unfold_dev.
  split.
  - destruct o as [x m' evs|]; intros H; inv_sys; rewrite Hlk in *; cbn [negb] in *; inv_sys; reflexivity.
  - intros ->. eexists _, _, _, _. split; [reflexivity|]. split; [|reflexivity].
    eexists _, _, _, _. split; [reflexivity|]. rewrite Hlk. cbn [negb]. split; reflexivity.
Qed.

Lemma read_urandom_outcome : forall fd buf count i m o wr w1 wn,
  fd_lookup (m_fds m) fd = Some (FdUrandom true wr) ->
  access_okb buf (bv_unsigned count) = true ->
  w_is0 count = false ->
  stream_infinite (m_urandom m) ->
  read_bytes_map (in_wmem i) buf (Z_to_bv 64 1) = Some w1 ->
  read_bytes_map (in_wmem i) buf (Z_to_bv 64 (rw_count_clamp count)) = Some wn ->
  read_spec fd buf count i m o <->
  exists k, (k = rw_count_clamp count \/ random_page_stopb (rw_count_clamp count) k = true) /\
    o = Ok (mkEffect (len_word (fst (stream_take_z (m_urandom m) k))) [(buf, fst (stream_take_z (m_urandom m) k))] [])
           (with_urandom (snd (stream_take_z (m_urandom m) k)) m) [].
Proof.
  intros fd buf count i m o wr w1 wn Hlk Hacc Hz Hinf H1 Hn.
  assert (Hn0 : (0 <= rw_count_clamp count)%Z).
  { unfold rw_count_clamp. pose proof (bv_unsigned_in_range 64 count). unfold MAX_RW_COUNT. lia. }
  pose proof (stream_take_z_infinite_length _ _ Hinf Hn0) as Hlen.
  assert (Hlw : len_word (fst (stream_take_z (m_urandom m) (rw_count_clamp count))) = Z_to_bv 64 (rw_count_clamp count)).
  { unfold len_word. rewrite Hlen. reflexivity. }
  assert (Heq : Z.eqb (Z.of_nat (length (fst (stream_take_z (m_urandom m) (rw_count_clamp count))))) (rw_count_clamp count) = true).
  { rewrite Hlen. apply Z.eqb_refl. }
  unfold read_spec, read_urandom. sys_unfold_dev.
  split.
  - destruct o as [x m' evs|]; intros H; inv_sys; rewrite Hlk in *; cbn [negb] in *; rewrite Hacc in *;
      cbn [negb] in *; rewrite Hz in *; rewrite H1 in *; rewrite Heq in *; cbn [negb] in *;
      rewrite Hlw in *; rewrite Hn in *; inv_sys;
      match goal with |- context [with_urandom (snd (stream_take_z _ ?K)) _] => exists K end;
      (split; [first [left; reflexivity | right; assumption] | reflexivity]).
  - intros (k & Hk & ->). eexists _, _, _, _. split; [reflexivity|]. split; [|reflexivity].
    eexists _, _, _, _. split; [reflexivity|]. rewrite Hlk. cbn [negb]. rewrite Hacc. cbn [negb].
    rewrite Hz, H1, Heq. cbn [negb]. rewrite Hlw, Hn.
    split; [|reflexivity]. exists k, m, (@nil event), (@nil event).
    split; [exists k; split; [exact Hk|reflexivity]|]. split; [|reflexivity].
    exists tt, (with_urandom (snd (stream_take_z (m_urandom m) k)) m), (@nil event), (@nil event).
    split; [reflexivity|]. split; reflexivity.
Qed.

Lemma lseek_dev_outcome : forall fd off whence i m o e,
  fd_lookup (m_fds m) fd = Some e ->
  (bv_unsigned whence <= SEEK_MAX)%Z ->
  match e with FdDevNull _ _ | FdUrandom _ _ => True | _ => False end ->
  lseek_spec fd off whence i m o <-> o = Ok (mkEffect (Z_to_bv 64 0) [] []) m [].
Proof.
  intros fd off whence i m o e Hlk Hw He. unfold lseek_spec. sys_unfold_dev.
  assert (Hw' : (SEEK_MAX <? bv_unsigned whence)%Z = false) by (apply Z.ltb_ge; exact Hw).
  split.
  - destruct o as [x m' evs|]; intros H; inv_sys; rewrite Hlk in *; rewrite Hw' in *;
      destruct e; try contradiction; inv_sys; reflexivity.
  - intros ->. eexists _, _, _, _. split; [reflexivity|]. rewrite Hlk, Hw'.
    destruct e; try contradiction; split; reflexivity.
Qed.
