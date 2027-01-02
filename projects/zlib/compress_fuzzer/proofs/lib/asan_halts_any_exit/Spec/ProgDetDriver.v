(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: module paths, names and numbers changed for zlib/compress_fuzzer. *)
(* Modified by Theorem Labs, 2027-01: 26 lemmas that no proof uses are taken out, and so is what is left of the
   section Diag; files that nothing here uses are no longer loaded. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Uapi.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Lib Require Import PropExec MState Mem ITree Nodes Decode Ceiling.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec Require Import Prelim Monad Stdio Driver Prog Canon ZApi ZHarness ZApiL ZHarnessL ZApiC ZHarnessC ZInstC.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec Require Import ProgDetIface ProgDetLogic ProgDetStdio ProgDetTarget.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec Require TargetSafeR.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Ltac splits := repeat (lazymatch goal with |- _ /\ _ => split | |- _ => fail end).

Definition diag_bytes (d : diag_msg) : list Z :=
  match d with
  | DUsage a => msg_usage a
  | DCannotOpen p => msg_cannot_open p
  | DReadError p => msg_read_error p
  | DOom => concat pieces_oom
  | DTooBig => msg_too_big
  | DShortHdr => msg_short_hdr
  | DCfgOverrun => msg_cfg_overrun
  end.

Definition diag_short (d : diag_msg) : Prop :=
  match d with DUsage a | DCannotOpen a | DReadError a => zlength a < 2^32 | _ => True end.

Lemma concat_pieces_usage : forall a, concat (pieces_usage a) = msg_usage a.
Proof. intros a. unfold pieces_usage, msg_usage. cbn [concat]. rewrite !app_nil_l, app_nil_r. reflexivity. Qed.

Definition fds_std : list (word * FdEntry) :=
  [ (Z_to_bv 64 0, FdChannel (Z_to_bv 64 0));
    (Z_to_bv 64 1, FdChannel (Z_to_bv 64 1));
    (Z_to_bv 64 2, FdChannel (Z_to_bv 64 2)) ].

Definition compat (sel : option bool) (b : bool) : Prop := forall b', sel = Some b' -> b = b'.

Definition sel_default (sel : option bool) : bool := match sel with Some b => b | None => false end.

Definition ra_trace (path : list Z) (fs : Fs) (b : bool) : ctrace :=
  match (if b then open_class path fs else OCFail) with
  | OCFail => mkCT 2 (msg_cannot_open path) 2
  | OCDir => mkCT 2 (msg_read_error path) 2
  | OCFile data => file_trace (map bv_unsigned data)
  end.

Definition capk (c : Z) : Prop := exists k, (k <= 10)%nat /\ c = 65536 * 2 ^ (Z.of_nat k).

Section ReadLoop.
Context {CE__ : Ceiling}.
Variable sel : option bool.
Variable X : list event -> Prop.
Variable rstage : Z.
Variable fs : Fs.
Variable path : list Z.
Variable tr0 : list event.

Definition Ifile (p : list byte) (data : list byte) (st : @rd_st bptr) : assnE PState :=
  fun s mo tr => exists n, rd_content st = map bv_unsigned (firstn n data) /\ (n <= length data)%nat
    /\ fd_lookup (m_fds mo) (Z_to_bv 64 3) = Some (FdFile p (Z_to_bv 64 (Z.of_nat n)))
    /\ m_fs mo = fs /\ fs_lookup fs p = Some data
    /\ Z.of_nat n <= rd_cap st /\ capk (rd_cap st) /\ ps_so s = stdout_init /\ tr = tr0.

Definition Qfile (data : list byte) (r : rd_result (ptr:=bptr)) : assnE PState :=
  fun s mo tr => m_fs mo = fs /\ ps_so s = stdout_init /\
    match r with
    | RdExit => 67108864 <= zlength data /\ tr = tr0 ++ evw 2 msg_too_big
    | RdDone _ content => content = map bv_unsigned data /\ zlength data < 67108864 /\ tr = tr0
    end.

Definition Kobs (fds : list (word * FdEntry)) (so : stdout_st) (tr1 : list event) : assnE PState :=
  fun s mo tr => m_fds mo = fds /\ m_fs mo = fs /\ ps_so s = so /\ tr = tr1.

Definition Idir (st : @rd_st bptr) : assnE PState :=
  fun s mo tr => fd_lookup (m_fds mo) (Z_to_bv 64 3) = Some FdDir /\ m_fs mo = fs /\ ps_so s = stdout_init /\ tr = tr0
                 /\ rd_content st = [] /\ rd_cap st = 65536.

Definition Qdir (r : rd_result (ptr:=bptr)) : assnE PState :=
  fun s mo tr => r = RdExit /\ m_fs mo = fs /\ ps_so s = stdout_init /\ tr = tr0 ++ evw 2 (msg_read_error path).

End ReadLoop.

Section ReadAll.
Context {CE__ : Ceiling}.
Variable sel : option bool.
Variable X : list event -> Prop.
Variable rstage : Z.
Variable fs : Fs.
Variable path : list Z.
Variable tr0 : list event.
Hypothesis Hpath : zlength path < 2^32.

Definition Qra (r : rd_result (ptr:=bptr)) : assnE PState :=
  fun s mo tr => m_fs mo = fs /\ ps_so s = stdout_init /\
    match r with
    | RdExit => exists b, compat sel b /\ tr = tr0 ++ evws (ct_chunks (ra_trace path fs b))
                          /\ ct_code (ra_trace path fs b) = 2
    | RdDone _ content => exists data, open_class path fs = OCFile data /\ content = map bv_unsigned data
                          /\ zlength data < 67108864 /\ compat sel true /\ tr = tr0
    end.

End ReadAll.

Section Main.
Context {CE__ : Ceiling}.
Variable sel : option bool.
Variable X : list event -> Prop.
Variable rstage : Z.
Variable fs : Fs.
Variable tr0 : list event.

Definition Qmain (argv : list (list Z)) (code : Z) : assnE PState :=
  fun s mo tr => exists b, compat sel b /\ code = ct_code (ctrace_of argv fs b) /\ m_fs mo = fs
     /\ zlength (so_buf (ps_so s)) < 2^62
     /\ tr ++ evw 1 (so_buf (ps_so s)) = tr0 ++ evws (ct_chunks (ctrace_of argv fs b)).

End Main.
