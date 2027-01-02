(* SPDX-License-Identifier: MIT *)
(** * GzADrv.DrvT — gzio_fuzzer's run trace set on the patched ASan image

    The driver is compress's cli.o, so the trace set is Spec/Canon's [ctrace_of] with gzio's harness in the file
    branch, read off the model:
    - each harness call prints [dec_line rc] (GzioHarness: "0\n" or "-1\n"); the first line is written at once
      (stdout is no tty, so the line buffer goes off at the first "\n"), the later ones stay in the buffer until
      the exit flush (compress's [call_chunks] with [M = []] and gzio's lines);
    - a call's result and the file system it leaves are functions of the input and the file system it starts on
      ((A1)): [rc_of d FS] and [fs_of FS] (at the instance, GzM/MUniqH's [call_abs] and [fs_end]); the file system
      threads from call to call, and the exit event carries the last one;
    - at forced_only the driver's own open of an existing file has no refused branch, so only canonT's
      [ok = true] alternative is left. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Canon Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzH Require Import GzioHarness.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section DrvT.
(** One call's result from its payload and starting file system, and the file system it leaves. *)
Variable rc_of : list Z -> Fs -> Z.
Variable fs_of : Fs -> Fs.

(** The file system after [n] calls. *)
Fixpoint fs_iter (n : nat) (FS : Fs) : Fs := match n with O => FS | S n' => fs_iter n' (fs_of FS) end.

(** The lines of [n] calls from [FS], each at the file system the earlier calls left. *)
Fixpoint gz_lines (d : list Z) (n : nat) (FS : Fs) : list Z :=
  match n with O => [] | S n' => dec_line (rc_of d FS) ++ gz_lines d n' (fs_of FS) end.

(** stdout's writes: the first call's line at once, the others at the exit flush. *)
Definition gz_call_chunks (d : list Z) (calls : nat) (FS : Fs) : list (Z * list Z) :=
  match calls with
  | O => []
  | S k => [(1, dec_line (rc_of d FS)); (1, gz_lines d k (fs_of FS))]
  end.

(** The file branch: compress's header checks, then the calls; the trace and the exit's file system. *)
Definition gz_file_trace (data : list Z) (FS : Fs) : ctrace * Fs :=
  let len := zlength data in
  if 67108864 <=? len then (mkCT 2 msg_too_big 2, FS)
  else if len <? 6 then (mkCT 2 msg_short_hdr 2, FS)
  else if len <? 6 + cfg_len data then (mkCT 2 msg_cfg_overrun 2, FS)
  else (mkCTc (gz_call_chunks (payload_of data) (cfg_calls data) FS) 0, fs_iter (cfg_calls data) FS).

(** The driver's branches (Spec/Canon's [ctrace_of] at [ok = true]). *)
Definition gz_ctrace_of (argv : list (list Z)) (FS : Fs) : ctrace * Fs :=
  if negb (Z.of_nat (length argv) =? 2) then (mkCT 2 (msg_usage (nth 0 argv [])) 2, FS)
  else
    let path := nth 1 argv [] in
    match open_class path FS with
    | OCFail => (mkCT 2 (msg_cannot_open path) 2, FS)
    | OCDir => (mkCT 2 (msg_read_error path) 2, FS)
    | OCFile data => gz_file_trace (map bv_unsigned data) FS
    end.

Definition gz_events (r : ctrace * Fs) : list event := ct_events (snd r) (fst r).

(** DRV's trace set: the prefixes of the one run. *)
Definition T_gz (argv : list (list byte)) (FS : Fs) : list event -> Prop :=
  fun tr => is_prefix tr (gz_events (gz_ctrace_of (argv_Z argv) FS)).

Lemma gz_file_trace_code : forall data FS,
  ct_code (fst (gz_file_trace data FS)) = 0 \/ ct_code (fst (gz_file_trace data FS)) = 2.
Proof.
  intros data FS. unfold gz_file_trace. repeat match goal with |- context [if ?c then _ else _] => destruct c end;
    cbn; auto.
Qed.

End DrvT.
