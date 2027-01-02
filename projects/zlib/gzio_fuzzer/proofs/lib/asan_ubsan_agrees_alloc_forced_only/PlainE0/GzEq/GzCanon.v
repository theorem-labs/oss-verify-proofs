(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/Spec/Canon.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67; 44 of its 77 lines of code are new or changed and 55 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: made from lib/ubsan_agrees_alloc_forced_only/PlainE0/GzEq/GzCanon.v of this fuzz target, with its module paths changed; 7 of its 80 lines of code are new or changed and 4 lines of the source are left out. *)

From Stdlib Require Import ZArith List Lia Bool String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Uapi.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import Gz.GzDefs Gz.GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzH.GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import PlainE0.GzEq.GzRef.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition evw (fd : Z) (bs : list Z) : list event :=
  map (fun b => WriteEv (Z_to_bv 64 fd) (Z_to_bv 8 b)) bs.

Definition evws (cs : list (Z * list Z)) : list event := concat (map (fun c => evw (fst c) (snd c)) cs).

(** A canonical trace: what is written (fd, bytes) in order, the exit code, the file system at the exit. *)
Record ctraceG : Type := mkCTG { cg_out : list (Z * list Z); cg_code : Z; cg_fs : Fs }.

Definition cg_events (ct : ctraceG) : list event :=
  evws (cg_out ct) ++ [ExitEv (Z_to_bv 64 (cg_code ct)) (cg_fs ct)].

(** The driver's messages (the source's driver, as in compress's Spec/Canon.v). *)
Definition msg_usage (argv0 : list Z) : list Z := str "usage: " ++ argv0 ++ str " INPUT" ++ [10].
Definition msg_cannot_open (path : list Z) : list Z := str "cli: cannot open " ++ path ++ [10].
Definition msg_read_error (path : list Z) : list Z := str "cli: read error on " ++ path ++ [10].
Definition msg_too_big : list Z := str "cli: input >= 67108864 bytes, refused" ++ [10].
Definition msg_short_hdr : list Z := str "cli: input shorter than header" ++ [10].
Definition msg_cfg_overrun : list Z := str "cli: config_len overruns input" ++ [10].

(** The input file's header: the config word, its length field, the calls, the payload. *)
Definition cfg_word (data : list Z) : Z := znth data 0 + znth data 1 * 256.
Definition cfg_len (data : list Z) : Z := Z.land (cfg_word data) 0x7fff.
Definition cfg_calls (data : list Z) : nat :=
  let cfg := if 0 <? cfg_len data then znth data 2 else 0 in
  Z.to_nat (Z.land cfg 3 + 1).
Definition payload_of (data : list Z) : list Z := skipn (Z.to_nat (6 + cfg_len data)) data.

(** The adapter's verdict and the driver's exit code. *)
Definition bad_of (rcs : list Z) : bool := existsb (fun r => negb ((r =? 0) || (r =? -1))) rcs.
Definition exit_of (data rcs : list Z) : Z :=
  if Z.testbit (cfg_word data) 15 then 0 else if bad_of rcs then 78 else 0.

(** lps's three standard channels, the fd table when the harness starts (the driver closed its input). *)
Definition fds_std : list (word * FdEntry) :=
  [ (Z_to_bv 64 0, FdChannel (Z_to_bv 64 0));
    (Z_to_bv 64 1, FdChannel (Z_to_bv 64 1));
    (Z_to_bv 64 2, FdChannel (Z_to_bv 64 2)) ].

(** What the driver's open finds (compress's [open_class]). *)
Inductive oclass : Type := OCFail | OCDir | OCFile (data : list byte).

Definition open_class (path : list Z) (fs : Fs) : oclass :=
  let p := map (Z_to_bv 8) path in
  if (path_max <=? length p)%nat then OCFail
  else match p with
       | [] => OCFail
       | _ :: _ => if path_eqb p dot_path then OCDir
                   else match fs_lookup fs p with
                        | None => OCFail
                        | Some data => OCFile data
                        end
       end.

Section Canon.
Context {RIS : Type}.
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable ri_init2 : M RSt (RIS + Z).
Variable ri_inflate : RIS -> list Z -> Z -> M RSt (RIS * Z * list Z * Z * option (list Z)).  (* 1.4: monadic (GzRef) *)
Variable ri_reset : RIS -> RIS.
Variable ri_end : RIS -> M RSt Z.
Variable gfuel : nat.

Local Notation calls := (gz_calls strerror vsnprintf ri_init2 ri_inflate ri_reset ri_end gfuel).

(** The input file's bytes [data], the file system [fs], the refusal word [w]. *)
Definition file_traceG (data : list Z) (fs : Fs) (w : list bool) : option ctraceG :=
  let len := zlength data in
  if 67108864 <=? len then Some (mkCTG [(2, msg_too_big)] 2 fs)
  else if len <? 6 then Some (mkCTG [(2, msg_short_hdr)] 2 fs)
  else if len <? 6 + cfg_len data then Some (mkCTG [(2, msg_cfg_overrun)] 2 fs)
  else match calls (payload_of data) (cfg_calls data) fds_std fs w with
       | Some (rcs, _, fs', _) => Some (mkCTG [(1, concat (map dec_line rcs))] (exit_of data rcs) fs')
       | None => None
       end.

(** [ok]: the driver's open of argv[1] is answered (false: refused). *)
Definition ctraceG_of (argv : list (list Z)) (fs : Fs) (ok : bool) (w : list bool) : option ctraceG :=
  if negb (Z.of_nat (length argv) =? 2) then Some (mkCTG [(2, msg_usage (nth 0 argv []))] 2 fs)
  else
    let path := nth 1 argv [] in
    match (if ok then open_class path fs else OCFail) with
    | OCFail => Some (mkCTG [(2, msg_cannot_open path)] 2 fs)
    | OCDir => Some (mkCTG [(2, msg_read_error path)] 2 fs)
    | OCFile data => file_traceG (map bv_unsigned data) fs w
    end.

(** THE CANONICAL SPEC: the traces gzio_fuzzer may show on [argv] and [fs] at the row's configuration. *)
Definition canonG (argv : list (list Z)) (fs : Fs) : list event -> Prop :=
  fun tr => exists ok w ct, ctraceG_of argv fs ok w = Some ct /\ is_prefix tr (cg_events ct).



(** Every path the driver leaves before the harness writes no file. *)

End Canon.

Example msg_usage_ex : msg_usage (str "prog") = str "usage: prog INPUT" ++ [10].
Proof. vm_compute. reflexivity. Qed.
