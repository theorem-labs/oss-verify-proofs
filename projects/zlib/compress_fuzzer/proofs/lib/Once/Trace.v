(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/compress_fuzzer. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/ubsan_halts_any_exit/Spec/Canon.v of this fuzz target, with its module paths changed. *)
(* Modified by Theorem Labs, 2027-01: made from
   projects/zlib/compress_fuzzer/proofs/lib/asan_ubsan_halts_any_exit/Spec/Canon.v, SHA-256
   e18d103ad59e92542c189962e10f2001dededdfab90b2e65bb39f4b7e3137f22 and
   projects/zlib/compress_fuzzer/proofs/lib/asan_ubsan_halts_any_exit/Spec/Prelim.v, SHA-256
   f533c855ecb8806cef7bec58082262f4b7b8ce7878832f2727622c1c6d7b9dbf and
   projects/zlib/compress_fuzzer/proofs/lib/asan_ubsan_halts_any_exit/Spec/Prog.v, SHA-256
   63a161bd8d5847b7fe5cd08629c4eea3011a3cd627d4be3762aec3c4fe8d489b: zeros, cfg_len, wr and wrs are zeros_out,
   cfg_len, evw and evws of Canon.v, zlen, at_z and str are zlength, znth and str of Prelim.v, and args_Z is argv_Z of
   Prog.v; the other eight definitions say what those of Canon.v say, without the case of a failed check; the rest of
   the three files is left out. *)
(** * Once.Trace: what the fuzz target writes and how it exits, in the types of the model of Linux alone

    Each folder of this library proves its runs against the trace set [Spec.Canon.canonT] of its own models.  [run_T] is
    the same set, said without a type of any of these folders ([Once.SameTrace.canonT_same] of each folder that needs
    it).  So a theorem about the plain program that is proved in one folder serves the theorems of the others.

    The fuzz target has a check that exits with another code when it fails.  It never fails ([TargetSafeR.NoCkFail]),
    so [run_ev] has no such case. *)
From Stdlib Require Import ZArith List Bool String Ascii.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Uapi.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition zlen {A} (l : list A) : Z := Z.of_nat (length l).
Definition at_z (l : list Z) (i : Z) : Z := if i <? 0 then 0 else nth (Z.to_nat i) l 0.
Definition str (s : string) : list Z := map (fun a => Z.of_N (N_of_ascii a)) (list_ascii_of_string s).
Definition args_Z (argv : list (list byte)) : list (list Z) := map (map bv_unsigned) argv.

Definition wr (fd : Z) (bs : list Z) : list event := map (fun b => WriteEv (Z_to_bv 64 fd) (Z_to_bv 8 b)) bs.
Fixpoint wrs (cs : list (Z * list Z)) : list event :=
  match cs with
  | [] => []
  | [c] => wr (fst c) (snd c)
  | c :: cs' => wr (fst c) (snd c) ++ wrs cs'
  end.
Definition ends (cs : list (Z * list Z)) (code : Z) (fs : Fs) : list event := wrs cs ++ [ExitEv (Z_to_bv 64 code) fs].

Definition cfg_len (data : list Z) : Z := Z.land (at_z data 0 + at_z data 1 * 256) 0x7fff.
Definition cfg_calls (data : list Z) : nat := Z.to_nat (Z.land (if 0 <? cfg_len data then at_z data 2 else 0) 3 + 1).
Definition zeros (calls : nat) : list Z := concat (repeat [48; 10] calls).
Definition chunks (calls : nat) : list (Z * list Z) :=
  match calls with
  | O => []
  | S k => [(2, []); (1, [48; 10])] ++ repeat (2, []) k ++ [(1, zeros k)]
  end.

Definition file_ev (fs : Fs) (data : list Z) : list event :=
  if 67108864 <=? zlen data then ends [(2, str "cli: input >= 67108864 bytes, refused" ++ [10])] 2 fs
  else if zlen data <? 6 then ends [(2, str "cli: input shorter than header" ++ [10])] 2 fs
  else if zlen data <? 6 + cfg_len data then ends [(2, str "cli: config_len overruns input" ++ [10])] 2 fs
  else ends (chunks (cfg_calls data)) 0 fs.

Definition cannot_open (path : list Z) (fs : Fs) : list event :=
  ends [(2, str "cli: cannot open " ++ path ++ [10])] 2 fs.
Definition path_ev (path : list Z) (fs : Fs) : list event :=
  if (path_max <=? length (map (Z_to_bv 8) path))%nat then cannot_open path fs
  else match map (Z_to_bv 8) path with
       | [] => cannot_open path fs
       | b :: p => if path_eqb (b :: p) dot_path then ends [(2, str "cli: read error on " ++ path ++ [10])] 2 fs
                   else match fs_lookup fs (b :: p) with
                        | None => cannot_open path fs
                        | Some data => file_ev fs (map bv_unsigned data)
                        end
       end.

(** The events of a whole run.  [ok]: whether the open system call succeeds where the file is there. *)
Definition run_ev (argv : list (list byte)) (fs : Fs) (ok : bool) : list event :=
  let av := args_Z argv in
  if negb (Z.of_nat (length av) =? 2) then ends [(2, str "usage: " ++ nth 0 av [] ++ str " INPUT" ++ [10])] 2 fs
  else if ok then path_ev (nth 1 av []) fs else cannot_open (nth 1 av []) fs.

(** The trace set of a run: every prefix of the events of one of the two cases. *)
Definition run_T (argv : list (list byte)) (fs : Fs) (tr : list event) : Prop :=
  exists ok, is_prefix tr (run_ev argv fs ok).
