(** * MgP.MgProg — minigzip_fuzzer's program model on the instance's state (            , 2026-11-03; TL 18:14Z item 3)

    GzInst/GzProg's program shape ([Spec.Prog.prog_with]: startup, [Spec.Driver.main_model], [exit_model]) with the
    harness's run left as a parameter ([prog_with_r] / [prog_r]: gzio's [prog_with_g] / [prog_g] are these at
    GzProg's [run_g], by reflexivity), and minigzip's run:
    - [target_run_mg]: the OSS-Fuzz adapter (the same driver code as gzio's,         18:16Z): one malloc of the payload
      (none for an empty one), then (cfg & 3) + 1 calls of LLVMFuzzerTestOneInput, each followed by its "%d\n"
      line ([GzioHarness.dec_line]), then the free; 2 when the malloc fails, 78 when a call returned neither 0 nor -1.
      It is [GzioHarness.target_run]'s text with        's [MgHarness.mg_fuzz_one] for gzio's [fuzz_one];
    - [run_mg cfg payload]: [main_model]'s [run] (the config byte, then the payload), as [GzProg.run_g];
    - [prog_with_mg] / [prog_mg]: the program. NEW. *)

From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import MState ITree Nodes Decode Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad Stdio Driver Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzProg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Section ProgR.
Context {CE__ : Ceiling}.
Variable run : Z -> list Z -> M GSt Z.

(** GzProg's [prog_with_g] / [prog_g] with the harness's run as a parameter. *)
Definition prog_with_r (rstage : Z) (argv : list (list Z)) : M GSt Empty_set :=
  mbind startup_g (fun _ =>
  mbind (main_model io_g drv_malloc_g drv_free_g rstage (fun _ => mret tt) run (mret 0) argv) (fun code =>
  exit_model io_g code)).

Definition prog_r (segs : list Segment) (rstage : Z) (mo : Model) (argv : list (list byte)) : itree node (exc unit) :=
  ebind (prog_with_r rstage (argv_Z argv) (gs_init segs mo)) (fun p => match fst p : Empty_set with end).
End ProgR.

(** gzio's program is the parametric one at its run. *)
Lemma prog_with_g_r : forall {CE__ : Ceiling} {DS IS} (gops : gz_ops (M GSt) gptr DS IS) hops gfuel rstage argv,
  prog_with_g gops hops gfuel rstage argv = prog_with_r (run_g gops hops gfuel) rstage argv.
Proof. reflexivity. Qed.

Section MgProg.
Context {CE__ : Ceiling}.
Context {DS IS : Type}.
Variable gops : gz_ops (M GSt) gptr DS IS.
Variable gfuel : nat.
Variable strerror : Z -> list Z.
(** the adapter's output line (gzio's [h_stdout]) *)
Variable out : list Z -> M GSt unit.

(** The calls, each judged: [bad] once a call returned anything but 0 or -1 (GzioHarness.run_calls). *)
Fixpoint run_calls_mg (d : list Z) (n : nat) (bad : bool) : M GSt bool :=
  match n with
  | O => mret bad
  | S n' =>
      mbind (mg_fuzz_one gops gfuel strerror d) (fun rc' =>
      mbind (out (dec_line rc')) (fun _ =>
      run_calls_mg d n' (bad || negb ((rc' =? 0) || (rc' =? -1)))))
  end.

(** The adapter (GzioHarness.target_run). *)
Definition target_run_mg (d : list Z) (cfg : list Z) : M GSt Z :=
  let c := match cfg with [] => 0 | b :: _ => b end in
  let calls := Z.to_nat (Z.land c 3 + 1) in
  mbind (if zlen d =? 0 then mret (Some None)
         else mbind (gmalloc gops (zlen d)) (fun p => mret (match p with None => None | Some q => Some (Some q) end)))
    (fun a =>
  match a with
  | None => mret 2
  | Some owned =>
      mbind (run_calls_mg d calls false) (fun bad =>
      mbind (gfree gops owned) (fun _ =>
      mret (if bad then 78 else 0)))
  end).

Definition run_mg (cfg : Z) (payload : list Z) : M GSt Z := target_run_mg payload [cfg].

Definition prog_with_mg (rstage : Z) (argv : list (list Z)) : M GSt Empty_set := prog_with_r run_mg rstage argv.

Definition prog_mg (segs : list Segment) (rstage : Z) (mo : Model) (argv : list (list byte)) : itree node (exc unit) :=
  prog_r run_mg segs rstage mo argv.
End MgProg.
