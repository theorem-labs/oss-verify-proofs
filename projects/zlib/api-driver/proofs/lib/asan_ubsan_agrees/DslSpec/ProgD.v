(* [comment removed for export]










 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Exec ITree Nodes Decode Image InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad STree Malloc Stdio PState Driver Prog.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DriverD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Export DslZlibD.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section ProgD.
  (** the abstract target actions at THE instance (Spec/PState, musl allocator, musl stdout) *)
  Variable zstepD : N -> MD PState bptr zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.

  (** target_alloc_init ; target_run ; target_alloc_count — DslSpec/DriverD's [runD] *)
  Definition runDP : Z -> list Z -> list Z -> Monad.M PState (Z * Z) :=
    runD_zlibP zstepD zkill_def zkill_inf zser_def zser_inf.

  (** [rs] = the image's [read_stage] address (cli.c's static 64 KiB read buffer) *)
  Definition prog_withD (rs : Z) (argv : list (list Z)) : Monad.M PState Empty_set :=
    Monad.mbind Prog.startup (fun _ =>
    Monad.mbind (main_modelD Prog.io raw_malloc raw_free rs runDP argv) (fun code =>
    exit_model Prog.io code)).

  (** the itree of a whole run from the initial program state of an image occupying [reservedZ segs], grant top [atop] *)
  Definition progD_itree (segs : list Segment) (rs : Z) (argv : list (list byte)) (atop : Z) : itree node (exc unit) :=
    ebind (prog_withD rs (argv_Z argv) (ps_init (reservedZ segs) atop))
          (fun p => match fst p : Empty_set with end).

  (** in the shape of [TopLevel.prog_tree]: input only through [argv], entry only through [entry_atop en] *)
  Definition progDsl (segs : list Segment) (rs : Z) (inp : ProcInput) (en : ExecEntry) : itree node (exc unit) :=
    progD_itree segs rs (in_argv inp) (entry_atop en).
End ProgD.
