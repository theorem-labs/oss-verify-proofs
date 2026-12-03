(* SPDX-License-Identifier: MIT *)
(** * D_topGOkr — [T_gz]'s exit fact with the exit set narrowed to [Exits.ok_or_refused]

    GzBDrv/D_topG's [T_gz_exits] states [exits_in AnyExit.codes (T_gz rc_of fs_of argv FS)].  Its proof reads
    the exit status off [gz_ctrace_code], which already says that the status is 0 or 2.  [T_gz_exits_okr] is the
    same proof with the exit set [Exits.ok_or_refused] (0 and 2) of the repository's statements. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Frame Cells Step Arr Exec ImageA RzCPS NodesA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Prelim Canon Stdio Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface D_iface D_defs D_kit D_libiface D_clx D_trdefs D_trpro.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import SoLines.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzAT Require Import RzMustExitA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBDrv Require Import DrvT DrvDefs D_mainG D_fileG.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBDrv Require Import D_topG.
From OSSVerify.Core Require Shapes.

Theorem T_gz_exits_okr : forall rc_of fs_of argv FS,
  exits_in OSSVerify.Core.Shapes.Exits.ok_or_refused (T_gz rc_of fs_of argv FS).
Proof.
  intros rc_of fs_of argv FS tr code f HT Hin. unfold T_gz, gz_events in HT.
  destruct (ct_events_in _ _ _ (is_prefix_in _ _ _ HT Hin)) as [(fd & b & E)|E]; [discriminate E|].
  injection E as -> _. unfold OSSVerify.Core.Shapes.Exits.ok_or_refused.
  destruct (gz_ctrace_code rc_of fs_of (argv_Z argv) FS) as [-> | ->]; cbn [In]; [left | right; left];
    reflexivity.
Qed.
