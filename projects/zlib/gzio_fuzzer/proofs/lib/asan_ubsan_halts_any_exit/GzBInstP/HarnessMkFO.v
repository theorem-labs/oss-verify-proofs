(* SPDX-License-Identifier: MIT *)
(** * GzBInstP.HarnessMkFO — the harness's sealed mkstemp at the forced-only both (ASan + UBSan) instance; the twin
    of projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzAInstP/HarnessMkFO.v, names carried by the A-to-B name table

    GzBInstP/HarnessMkB's [gA_mkstemp_stmtA] with its trap hypothesis discharged by GzBH/MuslBridgeB's [trap_openF]:
    the halts row's configuration (forced_only_cfg), where every answer lps keeps at the openat trap is a [gnstepA]
    step.  This file builds only in the forced-only stage. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS
  ImageA Image SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface D_defs D_kit I_lift I_lkit Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzInst Require Import GzSt GzGhost.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import KitB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB WalkB IcptGz I_strrchrL.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBH Require Import HarnessPreP MuslBridgeB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBInst Require Import GzEnvB GzObsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBInstP Require Import HarnessMkB.

Section MkFO.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis SLC : strlen_icontract RT.
Hypothesis MSC : memset_icontract RT e_memset.
Hypothesis SRC : strrchr_icontract RT.
(** The runtime's model facts do not read the file system ([GzB/I_rtaGz.rta_with_fs] at RTA). *)
Hypothesis ARTW : forall Σ mo fs, ARTM RT Σ mo -> ARTM RT Σ (with_fs fs mo).

Context {CE__ : Ceiling} {DS IS : Type}.
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Z -> Z -> M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : DS -> M GSt Z.
Variable i_init2 : M GSt (IS + Z).
Variable i_inflate : IS -> list Z -> Z -> M GSt (IS * Z * list Z * Z * option (list Z)).
Variable i_reset : IS -> IS.
Variable i_end : IS -> M GSt Z.

Local Notation GOPS := (@gzops CE__ DS IS strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                          i_reset i_end).

(** GzBH/HarnessPreP's [mkstemp_stmtA] at the forced-only both instance. *)
Theorem gA_mkstemp_stmtA_fo : mkstemp_stmtA GOPS gaddr genvA gframeA gclientA clA_live clA_frames RT gnstepA MK_STK.
Proof. apply (gA_mkstemp_stmtA RT AF SLC MSC SRC (trap_openF RT AF ARTW)). Qed.

End MkFO.
