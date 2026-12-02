(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (STACK_SPAN as the guaranteed stack span and the stack-top bound from main's alignment). *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/D_file4.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 9 of its 56 lines of code are new or changed and 455 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: made from lib/asan_halts_any_exit/A/D_file4.v of this fuzz target, with its module paths changed; 1 of its 55 lines of code is new or changed and 2 lines of the source are left out. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Uapi.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA Nodes RzCPS NodesA Image.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Canon Stdio Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface D_iface D_defs D_kit D_libiface D_clx D_rlkit D_loopdefs D_hdr D_trpro D_trwalk D_trdefs D_tr1 D_tr3 D_file3.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Open Scope Z_scope.


Definition cfgL (d0 d1 : byte) : Z := Z.land (bv_unsigned d0 + bv_unsigned d1 * 256) 32767.

Lemma cfg_len_cons : forall (d0 d1 : byte) (rest : list byte), cfg_len (map bv_unsigned (d0 :: d1 :: rest)) = cfgL d0 d1.
Proof. intros d0 d1 rest. reflexivity. Qed.





Lemma payload_of_cons : forall (d0 d1 : byte) (rest : list byte),
  payload_of (map bv_unsigned (d0 :: d1 :: rest)) = map bv_unsigned (skipn (Z.to_nat (6 + cfgL d0 d1)) (d0 :: d1 :: rest)).
Proof. intros d0 d1 rest. unfold payload_of. rewrite cfg_len_cons, skipn_map. reflexivity. Qed.

Lemma fd_remove_FD : forall argvb n, fd_remove (FD argvb n) (Z_to_bv 64 3) = fds0.
Proof. intros argvb n. reflexivity. Qed.

Lemma list3' : forall (l : list byte), (3 <= length l)%nat -> exists d0 d1 d2 r, l = d0 :: d1 :: d2 :: r.
Proof. intros l H. destruct l as [|d0 [|d1 [|d2 r]]]; cbn in H; try lia. do 4 eexists. reflexivity. Qed.

Section File4.
Variable RT : rt_sig.
Variable OUT_rep : stdout_st -> mem -> Prop.
Variable ERR_rep : mem -> Prop.
Variable IO_FP : list (Z * Z).
Variable XENV : mem -> Prop.
Variable XENV_FP : list (Z * Z).
Variable LIB : mem -> Prop.
Variable argvb : list (list byte).
Variable fs : Fs.
Variable data : list byte.
Hypothesis AF : art_facts RT.
Hypothesis AF_DRV : forall Σ m, ART RT Σ m -> drv_consts m.
Hypothesis CLS : close_contract RT.
Hypothesis MAL : malloc_contract_ok RT.
Hypothesis FRE : free_contract_ok RT.
Hypothesis FRN : free_null_contract_ok RT.
Hypothesis MCP : memcpy_icontract RT e_memcpy.
Hypothesis FWR : fwrite_stderr_icontract RT OUT_rep ERR_rep IO_FP.
Hypothesis FUZZ : fuzz_one_cps RT OUT_rep ERR_rep IO_FP LIB.
Hypothesis VPR : vprintf_emit0_icontract RT OUT_rep ERR_rep IO_FP.
Hypothesis EXC : exit_contract RT XENV OUT_rep ERR_rep.
Hypothesis OUT_loc : forall so, fp_local IO_FP (OUT_rep so).
Hypothesis ERR_loc : fp_local IO_FP ERR_rep.
Hypothesis XENV_loc : fp_local XENV_FP XENV.
Hypothesis LIB_loc : fp_local LIB_FP LIB.
Hypothesis IO_img : forall x, in_ranges IO_FP x -> client_static x /\ ~ drv_cell x /\ outside LIB_FP x.
Hypothesis XENV_img : forall x, in_ranges XENV_FP x -> client_static x /\ ~ drv_cell x /\ outside IO_FP x /\ outside LIB_FP x.

Hypothesis XTR : tr_xenv XENV XENV_FP.

Hypothesis CKX : ckexit_contract RT OUT_rep ERR_rep (XCB XENV XENV_FP).

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, ASTK, USTACK_TOP, RT_STACK, FUZZ_STACK, FUZZ_COST, CREDIT_DRV, g_read_stage, S_SHORT, S_OVER in *; lia.


End File4.
