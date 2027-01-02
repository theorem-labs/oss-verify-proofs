(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (STACK_SPAN as the guaranteed stack span and the string-end bounds below USTACK_TOP). *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/D_defs.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 21 of its 29 lines of code are new or changed and 271 lines of the source are left out. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface InflateState InflateArms Inflate InflateFast.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_irep.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface Zlib_iface ZA_kit Z_zriA Z_infl_ifaceA Z_itabA Z_iimgA
  Z_infl_defsA Zg_infl_defsA Zg_infl_t_kitA Zg_infl_ifaceA Zg_adler32_ifaceA Zg_adler32A Zg_inffastA Zg_infl_a_storedA Zg_infl_armsA Zg_infl_arms_haveA Zg_inflate_topA Zg_updwA3 Zg_infl_arms_codeA Zg_infl_a_copyA Zg_infl_a_codelensA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section WithRT.
Variable RT : rt_sig.
Hypothesis RC : rt_contracts RT.

Let AF : art_facts RT := rc_facts RT RC.

Let INFFAST : inflate_fast_specA RT := inflate_fast_proofA RT AF.

Let ADLER32 : adler32_specA := adler32_gA.

Let CPCORE : copy_coreG RT 0 := copy_coreG_ok RT AF (rc_asan_memcpy RT RC) 0.

Let UPDW : updatewindow_cpsG RT := updatewindow_proofG RT AF (rc_malloc RT RC) (rc_asan_memcpy RT RC).

Let ITAB : inflate_table_cpsA RT := inflate_table_proofA RT AF (rc_stack_malloc_2 RT RC) (rc_asan_memset RT RC).

Let CLCORE : codelens_coreG RT 0 := codelensG_core RT AF 0 ltac:(lia) ITAB (lenG__coreC RT AF INFFAST).

Lemma arms_okG_closed : arms_okG RT 0.
Proof.
  exact (arms_okG_0 RT AF ITAB ADLER32 CLCORE CPCORE
           (aG_LEN__ok RT AF INFFAST 0) (aG_LEN_ok RT AF INFFAST 0) (aG_LENEXT_ok RT AF 0)
           (aG_DIST_ok RT AF 0) (aG_DISTEXT_ok RT AF 0) (aG_MATCH_ok RT AF 0)).
Qed.

Theorem inflate_closedG : forall R : zrepsA, Zlib_iface.zr_iA R = Z_zriA.zr_iA -> inflate_cpsG RT R.
Proof. exact (inflate_proofG RT AF (rc_stack_malloc_0 RT RC) UPDW ADLER32 arms_okG_closed). Qed.
End WithRT.
