(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (STACK_SPAN as the guaranteed stack span and the string-end bounds below USTACK_TOP). *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/D_defs.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 36 of its 45 lines of code are new or changed and 270 lines of the source are left out. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import ZApi ZApiC ZHarnessC ZInstC.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface Zlib_iface ZA_kit Z_dimgA Z_zriA Z_cboundA Z_trees_iface Z_trees_closedA
     Zg_dinit_ifaceGA Zg_dinitGA3 Zg_defl_iface2A Zg_defl_closed2A Zg_dend2A Z_iinitA2 Zg_infl_ifaceA Zg_zlib_infl_closedA
     Zc_zrdA Zc_iendA Zc_iface.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition zlib_okC (RT : rt_sig) : Prop :=
  compressBound_stmtA
  /\ (forall lv, 0 <= lv <= 9 -> deflateInit_cpsG RT lv ZC_VERSION_C)
  /\ deflate_in_cpsG2 RT
  /\ deflateEnd_cpsA2 RT RCA
  /\ inflateInit_cpsA RT RCA
  /\ inflate_cpsG RT RCA
  /\ inflateEnd_cpsX RT RCA.

Section WithRT.
Variable RT : rt_sig.
Hypothesis RC : rt_contracts RT.
Hypothesis AXF : art_xfacts RT.
Let AF : art_facts RT := rc_facts RT RC.

Lemma deflateInit_closedC : forall lv, 0 <= lv <= 9 -> deflateInit_cpsG RT lv ZC_VERSION_C.
Proof.
  intros lv Hlv.
  exact (deflateInit_proofGA RT AF AXF (rc_malloc RT RC) (rc_asan_memset RT RC) (tr_init_closedA RT RC) lv Hlv ZC_VERSION_C
           ltac:(unfold ZC_VERSION_C; lia) ltac:(unfold ZC_VERSION_C, ZA_SEGTOP; lia) ltac:(reflexivity)).
Qed.

Lemma deflate_in_closedC : deflate_in_cpsG2 RT.
Proof. exact (deflate_in_closedG2 RT RC). Qed.

Lemma deflateEnd_closedC : deflateEnd_cpsA2 RT RCA.
Proof. exact (deflateEnd_proofA2X RT AF AXF (rc_free RT RC) RCA zr_dCA_shape). Qed.

Lemma inflateInit_closedC : inflateInit_cpsA RT RCA.
Proof. exact (inflateInit_proofA RT AF (rc_malloc RT RC) (rc_asan_memset RT RC) RCA RCA_i). Qed.

Lemma inflate_closedC : inflate_cpsG RT RCA.
Proof. exact (inflate_closedG RT RC RCA RCA_i). Qed.

Lemma inflateEnd_closedC : inflateEnd_cpsX RT RCA.
Proof. exact (inflateEnd_proofX RT AF AXF (rc_free RT RC) RCA RCA_i). Qed.

Theorem zlib_closedC_of : zlib_okC RT.
Proof.
  split; [exact compressBound_proofA|]. split; [exact deflateInit_closedC|]. split; [exact deflate_in_closedC|].
  split; [exact deflateEnd_closedC|]. split; [exact inflateInit_closedC|]. split; [exact inflate_closedC| exact inflateEnd_closedC].
Qed.
End WithRT.
