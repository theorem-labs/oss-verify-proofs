(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/example_small_fuzzer. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface Zlib_iface Z_defl_iface Z_trees_iface ZA_kit Z_zrdA Z_zriA
     Z_cboundA Z_trees_closedA Zlib_defl_closedA Z_iinitA2 Z_iendA.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Zg_infl_ifaceA Zg_zlib_infl_closedA Zg_infl_bridgeA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition RA : zrepsA :=
  mkZrepsA Z_zrdA.zr_dA Z_zriA.zr_iA Z_zrdA.zr_dA_frame Z_zriA.zr_iA_frame Z_zrdA.zr_dA_stream Z_zriA.zr_iA_stream.

Section WithRT.
Variable RT : rt_sig.
Hypothesis RC : rt_contracts RT.
Hypothesis AXF : art_xfacts RT.
Let AF : art_facts RT := rc_facts RT RC.

Lemma inflate_closedA : forall R : zrepsA, Zlib_iface.zr_iA R = Z_zriA.zr_iA -> inflate_cpsA RT R.
Proof.
  intros R ER.
  pose proof AF as AF0.
  assert (G : Zg_infl_ifaceA.inflate_cpsG RT R) by (eapply Zg_zlib_infl_closedA.inflate_closedG; eassumption).
  eapply Zg_infl_bridgeA.inflate_cpsA_of_G; eassumption.
Qed.


Theorem zlib_closedA_of : zlib_okA RT RA.
Proof.
  pose proof AF as AF0.
  pose proof (rc_malloc RT RC) as MALLOC. pose proof (rc_asan_memset RT RC) as MSET. pose proof (rc_free RT RC) as FREE.
  assert (TI : tr_init_cpsA RT) by (first [exact (tr_init_closedA RT RC) | exact (tr_init_closedA RT)]).
  assert (TB : tr_flush_bits_stmtA RT) by (first [exact (tr_flush_bits_closedA RT RC) | exact (tr_flush_bits_closedA RT)]).
  assert (TK : tr_flush_block_cpsE RT) by (first [exact (tr_flush_block_closedA RT RC) | exact (tr_flush_block_closedA RT)]).
  assert (ED : Zlib_iface.zr_dA RA = Z_zrdA.zr_dA) by reflexivity.
  assert (EI : Zlib_iface.zr_iA RA = Z_zriA.zr_iA) by reflexivity.
  assert (D4 : compressBound_stmtA /\ deflateInit_cpsA RT RA /\ deflate_cpsA RT RA /\ deflateEnd_cpsA RT RA)
    by (eapply zlib_defl_ofA; eassumption).
  destruct D4 as (CB & DI & DF & DE).
  assert (II : inflateInit_cpsA RT RA) by (eapply inflateInit_proofA; eassumption).
  assert (IE : inflateEnd_cpsA RT RA) by (eapply inflateEnd_proofA; eassumption).
  unfold zlib_okA. split; [exact CB|]. split; [exact DI|]. split; [exact DF|]. split; [exact DE|].
  split; [exact II|]. split; [exact (inflate_closedA RA EI)|]. exact IE.
Qed.
End WithRT.
