(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac ImageA.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.A Require Import RT_iface Zlib_iface Z_defl_iface Z_trees_iface ZA_kit Z_zrdA Z_zriA
     Z_cboundA Z_trees_closedA Zlib_defl_closedA Z_iinitA2 Z_iendA.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.A Require Zg_zlib_infl_closedA Zg_infl_bridgeA.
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
  exact (Zg_infl_bridgeA.inflate_cpsA_of_G RT R AF (Zg_zlib_infl_closedA.inflate_closedG RT RC R ER)).
Qed.

Theorem zlib_closedA_of : zlib_okA RT RA.
Proof.
  destruct (zlib_defl_ofA RT RC AXF (tr_init_closedA RT RC) (tr_flush_bits_closedA RT RC) (tr_flush_block_closedA RT RC)
              RA eq_refl) as (CB & DI & DF & DE).
  unfold zlib_okA. split; [exact CB|]. split; [exact DI|]. split; [exact DF|]. split; [exact DE|].
  split; [exact (inflateInit_proofA RT AF (rc_malloc RT RC) (rc_asan_memset RT RC) RA eq_refl)|].
  split; [exact (inflate_closedA RA eq_refl)|].
  exact (inflateEnd_proofA RT AF AXF (rc_free RT RC) RA eq_refl).
Qed.
End WithRT.
