(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.P Require Import Z_kit Z_dview Zp_drep Zp_dkit Zp_trees_iface Zp_defl_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Zp_slow_model.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.P Require Import Zp_slow_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_defl_model.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.P Require Import Zp_defl_kit Zp_defl_arms Zp_defl_put4 Zp_flushpend Z_adler32.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel FillWinModel DeflateSafe.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition hflags (X : deflate_state) : Z :=
  if ds_level X <? 2 then 0 else if ds_level X <? 6 then 1 else if ds_level X =? 6 then 2 else 3.
Definition hb0 (f : Z) : Z := if f =? 0 then 1 else if f =? 1 then 94 else if f =? 2 then 156 else 218.
Definition hb1 (f : Z) : Z := if f =? 0 then 63 else if f =? 1 then 125 else if f =? 2 then 187 else 249.

Lemma wbits_cases : forall w, 9 <= w <= 15 -> w = 9 \/ w = 10 \/ w = 11 \/ w = 12 \/ w = 13 \/ w = 14 \/ w = 15.
Proof. intros w H. lia. Qed.

Ltac enum_wf WB HF :=
  let HF' := fresh "HF" in pose proof HF as HF';
  let E := fresh "Ewb" in let G := fresh "Ehf" in
  destruct (wbits_cases _ WB) as [E|[E|[E|[E|[E|[E|E]]]]]]; rewrite ?E;
  try apply Z_to_bv_eqm;
  destruct HF' as [G|[G|[G|G]]]; rewrite ?G; vm_compute; first [reflexivity | (split; [discriminate | reflexivity])].

Definition zh_hdr (wb f d : Z) : Z :=
  let h := Z.lor (Z.shiftl (Z_DEFLATED + Z.shiftl (wb - 8) 4) 8) (Z.shiftl f 6) in
  if d =? 0 then h else Z.lor h PRESET_DICT.
Definition zh_full (wb f d : Z) : Z := zh_hdr wb f d + (31 - zh_hdr wb f d mod 31).
Definition zh_d (X : deflate_state) : Z := if ds_strstart X =? 0 then 0 else 1.

Section HDRG.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : defl_ctx L inp rest0 lo r me.
Hypothesis HTFB : tr_flush_bits_stmt.

End HDRG.
