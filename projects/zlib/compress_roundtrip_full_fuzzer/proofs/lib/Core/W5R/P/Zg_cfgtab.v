(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5R at 1.4 (                       ,                         after unit-d's               ): copy of                   md5                                 ; module paths of W5P's Z_drep / Z_irep dependents moved to W5R; Z_ZCALLOC / Z_ZCFREE are the harness's 1.4 rt_zalloc         / rt_zfree        . *)
(* w5-carry r2 (unit-d): P/Zg_cfgtab.v, source md5                                 , mover md5                                  *)
(* reloc-w5rt 03e5a5eed471a11e1b5a07b103f2bd8e *)
                                               
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.InitMem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.DeflateLz ubsan_halts.Z.RefDeflateInitLib.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wq := (Z_to_bv 64).

Definition Z_CFG_TABLEG : Z := (symaddr Symbols.Plain.s_configuration_table).

Definition cfg_faddr (lv : Z) : Z := if lv =? 0 then (symaddr Symbols.Plain.s_deflate_stored) else if lv <=? 3 then (symaddr Symbols.Plain.s_deflate_fast) else (symaddr Symbols.Plain.s_deflate_slow).

Ltac cfg_row :=
  lazymatch goal with |- rw_cells _ ?m ?a ?cs0 =>
    let cs := fresh "cs" in pose (cs := cs0); change (rw_cells psegs m a cs);
    apply (ubsan_halts.P.InitMem.rw_cells_recast psegs m a [CB 16 (cells_bytes cs)] cs);
    [ apply (ubsan_halts.P.InitMem.rw_cells_image0 psegs m a (cells_bytes cs));
      [ intros x Hx; match goal with RC : _ |- _ => apply RC end; change (Z.of_nat (length (cells_bytes cs))) with 16 in Hx; lia
      | vm_compute; reflexivity | lia | change (Z.of_nat (length (cells_bytes cs))) with 16; lia ]
    | cbn; repeat split; exact I | vm_compute; reflexivity | reflexivity ]
  end.

Lemma configG_relro : forall m lv, relro_clean m -> 0 <= lv <= 9 ->
  rw_cells psegs m (Z_CFG_TABLEG + 16 * lv)
    [C2 (wq (cfg_good lv)); C2 (wq (cfg_lazy lv)); C2 (wq (cfg_nice lv)); C2 (wq (cfg_chain lv)); C8 (wq (cfg_faddr lv))].
Proof.
  intros m lv RC H. unfold Z_CFG_TABLEG. unfold relro_clean, RELRO_LO, RELRO_HI in RC.
  assert (C : lv = 0 \/ lv = 1 \/ lv = 2 \/ lv = 3 \/ lv = 4 \/ lv = 5 \/ lv = 6 \/ lv = 7 \/ lv = 8 \/ lv = 9) by lia.
  destruct C as [-> |[-> |[-> |[-> |[-> |[-> |[-> |[-> |[-> | ->]]]]]]]]]; cbn; cfg_row.
Qed.
