(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState ITree Nodes Decode Ceiling Image Stage.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import TopLevel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.P Require F_fpglue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzC3 Require Import GzVsOf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.GzInst Require Import GzHaltsRows.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.GzLB Require Import LBStub.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.GzEq Require Import PDInst PDSoundAll.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUD Require UImplInst.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUE Require Import PDCanonRowU EqLinkU.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import Src_zlib_gzio_fuzzer_repro.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import Tgt_gzio_fuzzer_ubsan.
Open Scope Z_scope.

Local Notation VS := (gvs_of F_fpglue.FPP_gz).
Local Notation UPC := Tgt_gzio_fuzzer_ubsan.M.init_pc.
Local Notation UPH := Tgt_gzio_fuzzer_ubsan.M.phdrs.
Local Notation PIMG :=
  (mkImage Src_zlib_gzio_fuzzer_repro.M.loaded_segments Src_zlib_gzio_fuzzer_repro.M.init_pc
           Src_zlib_gzio_fuzzer_repro.M.phdrs).
Local Notation UIMG :=
  (mkImage Tgt_gzio_fuzzer_ubsan.M.loaded_segments Tgt_gzio_fuzzer_ubsan.M.init_pc Tgt_gzio_fuzzer_ubsan.M.phdrs).

(** H_IMPL_U at PDInst's instance: the UBSan code refines the plain instance's tree. *)
Theorem h_impl_u_inst : forall en inp, row_pre_u UPC UPH en inp ->
  impl usegs (at_node usegs)
    (tree_of_u ISs i_init2_s i_inflate_s i_reset_s i_end_s VS gz_fuel ShippedBudgets.lim_target en inp)
    (epost (fun (_ : unit) (_ : machine_state) => True)) (ms0 usegs UPC UPH en inp).
Proof.
  intros en inp (Hve & Hvi & _ & _).
  exact (UImplInst.impl_u_inst gz_fuel ShippedBudgets.lim_target en inp Hve Hvi).
Qed.

(** THE UE ROW with H_IMPL_U met: E0's SOUND left. *)
Definition gzio_ubsan_equiv_row_u SIMW_ALL :=
  gzio_ubsan_equiv_row_inst SIMW_ALL h_impl_u_inst.

(** THE UE ROW, closed: H_IMPL_U and SOUND met. *)
Theorem gzio_ubsan_equiv_row :
  strong_universal_error_free_T_scfg_budgets alloc_forced_cfg ShippedBudgets.lim_source ShippedBudgets.lim_target
    PIMG UIMG.
Proof.
  exact (gzio_ubsan_equiv_row_inst (fun CE => @simw_all CE gz_fuel) h_impl_u_inst).
Qed.
