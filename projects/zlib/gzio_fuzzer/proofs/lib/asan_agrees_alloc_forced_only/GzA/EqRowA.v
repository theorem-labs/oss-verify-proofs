(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Import Src_zlib_gzio_fuzzer_repro.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Import Tgt_gzio_fuzzer_asan.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg SpinAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import FO.FOCore.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import FO.RzCfg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzInst.GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import CanonRowA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.

Local Notation PIMG :=
  (mkImage Src_zlib_gzio_fuzzer_repro.M.loaded_segments Src_zlib_gzio_fuzzer_repro.M.init_pc
           Src_zlib_gzio_fuzzer_repro.M.phdrs).
Local Notation AIMG :=
  (mkImage Tgt_gzio_fuzzer_asan.M.loaded_segments Tgt_gzio_fuzzer_asan.M.init_pc Tgt_gzio_fuzzer_asan.M.phdrs).

(** [CANON_ROW]'s body for an image at a limit, the canonical set [Tc] a parameter. *)
Definition canon_row_of (Tc : list (list Z) -> Fs -> list event -> Prop) (O : Image) (lim : Z) : Prop :=
  forall en inp, valid_entry O en inp -> valid_input inp ->
    gzio_name_ok (in_fs inp) -> gzio_name_canon (in_fs inp) ->
    (forall tr, bh_traces (run_scfg alloc_forced_cfg O lim en inp) tr <-> Tc (argv_Z (in_argv inp)) (in_fs inp) tr)
    /\ ~ bh_errors (run_scfg alloc_forced_cfg O lim en inp).

(** R1.  The row from the two images' canonical rows and the name premises of every valid input. *)
Theorem equiv_row_of_canon : forall Tc : list (list Z) -> Fs -> list event -> Prop,
  canon_row_of Tc PIMG SanitizerBudgets.lim_source ->
  canon_row_of Tc AIMG SanitizerBudgets.lim_target ->
  (forall inp, valid_input inp -> gzio_name_ok (in_fs inp) /\ gzio_name_canon (in_fs inp)) ->
  strong_universal_error_free_T_scfg_budgets alloc_forced_cfg SanitizerBudgets.lim_source SanitizerBudgets.lim_target
    PIMG AIMG.
Proof.
  intros Tc HP HA HN enS enT inp HeS HeT Hi _.
  destruct (HN inp Hi) as [N1 N2].
  destruct (HP enS inp HeS Hi N1 N2) as [EP NP]. destruct (HA enT inp HeT Hi N1 N2) as [EA NA].
  split; [exact NP|]. split; [exact NA|].
  intros tr. rewrite (EP tr), (EA tr). reflexivity.
Qed.

(** R1 with T4: the ASan half from a realization of the canonical set at the target limit (GzA/CanonRowA,
    on the equivalence stage, where [rz_cfg = alloc_forced_cfg]). *)
Theorem equiv_row_of_srealizes : rz_cfg = alloc_forced_cfg ->
  forall Tc : list (list Z) -> Fs -> list event -> Prop,
  canon_row_of Tc PIMG SanitizerBudgets.lim_source ->
  (forall en inp, valid_entry AIMG en inp -> valid_input inp ->
     gzio_name_ok (in_fs inp) /\ gzio_name_canon (in_fs inp) ->
     (* over the run's segment list, as CanonRowA.canon_row_of_srealizes *)
     srealizes (run_segments Tgt_gzio_fuzzer_asan.M.loaded_segments inp (en_sp en) (en_mmap_base en))
       (init_config (run_segments Tgt_gzio_fuzzer_asan.M.loaded_segments inp (en_sp en) (en_mmap_base en))
          Tgt_gzio_fuzzer_asan.M.init_pc
          Tgt_gzio_fuzzer_asan.M.phdrs (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en)
          SanitizerBudgets.lim_target inp)
       (Tc (argv_Z (in_argv inp)) (in_fs inp))) ->
  (forall inp, valid_input inp -> gzio_name_ok (in_fs inp) /\ gzio_name_canon (in_fs inp)) ->
  strong_universal_error_free_T_scfg_budgets alloc_forced_cfg SanitizerBudgets.lim_source SanitizerBudgets.lim_target
    PIMG AIMG.
Proof.
  intros RZ Tc HP HS HN. apply (equiv_row_of_canon Tc HP); [| exact HN].
  intros en inp He Hi N1 N2.
  exact (canon_row_of_srealizes RZ (fun argv fs => Tc (argv_Z argv) fs) SanitizerBudgets.lim_target HS en inp He Hi N1 N2).
Qed.
