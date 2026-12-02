(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Import Tgt_gzio_fuzzer_asan.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg SpinAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import FO.FOCore.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import FO.RzCfg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzInst.GzSt.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.

Local Notation IMG :=
  (mkImage Tgt_gzio_fuzzer_asan.M.loaded_segments Tgt_gzio_fuzzer_asan.M.init_pc Tgt_gzio_fuzzer_asan.M.phdrs).

(** T4.  [Tc]'s traces, and no error, from a realization of [Tc] at every valid named start. *)
Theorem canon_row_of_srealizes : rz_cfg = alloc_forced_cfg ->
  forall (Tc : list (list byte) -> Fs -> list event -> Prop) (lim : Z),
  (forall en inp, valid_entry IMG en inp -> valid_input inp ->
     gzio_name_ok (in_fs inp) /\ gzio_name_canon (in_fs inp) ->
     (* the run's segment list is run_segments (the image's segments and the
        vDSO pair) *)
     srealizes (run_segments Tgt_gzio_fuzzer_asan.M.loaded_segments inp (en_sp en) (en_mmap_base en))
       (init_config (run_segments Tgt_gzio_fuzzer_asan.M.loaded_segments inp (en_sp en) (en_mmap_base en))
          Tgt_gzio_fuzzer_asan.M.init_pc
          Tgt_gzio_fuzzer_asan.M.phdrs (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en) lim inp)
       (Tc (in_argv inp) (in_fs inp))) ->
  forall en inp, valid_entry IMG en inp -> valid_input inp ->
    gzio_name_ok (in_fs inp) -> gzio_name_canon (in_fs inp) ->
    (forall tr, bh_traces (run_scfg alloc_forced_cfg IMG lim en inp) tr <-> Tc (in_argv inp) (in_fs inp) tr)
    /\ ~ bh_errors (run_scfg alloc_forced_cfg IMG lim en inp).
Proof.
  intros RZ Tc lim HS en inp He Hi N1 N2. pose proof (HS en inp He Hi (conj N1 N2)) as Hr.
  destruct en as [sp brk mb rnd]. cbn [run_scfg bh_traces bh_errors en_sp en_brk en_mmap_base en_draw] in *.
  rewrite <- RZ. split.
  - intros tr. exact (srealizes_obs_iff _ _ _ Hr tr).
  - exact (srealizes_no_error _ _ _ Hr).
Qed.
