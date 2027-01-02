(* SPDX-License-Identifier: MIT *)
(** * Once.PlainRun: every run of the plain program has the trace set [Once.Trace.run_T], and no error

    The proof stands on the walks of the plain program in [asan_ubsan_halts_any_exit].  The statement names no type of
    that folder, so the agreement theorems of all three sanitizer builds use it.  A file that loads this one loads it
    before the files of its own folder: both folders have modules with the same short names, and the last one loaded
    takes the short name. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Frame Exec ITree Nodes RegsEquiv Image Stage.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import TopLevel Obligations ProofBase.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Prog ModelInv Canon ProgDetIface ProgDet ProgNoEnomem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.World Require Import Src_zlib_compress_fuzzer_repro.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Rnd Zlib_iface Zlib_closed Impl_closed.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.FO Require Import FOCore NoCkStandIn.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib Require Once.Trace.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Once Require Import SameTrace.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Module SrcPA := Src_zlib_compress_fuzzer_repro.

Theorem plain_run : forall lim, prog_no_enomem_stmt psegs pstage SrcPA.M.init_pc SrcPA.M.phdrs lim ->
  forall en inp,
    valid_entry (mkImage SrcPA.M.loaded_segments SrcPA.M.init_pc SrcPA.M.phdrs) en inp -> valid_input inp ->
    trace_equiv
      (bh_traces (run_scfg alloc_forced_cfg
                    (mkImage SrcPA.M.loaded_segments SrcPA.M.init_pc SrcPA.M.phdrs) lim en inp))
      (Trace.run_T (in_argv inp) (in_fs inp))
    /\ ~ bh_errors (run_scfg alloc_forced_cfg
                      (mkImage SrcPA.M.loaded_segments SrcPA.M.init_pc SrcPA.M.phdrs) lim en inp).
Proof.
  intros lim Hne en inp He Hi.
  pose proof (valid_input_either_of_valid_input _ Hi) as Hie.
  destruct (prog_model_ok_run no_ckfail psegs pstage SrcPA.M.init_pc SrcPA.M.phdrs lim en inp segs_ok_psegs Hne He Hie)
    as [Hl Hs].
  destruct (run_of_tree psegs SrcPA.M.init_pc SrcPA.M.phdrs lim
              (the_prog psegs pstage inp en) (epost the_post) en inp
              (valid_input_either_channel_reader _ Hie)
              (P.Impl_closed.impl_P_of_zlib (fun CE => @P.Zlib_closed.zR CE) P.Zlib_closed.zlib_closed_all
                 en inp He Hi) Hl Hs)
    as (Htr & Herr & _).
  split; [| exact Herr].
  intros tr. rewrite (Htr tr), <- (canonT_same no_ckfail (in_argv inp) (in_fs inp) tr).
  exact (prog_det_gen no_ckfail psegs pstage SrcPA.M.init_pc SrcPA.M.phdrs lim segs_ok_psegs Hne en inp He Hie tr).
Qed.

(** At the memory budget of the agreement theorems of the two builds with ASan. *)
Definition plain_run_2G := plain_run SanitizerBudgets.lim_source prog_no_enomem_P_2G.

(** At the memory budget of the agreement theorem of the UBSan build. *)
Definition plain_run_src :=
  plain_run source_alloc_limit
    (prog_no_enomem_P_lim source_alloc_limit
       ltac:(unfold Unforced.KLIM, Unforced.SMALLREQ, source_alloc_limit; lia)).
