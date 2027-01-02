(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * LM.LimNoMr —                   (LimMono route (b): the fit to unit-d's no-mremap lemma).  NEW.
    unit-d's ZL2W/RtNoMremap.rt_no_mremap(_graded) concludes [x8 <> Z_to_bv 64 216] at every reachable pending
    ecall; LM/LimTableQ.run_no_mremap asks [bv_unsigned x8 <> 216].  [run_no_mremap_of_neq] turns the first form into
    the second, for any image and entry.
                       (lps         ): both forms are over the segments the run steps on, run_segments segs inp sp
    mbase (LM/LimTableQ.run_no_mremap); a caller's no-mremap lemma must speak of that star. *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Monad Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimTableQ.
Open Scope Z_scope.

Lemma run_no_mremap_of_neq : forall cfg segs pc ph sp brk0 mbase rnd lim inp,
  (forall tr c, star_cfg (run_segments segs inp sp mbase) cfg
                  (init_config (run_segments segs inp sp mbase) pc ph sp brk0 mbase rnd lim inp) tr c ->
     forall x8, ms_svc_pending (cfg_ms c) = Some x8 -> x8 <> Z_to_bv 64 216) ->
  run_no_mremap cfg (mkImage segs pc ph) lim (mkEntry sp brk0 mbase rnd) inp.
Proof.
  intros cfg segs pc ph sp brk0 mbase rnd lim inp H tr c x8 St Hs E.
  apply (H tr c St x8 Hs). rewrite <- E. symmetry. apply Z_to_bv_bv_unsigned.
Qed.
