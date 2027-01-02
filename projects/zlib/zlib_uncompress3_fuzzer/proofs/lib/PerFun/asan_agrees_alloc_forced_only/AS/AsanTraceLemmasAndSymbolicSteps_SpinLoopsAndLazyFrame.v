(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires). *)
(* Modified by Theorem Labs, 2026-12: its Require sentence loads Common/PropExec.v in place of a deleted copy
   of the same code (the sentence is split, its names in the same order); lia's entry points first run ZArithSel's
   hypothesis selection (Local redefinitions after its Requires); Proof using lines that clear unused section variables
   on 16 section lemmas; the Require of DrainSim removed, as another of its Requires already loads it (the Import of
   DrainSim kept). *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 23 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: 3 files joined in one, each now a module with its old name; the Require lines,
   which name the merged files now, stand once at the top; the Import lines name the merged file in front of a module
   that is in one; a qualified name of a module of another merged file starts with that file's name; comments that gave
   a merged file's path give its new place; lines that got too long are broken; 3 comments are reworded in the module
   SpinAlg; a new comment says what the modules hold; the proofs are the sources' own; the sources, in the order of the
   modules:
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/LazyFrame.v,
   sha256 bc924b0d811d04ddefdad2ca855a3d877f1f65f575a6d4294aacec6a07cdb53e;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/SymTac.v,
   sha256 3fd2349c93b36ffa4feee044c959f92ad982381bf61279adaec743d945d88073;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/SpinAlg.v,
   sha256 54c69c5cf9766b5a70f98c0abeece2bd25c190dec183a7d14c3ed303f79dca5e. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/AsanTraceLemmasAndSymbolicSteps_SpinLoopsAndLazyFrame.v,
   SHA-256 f53f8d9998bb12e1ff7e39ca9c44c625e32adf1bcd1770dd14ff73d4ff47d06e; only the target's name and the library's
   path; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out; loads and names of
   other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/AsanTraceLemmasAndSymbolicSteps_SpinLoopsAndLazyFrame.v,
   SHA-256 5d8f6d87bf7834b32781fd940e85c426b4e9b45adc032c693a5252fc1539e4a7; with the module paths of this target. *)
(* 3 modules, each named after the file that it was; other files name them
   AsanTraceLemmasAndSymbolicSteps_SpinLoopsAndLazyFrame.<module>. What they hold:
   - how the set of traces of a run is built, and what it says about the run: SpinAlg;
   - no definition or lemma of their own: SymTac, LazyFrame. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.StackLayout LinuxProcessSem.Fs LinuxProcessSem.State LinuxProcessSem.Monad LinuxProcessSem.Specs
  LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem
  EquivalenceDefinition.Equivalence.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require DivergeSim
  AsanTraceLemmas_Writes AsanTraceLemmasAndSymbolicSteps_CatExec AsanTraceLemmas_MmapAndAllocation HexScanFastAnd2More
  StoreOk AsanSymbolicSteps_TacticsAndSymStepR AsanTraceLemmasAndSymbolicSteps_DrainSim ShapeAlg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require PropExec.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.FO.P04 Require
  MmapAndMprotect.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.FO Require FOCore FOStep.

Module LazyFrame.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout
  LinuxProcessSemantics.LinuxProcessSem.Fs LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Monad LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import DivergeSim.
Unset Lia Cache.
Import ListNotations.
Open Scope bv_scope.


Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).

End LazyFrame.

Module SymTac.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Import AsanTraceLemmas_Writes.ExitSim.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.
Import AsanTraceLemmasAndSymbolicSteps_CatExec.CatExec
  AsanTraceLemmas_Writes.CatSim
  AsanTraceLemmasAndSymbolicSteps_CatExec.SeqExec
  AsanTraceLemmas_MmapAndAllocation.MmapSim
  HexScanFastAnd2More.WallSim
  HexScanFastAnd2More.StreamSim
  AsanTraceLemmasAndSymbolicSteps_DrainSim.DrainSim
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.StoreOk
  AsanSymbolicSteps_TacticsAndSymStepR.SymExec
  AsanTraceLemmasAndSymbolicSteps_DrainSim.StepTac
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.ShapeAlg.
Unset Lia Cache.
Import ListNotations.
Open Scope bv_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).

Section WithFP3.
Context {fx : FPState}.

End WithFP3.

Section WithFP6.
Context {fx : FPState}.

End WithFP6.

Section WithFP7.
Context {fx : FPState}.

End WithFP7.

Section WithFP8.
Context {fx : FPState}.

End WithFP8.

Section WithFP10.
Context {fx : FPState}.

End WithFP10.

Section WithFP13.
Context {fx : FPState}.

End WithFP13.

Section WithFP14.
Context {fx : FPState}.


End WithFP14.

Section WithFP15.
Context {fx : FPState}.

End WithFP15.

Section WithFP16.
Context {fx : FPState}.

End WithFP16.

Section WithFP17.
Context {fx : FPState}.

End WithFP17.

Section WithFP18.
Context {fx : FPState}.

End WithFP18.

Section WithFP19.
Context {fx : FPState}.

End WithFP19.

Section WithFP20.
Context {fx : FPState}.


End WithFP20.

Section WithFP21.
Context {fx : FPState}.


End WithFP21.
End SymTac.

Module SpinAlg.
(* SpinAlg: this library's text, with the edits that linux-process-semantics made to theories/Common/SpinAlg.v *)

Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.EquivalenceDefinition.Equivalence.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout
  LinuxProcessSemantics.LinuxProcessSem.Fs LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Monad LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import MmapAndMprotect.Mmap
  MmapAndMprotect.Mprotect.
Import AsanTraceLemmas_Writes.SimInv AsanTraceLemmas_Writes.ExitSim AsanTraceLemmas_Writes.CatSim
  AsanTraceLemmas_MmapAndAllocation.MmapSim
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.ShapeAlg DivergeSim
    LazyFrame
    SymTac.
Import FOCore FOStep.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).
Section WithSegs.
Variable segs : list Segment.


Inductive srealizes : config -> TSet -> Prop :=
| srz_node : forall c (I : Type) (evs : I -> list event) (nx : I -> config)
                    (T : I -> TSet) (i0 : I),
    node_ok segs c I evs nx ->
    (forall i, srealizes (nx i) (T i)) ->
    srealizes c (t_alt (fun i => t_emit (evs i) (T i)))
| srz_halt : forall c,
    m_halted (cfg_model c) <> None ->
    srealizes c t_nil
| srz_conseq : forall c T T',
    srealizes c T -> t_eq T T' -> srealizes c T'.


Lemma srealizes_of_realizes : forall c T,
  realizes segs c T -> srealizes c T.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros c T H;
    induction H as [c I evs nx T i0 Hnode Hcont IH | c Hh | c T T' H IH Heq].
  - exact (srz_node c I evs nx T i0 Hnode IH).
  - exact (srz_halt c Hh).
  - exact (srz_conseq c T T' IH Heq).
Qed.

Lemma realizes_of_srealizes : forall c T,
  srealizes c T -> realizes segs c T.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros c T H;
    induction H as [c I evs nx T i0 Hnode Hcont IH | c Hh | c T T' H IH Heq].
  - exact (rz_node segs c I evs nx T i0 Hnode IH).
  - exact (rz_halt segs c Hh).
  - exact (rz_conseq segs c T T' IH Heq).
Qed.



Lemma srealizes_nonempty : forall c T, srealizes c T -> T [].
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros c T H;
    induction H as [c I evs nx T i0 Hnode Hcont IH | c Hh
                   | c T T' H IH Heq].
  - exists i0. left. apply is_prefix_nil.
  - reflexivity.
  - apply Heq. exact IH.
Qed.

Lemma srealizes_pclosed : forall c T, srealizes c T ->
  forall tr tr', T tr -> is_prefix tr' tr -> T tr'.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros c T H;
    induction H as [c I evs nx T i0 Hnode Hcont IH | c Hh
                   | c T T' H IH Heq];
    intros tr tr' HT Hp.
  - destruct HT as [i [Hpre | (tr0 & -> & HT0)]]; exists i.
    + left. eapply is_prefix_trans; eauto.
    + apply is_prefix_app_split in Hp as [Hp | (tr0' & -> & Hp)].
      * left. exact Hp.
      * right. exists tr0'. split; [reflexivity | eapply IH; eauto].
  - unfold t_nil in *. subst tr. apply is_prefix_nil_r in Hp. exact Hp.
  - apply Heq. eapply IH; [apply Heq; exact HT | exact Hp].
Qed.


Lemma srealizes_star_only : forall c T, srealizes c T ->
  forall tr c', star_cfg segs alloc_forced_cfg c tr c' -> T tr.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros c T H;
    induction H as [c I evs nx T i0 Hnode Hcont IH | c Hh
                   | c T T' H IH Heq];
    intros tr c' Hstar.
  - inversion Hstar as [|c1 e c2 tr2 c3 Hss Hstar2]; subst.
    + exists i0. left. apply is_prefix_nil.
    + destruct Hnode as [_ Hsound].
      destruct (Hsound e (SNext c2) Hss) as (i & -> & Heq2).
      inversion Heq2; subst c2.
      exists i. right. exists tr2.
      split; [reflexivity | eapply IH; exact Hstar2].
  - destruct (star_cfg_halted_nil segs alloc_forced_cfg c tr c' Hh Hstar) as [-> _]. reflexivity.
  - apply Heq. eapply IH; exact Hstar.
Qed.


Lemma srealizes_admits : forall c T, srealizes c T ->
  forall tr, T tr -> obs_trace_cfg segs alloc_forced_cfg c tr.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros c T H;
    induction H as [c I evs nx T i0 Hnode Hcont IH | c Hh
                   | c T T' H IH Heq];
    intros tr HT.
  - destruct Hnode as [Hcomp _].
    destruct HT as [i [Hpre | (tr0 & -> & HT0)]].
    + exists (evs i), (nx i). split; [apply star_cfg_one; apply Hcomp | exact Hpre].
    + destruct (IH i tr0 HT0) as (tr'' & c'' & Hstar & Hp).
      exists (evs i ++ tr''), c''.
      split; [eapply star_cfg_step; [apply Hcomp | exact Hstar]
             | apply is_prefix_app_mono; exact Hp].
  - unfold t_nil in HT; subst tr. apply obs_trace_cfg_nil.
  - apply IH. apply Heq. exact HT.
Qed.

Theorem srealizes_obs_iff : forall c T, srealizes c T ->
  forall tr, obs_trace_cfg segs alloc_forced_cfg c tr <-> T tr.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros c T H tr. split.
  - intros (tr' & c' & Hstar & Hp).
    eapply srealizes_pclosed;
      [exact H | eapply srealizes_star_only; eauto | exact Hp].
  - apply srealizes_admits; exact H.
Qed.


Lemma srealizes_step : forall c T e c',
  srealizes c T -> sstep_cfg segs alloc_forced_cfg c e (SNext c') -> exists T', srealizes c' T'.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros c T e c' H; revert e c';
    induction H as [c I evs nx T i0 Hnode Hcont IH | c Hh
                   | c T T' H IH Heq];
    intros e c' Hss.
  - destruct Hnode as [_ Hsound].
    destruct (Hsound e (SNext c') Hss) as (i & _ & Heq2).
    inversion Heq2; subst c'. exists (T i). apply Hcont.
  - exfalso. apply Hh. eapply sstep_halted_none; exact Hss.
  - eapply IH; exact Hss.
Qed.

Lemma srealizes_no_sserror : forall c T e,
  srealizes c T -> ~ sstep_cfg segs alloc_forced_cfg c e SError.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros c T e H; revert e;
    induction H as [c I evs nx T i0 Hnode Hcont IH | c Hh
                   | c T T' H IH Heq];
    intros e Hss.
  - destruct Hnode as [_ Hsound].
    destruct (Hsound e SError Hss) as (i & _ & Hbad). discriminate.
  - apply Hh. eapply sstep_halted_none; exact Hss.
  - eapply IH; exact Hss.
Qed.

Theorem srealizes_no_error : forall c T,
  srealizes c T -> ~ reaches_error_cfg segs alloc_forced_cfg c.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros c T H (tr & c' & evs & Hstar & Herr). revert Herr T H.
  induction Hstar as [c | c1 e c2 tr c3 Hss Hstar IH]; intros Herr T H.
  - exact (srealizes_no_sserror c T evs H Herr).
  - destruct (srealizes_step c1 T e c2 H Hss) as (T' & H'). exact (IH Herr T' H').
Qed.


Lemma srz_silent1 : forall c c' T,
  node_ok segs c unit (fun _ => []) (fun _ => c') ->
  srealizes c' T ->
  srealizes c T.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros c c' T Hnode Hc.
  apply (srz_conseq c (t_alt (fun _ : unit => t_emit [] T))).
  - apply (srz_node c unit (fun _ => []) (fun _ => c') (fun _ => T) tt Hnode).
    intros []; exact Hc.
  - eapply t_eq_trans;
      [ apply (t_alt_unit (fun _ : unit => t_emit [] T))
      | apply t_emit_nil_eq; eapply srealizes_nonempty; exact Hc ].
Qed.

Lemma srz_exit : forall ms model x8,
  m_halted model = None ->
  ms_svc_pending ms = Some x8 ->
  is_exit_no x8 ->
  srealizes (mkCfg ms model)
            (t_exit (bv_and (ms_gpr ms 0) (Z_to_bv 64 255)) (m_fs model)).
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros ms model x8 Hh Hsvc Hx8.
  apply srealizes_of_realizes. apply (rz_exit segs ms model x8); assumption.
Qed.

End WithSegs.





End SpinAlg.
