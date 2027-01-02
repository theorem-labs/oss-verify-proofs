(* SPDX-License-Identifier: MIT *)
(** * ck/TopsPU: statements about the plain and the UBSan program, from their two walk statements

    The hypotheses are the two walk statements of [ck/PlainModel].  From them, with the model's exit codes
    ([ck/ExitCodes]) and the equivalence of the two builds' models ([Spec/EquivPAAnd2More.EquivPA.equiv_PU_D]):
    - [plain_halts_ok], [ubsan_halts_ok]: every run ends with exit code 0 or 2;
    - [ubsan_agrees_alloc_forced_only_ok]: the two builds have the same traces.
    [ck/InstPU] applies these theorems to the proved walks. *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Core Require Import Shapes.
From OSSVerify.zlib.zlib_uncompress3_fuzzer Require Statements Images.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import ITree
  Nodes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require CRSimAnd7More
  EquivPAAnd2More.
Import CRSimAnd7More.ProgC EquivPAAnd2More.EquivPA.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require ImgFacts.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only Require Import TopLevel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require Import ModelGame PlainModel ExitCodes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Import ListNotations.
Open Scope Z_scope.

(** From one walk: every run ends with exit code 0 or 2, for any budget from 2 GiB. *)
Theorem halts_of_walk : forall segs pc ph rs, small_image segs -> tree_walk_stmt segs pc ph rs ->
  forall lim, 2 ^ 31 <= lim -> halts_within_budget lim Exits.ok_or_refused (mkImage segs pc ph).
Proof.
  intros segs pc ph rs HS W lim Hlim en inp He Hi _.
  assert (C : halts_core alloc_forced_cfg lim Exits.ok_or_refused (mkImage segs pc ph)).
  { intros en' inp' He' Hi'.
    exact (walk_must_exit segs pc ph rs _ HS W lim Hlim en' inp' He' (valid_input_either_of_valid_input _ Hi')
             (prog_exits _ segs rs inp' en' _)). }
  exact (halts_core_mono forced_only_cfg alloc_forced_cfg _ _ _ (forced_only_cfg_least _) C en inp He Hi).
Qed.

Lemma any_of_ok_or_refused : forall code, In code Exits.ok_or_refused -> In code Exits.any.
Proof. intros c [<- | [<- | []]]; apply HaltsAllowed.in_byte_codes; lia. Qed.

Section Tops.
Hypothesis W1 : plain_walk_stmt.
Hypothesis W1u : ubsan_walk_stmt.

Theorem plain_halts_ok : Statements.plain_halts.
Proof using W1. ltac2:(PinC.pin_clear [@W1]).
  unfold Statements.plain_halts. rewrite plain_is. exact (halts_of_walk _ _ _ _ small_plain W1 _ ImgFacts.lim_p).
Qed.
Theorem ubsan_halts_ok : Statements.ubsan_halts.
Proof using W1u. ltac2:(PinC.pin_clear [@W1u]).
  unfold Statements.ubsan_halts. rewrite ubsan_is. exact (halts_of_walk _ _ _ _ small_ubsan W1u _ ImgFacts.lim_p).
Qed.

Theorem ubsan_agrees_alloc_forced_only_ok : Statements.ubsan_agrees_alloc_forced_only.
Proof using W1 W1u. ltac2:(PinC.pin_clear [@W1; @W1u]).
  unfold Statements.ubsan_agrees_alloc_forced_only. rewrite plain_is, ubsan_is. intros en en' inp He He' Hi _.
  pose proof (valid_input_either_of_valid_input _ Hi) as Hie. pose (D := fun _ : CTree.hist => true).
  destruct (walk_traces _ _ _ _ small_plain W1 _ D ImgFacts.lim_p en inp He Hie) as [EP SP].
  destruct (walk_traces _ _ _ _ small_ubsan W1u _ D ImgFacts.lim_u en' inp He' Hie) as [EU SU].
  split; [exact SP |]. split; [exact SU |].
  exact (trace_equiv_trans _ _ _ EP
           (trace_equiv_trans _ _ _ (equiv_PU_D D D _ _ en en' inp He He' Hie) (trace_equiv_sym _ _ EU))).
Qed.
End Tops.
