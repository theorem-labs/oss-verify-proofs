(* SPDX-License-Identifier: MIT *)
(** * ck/Walks: the walk statements that the 30 tops read

    Each statement below is what one walk proves; [ck/Tops] takes them as Section hypotheses
    and proves the 30 statements of checksum_fuzzer from them and the
    library.  Here they are only stated, with the step from each to
    [OGen.side_ok]:
    - [gwalk_stmt cfg img lim T]: a realization ([GShape.realizes]) from
      the initial configuration at every valid entry: the hypothesis of
      [GShape.side_of_realizes]; [side_of_gwalk] is that lemma.  No W below has this form;
    - W1 [PlainModel.plain_walk_stmt]: the plain image implements [Prog]'s
      tree, which gives the plain build's forced-only fact at every budget
      from 2 GiB, and [plain_halts_may_fail] ([PlainMF]);
    - W1u [PlainModel.ubsan_walk_stmt]: the UBSan image implements the same
      tree, which gives the UBSan build's forced-only fact at every budget
      from 2 GiB;
    - W7 [cls_walk_stmt]: the accept-all classifier image accepts all.
    The ASan and ASan+UBSan statements (W5, W6) are in [ck/ARouteW] and
    [ck/ARouteWB], with the steps from each to its per-build facts.

    No axiom, no parameter, no unfinished proof. *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Core Require Import Shapes ClassifierShapes.
From OSSVerify.zlib.checksum_fuzzer Require Images.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require Import OTraces OGen OTops GShape.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require PlainModel.

(** ** The realization form *)

(** A realization of [T] from the initial configuration, at every valid
    entry, under the setting [cfg] and the budget [lim]. *)
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(LiaTuning.lia_tuned).
Definition gwalk_stmt (cfg : SpuriousCfg) (img : Image) (lim : Z) (T : ProcInput -> TSet) : Prop :=
  match img with
  | mkImage segs pc ph =>
      forall sp brk mb draw inp,
        valid_entry (mkImage segs pc ph) (mkEntry sp brk mb draw) inp -> valid_input inp ->
        realizes cfg (run_segments segs inp sp mb)
          (init_config (run_segments segs inp sp mb) pc ph sp brk mb draw lim inp) (T inp)
  end.

Lemma side_of_gwalk : forall cfg img lim T, gwalk_stmt cfg img lim T -> side_ok cfg img lim T.
Proof. intros cfg [segs pc ph] lim T H. exact (side_of_realizes cfg segs pc ph lim T H). Qed.

(** ** The walk statements *)

(** W1: the plain image implements [Prog]'s tree (proved in
    ck/PlainWalkToday.v); every budget from 2 GiB. *)
Definition plain_walk_stmt : Prop := PlainModel.plain_walk_stmt.

(** W1u: the UBSan image implements [Prog]'s tree (proved in ck/UbsanWalk.v); every
    budget from 2 GiB. *)
Definition ubsan_walk_stmt : Prop := PlainModel.ubsan_walk_stmt.

(** W7: the classifier image accepts every pair (proved in
    ck/ClsWalkToday.v). *)
Definition cls_walk_stmt : Prop := accepts_all Images.classifier_a_asan.

(** ** From each walk to its per-build facts *)

Lemma plain_fo_2g_of_walk : plain_walk_stmt ->
  side_ok Env.alloc_forced_only Images.plain Budgets.Asan.lim_source T_fo.
Proof. intros W. apply (PlainModel.plain_fo_lim W). vm_compute. discriminate. Qed.

Lemma plain_fo_16g_of_walk : plain_walk_stmt ->
  side_ok Env.alloc_forced_only Images.plain Budgets.Standard.lim_source T_fo.
Proof. intros W. apply (PlainModel.plain_fo_lim W). vm_compute. discriminate. Qed.

Lemma ubsan_fo_16g_of_walk : ubsan_walk_stmt ->
  side_ok Env.alloc_forced_only Images.ubsan Budgets.Standard.lim_source T_fo.
Proof. intros W. apply (PlainModel.ubsan_fo_lim W). vm_compute. discriminate. Qed.

Lemma ubsan_fo_512g_of_walk : ubsan_walk_stmt ->
  side_ok Env.alloc_forced_only Images.ubsan Budgets.Standard.lim_target T_fo.
Proof. intros W. apply (PlainModel.ubsan_fo_lim W). vm_compute. discriminate. Qed.
