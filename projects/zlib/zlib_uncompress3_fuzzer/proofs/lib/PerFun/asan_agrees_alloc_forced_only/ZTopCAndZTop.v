(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/ZTop.v, SHA-256
   823851c099cb18f2e00e014e3c816097c77fdf1291816630362d014b7fb7402b and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/ZTopC.v, SHA-256
   b7a48ab0bff388bfebe8123e356830539582399e5fc5e14d73754611a3c446bc; 2 files joined in one, each a module with its old
   name; loads name the new library's files; tactic settings that came from other files are Local lines. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out; loads and names of
   other files brought up to date; comments reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/ZTopCAndZTop.v, SHA-256
   172ac3ed6b56f68e2297aa889d768d6885b98a0f6222e8af20d0e69593834973; with the module paths of this target. *)
(* 2 modules, each named after the file that it was; other files name them ZTopCAndZTop.<module>: ZTop, ZTopC. *)
From Stdlib Require ZArith.ZArith Lists.List micromega.Lia Logic.Classical Logic.IndefiniteDescription.
From LinuxProcessSemantics Require EquivalenceDefinition.Equivalence LinuxProcessSem.BvBase
  LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType LinuxProcessSem.State LinuxProcessSem.Run.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only Require TopLevel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require ITree Nodes
  LiaTuning
  ZifyLit CTree.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require
  ITreeALiftAndTopLevelGen.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Prog
  LB_WNtfAnd7More
  ImgFacts EquivPAAnd2More StdioAnd5More RSimAnd8More CRSimAnd7More LB_MainAndModelOKC.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Plain Require PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.FO Require FOCore.

Module ZTop.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia.
Import LinuxProcessSemantics.EquivalenceDefinition.Equivalence.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import TopLevel.
Import ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes.
Import ITreeALiftAndTopLevelGen.TopLevelGen.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.Prog
  LB_WNtfAnd7More.ModelInv ImgFacts EquivPAAnd2More.EquivPA.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Plain.PImg.
Import FOCore.
(* the settings that this module had from the files that it loads *)
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Theorem side_ok_equiv_budgets :
  forall (limS limT : Z) (segsS : list Segment) (pcS : N) (phS : PhdrInfo)
         (segsT : list Segment) (pcT : N) (phT : PhdrInfo) (TS TT : tfam),
    side_ok segsS pcS phS limS TS ->
    side_ok segsT pcT phT limT TT ->
    (forall enS enT inp,
        valid_entry (mkImage segsS pcS phS) enS inp ->
        valid_entry (mkImage segsT pcT phT) enT inp ->
        valid_input_either inp ->
        trace_equiv (TS inp enS) (TT inp enT)) ->
    strong_universal_error_free_T_scfg_budgets alloc_forced_cfg limS limT
      (mkImage segsS pcS phS) (mkImage segsT pcT phT).
Proof.
  intros limS limT segsS pcS phS segsT pcT phT TS TT HS HT HEQ enS enT inp HvS HvT Hvi0 _.
  pose proof (valid_input_either_of_valid_input _ Hvi0) as Hvi.
  destruct (HS enS inp HvS Hvi) as [HtrS HerrS].
  destruct (HT enT inp HvT Hvi) as [HtrT HerrT].
  split; [exact HerrS|]. split; [exact HerrT|].
  eapply trace_equiv_trans; [exact HtrS|].
  eapply trace_equiv_trans; [exact (HEQ enS enT inp HvS HvT Hvi)|].
  apply trace_equiv_sym. exact HtrT.
Qed.
End ZTop.

Module ZTopC.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia.
Import Stdlib.Logic.Classical Stdlib.Logic.IndefiniteDescription.
Import LinuxProcessSemantics.EquivalenceDefinition.Equivalence.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import TopLevel ZTop.
Import ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes CTree.
Import ITreeALiftAndTopLevelGen.TopLevelGen.
Import StdioAnd5More.Monad RSimAnd8More.CMonad
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.Prog CRSimAnd7More.ProgC
  LB_WNtfAnd7More.ModelInv LB_MainAndModelOKC.ModelOKC EquivPAAnd2More.EquivPA.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Plain.PImg.
Import FOCore.
(* the settings that this module had from the files that it loads *)
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
(* The informative excluded middle, proved from Stdlib.Logic.Classical_Prop.classic and
   Stdlib.Logic.IndefiniteDescription.constructive_indefinite_description only (the repository's allowlist), in place of
   ClassicalDescription. Local: no importer sees its name. *)
Local Lemma excluded_middle_informative : forall P : Prop, {P} + {~ P}.
Proof.
  intro P.
  assert (E : exists b : bool, if b then P else ~ P).
  { destruct (classic P) as [p|np]; [exists true; exact p | exists false; exact np]. }
  destruct (constructive_indefinite_description _ E) as [[|] H].
  - left; exact H.
  - right; exact H.
Qed.
Open Scope Z_scope.


Definition plain_implC_stmt : Prop :=
  forall (en : ExecEntry) (inp : ProcInput),
    valid_entry (mkImage psegs p_init_pc p_phdrs) en inp -> valid_input_either inp ->
    implC psegs (at_node psegs) (progC_tree psegs PREAD_STAGE inp en) (epost (fun (_ : unit) (_ : machine_state) => True))
          (ms0 psegs p_init_pc p_phdrs en inp).

Definition D0 : hist -> bool := fun _ => false.
Definition TAC (lim : Z) : tfam := fun inp en => tree_traces (progD D0 psegs PREAD_STAGE inp (toP en)) (mo0 psegs lim (toP en) inp).

Definition asan_sideC_stmt (segsX : list Segment) (pcX : N) (phX : PhdrInfo) : Prop :=
  forall lim, 2^31 <= lim -> side_ok segsX pcX phX target_alloc_limit (TAC lim).

Definition oracle_of (P : (hist -> bool) -> Prop) : hist -> bool :=
  match excluded_middle_informative (exists D, P D) with
  | left E => proj1_sig (constructive_indefinite_description P E)
  | right _ => D0
  end.
Lemma oracle_of_ok : forall P, (exists D, P D) -> P (oracle_of P).
Proof.
  intros P E. unfold oracle_of. destruct (excluded_middle_informative (exists D, P D)) as [E'|N]; [| contradiction].
  exact (proj2_sig (constructive_indefinite_description P E')).
Qed.

Section Plain.
  Hypothesis plain_implC : plain_implC_stmt.

  Definition DP (inp : ProcInput) (en : ExecEntry) : hist -> bool :=
    oracle_of (fun D => impl psegs (at_node psegs) (progD D psegs PREAD_STAGE inp en) (epost (fun (_ : unit) (_ : machine_state) => True))
                             (ms0 psegs p_init_pc p_phdrs en inp)).
  Definition tP : prog_tree (exc unit) := fun inp en => progD (DP inp en) psegs PREAD_STAGE inp en.

  Lemma plain_tree_okC : forall lim, 2^31 <= lim ->
    tree_ok psegs p_init_pc p_phdrs lim tP (epost (fun (_ : unit) (_ : machine_state) => True)).
  Proof.
    intros lim Hlim en inp Hen Hinp. unfold tP. split.
    - unfold DP. apply (oracle_of_ok (fun D => impl psegs (at_node psegs) (progD D psegs PREAD_STAGE inp en) _ _)).
      destruct (implC_res node psegs (at_node psegs) _ _ _ (plain_implC en inp Hen Hinp)) as [D HD].
      exists D. rewrite res_progC_tree in HD. exact HD.
    - exact (prog_model_ok_plain_DL lim (DP inp en) PREAD_STAGE en inp Hlim Hen Hinp).
  Qed.

  Lemma plain_side_okC : forall lim, 2^31 <= lim -> side_ok psegs p_init_pc p_phdrs lim
                                 (fun inp en => tree_traces (tP inp en) (mo0 psegs lim en inp)).
  Proof. intros lim Hlim. exact (side_ok_of_tree_ok _ _ _ _ _ _ (plain_tree_okC lim Hlim)). Qed.

  Section AsanSide.
    Variables (segsX : list Segment) (pcX : N) (phX : PhdrInfo).
    Hypothesis asan_side : asan_sideC_stmt segsX pcX phX.

    Lemma middleC : forall lim, 2^31 <= lim -> forall enS enT inp,
      valid_entry (mkImage psegs p_init_pc p_phdrs) enS inp -> valid_entry (mkImage segsX pcX phX) enT inp -> valid_input_either inp ->
      trace_equiv (tree_traces (tP inp enS) (mo0 psegs lim enS inp)) (TAC lim inp enT).
    Proof.
      intros lim Hlim enS enT inp HvS HvT Hi. unfold tP, TAC.
      apply (equiv_PP_D lim Hlim); [exact HvS | exact (toP_valid _ _ _ enT inp HvT) | exact Hi].
    Qed.

    Theorem zc_base_asan :
      strong_universal_error_free_T_scfg_budgets alloc_forced_cfg SanitizerBudgets.lim_source SanitizerBudgets.lim_target
        (mkImage psegs p_init_pc p_phdrs) (mkImage segsX pcX phX).
    Proof.
      exact (side_ok_equiv_budgets sanitizer_source_limit target_alloc_limit _ _ _ _ _ _ _ (TAC sanitizer_source_limit)
               (plain_side_okC _ ImgFacts.lim_s) (asan_side _ ImgFacts.lim_s) (middleC _ ImgFacts.lim_s)).
    Qed.
  End AsanSide.
End Plain.
End ZTopC.
