(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/LB_AG.v, SHA-256
   099633aba4ecfaa3a4dfcdb005c5817421ff70a76cae42d6d9901dc4748c312d and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/LB_WFree.v, SHA-256
   c7f629e3c7157f1833473850c61b7a1f15c452220931fd773e1eb02d9f262f36; items without data of
   asan_agrees_alloc_forced_only/Spec/LB_AG.v, asan_agrees_alloc_forced_only/Spec/LB_WFree.v; names of files that are
   joined now. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date; comments reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/LB_WFree_general.v, SHA-256
   fa2d59ca790b07586cb81d791aa97c2112bd7915822fd2f8bcedcd2f33e6174c; with the module paths of this target. *)
(* 2 modules: definitions, lemmas and tactics that hold no data of the program, from LB_WFreeAndLB_AG.LB_AG (LB_AG);
   LB_WFreeAndLB_AG.LB_WFree (LB_WFree). *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List Bool.Bool micromega.Lia Sorting.Permutation Vectors.FinFun.
From stdpp Require gmap.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.State LinuxProcessSem.Specs.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require MallocAnd3More
  KInv
  MI_KitAnd2More LB_Inv RSimProgAnd5More LB_Bound.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require MI_Cnt_general MI_Inv_general.

Module LB_AG.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia
  Stdlib.Sorting.Permutation Stdlib.Vectors.FinFun stdpp.gmap MallocAnd3More.Malloc MI_Inv_general.MI_Inv
    MI_KitAnd2More.MI_Kit
  MI_Cnt_general.MI_Cnt LB_Inv LB_Bound.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Lemma adj_small sc size c : adj sc size c = c \/ adj sc size c <= 5.
Proof. unfold adj. repeat (destruct (_ && _); [right; lia|]). left. reflexivity. Qed.
Section AGTQ.
Variables (stI st : mstate).
Variables (m p : aptr).
Hypothesis LKm : forall x, x <> m -> s_metas st !! x = s_metas stI !! x.
Lemma MR_st x : x <> m -> MR st x = MR stI x.
Proof. intros NE. unfold MR, get_meta_rec. rewrite (LKm x NE). reflexivity. Qed.
Lemma gmetas_hosts x b : In (x, b) (gmetas stI) -> exists b', hosts stI b' x.
Proof. intros H. apply gmetas_in in H as [aix Hb]. exists b, aix. exact Hb. Qed.
End AGTQ.
End LB_AG.

Module LB_WFree.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia
  Stdlib.Sorting.Permutation stdpp.gmap LinuxProcessSemantics.LinuxProcessSem.BvBase
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Specs MallocAnd3More.Malloc KInv
  MI_Inv_general.MI_Inv LB_Inv RSimProgAnd5More.LB_Sum.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Lemma MIS_sub st BL c c0 : MIS st (bl_remove c0 BL) c <= MIS st BL c.
Proof.
  unfold MIS. induction BL as [|k l IH]; cbn; [lia|]. destruct (aptr_eqb (bslot k) c0); rewrite ?zcount_cons; [| lia].
  pose proof (zcount_nonneg (fun k0 : blk => match slotcls st (bslot k0) with Some c' => (c' =? c) && (size_to_class (bsize k0) =? c - 1) | None => false end) l).
  destruct (match slotcls st (bslot k) with Some c' => (c' =? c) && (size_to_class (bsize k) =? c - 1) | None => false end); lia.
Qed.
Lemma LR_sub BL c c0 : LR (bl_remove c0 BL) c <= LR BL c.
Proof.
  unfold LR. induction BL as [|k l IH]; cbn; [lia|]. destruct (aptr_eqb (bslot k) c0); rewrite ?zcount_cons; [| lia].
  pose proof (zcount_nonneg (fun k0 : blk => negb (isbig k0) && (size_to_class (bsize k0) =? c)) l). destruct (negb (isbig k) && _); lia.
Qed.
Lemma n63_sub BL c0 : n63 (bl_remove c0 BL) <= n63 BL.
Proof.
  unfold n63. induction BL as [|k l IH]; cbn; [lia|]. destruct (aptr_eqb (bslot k) c0); rewrite ?zcount_cons; [| lia].
  pose proof (zcount_nonneg isbig l). destruct (isbig k); lia.
Qed.
Lemma In_bl_remove k c0 BL : In k (bl_remove c0 BL) -> In k BL.
Proof. induction BL as [|k' l IH]; cbn; [tauto|]. destruct (aptr_eqb (bslot k') c0); cbn; tauto. Qed.
Lemma mask_le0_zero x : 0 <= x -> (forall i, 0 <= i -> Z.testbit x i = true -> i <= 0) -> Z.testbit x 0 = false -> x = 0.
Proof.
  intros Hx Hb H0. apply Z.bits_inj_0. intros j.
  destruct (Z_lt_dec j 0) as [Hn|Hn]; [apply Z.testbit_neg_r; lia|].
  destruct (Z.testbit x j) eqn:E; [| reflexivity]. exfalso.
  pose proof (Hb j ltac:(lia) E). assert (j = 0) by lia. subst j. rewrite H0 in E. discriminate.
Qed.
Lemma bl_remove_map' c BL : map bslot (bl_remove c BL) = ap_remove c (map bslot BL).
Proof.
  induction BL as [|k BL IH]; cbn; [reflexivity|]. destruct (aptr_eqb (bslot k) c); [reflexivity|]. cbn. rewrite IH. reflexivity.
Qed.
End LB_WFree.
