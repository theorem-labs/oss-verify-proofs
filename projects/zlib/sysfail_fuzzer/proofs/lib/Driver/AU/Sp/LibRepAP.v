(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU ZtInvGzU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateCarDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRepA ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzReadM GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzInHeapSA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).
Local Notation wz z := (Z_to_bv 64 z).

Lemma lbl_relA_nil_inv LBL : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lbl_relA [] LBL -> LBL = [].
Proof. destruct LBL; cbn; [reflexivity| intros []]. Qed.
Lemma bmapA_In : forall bl LBL b blk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA bl LBL b = Some blk -> In blk LBL.
Proof.
  induction bl as [|[b' pn] bl IH]; intros [|blk0 LBL] b blk H; cbn in H; try discriminate H.
  destruct (b' =? b)%N; [injection H as ->; left; reflexivity| right; eapply IH; exact H].
Qed.
Lemma lbl_relA_app : forall a A b B, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lbl_relA a A -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lbl_relA b B -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lbl_relA (a ++ b) (A ++ B).
Proof.
  induction a as [|[i [p n]] a IH]; intros [|blk A] b B Ha Hb; cbn in Ha |- *; try contradiction; [exact Hb|].
  destruct Ha as (E1 & E2 & Ha). split; [exact E1| split; [exact E2| apply IH; assumption]].
Qed.

Lemma bmapA_app_new : forall nb NL bl LBL b, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lbl_relA nb NL -> ~ In b (map fst nb) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA (nb ++ bl) (NL ++ LBL) b = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA bl LBL b.
Proof.
  induction nb as [|[i [p n]] nb IH]; intros [|blk NL] bl LBL b Hr Hn; cbn in Hr |- *; try contradiction; [reflexivity|].
  destruct (N.eqb_spec i b) as [->|NE]; [exfalso; apply Hn; left; reflexivity|].
  apply IH; [tauto| intros Hin; apply Hn; right; exact Hin].
Qed.
Lemma blk_remove_notinA : forall b (bl : list (N * (aptrA * Z))), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.blk_lookup b bl = None -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.blk_remove b bl = bl.
Proof.
  induction bl as [|[b' pq] bl IH]; cbn; intros H; [reflexivity|].
  destruct (b' =? b)%N; [discriminate H| rewrite IH; [reflexivity| exact H]].
Qed.
Lemma bremA_remove : forall b (bl : list (N * (aptrA * Z))), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bremA b bl = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.blk_remove b bl.
Proof.
  intros b bl. unfold bremA. destruct (blk_lookup b bl) eqn:E; [reflexivity| symmetry; apply blk_remove_notinA; exact E].
Qed.
Lemma lbl_relA_rem : forall b (bl : list (N * (aptrA * Z))) LBL, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lbl_relA bl LBL -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lbl_relA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.blk_remove b bl) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lremA b bl LBL).
Proof.
  induction bl as [|[i [p n]] bl IH]; intros [|blk LBL] Hr; cbn in Hr |- *; try contradiction; [exact I|].
  destruct (i =? b)%N; [tauto| cbn; repeat split; try tauto]. apply IH. tauto.
Qed.
Lemma bmapA_rem : forall b (bl : list (N * (aptrA * Z))) LBL x, List.NoDup (map fst bl) -> x <> b -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lbl_relA bl LBL ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.blk_remove b bl) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lremA b bl LBL) x = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA bl LBL x.
Proof.
  induction bl as [|[i [p n]] bl IH]; intros [|blk LBL] x ND NE Hr; cbn in Hr |- *; try contradiction; [reflexivity|].
  inversion ND as [|i0 l0 NI ND']; subst.
  destruct (N.eqb_spec i b) as [->|NEb].
  - cbn. destruct (N.eqb_spec b x) as [->|_]; [exfalso; exact (NE eq_refl)| reflexivity].
  - cbn. destruct (i =? x)%N; [reflexivity|]. apply IH; [exact ND'| exact NE| tauto].
Qed.
Lemma lremA_bremA_rel : forall b bl LBL, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lbl_relA bl LBL -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lbl_relA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bremA b bl) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lremA b bl LBL).
Proof. intros b bl LBL Hr. rewrite bremA_remove. apply lbl_relA_rem. exact Hr. Qed.
Lemma lbl_relA_rems : forall F bl LBL, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lbl_relA bl LBL -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lbl_relA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bremsA F bl) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lremsA F bl LBL).
Proof. induction F as [|b F IH]; intros bl LBL Hr; cbn; [exact Hr|]. apply IH. apply lremA_bremA_rel. exact Hr. Qed.
Lemma NoDup_bremA : forall b (bl : list (N * (aptrA * Z))), List.NoDup (map fst bl) -> List.NoDup (map fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bremA b bl)).
Proof.
  intros b bl ND. rewrite bremA_remove. revert ND. induction bl as [|[i pq] bl IH]; cbn; intros ND; [constructor|].
  inversion ND as [|i0 l0 NI ND']; subst. destruct (i =? b)%N; [exact ND'|]. cbn. constructor; [| apply IH; exact ND'].
  intros Hin. apply NI. clear -Hin. induction bl as [|[i' pq'] bl IH]; cbn in *; [exact Hin|].
  destruct (i' =? b)%N; [right; exact Hin| destruct Hin as [Hin|Hin]; [left; exact Hin| right; apply IH; exact Hin]].
Qed.
Lemma bmapA_rems : forall F bl LBL x, List.NoDup (map fst bl) -> ~ In x F -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lbl_relA bl LBL ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bremsA F bl) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lremsA F bl LBL) x = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA bl LBL x.
Proof.
  induction F as [|b F IH]; intros bl LBL x ND NI Hr; cbn; [reflexivity|].
  rewrite IH; [| apply NoDup_bremA; exact ND| intros Hin; apply NI; right; exact Hin| apply lremA_bremA_rel; exact Hr].
  rewrite bremA_remove. apply bmapA_rem; [exact ND| intros ->; apply NI; left; reflexivity| exact Hr].
Qed.
Lemma blk_lookup_in_fstA b (bs : list (N * (aptrA * Z))) pq :
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.blk_lookup b bs = Some pq -> Permutation (map fst bs) (b :: map fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.blk_remove b bs)).
Proof.
  induction bs as [|[b' pq'] bs IH]; cbn; intros Hl; [discriminate|].
  destruct (N.eqb_spec b' b) as [->|Hne]; [apply Permutation_refl|]. cbn.
  etransitivity; [apply perm_skip; apply IH; exact Hl| apply perm_swap].
Qed.
Lemma blk_lookup_none_notinA b (bs : list (N * (aptrA * Z))) : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.blk_lookup b bs = None -> ~ In b (map fst bs).
Proof.
  induction bs as [|[b' pq'] bs IH]; cbn; intros Hl; [tauto|].
  destruct (N.eqb_spec b' b) as [->|Hne]; [discriminate|]. intros [E|Hin]; [congruence| exact (IH Hl Hin)].
Qed.

Lemma bremsA_frees_perm : forall (F : list N) (bs : list (N * (aptrA * Z))) rest,
  Permutation (map fst bs) (F ++ rest) -> Permutation (map fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bremsA F bs)) rest.
Proof.
  induction F as [|b F IH]; intros bs rest HP; cbn [bremsA app] in *; [exact HP|].
  rewrite bremA_remove. destruct (blk_lookup b bs) as [pq|] eqn:HL.
  - apply IH. apply Permutation_cons_inv with (a := b). etransitivity; [| exact HP]. symmetry.
    apply (blk_lookup_in_fstA b bs pq). exact HL.
  - exfalso. apply (blk_lookup_none_notinA b bs HL). eapply Permutation_in; [symmetry; exact HP|]. left. reflexivity.
Qed.
Lemma nodup_app_disjA {A} (l1 l2 : list A) x : List.NoDup (l1 ++ l2) -> In x l1 -> In x l2 -> False.
Proof.
  induction l1 as [|y l1 IH]; cbn; intros ND H1 H2; [exact H1|].
  inversion ND as [|y0 l0 NI ND']; subst. destruct H1 as [->|H1]; [apply NI; apply in_app_iff; right; exact H2| exact (IH ND' H1 H2)].
Qed.
Lemma nodup_app_lA {A} (l1 l2 : list A) : List.NoDup (l1 ++ l2) -> List.NoDup l2.
Proof. induction l1 as [|y l1 IH]; cbn; intros ND; [exact ND|]. inversion ND; subst. apply IH. assumption. Qed.
Lemma slots_disjointA : forall (h : list (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.handle OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj)) i j b, List.NoDup (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.slots_blksA h) -> i <> j ->
  (i < length h)%nat -> (j < length h)%nat ->
  In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.obj_blksA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p (nth i h OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty))) -> In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.obj_blksA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p (nth j h OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty))) -> False.
Proof.
  induction h as [|e h IH]; intros i j b ND NE Hi Hj Hbi Hbj; cbn [length] in Hi, Hj; [lia|].
  unfold slots_blksA in ND. cbn [flat_map] in ND. fold (slots_blksA h) in ND.
  assert (SUB : forall k, (k < length h)%nat -> forall x, In x (obj_blksA (h_p (nth k h h_empty))) -> In x (slots_blksA h)).
  { intros k Hk x Hx. unfold slots_blksA. apply in_flat_map. exists (nth k h h_empty). split; [apply nth_In; exact Hk| exact Hx]. }
  destruct i as [|i], j as [|j]; cbn [nth] in Hbi, Hbj; [lia| | |].
  - exact (nodup_app_disjA _ _ b ND Hbi (SUB j ltac:(lia) b Hbj)).
  - exact (nodup_app_disjA _ _ b ND Hbj (SUB i ltac:(lia) b Hbi)).
  - exact (IH i j b (nodup_app_lA _ _ ND) ltac:(lia) ltac:(lia) ltac:(lia) Hbi Hbj).
Qed.

Lemma slot_ids_inA : forall (h : list (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.handle OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj)) (bl : list (N * (aptrA * Z))) j b,
  Permutation (map fst bl) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.slots_blksA h) -> In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.obj_blksA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p (nth j h OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty))) -> In b (map fst bl).
Proof.
  intros h bl j b PM Hb. eapply Permutation_in; [symmetry; exact PM|].
  unfold slots_blksA. apply in_flat_map. exists (nth j h h_empty). split; [| exact Hb].
  destruct (nth_in_or_default j h h_empty) as [Hin| E]; [exact Hin|]. rewrite E in Hb. cbn in Hb. destruct Hb.
Qed.
Lemma obj_blksA_nonlib o : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.lib_payload o = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.obj_blksA o = [].
Proof. destruct o as [[bs|bs|z ds|z st|g|f]|]; cbn; intros H; try reflexivity; discriminate H. Qed.
Lemma slots_blksA_nonlib h : Forall (fun e => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.lib_payload (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p e) = false) h -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.slots_blksA h = [].
Proof.
  induction h as [|e h IH]; cbn [slots_blksA flat_map]; intros HF; [reflexivity|].
  apply Forall_cons_iff in HF as [H1 H2]. unfold slots_blksA in IH. rewrite (obj_blksA_nonlib _ H1), IH; auto.
Qed.
Lemma slots_blksA_set_nth : forall h i e, (i < length h)%nat ->
  Permutation (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.slots_blksA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.set_nth i h e) ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.obj_blksA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p (nth i h OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.slots_blksA h ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.obj_blksA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p e)).
Proof.
  induction h as [|x h IH]; intros [|i] e Hi; cbn [length set_nth nth slots_blksA flat_map] in *; try lia.
  - fold (slots_blksA h). rewrite <- !app_assoc. etransitivity; [apply Permutation_app_head; apply Permutation_app_comm|].
    etransitivity; [apply Permutation_app_swap_app|]. apply Permutation_app_head. apply Permutation_app_comm.
  - fold (slots_blksA h). fold (slots_blksA (set_nth i h e)). rewrite <- !app_assoc. apply Permutation_app_head. apply IH. lia.
Qed.
Lemma set_nth_oobA {A} : forall (l : list A) i v, (length l <= i)%nat -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.set_nth i l v = l.
Proof. induction l as [|x l IH]; intros [|i] v H; cbn in *; try reflexivity; try lia. rewrite IH; [reflexivity| lia]. Qed.
Lemma kind_ofA_none o : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.kind_ofA o = 0 -> o = None.
Proof. destruct o as [[bs|bs|z ds|z st|g|f]|]; cbv; intros H; try reflexivity; discriminate H. Qed.

Lemma words_apartA_set : forall (h : list (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.handle OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj)) ps i e pv, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.slot_words_apartA h ps -> length h = 16%nat ->
  length ps = 16%nat ->
  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p e <> None -> forall j, (j < 16)%nat -> j <> i -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p (nth j h OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty) <> None -> nth j ps 0 <> pv) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.slot_words_apartA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.set_nth i h e) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.set_nth i ps pv).
Proof.
  intros h ps i e pv DW Lh Lp NEW j1 j2 H1 H2 NE O1 O2 FD.
  destruct (Nat.eq_dec j1 i) as [->|N1]; destruct (Nat.eq_dec j2 i) as [->|N2].
  - exfalso. exact (NE eq_refl).
  - rewrite (nth_set_nth_same h i e) in O1 by lia. rewrite (nth_set_nth_other h i j2) in O2 by exact N2.
    rewrite (nth_set_nth_same ps i pv) by lia. rewrite (nth_set_nth_other ps i j2) by exact N2.
    intros E. exact (NEW O1 j2 H2 N2 O2 (eq_sym E)).
  - rewrite (nth_set_nth_same h i e) in O2 by lia. rewrite (nth_set_nth_other h i j1) in O1 by exact N1.
    rewrite (nth_set_nth_same ps i pv) by lia. rewrite (nth_set_nth_other ps i j1) by exact N1.
    exact (NEW O2 j1 H1 N1 O1).
  - rewrite (nth_set_nth_other h i j1) in O1 by exact N1. rewrite (nth_set_nth_other h i j2) in O2 by exact N2.
    rewrite (nth_set_nth_other ps i j1) by exact N1. rewrite (nth_set_nth_other ps i j2) by exact N2.
    rewrite (nth_set_nth_other h i j1) in FD by exact N1. rewrite (nth_set_nth_other h i j2) in FD by exact N2.
    exact (DW j1 j2 H1 H2 NE O1 O2 FD).
Qed.
Lemma words_apartA_clear : forall (h : list (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.handle OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj)) ps i, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.slot_words_apartA h ps -> length h = 16%nat ->
  length ps = 16%nat -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.slot_words_apartA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.set_nth i h OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.set_nth i ps 0).
Proof. intros h ps i DW Lh Lp. apply words_apartA_set; [exact DW| exact Lh| exact Lp|]. intros H. exfalso. apply H. reflexivity. Qed.

Lemma in_set_nth_invA {A} : forall (l : list A) i v x, In x (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.set_nth i l v) -> x = v \/ In x l.
Proof.
  induction l as [|y l IH]; intros [|i] v x H; cbn in H; [destruct H| destruct H| |].
  - destruct H as [<-|H]; [left; reflexivity| right; right; exact H].
  - destruct H as [<-|H]; [right; left; reflexivity|]. destruct (IH i v x H) as [E|E]; [left; exact E| right; right; exact E].
Qed.
Ltac zi_unfoldA := unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.HDR_IDS_FRESH, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.IBUF_IDS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.DEF_GZHEAD_NUL, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.INF_HEAD_IDS,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.IHDR_VIEW, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.INF_HEAD_FIT, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.DEF_GZHEAD_XLEN, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.HEAD_ROLES, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.INF_CAR, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.WIN_BYTES,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.DEF_HDRP, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.GZ_SLOT_MODE, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ZT_ERRNO_RANGE in *.
Lemma ztinvA_ext : forall (d d' : DS), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv d -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv d'.
Proof. intros d d' Eh Et H. zi_unfoldA. rewrite Eh, Et. exact H. Qed.
Lemma zi_view_headA : forall (t : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt), (forall id b, In (id, b) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_ibufs t) -> In id (map fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_heads t))) ->
  forall x, In x (map fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_ibufs t)) -> In x (map fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_heads t)).
Proof. intros t IB x Hx. apply in_map_iff in Hx. destruct Hx as ([k v] & Ek & Hk). cbn [fst] in Ek. subst k. exact (IB x v Hk). Qed.
Lemma zi_head_posA : forall (t : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt), Forall (fun e : Z * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.GzHeader.gz_header => 0 < fst e < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_next_hid t) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_heads t) ->
  forall x, In x (map fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_heads t)) -> 0 < x.
Proof. intros t HF x Hx. apply in_map_iff in Hx. destruct Hx as (e & <- & He). exact (proj1 (proj1 (Forall_forall _ _) HF e He)). Qed.
Lemma zt_slot_okA_gz : forall t e, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.zt_slot_okA t e -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvGzU.gz_slot_mode_ok e.
Proof. intros t e OK g E. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.zt_slot_okA in OK. rewrite E in OK. exact OK. Qed.
Lemma ztinvA_set : forall (d : DS) i e, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv d -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.zt_slot_okA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d) e ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_h d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.set_nth i (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) e)).
Proof.
  intros d i e H OK. pose proof H as ((HF & N1) & IB & DG & IH & IV & FT & XL & (RD & RI) & IC & WB & DH & GZ & ER). zi_unfoldA.
  cbn [sd_h d_h d_t].
  assert (NZ : ~ In 0 (map fst (zt_ibufs (d_t d)))).
  { intros C. pose proof (zi_head_posA _ HF 0 (zi_view_headA _ IB 0 C)). lia. }
  pose proof (zt_slot_okA_gz _ _ OK) as OKG.
  unfold zt_slot_okA in OK.
  split; [split; [exact HF| exact N1]|]. split; [exact IB|].
  split; [| split; [| split; [exact IV| split; [| split; [| split; [split| split; [| split; [exact WB| split]]]]]]]].
  - intros e0 z ds Hin Hp. destruct (in_set_nth_invA _ _ _ _ Hin) as [->|Hin']; [| exact (DG e0 z ds Hin' Hp)].
    rewrite Hp in OK. destruct OK as ([G0|(Gin & GN & _)] & _); [left; exact G0| right; split; [exact Gin| exact GN]].
  - intros e0 z st Hin Hp. destruct (in_set_nth_invA _ _ _ _ Hin) as [->|Hin']; [| exact (IH e0 z st Hin' Hp)].
    rewrite Hp in OK. destruct OK as ([G0|(Gv & _)] & _); [left; exact G0| right; exact (zi_view_headA _ IB _ Gv)].
  - intros e0 z st Hin Hp NZ0. destruct (in_set_nth_invA _ _ _ _ Hin) as [->|Hin']; [| exact (FT e0 z st Hin' Hp NZ0)].
    rewrite Hp in OK. destruct OK as ([G0|(_ & GF)] & _); [contradiction| exact GF].
  - intros e0 z ds Hin Hp NZ0. destruct (in_set_nth_invA _ _ _ _ Hin) as [->|Hin']; [| exact (XL e0 z ds Hin' Hp NZ0)].
    rewrite Hp in OK. destruct OK as ([G0|(_ & _ & GX & _)] & _); [contradiction| exact GX].
  - intros e0 z ds Hin Hp. destruct (in_set_nth_invA _ _ _ _ Hin) as [->|Hin']; [| exact (RD e0 z ds Hin' Hp)].
    rewrite Hp in OK. destruct OK as ([G0|(_ & _ & _ & GV)] & _); [rewrite G0; exact NZ| exact GV].
  - intros e0 z st Hin Hp. destruct (in_set_nth_invA _ _ _ _ Hin) as [->|Hin']; [| exact (RI e0 z st Hin' Hp)].
    rewrite Hp in OK. destruct OK as ([G0|(Gv & _)] & _); [left; exact G0| right; exact Gv].
  - intros e0 z st Hin Hp. destruct (in_set_nth_invA _ _ _ _ Hin) as [->|Hin']; [| exact (IC e0 z st Hin' Hp)].
    rewrite Hp in OK. exact (proj2 OK).
  - intros e0 z ds Hin Hp. destruct (in_set_nth_invA _ _ _ _ Hin) as [->|Hin']; [| exact (DH e0 z ds Hin' Hp)].
    rewrite Hp in OK. exact (proj2 OK).
  - split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvGzU.GZ_SLOT_MODE_set d i e GZ OKG)| exact ER].
Qed.
Lemma ztinvA_clear : forall (d : DS) i, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv d -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_h d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.set_nth i (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty)).
Proof. intros d i H. apply ztinvA_set; [exact H| exact I]. Qed.
Lemma ztinvA_begun : forall (d : DS), Forall (fun e => e = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_heads (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d) = [] ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_ibufs (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d) = [] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_ihdr (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d) = 0 -> 1 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_next_hid (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_win (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_make (Z.of_N OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.SC_WIN) 0 -> - 2 ^ 31 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_errno (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d) < 2 ^ 31 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv d.
Proof.
  intros d HE H0 I0 Z0 N1 HW ER. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvGzU.GZ_SLOT_MODE_begun d HE) as GZ. zi_unfoldA. rewrite H0, I0, Z0. rewrite Forall_forall in HE.
  assert (NS : forall e (P : Prop), In e (d_h d) -> h_p e <> None -> P).
  { intros e P Hin Hp. rewrite (HE e Hin) in Hp. exfalso. apply Hp. reflexivity. }
  split; [split; [constructor| exact N1]|]. split; [intros id b []|].
  split; [intros e z ds Hin Hp; exact (NS e _ Hin ltac:(rewrite Hp; discriminate))|].
  split; [intros e z st Hin Hp; exact (NS e _ Hin ltac:(rewrite Hp; discriminate))|].
  split; [intros C; exfalso; apply C; reflexivity|].
  split; [intros e z st Hin Hp; exact (NS e _ Hin ltac:(rewrite Hp; discriminate))|].
  split; [intros e z ds Hin Hp; exact (NS e _ Hin ltac:(rewrite Hp; discriminate))|].
  split; [split; [intros e z ds Hin Hp; exact (NS e _ Hin ltac:(rewrite Hp; discriminate))|]|].
  - intros e z st Hin Hp; exact (NS e _ Hin ltac:(rewrite Hp; discriminate)).
  - split; [intros e z st Hin Hp; exact (NS e _ Hin ltac:(rewrite Hp; discriminate))|].
    split.
    + rewrite HW. split; [apply ZIface.arr_len_make| intros j; rewrite ZIface.arr_get_make; lia].
    + split; [intros e z ds Hin Hp; exact (NS e _ Hin ltac:(rewrite Hp; discriminate))| split; [exact GZ| exact ER]].
Qed.

Lemma bytes_at_agreeL : forall segs (m m' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem) a bs, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at segs m a bs ->
  (forall x, a <= x < a + Z.of_nat (length bs) -> m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa x) = m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa x)) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at segs m' a bs.
Proof.
  intros segs m m' a bs (H0 & H1 & H) AG. split; [exact H0| split; [exact H1|]]. intros i Hi.
  rewrite <- (H i Hi). unfold mrd. rewrite (AG (a + Z.of_nat i)) by lia. reflexivity.
Qed.
Lemma rw_cells_agreeL : forall segs (m m' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem) A cs, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells segs m A cs ->
  (forall x, A <= x < A + Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_size cs) -> m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa x) = m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa x)) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells segs m' A cs.
Proof.
  intros segs m m' A cs [[WF BY] (W0 & W1 & W)] AG. split; [split; [exact WF|]|].
  - eapply bytes_at_agreeL; [exact BY|]. intros x Hx. apply AG. rewrite (cells_bytes_length cs WF) in Hx. exact Hx.
  - split; [exact W0| split; [exact W1|]]. intros i Hi. unfold wview. rewrite (AG (A + i)) by lia. apply (W i Hi).
Qed.
Lemma length_to_bytesA l : length (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Stdio.to_bytes l) = length l.
Proof. unfold to_bytes. apply length_map. Qed.

Lemma bytes_keepA : forall (m m' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem) a bs, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m a bs ->
  (forall x, 0 <= x < 2^64 -> a <= x < a + Z.of_nat (length bs) -> m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa x) = m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa x)) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' a bs.
Proof.
  intros m m' a bs BY AG. pose proof BY as (H0 & H1 & _). eapply bytes_at_agreeL; [exact BY|].
  intros x Hx. apply AG; [lia| exact Hx].
Qed.
Lemma rw_cells_keepA : forall (m m' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem) A cs, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m A cs ->
  (forall x, 0 <= x < 2^64 -> A <= x < A + Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_size cs) -> m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa x) = m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa x)) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' A cs.
Proof.
  intros m m' A cs RW AG. pose proof RW as [[WF (H0 & H1 & _)] _]. pose proof (cells_bytes_length cs WF) as CL.
  eapply rw_cells_agreeL; [exact RW|]. intros x Hx. apply AG; [rewrite CL in H1; lia| exact Hx].
Qed.

Lemma pay_arenaA_cons_in : forall (blk b : ablk3) LA, (3 <= length LA)%nat ->
  In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteS.pay_arenaA LA) -> In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteS.pay_arenaA (blk :: LA)).
Proof.
  intros blk b LA HL Hin. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteS.pay_arenaA in *. cbn [length].
  destruct (Nat.eq_dec (length LA) 3) as [E3|N3]; [rewrite E3 in Hin; destruct Hin|].
  replace (S (length LA) - 4)%nat with (S (length LA - 4)) by lia. cbn [firstn]. right. exact Hin.
Qed.
Lemma pay_arenaA_sub : forall LA b, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteS.pay_arenaA LA) -> In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.lib_arenaA LA).
Proof.
  intros LA b Hin. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteS.pay_arenaA, lib_arenaA in *.
  replace (firstn (length LA - 4) LA) with (firstn (length LA - 4) (firstn (length LA - 3) LA)) in Hin
    by (rewrite firstn_firstn; f_equal; lia).
  rewrite <- (firstn_skipn (length LA - 4) (firstn (length LA - 3) LA)). apply in_or_app. left. exact Hin.
Qed.
Lemma in_lib_arenaA_cons : forall blk LA pv n, (3 <= length LA)%nat -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.in_lib_arenaA LA pv n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.in_lib_arenaA (blk :: LA) pv n.
Proof. intros blk LA pv n HL (b & Hb & E & R). exists b. split; [apply pay_arenaA_cons_in; assumption| auto]. Qed.
Lemma fp_blksA_in : forall bl LBL ids a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.fp_blksA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA bl LBL) ids a -> (exists b, In b LBL /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size b).
Proof. intros bl LBL ids a (b & blk & _ & HL & R). exists blk. split; [eapply bmapA_In; exact HL| exact R]. Qed.
Lemma in_lib_arenaA_strm : forall LA pv a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.in_lib_arenaA LA pv 112 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.fp_strmA pv a -> (exists b, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.lib_arenaA LA) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size b).
Proof.
  intros LA pv a (blk & Hin & E & R) Ha. unfold fp_strmA in Ha. exists blk. split; [apply pay_arenaA_sub; exact Hin|].
  subst pv. lia.
Qed.
Lemma in_lib_arenaA_bytes : forall LA pv n a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.in_lib_arenaA LA pv n -> pv <= a < pv + n -> (exists b, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.lib_arenaA LA) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size b).
Proof. intros LA pv n a (blk & Hin & E & R) Ha. exists blk. split; [apply pay_arenaA_sub; exact Hin|]. subst pv. lia. Qed.

Lemma statics_rngA_dslc : forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.statics_rngA a -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.A_DSLC_LO <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.A_DSLC_HI.
Proof. intros a Ha. unfold statics_rngA in Ha. unfold A_DSLC_LO, A_DSLC_HI. lia. Qed.
Lemma ihdr_rangeA_dslc : forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.ihdr_rangeA a -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.A_DSLC_LO <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.A_DSLC_HI.
Proof. intros a Ha. unfold ihdr_rangeA in Ha. unfold A_DSLC_LO, A_DSLC_HI. lia. Qed.
Lemma statics_rngA_fine : forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.statics_rngA a ->
  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_fa_ready <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_win + 32) \/ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_dsl_alloc_armed <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_dsl_alloc_armed + 32).
Proof. intros a Ha. unfold statics_rngA in Ha. lia. Qed.
Lemma ihdr_rangeA_fine : forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.ihdr_rangeA a ->
  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_fa_ready <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_win + 32) \/ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_dsl_alloc_armed <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_dsl_alloc_armed + 32).
Proof. intros a Ha. unfold ihdr_rangeA in Ha. lia. Qed.



Lemma bufs_neA_rhinv : forall g, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzReadM.gz_rhinv g ->
  (forall b s, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_in g = Some (b, s) -> s <> [])
  /\ (forall b s, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_out g = Some (b, s) -> s <> []).
Proof.
  intros g (_ & _ & [(S0 & I & O)|(SP & bi & ii & bo & oo & I & LI & O & LO)] & _).
  - split; intros b s E; congruence.
  - split; intros b s E H; subst s.
    + rewrite I in E. inversion E; subst. cbn in LI. lia.
    + rewrite O in E. inversion E; subst. cbn in LO. lia.
Qed.
Lemma bufs_neA_wok : forall g, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWrite_m.gz_wok g ->
  (forall b s, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_in g = Some (b, s) -> s <> [])
  /\ (forall b s, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_out g = Some (b, s) -> s <> []).
Proof.
  intros g (_ & W8 & _ & D01 & _ & _ & _ & _ & Z0 & NZ).
  destruct (Z.eq_dec (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_size g) 0) as [E0|E0].
  - destruct (Z0 E0) as (I & O & _). split; intros b s E; congruence.
  - destruct (NZ E0) as (_ & (bi & bs & I & LI & _) & _ & DR & DZ).
    split; intros b s E H; subst s.
    + rewrite I in E. inversion E; subst. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWrite_m.zlen in LI. cbn in LI. lia.
    + destruct D01 as [D|D].
      * destruct (DZ D) as (bo & os & z & ds & q & O & LO & _). rewrite O in E. inversion E; subst.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWrite_m.zlen in LO. cbn in LO. lia.
      * destruct (DR D) as (O & _). congruence.
Qed.

Lemma bmapA_some_idsA : forall (bl : list (N * (aptrA * Z))) LBL b k,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA bl LBL b = Some k -> In b (map fst bl).
Proof.
  induction bl as [|[b' pn] bl IH]; intros [|blk0 LBL] b k H; cbn in H; try discriminate H.
  destruct (b' =? b)%N eqn:E; [apply N.eqb_eq in E; subst; left; reflexivity| right; eapply IH; exact H].
Qed.

 
Lemma shadow_rangeA : forall a, 0 <= a < 2^64 -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of a < 2^64.
Proof.
  intros a Ha. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB.
  rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.
Lemma with_shadowA_monoA : forall (P Q : Z -> Prop) a, (forall x, P x -> Q x) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.with_shadowA P a -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.with_shadowA Q a.
Proof. intros P Q a PQ [H|(a' & H & ->)]; [left; exact (PQ a H)| right; exists a'; split; [exact (PQ a' H)| reflexivity]]. Qed.
Lemma keepsA_reflA : forall m P, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.keepsA m m P.
Proof. intros m P a _ _. split; [reflexivity| exact (fun H => H)]. Qed.
Lemma fp_blksA_agreeA : forall (L L' : N -> option ablk3) ids a, (forall b, In b ids -> L' b = L b) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.fp_blksA L' ids a -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.fp_blksA L ids a.
Proof. intros L L' ids a HL (b & k & Hb & Hk & Hr). exists b, k. rewrite (HL b Hb) in Hk. auto. Qed.

Ltac ab3n := unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.ab3_addr, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.ab3_size, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size in *.
Lemma buf_okA_keepA : forall (m m' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem) (L L' : N -> option ablk3) o a lo hi,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzStateAU.buf_okA m L o a lo hi ->
  (forall b s, o = Some (b, s) -> s <> []) ->
  (forall b s, o = Some (b, s) -> L' b = L b) ->
  (forall b s k x, o = Some (b, s) -> L b = Some k -> ab3_addr k <= x < ab3_addr k + ab3_size k -> 0 <= x < 2^64 ->
     m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa x) = m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa x)) ->
  (forall b s k x, o = Some (b, s) -> L b = Some k -> ab3_addr k <= x < ab3_addr k + ab3_size k -> 0 <= x < 2^64 ->
     m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of x))
     = m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of x))) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzStateAU.buf_okA m' L' o a lo hi.
Proof.
  intros m m' L L' o a lo hi H NE HL HV HS. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzStateAU.buf_okA in *.
  destruct o as [[b s]|]; [| exact I].
  destruct H as ((k & Hk & Ek & Hn) & Hr1 & Hr2 & (j1 & j2 & Hc) & Hsh).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_bound OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS _ _ _ Hc) as [B0 B1].
  cbn [cells_size csize] in B1.
  assert (NS : (1 <= length s)%nat) by (destruct s; [exfalso; exact (NE b [] eq_refl eq_refl)| cbn; lia]).
  split; [exists k; rewrite (HL b s eq_refl); repeat split; assumption|]. split; [exact Hr1|]. split; [exact Hr2|].
  split.
  - exists j1, j2. apply (rw_cells_keepA m m' a _ Hc). intros x Hx0 Hx. cbn [cells_size csize] in Hx.
    apply (HV b s k x eq_refl Hk); ab3n; lia.
  - apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzStateAU.blk_shA_agree m m' a _ B0 Hsh).
    + apply (HS b s k a eq_refl Hk); ab3n; lia.
    + intros x Hx. apply (HS b s k x eq_refl Hk); ab3n; lia.
Qed.

Section Laws.
  Variable srep_defA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state -> Prop.
  Variable srep_infA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state -> Prop.
  Variable trepA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.
  Hypothesis SDF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.SREP_DEF_FRAME_A srep_defA.
  Hypothesis SIF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.SREP_INF_FRAME_A srep_infA.
  Hypothesis SDM : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.SREP_DEF_MAP_A srep_defA.
  Hypothesis SIM : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.SREP_INF_MAP_A srep_infA.
  Hypothesis TRF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.TREP_FRAME_A trepA tfpA.
  Hypothesis TFP : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.TREP_FP_A trepA tfpA.
  Hypothesis TRA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.TREP_ARENA_A trepA tfpA.
  Hypothesis TRC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.TREP_CELLS_A trepA.
  Hypothesis TRB : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.TREP_BEGIN_A trepA.
  Variable gz_defrepA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem -> (N -> option ablk3) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state -> Prop.
  Variable gz_infrepA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem -> (N -> option ablk3) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state -> Prop.
  Variable gz_rhinvA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem -> (N -> option ablk3) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst -> Prop.
  Hypothesis GZDF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.GZ_DEFREP_FRAME_A gz_defrepA.
  Hypothesis GZIF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.GZ_INFREP_FRAME_A gz_infrepA.
  Hypothesis GZRF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.GZ_RHINV_FRAME_A gz_rhinvA.
  Hypothesis GZDM : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.GZ_DEFREP_MAP_A gz_defrepA.
  Hypothesis GZIM : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.GZ_INFREP_MAP_A gz_infrepA.
  Hypothesis GZRM : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.GZ_RHINV_MAP_A gz_rhinvA.
  #[local] Notation LX := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.librepAx srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA).
  #[local] Notation LR := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.librepA srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA).
  #[local] Notation SR := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.slot_repA srep_defA srep_infA gz_defrepA gz_infrepA gz_rhinvA).

  Lemma slot_repA_empty : forall m L HA LA, SR m L HA LA 0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty.
  Proof. intros. unfold slot_repA. cbn. repeat split; reflexivity. Qed.

  

  Lemma gzrepA_keepA : forall (m m' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem) (L L' : N -> option ablk3) p g,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzStateAU.gzrepA gz_defrepA gz_infrepA m L p g ->
    (forall b s, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_in g = Some (b, s) -> s <> []) ->
    (forall b s, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_out g = Some (b, s) -> s <> []) ->
    (forall b, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_blks g) -> L' b = L b) ->
    keepsA m m' (with_shadowA (fun x => fp_blksA L (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_blks g) x)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzStateAU.gzrepA gz_defrepA gz_infrepA m' L' p g.
  Proof.
    intros m m' L L' p g (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 &
                          zr1 & zr2 & Hs & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hb & Hm & Hap & Hblk) NEi NEo HL K.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_bound OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS _ _ _ Hc) as [B0 B1].
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.gz_cells cells_size csize OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.c4 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.c8] in B1.
    assert (KV1 : forall b0 k a, In b0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_blks g) -> L b0 = Some k ->
                  ab3_addr k <= a < ab3_addr k + ab3_size k -> 0 <= a < 2^64 ->
                  m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a)).
    { intros b0 k a Hb0 Hk Hr2 Ha0. apply (K a Ha0). left. exists b0, k. auto. }
    assert (KV2 : forall b0 k a, In b0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_blks g) -> L b0 = Some k ->
                  ab3_addr k <= a < ab3_addr k + ab3_size k -> 0 <= a < 2^64 ->
                  m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (shadow_of a)) = m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (shadow_of a))).
    { intros b0 k a Hb0 Hk Hr2 Ha0. apply (K (shadow_of a) (shadow_rangeA a Ha0)). right. exists a. split; [exists b0, k; auto| reflexivity]. }
    assert (SELF : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_self g) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_blks g))
      by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_blks; left; reflexivity).
    assert (EB : forall b0, In b0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateBlkA.gz_ownedA g) -> In b0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_blks g)).
    { intros b0 H0. change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_blks g) with
        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_self g :: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateBlkA.gz_ownedA g). right. exact H0. }
    pose proof Hs as (ks & Hks & HAs & Hns).
    exists pa, ma, ia, oa, nx, st, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
    split.
    { exists ks. rewrite (HL _ SELF). repeat split; assumption. }
    split.
    { apply (rw_cells_keepA m m' p _ Hc). intros a Ha0 Hr2.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.gz_cells cells_size csize OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.c4 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.c8] in Hr2.
      apply (KV1 _ ks a SELF Hks); ab3n; lia. }
    do 4 (split; [assumption|]). split; [exact Hr|].
    split.
    { destruct Hrest as (Hpb & Hpc & Hpsh & Hmsg & Hbuf & Hst).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_bound OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS _ _ _ Hpc) as [PB0 PB1].
      cbn [cells_size csize] in PB1.
      pose proof (EB _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.in_owned_path g)) as PIN.
      destruct Hpb as (kp & Hkp & HAp & Hnp).
      split; [exists kp; rewrite (HL _ PIN); repeat split; assumption|].
      split.
      { apply (rw_cells_keepA m m' pa _ Hpc). intros a Ha0 Hr2. cbn [cells_size csize] in Hr2.
        apply (KV1 _ kp a PIN Hkp); ab3n; lia. }
      split.
      { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzStateAU.blk_shA_agree m m' pa _ PB0 Hpsh).
        - apply (KV2 _ kp pa PIN Hkp); ab3n; lia.
        - intros x Hx. apply (KV2 _ kp x PIN Hkp); ab3n; lia. }
      split.
      { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzStateAU.msg_okA in *.
        destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_msg g) as [|b s] eqn:Em; [exact Hmsg|].
        destruct Hmsg as (He & (k & Hk & HA & Hn) & Hc2 & Hsh2).
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_bound OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS _ _ _ Hc2) as [MB0 MB1].
        cbn [cells_size csize] in MB1.
        pose proof (EB _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.in_owned_msg g b s Em)) as MIN.
        split; [exact He|].
        split; [exists k; rewrite (HL _ MIN); repeat split; assumption|].
        split.
        - apply (rw_cells_keepA m m' ma _ Hc2). intros a Ha0 Hr2. cbn [cells_size csize] in Hr2.
          apply (KV1 b k a MIN Hk); ab3n; lia.
        - apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzStateAU.blk_shA_agree m m' ma _ MB0 Hsh2).
          + apply (KV2 b k ma MIN Hk); ab3n; lia.
          + intros x Hx. apply (KV2 b k x MIN Hk); ab3n; lia. }
      split.
      { intros Hb2. destruct (Hbuf Hb2) as [Hi Ho]. split.
        - apply (buf_okA_keepA m m' L L' _ _ _ _ Hi NEi).
          + intros b0 s0 E. exact (HL b0 (EB _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.in_owned_in g b0 s0 E))).
          + intros b0 s0 k a E Hk Hr2 Ha0. exact (KV1 b0 k a (EB _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.in_owned_in g b0 s0 E)) Hk Hr2 Ha0).
          + intros b0 s0 k a E Hk Hr2 Ha0. exact (KV2 b0 k a (EB _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.in_owned_in g b0 s0 E)) Hk Hr2 Ha0).
        - apply (buf_okA_keepA m m' L L' _ _ _ _ Ho NEo).
          + intros b0 s0 E. exact (HL b0 (EB _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.in_owned_out g b0 s0 E))).
          + intros b0 s0 k a E Hk Hr2 Ha0. exact (KV1 b0 k a (EB _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.in_owned_out g b0 s0 E)) Hk Hr2 Ha0).
          + intros b0 s0 k a E Hk Hr2 Ha0. exact (KV2 b0 k a (EB _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.in_owned_out g b0 s0 E)) Hk Hr2 Ha0). }
      { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzStateAU.gz_strm_okA in *.
        destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_strm g) as [|z ds|z st0] eqn:Es; [exact I| |].
        - destruct Hst as [Hd Hk0]. split; [|exact Hk0].
          apply (GZDM m' L L' (p + 136) z ds).
          + apply (GZDF m m' L (p + 136) z ds Hd). intros a Ha0 Ha. apply (K a Ha0). revert Ha. apply with_shadowA_monoA.
            intros x [Hz|(b0 & k & Hb0 & Hk2 & Hr2)].
            * exists (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_self g), ks. unfold fp_strmA in Hz.
              split; [exact SELF|]. split; [exact Hks| ab3n; lia].
            * exists b0, k. split; [| split; [exact Hk2| exact Hr2]].
              apply EB. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.in_owned_strm. rewrite Es. exact Hb0.
          + intros b0 Hb0. apply HL. apply EB. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.in_owned_strm. rewrite Es. exact Hb0.
        - apply (GZIM m' L L' (p + 136) z st0).
          + apply (GZIF m m' L (p + 136) z st0 Hst). intros a Ha0 Ha. apply (K a Ha0). revert Ha. apply with_shadowA_monoA.
            intros x [Hz|(b0 & k & Hb0 & Hk2 & Hr2)].
            * exists (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_self g), ks. unfold fp_strmA in Hz.
              split; [exact SELF|]. split; [exact Hks| ab3n; lia].
            * exists b0, k. split; [| split; [exact Hk2| exact Hr2]].
              apply EB. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.in_owned_strm. rewrite Es. exact Hb0.
          + intros b0 Hb0. apply HL. apply EB. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.in_owned_strm. rewrite Es. exact Hb0. } }
    split; [exact Hb|]. split; [exact Hm|].
    split.
    { intros b0 k H0 Hk. rewrite (HL b0 (EB _ H0)) in Hk. exact (Hap b0 k H0 Hk). }
    destruct Hblk as (AL & SZ & RV). split; [exact AL|]. split; [| exact RV].
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzStateAU.shz0_agreeA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m m' p 248 B0 ltac:(lia) SZ).
    intros x Hx. apply (KV2 _ ks x SELF Hks); ab3n; lia.
  Qed.

   
  Lemma gz_handle_invA_keepA : forall (m m' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem) (L L' : N -> option ablk3) p g,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzStateAU.gz_handle_invA gz_defrepA gz_infrepA gz_rhinvA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.gz_whinvA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS) m L p g ->
    (forall b s, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_in g = Some (b, s) -> s <> []) ->
    (forall b s, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_out g = Some (b, s) -> s <> []) ->
    (forall b, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_blks g) -> L' b = L b) ->
    keepsA m m' (with_shadowA (fun x => fp_blksA L (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_blks g) x)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzStateAU.gz_handle_invA gz_defrepA gz_infrepA gz_rhinvA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.gz_whinvA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS) m' L' p g.
  Proof.
    intros m m' L L' p g (R & RH & WH) NEi NEo HL K.
    pose proof R as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 &
                     zr1 & zr2 & (ks & Hks & HAs & Hns) & Hc & _).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_bound OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS _ _ _ Hc) as [B0 B1].
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.gz_cells cells_size csize OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.c4 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.c8] in B1.
    assert (SELF : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_self g) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_blks g))
      by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_blks; left; reflexivity).
    split; [exact (gzrepA_keepA m m' L L' p g R NEi NEo HL K)|].
    split.
    - intros Hmd. apply (GZRM m' L L' p g); [| exact HL].
      apply (GZRF m m' L p g (RH Hmd)). intros a Ha0 Ha. apply (K a Ha0). revert Ha. apply with_shadowA_monoA.
      intros x [[Hx|(b0 & k & Hb0 & _ & Hk & Hr2)]|Hx]; [| exists b0, k; split; [exact Hb0| split; [exact Hk| ab3n; lia]]| exact Hx].
      exists (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_self g), ks. split; [exact SELF|]. split; [exact Hks| ab3n; lia].
    - intros Hmd. destruct (WH Hmd) as [H0 (WK & WC)]. split; [exact H0|]. split; [exact WK|].
      intros Hsz. destruct (WC Hsz) as (b & s & k & Ei & Hk & Hc8). exists b, s, k.
      split; [exact Ei|].
      split.
      + rewrite (HL b); [exact Hk|].
        change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_blks g) with
          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_self g :: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateBlkA.gz_ownedA g).
        right. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.in_owned_in g b s Ei).
      + apply (rw_cells_keepA m m' (p + 136) _ Hc8). intros a Ha0 Hr2. cbn in Hr2.
        apply (K a Ha0). left. exists (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_self g), ks.
        split; [exact SELF|]. split; [exact Hks| ab3n; lia].
  Qed.

  Theorem lrx_frame_genA : forall (Sx : Z -> Prop) m m' d ps LA LBL HA,
      (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.statics_rngA a -> Sx a) -> (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.ihdr_rangeA a -> Sx a) ->
      LX m d ps LA LBL HA ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.keepsA m m' (fun a => (exists b, In b LBL /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size b) \/ (exists b, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.lib_arenaA LA) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size b) \/ Sx a
                            \/ (exists a', ((exists b, In b LBL /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b <= a' < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size b) \/ (exists b, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.lib_arenaA LA) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b <= a' < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size b)) /\ a = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of a')) ->
      LX m' d ps LA LBL HA.
  Proof.
    intros Sx m m' d ps LA LBL HA SS SI (ST & (TR & SL) & LB & PM & AP & HL & H16 & P16 & DW & ZI & BT) AG.
    assert (AGs : forall a, 0 <= a < 2^64 -> statics_rngA a -> m' (Mem.wa a) = m (Mem.wa a)).
    { intros a Ha R. apply (AG a Ha). right. right. left. apply SS. exact R. }
    assert (K : forall X cs, rw_cells psegsAUS m X cs -> (forall a, X <= a < X + Z.of_nat (cells_size cs) -> statics_rngA a) ->
                  rw_cells psegsAUS m' X cs).
    { intros X cs RW IN. eapply rw_cells_keepA; [exact RW|]. intros a Ha0 Ha1. apply AGs; [exact Ha0| apply IN; exact Ha1]. }
    split; [| split; [split| split; [exact LB| split; [exact PM| split; [exact AP|
            exact (conj HL (conj H16 (conj P16 (conj DW (conj ZI BT)))))]]]]].
    - destruct ST as [((armed & Har & RA) & (w1 & R1) & (w2 & R2) & (w3 & R3) & (w4 & R4)) FA].
      split; [split; [exists armed; split; [exact Har|]| split; [exists w1| split; [exists w2| split; [exists w3| exists w4]]]]|];
        (apply K; [assumption|]); intros a Hx; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx;
        unfold statics_rngA; lia.
    - eapply TRF; [exact TR|]. intros a Ha Ht. apply (AG a Ha).
      destruct (TFP _ _ _ _ _ TR Ht) as [Hh|Hb]; [right; right; left; apply SI; exact Hh| right; left; exact Hb].
    - intros i Hi. specialize (SL i Hi). destruct SL as (Kd & HP & R). split; [exact Kd|]. split; [exact HP|].
      destruct (h_p (nth i (d_h d) h_empty)) as [[bs|bs|z ds|z st|g|f]|]; try exact I.
      + destruct R as (N1 & BY & IA). split; [exact N1|]. split; [| exact IA].
        eapply bytes_keepA; [exact BY|]. intros a Ha0 Ha. apply (AG a Ha0). right. left.
        eapply in_lib_arenaA_bytes; [exact IA|]. rewrite length_to_bytesA in Ha. exact Ha.
      + destruct R as (N1 & BY & IA). split; [exact N1|]. split; [| exact IA].
        eapply bytes_keepA; [exact BY|]. intros a Ha0 Ha. apply (AG a Ha0). right. left.
        eapply in_lib_arenaA_bytes; [exact IA|]. rewrite length_to_bytesA in Ha. exact Ha.
      + destruct R as [IA SRd]. split; [exact IA|]. eapply SDF; [exact SRd|].
        intros a Ha0 Ha. apply (AG a Ha0). unfold with_shadowA in Ha.
        destruct Ha as [[Hs|Hb]|(a' & [Hs|Hb] & ->)].
        * right; left; eapply in_lib_arenaA_strm; eassumption.
        * left; eapply fp_blksA_in; exact Hb.
        * right; right; right; exists a'; split; [right; eapply in_lib_arenaA_strm; eassumption| reflexivity].
        * right; right; right; exists a'; split; [left; eapply fp_blksA_in; exact Hb| reflexivity].
      + destruct R as [IA SRi]. split; [exact IA|]. eapply SIF; [exact SRi|].
        intros a Ha0 Ha. apply (AG a Ha0). unfold with_shadowA in Ha.
        destruct Ha as [[Hs|Hb]|(a' & [Hs|Hb] & ->)].
        * right; left; eapply in_lib_arenaA_strm; eassumption.
        * left; eapply fp_blksA_in; exact Hb.
        * right; right; right; exists a'; split; [right; eapply in_lib_arenaA_strm; eassumption| reflexivity].
        * right; right; right; exists a'; split; [left; eapply fp_blksA_in; exact Hb| reflexivity].
      + destruct R as (GH & SA & NEi & NEo).
        split; [| split; [exact SA| split; [exact NEi| exact NEo]]].
        apply (gz_handle_invA_keepA m m' _ _ _ g GH NEi NEo (fun b _ => eq_refl)).
        intros a Ha0 Ha. apply (AG a Ha0). destruct Ha as [Hb|(a' & Hb & ->)].
        * left. eapply fp_blksA_in. exact Hb.
        * right; right; right. exists a'. split; [left; eapply fp_blksA_in; exact Hb| reflexivity].
      + exact R.
  Qed.

  Theorem lr_frameA_ok : forall m m' d ps LA LBL, LR m d ps LA LBL ->
      (forall a, 0 <= a < 2^64 ->
         ((exists b, In b LBL /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size b) \/ (exists b, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.lib_arenaA LA) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size b) \/ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.A_DSLC_LO <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.A_DSLC_HI)
          \/ (exists a', ((exists b, In b LBL /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b <= a' < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size b) \/ (exists b, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.lib_arenaA LA) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b <= a' < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size b)) /\ a = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of a')) ->
         m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) /\ (wview OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) <> None -> wview OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) <> None)) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.arena_blocks_ofA d LA -> LR m' d ps LA LBL.
  Proof.
    intros m m' d ps LA LBL [HA H] AG _. exists HA.
    eapply (lrx_frame_genA (fun a => A_DSLC_LO <= a < A_DSLC_HI)); [exact statics_rngA_dslc| exact ihdr_rangeA_dslc| exact H|].
    exact AG.
  Qed.

  Theorem lr_frame_sA_ok : forall m m' d ps LA LBL, LR m d ps LA LBL ->
      (forall a, 0 <= a < 2^64 ->
         ((exists b, In b LBL /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size b) \/ (exists b, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.lib_arenaA LA) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size b) \/ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_fa_ready <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_win + 32)
          \/ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_dsl_alloc_armed <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_dsl_alloc_armed + 32)
          \/ (exists a', ((exists b, In b LBL /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b <= a' < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size b) \/ (exists b, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.lib_arenaA LA) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b <= a' < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size b)) /\ a = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of a')) ->
         m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) /\ (wview OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) <> None -> wview OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) <> None)) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.arena_blocks_ofA d LA -> LR m' d ps LA LBL.
  Proof.
    intros m m' d ps LA LBL [HA H] AG _. exists HA.
    eapply (lrx_frame_genA (fun a => (AddrAUS.d_fa_ready <= a < AddrAUS.d_sc_win + 32)
                                     \/ (AddrAUS.d_dsl_alloc_armed <= a < AddrAUS.d_dsl_alloc_armed + 32)));
      [exact statics_rngA_fine| exact ihdr_rangeA_fine| exact H|].
    intros a Ha0 R. apply (AG a Ha0).
    destruct R as [R|[R|[[R|R]|R]]]; [left| right; left| right; right; left| right; right; right; left
                                      | right; right; right; right]; exact R.
  Qed.

  Theorem lrx_vmA : forall m d d' ps LA LBL HA, LX m d ps LA LBL HA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d -> LX m d' ps LA LBL HA.
  Proof.
    intros m d d' ps LA LBL HA H Eh Et Eb. pose proof H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & ZI & _).
    pose proof (ztinvA_ext d d' Eh Et ZI) as ZI'.
    unfold librepAx in *. rewrite Eh, Et, Eb. destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & _ & H10).
    exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj ZI' H10)))))))))).
  Qed.
  Theorem lr_vmA_ok : forall m d d' ps LA LBL, LR m d ps LA LBL -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_arena d' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_arena d -> LR m d' ps LA LBL.
  Proof. intros m d d' ps LA LBL [HA H] Eh Et Eb _. exists HA. eapply lrx_vmA; eassumption. Qed.

  Theorem lrx_clearA : forall m d ps LA LBL HA i, LX m d ps LA LBL HA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.lib_payload (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p (nth i (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty)) = false ->
      LX m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.hclr (N.of_nat i) d) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.set_nth i ps 0) LA LBL HA.
  Proof.
    intros m d ps LA LBL HA i (ST & (TR & SL) & LB & PM & AP & HL & H16 & P16 & DW & ZI & BT) NL.
    unfold librepAx, hclr. cbn [d_t d_blocks d_h d_arena sd_h]. rewrite !set_nthN_set_nth, !Nat2N.id, !length_set_nth.
    split; [exact ST|].
    split; [| split; [exact LB| split; [| split; [| split; [exact HL| split; [exact H16| split; [exact P16|
      split; [apply words_apartA_clear; assumption| split; [exact (ztinvA_clear d i ZI)|]]]]]]]]].
    - split; [exact TR|]. intros j Hj.
      destruct (Nat.eq_dec j i) as [->|NE].
      + rewrite !nth_set_nth_same by lia. apply slot_repA_empty.
      + rewrite !nth_set_nth_other by exact NE. apply SL. exact Hj.
    - destruct (Nat.lt_ge_cases i (length (d_h d))) as [LT|GE].
      + pose proof (slots_blksA_set_nth (d_h d) i h_empty LT) as P. cbn [h_p obj_blksA] in P. rewrite app_nil_r in P.
        rewrite (obj_blksA_nonlib _ NL), app_nil_r in P. etransitivity; [exact PM| symmetry; exact P].
      + rewrite set_nth_oobA by exact GE. exact PM.
    - intros j a Hj HLj Hs. destruct (Nat.eq_dec j i) as [->|NE].
      + rewrite nth_set_nth_same in HLj by lia. destruct HLj as [(z0 & ds0 & C0)|(z0 & st0 & C0)]; cbn in C0; discriminate C0.
      + rewrite nth_set_nth_other in HLj by exact NE; rewrite nth_set_nth_other in Hs by exact NE. exact (AP j a Hj HLj Hs).
    - intros j a bs Hj HBj Hs. destruct (Nat.eq_dec j i) as [->|NE].
      + rewrite nth_set_nth_same in HBj by lia. destruct HBj as [E|E]; discriminate E.
      + rewrite nth_set_nth_other in HBj by exact NE; rewrite nth_set_nth_other in Hs by exact NE. exact (BT j a bs Hj HBj Hs).
  Qed.
  Theorem lr_clearA_ok : forall m d ps LA LBL i, LR m d ps LA LBL -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.lib_payload (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.nthN i (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty)) = false ->
      LR m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.hclr i d) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.set_nthN i ps 0) LA LBL.
  Proof.
    intros m d ps LA LBL i [HA H] NL. exists HA. rewrite nthN_nth in NL.
    pose proof (lrx_clearA m d ps LA LBL HA (N.to_nat i) H NL) as R. rewrite N2Nat.id in R. rewrite set_nthN_set_nth. exact R.
  Qed.

  Theorem lrx_arenaA : forall m d ps LA LBL HA blk, LX m d ps LA LBL HA -> LX m d ps (blk :: LA) LBL HA.
  Proof.
    intros m d ps LA LBL HA blk (ST & (TR & SL) & LB & PM & AP & HL4 & H16 & P16 & DW & ZI & BT).
    assert (HL : (3 <= length LA)%nat) by lia.
    unfold librepAx. cbn [length].
    split; [exact ST|]. split; [| split; [exact LB| split; [exact PM| split; [| split; [lia| split; [exact H16|
      split; [exact P16| split; [exact DW|
      split; [exact ZI| intros i a bs Hi HBi Hs Ht; exact (BT i a bs Hi HBi Hs (proj2 (TRA _ _ _ _ blk TR HL) a Ht))]]]]]]]]];
      [| intros i a Hi HLi Hs Ht; exact (AP i a Hi HLi Hs (proj2 (TRA _ _ _ _ blk TR HL) a Ht))].
    split; [apply (proj1 (TRA _ _ _ _ blk TR HL))|]. intros i Hi. specialize (SL i Hi).
    destruct SL as (K & HP & R). split; [exact K|]. split; [exact HP|].
    destruct (h_p (nth i (d_h d) h_empty)) as [[bs|bs|z ds|z st|g|f]|]; try exact I; try exact R.
    - destruct R as (N1 & BY & IA). split; [exact N1| split; [exact BY| apply in_lib_arenaA_cons; assumption]].
    - destruct R as (N1 & BY & IA). split; [exact N1| split; [exact BY| apply in_lib_arenaA_cons; assumption]].
    - destruct R as [IA SRd]. split; [apply in_lib_arenaA_cons; assumption| exact SRd].
    - destruct R as [IA SRi]. split; [apply in_lib_arenaA_cons; assumption| exact SRi].
  Qed.
  Theorem lr_arenaA_ok : forall m d ps LA LBL b p A n, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_arena d = (p, n) :: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_arena b -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h b -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t b ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks b -> LR m b ps LA LBL -> LR m d ps ((p, A, n) :: LA) LBL.
  Proof.
    intros m d ps LA LBL b p A n Ea Eh Et Eb [HA H]. exists HA. eapply lrx_vmA; [apply lrx_arenaA; exact H| auto| auto| auto].
  Qed.

  Theorem lrx_beginA : forall (HA : Z -> option Z) m d ps (p1 p2 p3 p4 : aptrA) (A1 A2 A3 A4 : Z),
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.begun_okA d -> ps = repeat 0 16%nat -> length (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) = 16%nat ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_win (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_make (Z.of_N OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.SC_WIN) 0 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_in [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (wz (A1 + 16))] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_out [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (wz (A2 + 16))] ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_dict [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (wz (A3 + 16))] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_win [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (wz (A4 + 16))] ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_fa_ready [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C1 (Z_to_bv 8 1)] ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_ihdr [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 48 (repeat (Z_to_bv 8 0) 48)] ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (A4 + 16) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))] ->
      (exists armed, 0 <= armed < 256 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_dsl_alloc_armed [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C1 (Z_to_bv 8 armed)]) ->
      - 2 ^ 31 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_errno (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d) < 2 ^ 31 ->
      LX m d ps [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] [] HA.
  Proof.
    intros HA m d ps p1 p2 p3 p4 A1 A2 A3 A4 (HE & HB & HH & HI & HIH & HN) -> H16 HW S1 S2 S3 S4 FA IH WIN ARM ER.
    unfold librepAx. rewrite HB. cbn [lbl_relA map length].
    assert (E : forall i, nth i (d_h d) h_empty = h_empty).
    { intros i. destruct (nth_in_or_default i (d_h d) h_empty) as [Hin| ->]; [exact (proj1 (Forall_forall _ _) HE _ Hin)| reflexivity]. }
    split; [split; [split; [exact ARM| split; [exists (wz (A1 + 16)); exact S1| split; [exists (wz (A2 + 16)); exact S2|
      split; [exists (wz (A3 + 16)); exact S3| exists (wz (A4 + 16)); exact S4]]]]| exact FA]|].
    split; [| split; [exact I| split; [| split; [| split; [lia| split; [exact H16| split; [apply repeat_length| split]]]]]]];
      [| | | intros i j _ _ _ O1; rewrite E in O1; exfalso; exact (O1 eq_refl)
       | split; [apply ztinvA_begun; assumption| intros i a bs Hi HBi; rewrite E in HBi; destruct HBi as [X|X]; discriminate X]].
    - split; [apply (TRB m (d_t d) p1 p2 p3 p4 A1 A2 A3 A4 HA); assumption|].
      intros i Hi.
      replace (nth i (repeat 0 16) 0) with 0 by (symmetry; apply nth_repeat).
      rewrite E. apply slot_repA_empty.
    - rewrite (slots_blksA_nonlib (d_h d)); [apply Permutation_refl|].
      apply Forall_forall. intros e He. rewrite (proj1 (Forall_forall _ _) HE e He). reflexivity.
    - intros i a Hi HLi. rewrite E in HLi. destruct HLi as [(z0 & ds0 & C0)|(z0 & st0 & C0)]; cbn in C0; discriminate C0.
  Qed.
  Theorem lr_beginA_ok : forall m d ps (p1 p2 p3 p4 : aptrA) (A1 A2 A3 A4 : Z),
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.begun_okA d -> ps = repeat 0 16%nat -> length (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) = 16%nat ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_win (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_make (Z.of_N OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.SC_WIN) 0 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_in [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (wz (A1 + 16))] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_out [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (wz (A2 + 16))] ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_dict [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (wz (A3 + 16))] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_win [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (wz (A4 + 16))] ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_fa_ready [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C1 (Z_to_bv 8 1)] ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_ihdr [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 48 (repeat (Z_to_bv 8 0) 48)] ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (A4 + 16) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))] ->
      (exists armed, 0 <= armed < 256 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_dsl_alloc_armed [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C1 (Z_to_bv 8 armed)]) ->
      (- 2 ^ 31 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_errno (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d) < 2 ^ 31
       \/ (exists m' d' ps' LA' LBL', LR m' d' ps' LA' LBL'
             /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_errno (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d') = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_errno (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d))) ->
      LR m d ps [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] [].
  Proof.
    intros m d ps p1 p2 p3 p4 A1 A2 A3 A4 B1 B2 B3 B4 B5 B6 B7 B8 B9 B10 B11 B12 HER.
    exists (fun _ => None). eapply lrx_beginA; try eassumption.
    destruct HER as [R0|(m' & d' & ps' & LA' & LBL' & (HA' & LX') & E')]; [exact R0|].
    destruct LX' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & ZI & _).
    destruct ZI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & R).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ZT_ERRNO_RANGE in R. rewrite E' in R. exact R.
  Qed.

  Theorem lr_emptyA_ok : forall m d ps LA LBL, LR m d ps LA LBL -> Forall (fun e => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_kind e = 0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) ->
      LBL = [] /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d = [].
  Proof.
    intros m d ps LA LBL (HA & ST & (TR & SL) & LB & PM & AP & HL & H16 & P16 & DW) HK.
    assert (HN : Forall (fun e => lib_payload (h_p e) = false) (d_h d)).
    { apply Forall_forall. intros e He.
      destruct (In_nth _ _ h_empty He) as (i & Hi & <-).
      destruct (SL i ltac:(lia)) as (K & _ & _). rewrite (proj1 (Forall_forall _ _) HK _ He) in K.
      rewrite (kind_ofA_none _ (eq_sym K)). reflexivity. }
    rewrite (slots_blksA_nonlib _ HN) in PM. apply Permutation_sym, Permutation_nil in PM. apply map_eq_nil in PM.
    split; [| exact PM]. rewrite PM in LB. exact (lbl_relA_nil_inv _ LB).
  Qed.

  Theorem lr_staticsA_ok : forall m d ps LA LBL, LR m d ps LA LBL ->
      (exists armed, 0 <= armed < 256 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_dsl_alloc_armed [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C1 (Z_to_bv 8 armed)])
      /\ (exists cs, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_size cs = 48%nat /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_ihdr cs)
      /\ (exists w, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_in [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 w]) /\ (exists w, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_out [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 w])
      /\ (exists w, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_dict [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 w]) /\ (exists w, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_win [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 w]).
  Proof.
    intros m d ps LA LBL (HA & ST & (TR & SL) & _). destruct ST as [(AR & W1 & W2 & W3 & W4) FA].
    split; [exact AR| split; [exact (TRC _ _ _ _ TR)| split; [exact W1| split; [exact W2| split; [exact W3| exact W4]]]]].
  Qed.
  Theorem lr_fa_readyA_ok : forall m d ps LA LBL, LR m d ps LA LBL -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_fa_ready [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C1 (Z_to_bv 8 1)].
  Proof. intros m d ps LA LBL (HA & ST & _). exact (proj2 ST). Qed.

  Theorem lr_bytesA_ok : forall m d ps LA LBL i o bs, LR m d ps LA LBL -> (i < 16)%N ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.nthN i (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty) = Some o -> (o = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_raw bs \/ o = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_zbuf bs) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_n (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.nthN i (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength bs /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.nthN i ps 0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Stdio.to_bytes bs)
      /\ exists p A t, In (p, A, t) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.lib_arenaA LA) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.nthN i ps 0 = A + 16 /\ 16 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength bs <= t.
  Proof.
    intros m d ps LA LBL i o bs (HA & ST & (TR & SL) & _) Hi Ho HO. rewrite !nthN_nth in *.
    destruct (SL (N.to_nat i) ltac:(lia)) as (K & HP & R). rewrite Ho in R.
    destruct HO as [-> | ->]; destruct R as (N1 & BY & ([[p A] t] & Hin & E & Rr));
      (split; [exact N1| split; [exact BY| exists p, A, t; split; [apply pay_arenaA_sub; exact Hin|]]]);
      unfold ab3_addr, ab3_size in *; cbn [fst snd] in *; split; lia.
  Qed.

  Ltac kiffA := split; [intros X; first [discriminate X| repeat eexists; reflexivity]
                       | intros X; decompose [ex] X; first [discriminate| reflexivity]].
  Theorem lr_kindsA_ok : forall m d ps LA LBL e, LR m d ps LA LBL -> In e (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) ->
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_kind e = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_DEF <-> exists z ds, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p e = Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_def z ds))
      /\ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_kind e = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_INF <-> exists z st, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p e = Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_inf z st))
      /\ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_kind e = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p e = None) /\ (exists pv, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p e) pv /\ 0 <= pv < 2^64)
      /\ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_kind e = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_RAW <-> exists bs, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p e = Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_raw bs))
      /\ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_kind e = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_ZBUF <-> exists bs, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p e = Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_zbuf bs))
      /\ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_kind e = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.K_GZ <-> exists g, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p e = Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_gz g))
      /\ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_kind e = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.K_FD <-> exists f, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p e = Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_fd f)).
  Proof.
    intros m d ps LA LBL e (HA & ST & (TR & SL) & LB & PM & AP & HL & H16 & P16 & DW) He.
    destruct (In_nth _ _ h_empty He) as (i & Hi & <-).
    destruct (SL i ltac:(lia)) as (K & HP & _). rewrite K. clear K.
    destruct (h_p (nth i (d_h d) h_empty)) as [[bs|bs|z ds|z st|g|f]|]; cbn [kind_ofA hpA] in HP |- *;
      cbv [K_DEF K_INF K_RAW K_ZBUF K_GZ K_FD];
      (split; [kiffA|]); (split; [kiffA|]); (split; [intros X; first [discriminate X| reflexivity]|]);
      (split; [first [exists (nth i ps 0); split; [exact HP| lia]| exists 0; split; [reflexivity| lia]]|]); (split; [kiffA|]); (split; [kiffA|]); (split; kiffA).
  Qed.

  Theorem lr_zstrmA_ok : forall m d ps LA LBL i o, LR m d ps LA LBL -> (i < 16)%N -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.nthN i (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty) = Some o ->
      ((exists z ds, o = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_def z ds) \/ (exists z st, o = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_inf z st)) -> exists p A t, In (p, A, t) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.lib_arenaA LA) /\ A + 16 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.nthN i ps 0 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.nthN i ps 0 + 112 <= A + t.
  Proof.
    intros m d ps LA LBL i o (HA & ST & (TR & SL) & _) Hi Ho HLp. rewrite !nthN_nth in *.
    destruct (SL (N.to_nat i) ltac:(lia)) as (K & HP & R). rewrite Ho in R.
    destruct HLp as [(z & ds & ->)|(z & st & ->)]; destruct R as [([[p A] t] & Hin & E & Rr) _];
      exists p, A, t; (split; [apply pay_arenaA_sub; exact Hin|]); unfold ab3_addr, ab3_size in *; cbn [fst snd] in *; lia.
  Qed.

  Theorem lu_file_bytesA : forall m d ps LA LBL HA i kind o bs pv n,
      LX m d ps LA LBL HA -> (i < 16)%nat -> nth i (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty ->
      (kind = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_RAW /\ o = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_raw bs) \/ (kind = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_ZBUF /\ o = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_zbuf bs) -> n = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength bs -> 0 < pv < 2^64 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m pv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Stdio.to_bytes bs) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.in_lib_arenaA LA pv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength bs) ->
      (forall j, (j < 16)%nat -> j <> i -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p (nth j (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty) <> None -> nth j ps 0 <> pv) ->
      (forall a, pv <= a < pv + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength bs -> tfpA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d) LA HA a -> False) ->
      LX m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_h d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.set_nth i (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) {| OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_kind := kind; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p := Some o; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_n := n |})) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.set_nth i ps pv) LA LBL HA.
  Proof.
    intros m d ps LA LBL HA i kind o bs pv n (ST & (TR & SL) & LB & PM & AP & HL & H16 & P16 & DW & ZI & BT) Hi HE HK -> Hpv BY IA NW NT.
    unfold librepAx. cbn [d_t d_blocks d_h sd_h]. rewrite !length_set_nth.
    split; [exact ST|].
    split; [| split; [exact LB| split; [| split; [| split; [exact HL| split; [exact H16| split; [exact P16|]]]]]]];
      [| | | split; [apply words_apartA_set; [exact DW| exact H16| exact P16| intros _; exact NW]|
                     split; [apply ztinvA_set; [exact ZI| destruct HK as [[_ ->]|[_ ->]]; exact I]|]]].
    - split; [exact TR|]. intros j Hj. destruct (Nat.eq_dec j i) as [->|NE].
      + rewrite !nth_set_nth_same by lia. unfold slot_repA. cbn [h_kind h_p h_n].
        destruct HK as [[-> ->]|[-> ->]]; cbn [kind_ofA hpA];
          (split; [reflexivity| split; [exact Hpv| split; [reflexivity| split; [exact BY| exact IA]]]]).
      + rewrite !nth_set_nth_other by exact NE. apply SL. exact Hj.
    - pose proof (slots_blksA_set_nth (d_h d) i {| h_kind := kind; h_p := Some o; h_n := zlength bs |} ltac:(lia)) as P.
      rewrite HE in P.
      assert (E : obj_blksA (Some o) = []) by (destruct HK as [[_ ->]|[_ ->]]; reflexivity).
      cbn [h_p] in P. rewrite E in P. cbn [obj_blksA] in P. rewrite !app_nil_r in P.
      etransitivity; [exact PM| symmetry; exact P].
    - intros j a Hj HLj Hs. destruct (Nat.eq_dec j i) as [->|NE].
      + rewrite nth_set_nth_same in HLj by lia. cbn [h_p] in HLj. destruct HK as [[_ ->]|[_ ->]]; destruct HLj as [(z0 & ds0 & C0)|(z0 & st0 & C0)]; discriminate C0.
      + rewrite nth_set_nth_other in HLj by exact NE; rewrite nth_set_nth_other in Hs by exact NE. exact (AP j a Hj HLj Hs).
    - intros j a bs' Hj HBj Hs. destruct (Nat.eq_dec j i) as [->|NE].
      + rewrite nth_set_nth_same in HBj by lia. rewrite nth_set_nth_same in Hs by lia. cbn [h_p] in HBj.
        destruct HK as [[_ ->]|[_ ->]]; destruct HBj as [E|E]; inversion E; subst; exact (NT a Hs).
      + rewrite nth_set_nth_other in HBj by exact NE; rewrite nth_set_nth_other in Hs by exact NE. exact (BT j a bs' Hj HBj Hs).
  Qed.

  Lemma slot_repA_map : forall m L L' HA LA pv e, SR m L HA LA pv e ->
    (forall b, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.obj_blksA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p e)) -> L' b = L b) -> SR m L' HA LA pv e.
  Proof.
    intros m L L' HA LA pv e (K & HP & R) HL. split; [exact K|]. split; [exact HP|].
    destruct (h_p e) as [[bs|bs|z ds|z st|g|f]|]; try exact R.
    - destruct R as [IA SRd]. split; [exact IA|]. eapply SDM; [exact SRd|]. intros b Hb. apply HL. exact Hb.
    - destruct R as [IA SRi]. split; [exact IA|]. eapply SIM; [exact SRi|]. intros b Hb. apply HL. exact Hb.
    - destruct R as (GH & SA & NEi & NEo).
      assert (HL' : forall b, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_blks g) -> L' b = L b)
        by (intros b Hb; apply HL; exact Hb).
      split; [exact (gz_handle_invA_keepA m m L L' pv g GH NEi NEo HL' (keepsA_reflA m _))|].
      split; [| split; [exact NEi| exact NEo]].
      intros a Ha. apply SA. revert Ha. apply with_shadowA_monoA. intros x Hx. exact (fp_blksA_agreeA L L' _ x HL' Hx).
  Qed.
  Lemma slot_repA_frame : forall m m' L HA LA pv e, SR m L HA LA pv e -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.keepsA m m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.slot_fpA L pv e) ->
    SR m' L HA LA pv e.
  Proof.
    intros m m' L HA LA pv e (K & HP & R) AG. split; [exact K|]. split; [exact HP|]. unfold slot_fpA in AG.
    destruct (h_p e) as [[bs|bs|z ds|z st|g|f]|]; try exact I; try exact R.
    - destruct R as (N1 & BY & IA). split; [exact N1|]. split; [| exact IA]. eapply bytes_keepA; [exact BY|].
      intros a Ha0 Ha. apply (AG a Ha0). rewrite length_to_bytesA in Ha. exact Ha.
    - destruct R as (N1 & BY & IA). split; [exact N1|]. split; [| exact IA]. eapply bytes_keepA; [exact BY|].
      intros a Ha0 Ha. apply (AG a Ha0). rewrite length_to_bytesA in Ha. exact Ha.
    - destruct R as [IA SRd]. split; [exact IA|]. eapply SDF; [exact SRd| exact AG].
    - destruct R as [IA SRi]. split; [exact IA|]. eapply SIF; [exact SRi| exact AG].
    - destruct R as (GH & SA & NEi & NEo).
      split; [exact (gz_handle_invA_keepA m m' L L pv g GH NEi NEo (fun b _ => eq_refl) AG)|].
      split; [exact SA| split; [exact NEi| exact NEo]].
  Qed.

  Theorem lu_replaceA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.LU_REPLACE_A srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA.
  Proof.
    intros _ m m' d ps LA LBL HA i e' pv' nb NL (ST & (TR & SL) & LB & PM & AP & HL & H16 & P16 & DW & ZI & BT)
           Hi Hnb Hfresh Hperm AG SR' APn NW ZOK BTn.
    pose proof (ztinvA_set d i e' ZI ZOK) as ZI'.
    unfold librepAx. cbn [d_t d_blocks d_h sd_h sd_blocks]. rewrite !length_set_nth.
    split; [| split; [split| split; [| split; [| split; [| split; [exact HL| split; [exact H16| split; [exact P16|]]]]]]]];
      [| | | | | intros j a Hj HLj Hs; destruct (Nat.eq_dec j i) as [->|NE];
                 [rewrite nth_set_nth_same in HLj by lia; rewrite nth_set_nth_same in Hs by lia; exact (APn HLj a Hs)
                 | rewrite nth_set_nth_other in HLj by exact NE; rewrite nth_set_nth_other in Hs by exact NE; exact (AP j a Hj HLj Hs)]
                | split; [apply words_apartA_set; [exact DW| exact H16| exact P16| exact NW]| split; [exact ZI'|]]].
    - assert (K : forall X cs, rw_cells psegsAUS m X cs -> (forall a, X <= a < X + Z.of_nat (cells_size cs) -> statics_rngA a) ->
                    rw_cells psegsAUS m' X cs).
      { intros X cs RW IN. eapply rw_cells_keepA; [exact RW|]. intros a Ha0 Ha1. apply (AG a Ha0). left. apply IN. exact Ha1. }
      destruct ST as [((armed & Har & RA) & (w1 & R1) & (w2 & R2) & (w3 & R3) & (w4 & R4)) FA].
      split; [split; [exists armed; split; [exact Har|]| split; [exists w1| split; [exists w2| split; [exists w3| exists w4]]]]|];
        (apply K; [assumption|]); intros a Hx; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx;
        unfold statics_rngA; lia.
    - eapply TRF; [exact TR|]. intros a Ha0 Ha. apply (AG a Ha0). right; left. exact Ha.
    - intros j Hj. destruct (Nat.eq_dec j i) as [->|NE].
      + rewrite !nth_set_nth_same by lia. exact SR'.
      + rewrite !nth_set_nth_other by exact NE. eapply slot_repA_map.
        * eapply slot_repA_frame; [apply SL; exact Hj|]. intros a Ha0 Ha. apply (AG a Ha0). right; right. exists j. auto.
        * intros b Hb. apply (bmapA_app_new nb NL (d_blocks d) LBL b Hnb). intros Hin.
          destruct (proj1 (in_map_iff fst (d_blocks d) b) (slot_ids_inA _ _ j b PM Hb)) as (x & Ex & Hx).
          exact (Hfresh b x Hin Hx Ex).
    - apply lbl_relA_app; [exact Hnb| exact LB].
    - rewrite map_app. pose proof (slots_blksA_set_nth (d_h d) i e' ltac:(lia)) as P.
      set (OB := obj_blksA (h_p (nth i (d_h d) h_empty))) in *.
      assert (Q : Permutation (slots_blksA (set_nth i (d_h d) e') ++ OB) ((map fst nb ++ slots_blksA (d_h d)) ++ OB)).
      { etransitivity; [exact P|].
        etransitivity; [apply Permutation_app_head; symmetry; exact Hperm|].
        rewrite app_assoc. apply Permutation_app_tail. apply Permutation_app_comm. }
      apply Permutation_app_inv_r in Q.
      etransitivity; [| symmetry; exact Q]. apply Permutation_app_head. exact PM.
    - intros j a bs Hj HBj Hs. destruct (Nat.eq_dec j i) as [->|NE].
      + rewrite nth_set_nth_same in HBj by lia. rewrite nth_set_nth_same in Hs by lia. unfold bytes_tfp_newA in BTn.
        destruct HBj as [E|E]; rewrite E in BTn; exact (BTn a Hs).
      + rewrite nth_set_nth_other in HBj by exact NE; rewrite nth_set_nth_other in Hs by exact NE. exact (BT j a bs Hj HBj Hs).
  Qed.

  Theorem lu_sameA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.LU_SAME_A srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA.
  Proof.
    intros RL m m' d ps LA LBL HA i e' pv' LX Hi Hperm AG SR' APn NW ZOK BTn.
    pose proof (lu_replaceA RL m m' d ps LA LBL HA i e' pv' [] [] LX Hi I ltac:(intros b x Hb; destruct Hb) Hperm AG SR'
                  APn NW ZOK BTn) as R.
    cbn [map app] in R. replace (sd_blocks (sd_h d (set_nth i (d_h d) e')) (d_blocks d)) with (sd_h d (set_nth i (d_h d) e')) in R
      by (destruct d; reflexivity).
    exact R.
  Qed.

  Theorem lu_killA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.LU_KILL_A srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA.
  Proof.
    intros _ m d ps LA LBL HA i F (ST & (TR & SL) & LB & PM & AP & HL & H16 & P16 & DW & ZI & BT) Hi ND HF.
    pose proof (ztinvA_clear d i ZI) as ZI'.
    unfold librepAx, hclr. rewrite set_nthN_set_nth, Nat2N.id. cbn [d_t d_blocks d_h sd_h sd_blocks]. rewrite !length_set_nth.
    assert (NDs : List.NoDup (slots_blksA (d_h d))) by (eapply Permutation_NoDup; [exact PM| exact ND]).
    assert (OWN : forall j b, (j < 16)%nat -> j <> i -> In b (obj_blksA (h_p (nth j (d_h d) h_empty))) -> ~ In b F).
    { intros j b Hj NE Hb HbF. apply (slots_disjointA (d_h d) j i b NDs NE ltac:(lia) ltac:(lia) Hb).
      eapply Permutation_in; [exact HF| exact HbF]. }
    split; [exact ST|].
    split; [split; [exact TR|]| split; [| split; [| split; [| split; [exact HL| split; [exact H16| split; [exact P16|
      split; [apply words_apartA_clear; assumption| split; [exact ZI'|]]]]]]]]].
    - intros j Hj. destruct (Nat.eq_dec j i) as [->|NE].
      + rewrite !nth_set_nth_same by lia. apply slot_repA_empty.
      + rewrite !nth_set_nth_other by exact NE. eapply slot_repA_map; [apply SL; exact Hj|].
        intros b Hb. apply bmapA_rems; [exact ND| exact (OWN j b Hj NE Hb)| exact LB].
    - apply lbl_relA_rems. exact LB.
    - pose proof (slots_blksA_set_nth (d_h d) i h_empty ltac:(lia)) as P. cbn [h_p obj_blksA] in P. rewrite app_nil_r in P.
      apply (bremsA_frees_perm F). etransitivity; [exact PM|].
      etransitivity; [| apply Permutation_app; [symmetry; exact HF| apply Permutation_refl]].
      etransitivity; [| apply Permutation_app_comm]. symmetry. exact P.
    - intros j a Hj HLj Hs. destruct (Nat.eq_dec j i) as [->|NE].
      + rewrite nth_set_nth_same in HLj by lia. destruct HLj as [(z0 & ds0 & C0)|(z0 & st0 & C0)]; cbn in C0; discriminate C0.
      + rewrite nth_set_nth_other in HLj by exact NE; rewrite nth_set_nth_other in Hs by exact NE. exact (AP j a Hj HLj Hs).
    - intros j a bs Hj HBj Hs. destruct (Nat.eq_dec j i) as [->|NE].
      + rewrite nth_set_nth_same in HBj by lia. destruct HBj as [E|E]; discriminate E.
      + rewrite nth_set_nth_other in HBj by exact NE; rewrite nth_set_nth_other in Hs by exact NE. exact (BT j a bs Hj HBj Hs).
  Qed.

  Hypothesis TRT : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.TREP_T_A trepA.
  Hypothesis TFT : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.TFP_T_A tfpA.
  #[local] Notation GZB := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_blks.
  #[local] Notation INB := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.in_ablk3.
  #[local] Notation ARENA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.lib_arenaA.

  

  Lemma lu_refile_gzA : forall m m' d d' ps LA LBL LBL' HA i g g' (F : list N) (nb : list (N * (aptrA * Z))) (NL : list ablk3),
      LX m d ps LA LBL HA -> (i < 16)%nat ->
      h_p (nth i (d_h d) h_empty) = Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_gz g) ->
      d_h d' = set_nth i (d_h d) {| h_kind := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.K_GZ;
                                    h_p := Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_gz g');
                                    h_n := h_n (nth i (d_h d) h_empty) |} ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_win (d_t d') = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_win (d_t d) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_ihdr (d_t d') = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_ihdr (d_t d) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_heads (d_t d') = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_heads (d_t d) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_ibufs (d_t d') = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_ibufs (d_t d) ->
      incl F (GZB g) ->
      d_blocks d' = nb ++ bremsA F (d_blocks d) -> LBL' = NL ++ lremsA F (d_blocks d) LBL -> lbl_relA nb NL ->
      List.NoDup (map fst (d_blocks d)) -> List.NoDup (map fst (d_blocks d')) ->
      Permutation (map fst (d_blocks d')) (slots_blksA (d_h d')) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv d' ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzStateAU.gz_handle_invA gz_defrepA gz_infrepA gz_rhinvA
        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.gz_whinvA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS) m' (bmapA (d_blocks d') LBL') (nth i ps 0) g' ->
      (forall b s, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_in g' = Some (b, s) -> s <> []) ->
      (forall b s, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_out g' = Some (b, s) -> s <> []) ->
      keepsA m m' (fun a => with_shadowA (fun x => INB (lremsA (GZB g) (d_blocks d) LBL) x \/ INB (ARENA LA) x) a \/ (statics_rngA a \/ ihdr_rangeA a)) ->
      (forall a, with_shadowA (fun x => fp_blksA (bmapA (d_blocks d') LBL') (GZB g') x) a -> ~ (statics_rngA a \/ ihdr_rangeA a)) ->
      LX m' d' ps LA LBL' HA.
  Proof.
    intros m m' d d' ps LA LBL LBL' HA i g g' F nb NL (ST & (TR & SL) & LB & PM & AP & HL & H16 & P16 & DW & ZI & BT)
           Hi Hg Eh Ew Ei Ehd Eib HF Eb EL Hnb ND ND' PM' ZI' GH NEi NEo AG APN.
    assert (TF : forall a, tfpA (d_t d') LA HA a -> tfpA (d_t d) LA HA a)
      by (intros a; exact (TFT (d_t d) (d_t d') LA HA a Ew Ei Ehd Eib)).
    assert (NDs : List.NoDup (slots_blksA (d_h d))) by (eapply Permutation_NoDup; [exact PM| exact ND]).
    assert (EO : obj_blksA (h_p (nth i (d_h d) h_empty)) = GZB g) by (rewrite Hg; reflexivity).
    assert (OWN : forall j b, (j < 16)%nat -> j <> i -> In b (obj_blksA (h_p (nth j (d_h d) h_empty))) -> ~ In b (GZB g)).
    { intros j b Hj NE Hb Hbi. rewrite <- EO in Hbi. exact (slots_disjointA (d_h d) j i b NDs NE ltac:(lia) ltac:(lia) Hb Hbi). }
    assert (KEEPJ : forall j b k, (j < 16)%nat -> j <> i -> In b (obj_blksA (h_p (nth j (d_h d) h_empty))) ->
                    bmapA (d_blocks d) LBL b = Some k -> In k (lremsA (GZB g) (d_blocks d) LBL)).
    { intros j b k Hj NE Hb Ek. eapply bmapA_In.
      rewrite (bmapA_rems (GZB g) (d_blocks d) LBL b ND (OWN j b Hj NE Hb) LB). exact Ek. }
    assert (MAPJ : forall j b, (j < 16)%nat -> j <> i -> In b (obj_blksA (h_p (nth j (d_h d) h_empty))) ->
                   bmapA (nb ++ bremsA F (d_blocks d)) (NL ++ lremsA F (d_blocks d) LBL) b = bmapA (d_blocks d) LBL b).
    { intros j b Hj NE Hb.
      assert (NF : ~ In b F) by (intros Hf; exact (OWN j b Hj NE Hb (HF b Hf))).
      assert (Ek' : bmapA (bremsA F (d_blocks d)) (lremsA F (d_blocks d) LBL) b = bmapA (d_blocks d) LBL b)
        by (apply bmapA_rems; [exact ND| exact NF| exact LB]).
      rewrite <- Ek'. apply bmapA_app_new; [exact Hnb|]. intros Hin.
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.GzInHeapSA.bmapA_some_of_inSA (d_blocks d) LBL b LB
                  (slot_ids_inA _ _ j b PM Hb)) as (k & Ek).
      rewrite <- Ek' in Ek. pose proof (bmapA_some_idsA _ _ _ _ Ek) as Hbr.
      rewrite Eb, map_app in ND'. exact (nodup_app_disjA _ _ b ND' Hin Hbr). }
    assert (FRJ : forall j a, (j < 16)%nat -> j <> i -> slot_fpA (bmapA (d_blocks d) LBL) (nth j ps 0) (nth j (d_h d) h_empty) a ->
                  with_shadowA (fun x => INB (lremsA (GZB g) (d_blocks d) LBL) x \/ INB (ARENA LA) x) a).
    { intros j a Hj NE Hs. destruct (SL j Hj) as (Kj & HPj & Rj). unfold slot_fpA in Hs.
      destruct (h_p (nth j (d_h d) h_empty)) as [[bs|bs|z ds|z st|gj|fd]|] eqn:Ej; try contradiction.
      - destruct Rj as (_ & _ & IA). left. right.
        destruct (in_lib_arenaA_bytes _ _ _ a IA Hs) as (b & Hb & Rb). exists b. split; [exact Hb| ab3n; lia].
      - destruct Rj as (_ & _ & IA). left. right.
        destruct (in_lib_arenaA_bytes _ _ _ a IA Hs) as (b & Hb & Rb). exists b. split; [exact Hb| ab3n; lia].
      - destruct Rj as [IA _]. revert Hs. apply with_shadowA_monoA. intros x [Hx|(b & k & Hb & Ek & Rk)].
        + right. destruct (in_lib_arenaA_strm _ _ x IA Hx) as (b & Hb & Rb). exists b. split; [exact Hb| ab3n; lia].
        + left. exists k. split; [| ab3n; lia]. apply (KEEPJ j b k Hj NE); [rewrite Ej; exact Hb| exact Ek].
      - destruct Rj as [IA _]. revert Hs. apply with_shadowA_monoA. intros x [Hx|(b & k & Hb & Ek & Rk)].
        + right. destruct (in_lib_arenaA_strm _ _ x IA Hx) as (b & Hb & Rb). exists b. split; [exact Hb| ab3n; lia].
        + left. exists k. split; [| ab3n; lia]. apply (KEEPJ j b k Hj NE); [rewrite Ej; exact Hb| exact Ek].
      - revert Hs. apply with_shadowA_monoA. intros x (b & k & Hb & Ek & Rk).
        left. exists k. split; [| ab3n; lia]. apply (KEEPJ j b k Hj NE); [rewrite Ej; exact Hb| exact Ek]. }
    subst LBL'. rewrite Eb in GH, APN. unfold librepAx. rewrite Eh, Eb. rewrite !length_set_nth.
    split; [| split; [split| split; [| split; [| split; [| split; [exact HL| split; [exact H16| split; [exact P16|
      split; [| split; [exact ZI'|]]]]]]]]]].
    - assert (K : forall X cs, rw_cells psegsAUS m X cs -> (forall a, X <= a < X + Z.of_nat (cells_size cs) -> statics_rngA a) ->
                    rw_cells psegsAUS m' X cs).
      { intros X cs RW IN. eapply rw_cells_keepA; [exact RW|]. intros a Ha0 Ha1. apply (AG a Ha0). right; left. apply IN. exact Ha1. }
      destruct ST as [((armed & Har & RA) & (w1 & R1) & (w2 & R2) & (w3 & R3) & (w4 & R4)) FA].
      split; [split; [exists armed; split; [exact Har|]| split; [exists w1| split; [exists w2| split; [exists w3| exists w4]]]]|];
        (apply K; [assumption|]); intros a Hx; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx;
        unfold statics_rngA; lia.
    - apply (TRT m' (d_t d) (d_t d') LA HA); [| exact Ew| exact Ei| exact Ehd| exact Eib].
      eapply TRF; [exact TR|]. intros a Ha0 Ha. apply (AG a Ha0).
      destruct (TFP _ _ _ _ _ TR Ha) as [Hh|(b & Hb & Rb)]; [right; right; exact Hh|].
      left; left; right. exists b. split; [exact Hb| ab3n; lia].
    - intros j Hj. destruct (Nat.eq_dec j i) as [->|NE].
      + rewrite !nth_set_nth_same by lia. destruct (SL i Hi) as (Ki & HPi & Ri). rewrite Hg in HPi.
        unfold slot_repA. cbn [h_kind h_p]. split; [reflexivity|]. split; [exact HPi|].
        split; [exact GH|]. split; [intros a Ha; exact (APN a Ha)| split; [exact NEi| exact NEo]].
      + rewrite !nth_set_nth_other by exact NE. eapply slot_repA_map.
        * eapply slot_repA_frame; [apply SL; exact Hj|]. intros a Ha0 Ha. apply (AG a Ha0). left. exact (FRJ j a Hj NE Ha).
        * intros b Hb. exact (MAPJ j b Hj NE Hb).
    - apply lbl_relA_app; [exact Hnb| apply lbl_relA_rems; exact LB].
    - rewrite Eb, Eh in PM'. exact PM'.
    - intros j a Hj HLj Hs Ht. apply TF in Ht. destruct (Nat.eq_dec j i) as [->|NE].
      + rewrite nth_set_nth_same in HLj by lia. cbn [h_p] in HLj.
        destruct HLj as [(z0 & ds0 & C0)|(z0 & st0 & C0)]; discriminate C0.
      + rewrite nth_set_nth_other in HLj by exact NE. exact (AP j a Hj HLj Hs Ht).
    - intros j1 j2 Hj1 Hj2 NE O1 O2 FD.
      assert (OI : h_p (nth i (d_h d) h_empty) <> None) by (rewrite Hg; discriminate).
      assert (NFi : ~ (exists fd, h_p (nth i (d_h d) h_empty) = Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_fd fd)))
        by (rewrite Hg; intros (fd & E); discriminate E).
      destruct (Nat.eq_dec j1 i) as [->|N1]; destruct (Nat.eq_dec j2 i) as [->|N2].
      + exfalso. apply NE. reflexivity.
      + rewrite nth_set_nth_other in O2 by exact N2.
        apply (DW i j2 Hj1 Hj2 NE OI O2). intros (F1 & _). exact (NFi F1).
      + rewrite nth_set_nth_other in O1 by exact N1.
        apply (DW j1 i Hj1 Hj2 NE O1 OI). intros (_ & F2). exact (NFi F2).
      + rewrite nth_set_nth_other in O1 by exact N1. rewrite nth_set_nth_other in O2 by exact N2.
        rewrite nth_set_nth_other in FD by exact N1. rewrite nth_set_nth_other in FD by exact N2.
        exact (DW j1 j2 Hj1 Hj2 NE O1 O2 FD).
    - intros j a bs Hj HBj Hs Ht. apply TF in Ht. destruct (Nat.eq_dec j i) as [->|NE].
      + rewrite nth_set_nth_same in HBj by lia. cbn [h_p] in HBj. destruct HBj as [E|E]; discriminate E.
      + rewrite nth_set_nth_other in HBj by exact NE. exact (BT j a bs Hj HBj Hs Ht).
  Qed.

   
  Lemma lrx_tA : forall m d d' ps LA LBL HA, LX m d ps LA LBL HA ->
      d_h d' = d_h d -> d_blocks d' = d_blocks d ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_win (d_t d') = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_win (d_t d) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_ihdr (d_t d') = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_ihdr (d_t d) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_heads (d_t d') = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_heads (d_t d) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_ibufs (d_t d') = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_ibufs (d_t d) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv d' ->
      LX m d' ps LA LBL HA.
  Proof.
    intros m d d' ps LA LBL HA (ST & (TR & SL) & LB & PM & AP & HL & H16 & P16 & DW & ZI & BT) Eh Eb Ew Ei Ehd Eib ZI'.
    assert (TF : forall a, tfpA (d_t d') LA HA a -> tfpA (d_t d) LA HA a)
      by (intros a; exact (TFT (d_t d) (d_t d') LA HA a Ew Ei Ehd Eib)).
    unfold librepAx. rewrite Eh, Eb.
    split; [exact ST|]. split; [split; [exact (TRT _ _ _ _ _ TR Ew Ei Ehd Eib)| exact SL]|].
    split; [exact LB|]. split; [exact PM|]. split; [intros j a Hj HLj Hs Ht; exact (AP j a Hj HLj Hs (TF a Ht))|].
    split; [exact HL|]. split; [exact H16|]. split; [exact P16|]. split; [exact DW|]. split; [exact ZI'|].
    intros j a bs Hj HBj Hs Ht. exact (BT j a bs Hj HBj Hs (TF a Ht)).
  Qed.

  Theorem lib_lawsA_ok : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lib_lawsA LR OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
  Proof.
    constructor.
    - exact lr_frameA_ok.
    - exact lr_frame_sA_ok.
    - exact lr_vmA_ok.
    - exact lr_arenaA_ok.
    - exact lr_clearA_ok.
    - exact lr_beginA_ok.
    - exact lr_emptyA_ok.
    - exact lr_staticsA_ok.
    - exact lr_fa_readyA_ok.
    - exact lr_bytesA_ok.
    - exact lr_kindsA_ok.
    - intros pv. cbn. tauto.
    - intros o pv H. exact H.
    - intros o pv H. cbn in H. lia.
    - exact lr_zstrmA_ok.
  Qed.

  Section AtH.
    Variable HA : Z -> option Z.
    #[local] Notation LH := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.librepAH srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA HA).
    Theorem lib_lawsAH_ok : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lib_lawsA LH OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
    Proof.
      constructor.
      - intros m m' d ps LA LBL H AG _.
        eapply (lrx_frame_genA (fun a => A_DSLC_LO <= a < A_DSLC_HI)); [exact statics_rngA_dslc| exact ihdr_rangeA_dslc| exact H|].
        exact AG.
      - intros m m' d ps LA LBL H AG _.
        eapply (lrx_frame_genA (fun a => (AddrAUS.d_fa_ready <= a < AddrAUS.d_sc_win + 32)
                                         \/ (AddrAUS.d_dsl_alloc_armed <= a < AddrAUS.d_dsl_alloc_armed + 32)));
          [exact statics_rngA_fine| exact ihdr_rangeA_fine| exact H|].
        intros a Ha0 R. apply (AG a Ha0).
        destruct R as [R|[R|[[R|R]|R]]]; [left| right; left| right; right; left| right; right; right; left
                                          | right; right; right; right]; exact R.
      - intros m d d' ps LA LBL H Eh Et Eb _. eapply lrx_vmA; eassumption.
      - intros m d ps LA LBL b p A n Ea Eh Et Eb H. eapply lrx_vmA; [apply lrx_arenaA; exact H| auto| auto| auto].
      - intros m d ps LA LBL i H NL. rewrite nthN_nth in NL.
        pose proof (lrx_clearA m d ps LA LBL HA (N.to_nat i) H NL) as R. rewrite N2Nat.id in R. rewrite set_nthN_set_nth.
        exact R.
      - intros m d ps p1 p2 p3 p4 A1 A2 A3 A4 B1 B2 B3 B4 B5 B6 B7 B8 B9 B10 B11 B12 HER.
        eapply lrx_beginA; try eassumption.
        destruct HER as [R0|(m' & d' & ps' & LA' & LBL' & LX' & E')]; [exact R0|].
        destruct LX' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & ZI & _).
        destruct ZI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & R).
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ZT_ERRNO_RANGE in R. rewrite E' in R. exact R.
      - intros m d ps LA LBL H. exact (lr_emptyA_ok m d ps LA LBL (ex_intro _ HA H)).
      - intros m d ps LA LBL H. exact (lr_staticsA_ok m d ps LA LBL (ex_intro _ HA H)).
      - intros m d ps LA LBL H. exact (lr_fa_readyA_ok m d ps LA LBL (ex_intro _ HA H)).
      - intros m d ps LA LBL i o bs H. exact (lr_bytesA_ok m d ps LA LBL i o bs (ex_intro _ HA H)).
      - intros m d ps LA LBL e H. exact (lr_kindsA_ok m d ps LA LBL e (ex_intro _ HA H)).
      - intros pv. cbn. tauto.
      - intros o pv H. exact H.
      - intros o pv H. cbn in H. lia.
      - intros m d ps LA LBL i o H. exact (lr_zstrmA_ok m d ps LA LBL i o (ex_intro _ HA H)).
    Qed.

    Theorem lrH_fileA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lr_file_stmtA LH.
    Proof.
      unfold lr_file_stmtA.
      intros m d ps LA LBL i kind o bs pv H Hi HE HK Hpv BY (p & A & t & Hin & E & R) NW m0 d0 ps0 LA0 LBL0 blk H0 Et0 ELA FR.
      unfold librepAH in *. rewrite !set_nthN_set_nth. rewrite nthN_nth in HE.
      apply (lu_file_bytesA m d ps LA LBL HA (N.to_nat i) kind o bs pv (zlength bs) H ltac:(lia) HE HK eq_refl Hpv BY).
      - exists (p, A, t). unfold ab3_addr, ab3_size. cbn [fst snd]. auto.
      - intros j Hj NE Oj. pose proof (NW (N.of_nat j) ltac:(lia) ltac:(lia)) as X. rewrite !nthN_nth, !Nat2N.id in X.
        exact (X Oj).
      - intros a Ha Ht. destruct (FR a Ha) as [NS NA]. subst LA.
        pose proof H0 as (_ & (TR0 & _) & _ & _ & _ & L4 & _). rewrite Et0 in TR0.
        pose proof (proj2 (TRA _ _ _ _ blk TR0 ltac:(lia)) a Ht) as Ht0.
        destruct (TFP _ _ _ _ _ TR0 Ht0) as [Hh|Hb]; [apply NS; apply ihdr_rangeA_dslc; exact Hh| exact (NA Hb)].
    Qed.
  End AtH.
End Laws.

Lemma MemInvAc_openA : forall {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT} srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA AI F RNG d s m c,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.MemInvAc (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.librepA srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA AI F RNG d s m c ->
  exists HA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.MemInvAc (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.librepAH srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA HA) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA AI F RNG d s m c.
Proof.
  intros rc srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA AI F RNG d s m c (LA & LBL & errv & H).
  repeat lazymatch type of H with _ /\ _ => let X := fresh "C" in destruct H as [X H] end.
  lazymatch goal with X : librepA _ _ _ _ _ _ _ _ _ _ _ _ |- _ => destruct X as [HA HX] end.
  exists HA, LA, LBL, errv. repeat (split; [assumption|]). assumption.
Qed.
Lemma MemInvAc_closeA : forall {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT} srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA HA AI F RNG d s m c,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.MemInvAc (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.librepAH srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA HA) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA AI F RNG d s m c ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.MemInvAc (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.librepA srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA AI F RNG d s m c.
Proof.
  intros rc srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA HA AI F RNG d s m c (LA & LBL & errv & H). exists LA, LBL, errv.
  repeat lazymatch type of H with _ /\ _ => let X := fresh "C" in destruct H as [X H] end.
  repeat (split; [first [assumption| exists HA; assumption]|]). assumption.
Qed.

Theorem LIB_LAWS_A_ok : forall srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.LIB_LAWS_A srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA.
Proof.
  intros srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA (SDF & SIF & SDM & SIM & TRF & TFP & TRA & TRC & TRB & TRT & GZDF & GZIF & GZRF & GZDM & GZIM & GZRM & TFT).
  eapply lib_lawsA_ok; eassumption.
Qed.

Theorem LIB_LAWS_AH_ok : forall srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.LIB_LAWS_AH srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA.
Proof.
  intros srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA (SDF & SIF & SDM & SIM & TRF & TFP & TRA & TRC & TRB & TRT & GZDF & GZIF & GZRF & GZDM & GZIM & GZRM & TFT) HA.
  eapply lib_lawsAH_ok; eassumption.
Qed.
Theorem LR_FILE_AH_ok : forall srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.LR_FILE_AH srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA.
Proof.
  intros srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA (SDF & SIF & SDM & SIM & TRF & TFP & TRA & TRC & TRB & TRT & GZDF & GZIF & GZRF & GZDM & GZIM & GZRM & TFT) HA.
  eapply lrH_fileA; eassumption.
Qed.

Theorem LU_REPLACE_A_ok : forall srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.LU_REPLACE_A srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA.
Proof.
  intros srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA RL. pose proof RL as (SDF & SIF & SDM & SIM & TRF & TFP & TRA & TRC & TRB & TRT & GZDF & GZIF & GZRF & GZDM & GZIM & GZRM & TFT).
  revert RL. eapply lu_replaceA; eassumption.
Qed.
Theorem LU_SAME_A_ok : forall srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.LU_SAME_A srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA.
Proof.
  intros srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA RL. pose proof RL as (SDF & SIF & SDM & SIM & TRF & TFP & TRA & TRC & TRB & TRT & GZDF & GZIF & GZRF & GZDM & GZIM & GZRM & TFT).
  revert RL. eapply lu_sameA; eassumption.
Qed.
Theorem LU_KILL_A_ok : forall srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.LU_KILL_A srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA.
Proof.
  intros srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA RL. pose proof RL as (SDF & SIF & SDM & SIM & TRF & TFP & TRA & TRC & TRB & TRT & GZDF & GZIF & GZRF & GZDM & GZIM & GZRM & TFT).
  revert RL. eapply lu_killA; eassumption.
Qed.

Theorem ARM_OF_H_A_ok : forall {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT} srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.ARM_OF_H_A srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA.
Proof.
  intros rc srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA RESV zstepD zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd AI exit_kitA k AH.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.arm_stmtSAUx in *. intros until m.
  intros AOK S1 ABL FP [c MI] LSV DF DK DI AR NB RV Egp Etp FC FSZ GZR EK.
  destruct (MemInvAc_openA _ _ _ _ _ _ _ _ _ _ _ _ _ _ MI) as [HA MIh].
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono;
    [eapply (AH HA); try eassumption; exists c; exact MIh|].
  intros [rcv d'] s' RNG' ms' (LE & P). split; [exact LE|].
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.arm_postSAU in P |- *.
  destruct P as (ra' & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & s6' & s7' & s8' & s9' & s10' & s11' & t3' & t4' & t5' & t6' & FR' & fc' & m' & lo' & mid' & E & F0 & RC & [c' MI'] & REST).
  exists ra', t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', s6', s7', s8', s9', s10', s11', t3', t4', t5', t6', FR', fc', m', lo', mid'.
  split; [exact E|]. split; [exact F0|]. split; [exact RC|].
  split; [exists c'; exact (MemInvAc_closeA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ MI')| exact REST].
Qed.

 
Theorem LR_GZ_REP_LAW_A_ok : forall srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.LR_GZ_REP_LAW_A srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA.
Proof.
  intros srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA m d ps LA LBL i g
    (HA & ST & (TR & SL) & LB & PM & AP & HL & H16 & P16 & DW & ZI & BT) Hi NDb NDl Hg.
  split; [| exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.GzInHeapSA.gz_in_heap_slotSA d LBL i g Hg NDb PM LB NDl)].
  rewrite !nthN_nth in *. destruct (SL (N.to_nat i) ltac:(lia)) as (K & HP & R).
  rewrite Hg in R. destruct R as [GH _]. exact GH.
Qed.

 
Theorem LR_REFILE_GZ_A_ok : forall srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.LR_REFILE_GZ_A srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA.
Proof.
  intros srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA RL m m' d d' ps LA LBL LBL' i g g' s' e' F nb NL
    (HA & LX) Hi Hg Eh Et Ea HF Eb EL Hnb ND ND' PM' ZI' GH (NEi & NEo) AG APN.
  pose proof RL as (SDF & SIF & SDM & SIM & TRF & TFP & TRA & TRC & TRB & TRT & GZDF & GZIF & GZRF & GZDM & GZIM & GZRM & TFT).
  exists HA. rewrite !nthN_nth in *. rewrite set_nthN_set_nth in Eh.
  eapply lu_refile_gzA; try eassumption.
  all: first [lia| (rewrite Et; reflexivity)| (intros a Ha; exact (proj2 (proj2 (APN a Ha))))].
Qed.



Theorem LR_DROP_GZ_A_ok : forall srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.LR_DROP_GZ_A srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA.
Proof.
  intros srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA RL m m' d d' ps LA LBL i g s' e'
    (HA & LX) Hi Hg Eh Et Ea Eb ND PM' ZI' AG.
  pose proof RL as (SDF & SIF & SDM & SIM & TRF & TFP & TRA & TRC & TRB & TRT & GZDF & GZIF & GZRF & GZDM & GZIM & GZRM & TFT).
  exists HA. rewrite !nthN_nth in *. rewrite set_nthN_set_nth in Eh. rewrite set_nthN_set_nth.
  assert (Hi' : (N.to_nat i < 16)%nat) by lia.
  pose proof (LU_KILL_A_ok srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA RL m d ps LA LBL HA (N.to_nat i)
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_blks g) LX Hi' ND
                ltac:(rewrite Hg; apply Permutation_refl)) as K1.
  assert (K2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.librepAx srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA
                 m' (sd_blocks (hclr (N.of_nat (N.to_nat i)) d) (bremsA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_blks g) (d_blocks d)))
                 (set_nth (N.to_nat i) ps 0) LA (lremsA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_blks g) (d_blocks d) LBL) HA).
  { eapply lrx_frame_genA with (Sx := fun a => statics_rngA a \/ ihdr_rangeA a); try eassumption.
    - intros a H. left. exact H.
    - intros a H. right. exact H.
    - intros a Ha0 Ha. apply (AG a Ha0). destruct Ha as [(b & Hb & Rb)|[(b & Hb & Rb)|[Hs|(a' & Ha' & ->)]]].
      + left; left; left. exists b. split; [exact Hb| ab3n; lia].
      + left; left; right. exists b. split; [exact Hb| ab3n; lia].
      + right. exact Hs.
      + left; right. exists a'. split; [| reflexivity].
        destruct Ha' as [(b & Hb & Rb)|(b & Hb & Rb)]; [left| right]; exists b; (split; [exact Hb| ab3n; lia]). }
  eapply lrx_tA; try eassumption.
  all: first [ (rewrite Eh; unfold hclr; rewrite set_nthN_set_nth, Nat2N.id; reflexivity)
             | (rewrite Eb; reflexivity)
             | (rewrite Et; reflexivity) ].
Qed.
