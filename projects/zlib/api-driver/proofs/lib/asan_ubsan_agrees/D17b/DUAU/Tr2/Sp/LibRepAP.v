(*                      (                      ;                   ; api r2         , ASAN+UBSAN pin                     ,
   lps         ): D17b/DUAU/Tr2/Sp/LibRepAP.v (module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP), ported
   WHOLE (   ) from the 11-15 ASan+UBSan text D17b/Both/DUA/Sp/LibRepAP.v (            unreplayed edition, md5
   a26c0c5af51a53fa3691058b35499c67) by            's                    e1 (module paths only: AddrA -> AddrAU, DAImg ->
   DAUImg, D17b/Both -> D17b/DUAU/Tr2), then by hand the D17b.Both.DUA.Sp modules to D17b.DUAU.Tr2.Sp (                 's
   "au" column: Sp.LibRepA, Sp.A_minvA, Sp.A_hsiteS) in the From lines and in every qualified name. No statement changed.
   RETARGET r1: the only image values are dsl.c's statics by name (AddrAU.d_fa_ready, d_ihdr, d_sc_in, d_sc_out, d_sc_dict,
   d_sc_win, d_dsl_alloc_armed); checked against the r2 AU table AddrAU: same objects, same sizes (32 / 96) and the same
   relative layout as 11-15 AddrA (ihdr = fa_ready + 0x20, sc_in + 0x80, sc_out + 0xa0, sc_dict + 0xc0, sc_win + 0xe0), so
   every range fact in the text holds as stated. No raw address literal (addr-audit v3 OK).
   PROOF change (statements unchanged): the last theorem ARM_OF_H_A_ok proves LibRepA's ARM_OF_H_A, which            's       
   re-design states over ArmStmtA.arm_stmtAxB (           's LibRepA         ); its intro pattern and post destructuring follow
   that form, the steps are the 11-15 ones. *)
(* b6 DRAFT, UNBUILT: both twin of                   (template md5         ); made by                         *)
(* pc-inflate (the ASan librep instance, discharge r0 DRAFT,           ): LibRepA's [LIB_LAWS_A] proved: the record
   [lib_lawsA] holds for librepA under [rep_lawsA]. The port of LibRepU's lr_*_ok proofs to the ASan blocks (ablk3),
   the client-wise frames ([keepsA]: the writability conjunct follows from the bytes, as wview reads only the byte) and
   dsl.c's separate statics. The helpers are LibRepU's / LibInvD's, restated for the A names. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateCarDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hsiteS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplAKit.   (* implMDA_mono *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import LibRepA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
Local Notation wz z := (Z_to_bv 64 z).

(* ===================================================================== *)
(** ** Lists, the block map, the slot ids                                 *)
(* ===================================================================== *)
Lemma lbl_relA_nil_inv LBL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lbl_relA [] LBL -> LBL = [].
Proof. destruct LBL; cbn; [reflexivity| intros []]. Qed.
Lemma bmapA_In : forall bl LBL b blk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA bl LBL b = Some blk -> In blk LBL.
Proof.
  induction bl as [|[b' pn] bl IH]; intros [|blk0 LBL] b blk H; cbn in H; try discriminate H.
  destruct (b' =? b)%N; [injection H as ->; left; reflexivity| right; eapply IH; exact H].
Qed.
Lemma lbl_relA_app : forall a A b B, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lbl_relA a A -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lbl_relA b B -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lbl_relA (a ++ b) (A ++ B).
Proof.
  induction a as [|[i [p n]] a IH]; intros [|blk A] b B Ha Hb; cbn in Ha |- *; try contradiction; [exact Hb|].
  destruct Ha as (E1 & E2 & Ha). split; [exact E1| split; [exact E2| apply IH; assumption]].
Qed.
(** new entries in front do not shadow the old ids *)
Lemma bmapA_app_new : forall nb NL bl LBL b, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lbl_relA nb NL -> ~ In b (map fst nb) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA (nb ++ bl) (NL ++ LBL) b = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA bl LBL b.
Proof.
  induction nb as [|[i [p n]] nb IH]; intros [|blk NL] bl LBL b Hr Hn; cbn in Hr |- *; try contradiction; [reflexivity|].
  destruct (N.eqb_spec i b) as [->|NE]; [exfalso; apply Hn; left; reflexivity|].
  apply IH; [tauto| intros Hin; apply Hn; right; exact Hin].
Qed.
Lemma blk_remove_notinA : forall b (bl : list (N * (aptrA * Z))), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.blk_lookup b bl = None -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.blk_remove b bl = bl.
Proof.
  induction bl as [|[b' pq] bl IH]; cbn; intros H; [reflexivity|].
  destruct (b' =? b)%N; [discriminate H| rewrite IH; [reflexivity| exact H]].
Qed.
Lemma bremA_remove : forall b (bl : list (N * (aptrA * Z))), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bremA b bl = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.blk_remove b bl.
Proof.
  intros b bl. unfold bremA. destruct (blk_lookup b bl) eqn:E; [reflexivity| symmetry; apply blk_remove_notinA; exact E].
Qed.
Lemma lbl_relA_rem : forall b (bl : list (N * (aptrA * Z))) LBL, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lbl_relA bl LBL -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lbl_relA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.blk_remove b bl) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lremA b bl LBL).
Proof.
  induction bl as [|[i [p n]] bl IH]; intros [|blk LBL] Hr; cbn in Hr |- *; try contradiction; [exact I|].
  destruct (i =? b)%N; [tauto| cbn; repeat split; try tauto]. apply IH. tauto.
Qed.
Lemma bmapA_rem : forall b (bl : list (N * (aptrA * Z))) LBL x, List.NoDup (map fst bl) -> x <> b -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lbl_relA bl LBL ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.blk_remove b bl) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lremA b bl LBL) x = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA bl LBL x.
Proof.
  induction bl as [|[i [p n]] bl IH]; intros [|blk LBL] x ND NE Hr; cbn in Hr |- *; try contradiction; [reflexivity|].
  inversion ND as [|i0 l0 NI ND']; subst.
  destruct (N.eqb_spec i b) as [->|NEb].
  - cbn. destruct (N.eqb_spec b x) as [->|_]; [exfalso; exact (NE eq_refl)| reflexivity].
  - cbn. destruct (i =? x)%N; [reflexivity|]. apply IH; [exact ND'| exact NE| tauto].
Qed.
Lemma lremA_bremA_rel : forall b bl LBL, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lbl_relA bl LBL -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lbl_relA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bremA b bl) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lremA b bl LBL).
Proof. intros b bl LBL Hr. rewrite bremA_remove. apply lbl_relA_rem. exact Hr. Qed.
Lemma lbl_relA_rems : forall F bl LBL, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lbl_relA bl LBL -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lbl_relA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bremsA F bl) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lremsA F bl LBL).
Proof. induction F as [|b F IH]; intros bl LBL Hr; cbn; [exact Hr|]. apply IH. apply lremA_bremA_rel. exact Hr. Qed.
Lemma NoDup_bremA : forall b (bl : list (N * (aptrA * Z))), List.NoDup (map fst bl) -> List.NoDup (map fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bremA b bl)).
Proof.
  intros b bl ND. rewrite bremA_remove. revert ND. induction bl as [|[i pq] bl IH]; cbn; intros ND; [constructor|].
  inversion ND as [|i0 l0 NI ND']; subst. destruct (i =? b)%N; [exact ND'|]. cbn. constructor; [| apply IH; exact ND'].
  intros Hin. apply NI. clear -Hin. induction bl as [|[i' pq'] bl IH]; cbn in *; [exact Hin|].
  destruct (i' =? b)%N; [right; exact Hin| destruct Hin as [Hin|Hin]; [left; exact Hin| right; apply IH; exact Hin]].
Qed.
Lemma bmapA_rems : forall F bl LBL x, List.NoDup (map fst bl) -> ~ In x F -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lbl_relA bl LBL ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bremsA F bl) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lremsA F bl LBL) x = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA bl LBL x.
Proof.
  induction F as [|b F IH]; intros bl LBL x ND NI Hr; cbn; [reflexivity|].
  rewrite IH; [| apply NoDup_bremA; exact ND| intros Hin; apply NI; right; exact Hin| apply lremA_bremA_rel; exact Hr].
  rewrite bremA_remove. apply bmapA_rem; [exact ND| intros ->; apply NI; left; reflexivity| exact Hr].
Qed.
Lemma blk_lookup_in_fstA b (bs : list (N * (aptrA * Z))) pq :
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.blk_lookup b bs = Some pq -> Permutation (map fst bs) (b :: map fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.blk_remove b bs)).
Proof.
  induction bs as [|[b' pq'] bs IH]; cbn; intros Hl; [discriminate|].
  destruct (N.eqb_spec b' b) as [->|Hne]; [apply Permutation_refl|]. cbn.
  etransitivity; [apply perm_skip; apply IH; exact Hl| apply perm_swap].
Qed.
Lemma blk_lookup_none_notinA b (bs : list (N * (aptrA * Z))) : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.blk_lookup b bs = None -> ~ In b (map fst bs).
Proof.
  induction bs as [|[b' pq'] bs IH]; cbn; intros Hl; [tauto|].
  destruct (N.eqb_spec b' b) as [->|Hne]; [discriminate|]. intros [E|Hin]; [congruence| exact (IH Hl Hin)].
Qed.
(** frees of ids [F] against a table whose ids are [F ++ rest] up to permutation leave [rest] (LibInvD's
    rapply_frees_perm, for bremsA) *)
Lemma bremsA_frees_perm : forall (F : list N) (bs : list (N * (aptrA * Z))) rest,
  Permutation (map fst bs) (F ++ rest) -> Permutation (map fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bremsA F bs)) rest.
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
Lemma slots_disjointA : forall (h : list (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.handle OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj)) i j b, List.NoDup (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.slots_blksA h) -> i <> j ->
  (i < length h)%nat -> (j < length h)%nat ->
  In b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.obj_blksA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p (nth i h OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty))) -> In b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.obj_blksA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p (nth j h OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty))) -> False.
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
(** slots name only ids of the table (from the permutation) *)
Lemma slot_ids_inA : forall (h : list (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.handle OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj)) (bl : list (N * (aptrA * Z))) j b,
  Permutation (map fst bl) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.slots_blksA h) -> In b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.obj_blksA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p (nth j h OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty))) -> In b (map fst bl).
Proof.
  intros h bl j b PM Hb. eapply Permutation_in; [symmetry; exact PM|].
  unfold slots_blksA. apply in_flat_map. exists (nth j h h_empty). split; [| exact Hb].
  destruct (nth_in_or_default j h h_empty) as [Hin| E]; [exact Hin|]. rewrite E in Hb. cbn in Hb. destruct Hb.
Qed.
Lemma obj_blksA_nonlib o : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.lib_payload o = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.obj_blksA o = [].
Proof. destruct o as [[bs|bs|z ds|z st]|]; cbn; intros H; try reflexivity; discriminate H. Qed.
Lemma slots_blksA_nonlib h : Forall (fun e => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.lib_payload (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p e) = false) h -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.slots_blksA h = [].
Proof.
  induction h as [|e h IH]; cbn [slots_blksA flat_map]; intros HF; [reflexivity|].
  apply Forall_cons_iff in HF as [H1 H2]. unfold slots_blksA in IH. rewrite (obj_blksA_nonlib _ H1), IH; auto.
Qed.
Lemma slots_blksA_set_nth : forall h i e, (i < length h)%nat ->
  Permutation (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.slots_blksA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.set_nth i h e) ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.obj_blksA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p (nth i h OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.slots_blksA h ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.obj_blksA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p e)).
Proof.
  induction h as [|x h IH]; intros [|i] e Hi; cbn [length set_nth nth slots_blksA flat_map] in *; try lia.
  - fold (slots_blksA h). rewrite <- !app_assoc. etransitivity; [apply Permutation_app_head; apply Permutation_app_comm|].
    etransitivity; [apply Permutation_app_swap_app|]. apply Permutation_app_head. apply Permutation_app_comm.
  - fold (slots_blksA h). fold (slots_blksA (set_nth i h e)). rewrite <- !app_assoc. apply Permutation_app_head. apply IH. lia.
Qed.
Lemma set_nth_oobA {A} : forall (l : list A) i v, (length l <= i)%nat -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.set_nth i l v = l.
Proof. induction l as [|x l IH]; intros [|i] v H; cbn in *; try reflexivity; try lia. rewrite IH; [reflexivity| lia]. Qed.
Lemma kind_ofA_none o : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.kind_ofA o = 0 -> o = None.
Proof. destruct o as [[bs|bs|z ds|z st]|]; cbv; intros H; try reflexivity; discriminate H. Qed.

Lemma words_apartA_set : forall (h : list (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.handle OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj)) ps i e pv, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.slot_words_apartA h ps -> length h = 16%nat ->
  length ps = 16%nat ->
  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p e <> None -> forall j, (j < 16)%nat -> j <> i -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p (nth j h OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty) <> None -> nth j ps 0 <> pv) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.slot_words_apartA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.set_nth i h e) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.set_nth i ps pv).
Proof.
  intros h ps i e pv DW Lh Lp NEW j1 j2 H1 H2 NE O1 O2.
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
    exact (DW j1 j2 H1 H2 NE O1 O2).
Qed.
Lemma words_apartA_clear : forall (h : list (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.handle OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj)) ps i, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.slot_words_apartA h ps -> length h = 16%nat ->
  length ps = 16%nat -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.slot_words_apartA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.set_nth i h OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.set_nth i ps 0).
Proof. intros h ps i DW Lh Lp. apply words_apartA_set; [exact DW| exact Lh| exact Lp|]. intros H. exfalso. apply H. reflexivity. Qed.

(* ===================================================================== *)
(** ** The model invariants (LibRepU's ztinv lemmas at the ASan D-state)   *)
(* ===================================================================== *)
Lemma in_set_nth_invA {A} : forall (l : list A) i v x, In x (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.set_nth i l v) -> x = v \/ In x l.
Proof.
  induction l as [|y l IH]; intros [|i] v x H; cbn in H; [destruct H| destruct H| |].
  - destruct H as [<-|H]; [left; reflexivity| right; right; exact H].
  - destruct H as [<-|H]; [right; left; reflexivity|]. destruct (IH i v x H) as [E|E]; [left; exact E| right; right; exact E].
Qed.
Ltac zi_unfoldA := unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.ZtInvU.ztinv, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.ZtInvU.HDR_IDS_FRESH, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.ZtInvU.IBUF_IDS, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.ZtInvU.DEF_GZHEAD_NUL, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.ZtInvU.INF_HEAD_IDS,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.ZtInvU.IHDR_VIEW, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.ZtInvU.INF_HEAD_FIT, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.ZtInvU.DEF_GZHEAD_XLEN, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.ZtInvU.HEAD_ROLES, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.ZtInvU.INF_CAR, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.ZtInvU.WIN_BYTES,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.ZtInvU.DEF_HDRP in *.
Lemma ztinvA_ext : forall (d d' : DS), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.ZtInvU.ztinv d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.ZtInvU.ztinv d'.
Proof. intros d d' Eh Et H. zi_unfoldA. rewrite Eh, Et. exact H. Qed.
Lemma zi_view_headA : forall (t : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt), (forall id b, In (id, b) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt_ibufs t) -> In id (map fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt_heads t))) ->
  forall x, In x (map fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt_ibufs t)) -> In x (map fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt_heads t)).
Proof. intros t IB x Hx. apply in_map_iff in Hx. destruct Hx as ([k v] & Ek & Hk). cbn [fst] in Ek. subst k. exact (IB x v Hk). Qed.
Lemma zi_head_posA : forall (t : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt), Forall (fun e : Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gz_header => 0 < fst e < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt_next_hid t) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt_heads t) ->
  forall x, In x (map fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt_heads t)) -> 0 < x.
Proof. intros t HF x Hx. apply in_map_iff in Hx. destruct Hx as (e & <- & He). exact (proj1 (proj1 (Forall_forall _ _) HF e He)). Qed.
Lemma ztinvA_set : forall (d : DS) i e, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.ZtInvU.ztinv d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.zt_slot_okA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d) e ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.ZtInvU.ztinv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_h d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.set_nth i (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) e)).
Proof.
  intros d i e H OK. pose proof H as ((HF & N1) & IB & DG & IH & IV & FT & XL & (RD & RI) & IC & WB & DH). zi_unfoldA.
  cbn [sd_h d_h d_t].
  assert (NZ : ~ In 0 (map fst (zt_ibufs (d_t d)))).
  { intros C. pose proof (zi_head_posA _ HF 0 (zi_view_headA _ IB 0 C)). lia. }
  unfold zt_slot_okA in OK.
  split; [split; [exact HF| exact N1]|]. split; [exact IB|].
  split; [| split; [| split; [exact IV| split; [| split; [| split; [split| split; [| split; [exact WB|]]]]]]]].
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
Qed.
Lemma ztinvA_clear : forall (d : DS) i, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.ZtInvU.ztinv d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.ZtInvU.ztinv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_h d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.set_nth i (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty)).
Proof. intros d i H. apply ztinvA_set; [exact H| exact I]. Qed.
Lemma ztinvA_begun : forall (d : DS), Forall (fun e => e = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt_heads (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d) = [] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt_ibufs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d) = [] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt_ihdr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d) = 0 -> 1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt_next_hid (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt_win (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_make (Z.of_N OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.SC_WIN) 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.ZtInvU.ztinv d.
Proof.
  intros d HE H0 I0 Z0 N1 HW. zi_unfoldA. rewrite H0, I0, Z0. rewrite Forall_forall in HE.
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
    + intros e z ds Hin Hp; exact (NS e _ Hin ltac:(rewrite Hp; discriminate)).
Qed.

(* ===================================================================== *)
(** ** Memory: agreement at the addresses a predicate reads              *)
(* ===================================================================== *)
Lemma bytes_at_agreeL : forall segs (m m' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem) a bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at segs m a bs ->
  (forall x, a <= x < a + Z.of_nat (length bs) -> m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at segs m' a bs.
Proof.
  intros segs m m' a bs (H0 & H1 & H) AG. split; [exact H0| split; [exact H1|]]. intros i Hi.
  rewrite <- (H i Hi). unfold mrd. rewrite (AG (a + Z.of_nat i)) by lia. reflexivity.
Qed.
Lemma rw_cells_agreeL : forall segs (m m' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem) A cs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells segs m A cs ->
  (forall x, A <= x < A + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size cs) -> m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells segs m' A cs.
Proof.
  intros segs m m' A cs [[WF BY] (W0 & W1 & W)] AG. split; [split; [exact WF|]|].
  - eapply bytes_at_agreeL; [exact BY|]. intros x Hx. apply AG. rewrite (cells_bytes_length cs WF) in Hx. exact Hx.
  - split; [exact W0| split; [exact W1|]]. intros i Hi. unfold wview. rewrite (AG (A + i)) by lia. apply (W i Hi).
Qed.
Lemma length_to_bytesA l : length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes l) = length l.
Proof. unfold to_bytes. apply length_map. Qed.
(** ... where the agreement is only promised below 2^64 (the predicates' own bounds put every address there) *)
Lemma bytes_keepA : forall (m m' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem) a bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m a bs ->
  (forall x, 0 <= x < 2^64 -> a <= x < a + Z.of_nat (length bs) -> m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' a bs.
Proof.
  intros m m' a bs BY AG. pose proof BY as (H0 & H1 & _). eapply bytes_at_agreeL; [exact BY|].
  intros x Hx. apply AG; [lia| exact Hx].
Qed.
Lemma rw_cells_keepA : forall (m m' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem) A cs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m A cs ->
  (forall x, 0 <= x < 2^64 -> A <= x < A + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size cs) -> m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x)) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' A cs.
Proof.
  intros m m' A cs RW AG. pose proof RW as [[WF (H0 & H1 & _)] _]. pose proof (cells_bytes_length cs WF) as CL.
  eapply rw_cells_agreeL; [exact RW|]. intros x Hx. apply AG; [rewrite CL in H1; lia| exact Hx].
Qed.

(* ===================================================================== *)
(** ** The arena                                                          *)
(* ===================================================================== *)
Lemma pay_arenaA_cons_in : forall (blk b : ablk3) LA, (3 <= length LA)%nat ->
  In b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.pay_arenaA LA) -> In b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.pay_arenaA (blk :: LA)).
Proof.
  intros blk b LA HL Hin. unfold A_hsiteS.pay_arenaA in *. cbn [length].
  destruct (Nat.eq_dec (length LA) 3) as [E3|N3]; [rewrite E3 in Hin; destruct Hin|].
  replace (S (length LA) - 4)%nat with (S (length LA - 4)) by lia. cbn [firstn]. right. exact Hin.
Qed.
Lemma pay_arenaA_sub : forall LA b, In b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.pay_arenaA LA) -> In b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.lib_arenaA LA).
Proof.
  intros LA b Hin. unfold A_hsiteS.pay_arenaA, lib_arenaA in *.
  replace (firstn (length LA - 4) LA) with (firstn (length LA - 4) (firstn (length LA - 3) LA)) in Hin
    by (rewrite firstn_firstn; f_equal; lia).
  rewrite <- (firstn_skipn (length LA - 4) (firstn (length LA - 3) LA)). apply in_or_app. left. exact Hin.
Qed.
Lemma in_lib_arenaA_cons : forall blk LA pv n, (3 <= length LA)%nat -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.in_lib_arenaA LA pv n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.in_lib_arenaA (blk :: LA) pv n.
Proof. intros blk LA pv n HL (b & Hb & E & R). exists b. split; [apply pay_arenaA_cons_in; assumption| auto]. Qed.
Lemma fp_blksA_in : forall bl LBL ids a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.fp_blksA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA bl LBL) ids a -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.in_ablk3 LBL a.
Proof. intros bl LBL ids a (b & blk & _ & HL & R). exists blk. split; [eapply bmapA_In; exact HL| exact R]. Qed.
Lemma in_lib_arenaA_strm : forall LA pv a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.in_lib_arenaA LA pv 112 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.fp_strmA pv a -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.in_ablk3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.lib_arenaA LA) a.
Proof.
  intros LA pv a (blk & Hin & E & R) Ha. unfold fp_strmA in Ha. exists blk. split; [apply pay_arenaA_sub; exact Hin|].
  subst pv. lia.
Qed.
Lemma in_lib_arenaA_bytes : forall LA pv n a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.in_lib_arenaA LA pv n -> pv <= a < pv + n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.in_ablk3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.lib_arenaA LA) a.
Proof. intros LA pv n a (blk & Hin & E & R) Ha. exists blk. split; [apply pay_arenaA_sub; exact Hin|]. subst pv. lia. Qed.

(** the statics librep owns lie in LR_FRAME's [A_DSLC_LO, A_DSLC_HI) and in lr_frame_sA's fine ranges; so does ihdr *)
Lemma statics_rngA_dslc : forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.statics_rngA a -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_LO <= a < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_HI.
Proof. intros a Ha. unfold statics_rngA in Ha. unfold A_DSLC_LO, A_DSLC_HI. lia. Qed.
Lemma ihdr_rangeA_dslc : forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.ihdr_rangeA a -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_LO <= a < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_HI.
Proof. intros a Ha. unfold ihdr_rangeA in Ha. unfold A_DSLC_LO, A_DSLC_HI. lia. Qed.
Lemma statics_rngA_fine : forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.statics_rngA a ->
  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_fa_ready <= a < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_win + 32) \/ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_dsl_alloc_armed <= a < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_dsl_alloc_armed + 32).
Proof. intros a Ha. unfold statics_rngA in Ha. lia. Qed.
Lemma ihdr_rangeA_fine : forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.ihdr_rangeA a ->
  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_fa_ready <= a < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_win + 32) \/ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_dsl_alloc_armed <= a < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_dsl_alloc_armed + 32).
Proof. intros a Ha. unfold ihdr_rangeA in Ha. lia. Qed.

(* ===================================================================== *)
(** ** The record's laws under [rep_lawsA]                                *)
(* ===================================================================== *)
Section Laws.
  Variable srep_defA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> Prop.
  Variable srep_infA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> Prop.
  Variable trepA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.
  Hypothesis SDF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.SREP_DEF_FRAME_A srep_defA.
  Hypothesis SIF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.SREP_INF_FRAME_A srep_infA.
  Hypothesis SDM : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.SREP_DEF_MAP_A srep_defA.
  Hypothesis SIM : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.SREP_INF_MAP_A srep_infA.
  Hypothesis TRF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.TREP_FRAME_A trepA tfpA.
  Hypothesis TFP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.TREP_FP_A trepA tfpA.
  Hypothesis TRA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.TREP_ARENA_A trepA tfpA.
  Hypothesis TRC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.TREP_CELLS_A trepA.
  Hypothesis TRB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.TREP_BEGIN_A trepA.
  #[local] Notation LX := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepAx srep_defA srep_infA trepA tfpA).
  #[local] Notation LR := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepA srep_defA srep_infA trepA tfpA).
  #[local] Notation SR := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.slot_repA srep_defA srep_infA).

  Lemma slot_repA_empty : forall m L HA LA, SR m L HA LA 0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty.
  Proof. intros. unfold slot_repA. cbn. repeat split; reflexivity. Qed.

  (** the frame, for any statics region [Sx] that holds the statics and ihdr *)
  Theorem lrx_frame_genA : forall (Sx : Z -> Prop) m m' d ps LA LBL HA,
      (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.statics_rngA a -> Sx a) -> (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.ihdr_rangeA a -> Sx a) ->
      LX m d ps LA LBL HA ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.keepsA m m' (fun a => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.in_ablk3 LBL a \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.in_ablk3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.lib_arenaA LA) a \/ Sx a
                            \/ (exists a', (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.in_ablk3 LBL a' \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.in_ablk3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.lib_arenaA LA) a') /\ a = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a')) ->
      LX m' d ps LA LBL HA.
  Proof.
    intros Sx m m' d ps LA LBL HA SS SI (ST & (TR & SL) & LB & PM & AP & HL & H16 & P16 & DW & ZI & BT) AG.
    assert (AGs : forall a, 0 <= a < 2^64 -> statics_rngA a -> m' (Mem.wa a) = m (Mem.wa a)).
    { intros a Ha R. apply (AG a Ha). right. right. left. apply SS. exact R. }
    assert (K : forall X cs, rw_cells psegs m X cs -> (forall a, X <= a < X + Z.of_nat (cells_size cs) -> statics_rngA a) ->
                  rw_cells psegs m' X cs).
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
      destruct (h_p (nth i (d_h d) h_empty)) as [[bs|bs|z ds|z st]|]; try exact I.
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
  Qed.

  Theorem lr_frameA_ok : forall m m' d ps LA LBL, LR m d ps LA LBL ->
      (forall a, 0 <= a < 2^64 ->
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.in_ablk3 LBL a \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.in_ablk3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.lib_arenaA LA) a \/ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_LO <= a < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_HI)
          \/ (exists a', (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.in_ablk3 LBL a' \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.in_ablk3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.lib_arenaA LA) a') /\ a = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a')) ->
         m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) /\ (wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None -> wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None)) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.arena_blocks_ofA d LA -> LR m' d ps LA LBL.
  Proof.
    intros m m' d ps LA LBL [HA H] AG _. exists HA.
    eapply (lrx_frame_genA (fun a => A_DSLC_LO <= a < A_DSLC_HI)); [exact statics_rngA_dslc| exact ihdr_rangeA_dslc| exact H|].
    exact AG.
  Qed.

  Theorem lr_frame_sA_ok : forall m m' d ps LA LBL, LR m d ps LA LBL ->
      (forall a, 0 <= a < 2^64 ->
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.in_ablk3 LBL a \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.in_ablk3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.lib_arenaA LA) a \/ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_fa_ready <= a < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_win + 32)
          \/ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_dsl_alloc_armed <= a < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_dsl_alloc_armed + 32)
          \/ (exists a', (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.in_ablk3 LBL a' \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.in_ablk3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.lib_arenaA LA) a') /\ a = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a')) ->
         m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) /\ (wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None -> wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None)) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.arena_blocks_ofA d LA -> LR m' d ps LA LBL.
  Proof.
    intros m m' d ps LA LBL [HA H] AG _. exists HA.
    eapply (lrx_frame_genA (fun a => (AddrAU.d_fa_ready <= a < AddrAU.d_sc_win + 32)
                                     \/ (AddrAU.d_dsl_alloc_armed <= a < AddrAU.d_dsl_alloc_armed + 32)));
      [exact statics_rngA_fine| exact ihdr_rangeA_fine| exact H|].
    intros a Ha0 R. apply (AG a Ha0).
    destruct R as [R|[R|[[R|R]|R]]]; [left| right; left| right; right; left| right; right; right; left
                                      | right; right; right; right]; exact R.
  Qed.

  Theorem lrx_vmA : forall m d d' ps LA LBL HA, LX m d ps LA LBL HA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d -> LX m d' ps LA LBL HA.
  Proof.
    intros m d d' ps LA LBL HA H Eh Et Eb. pose proof H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & ZI & _).
    pose proof (ztinvA_ext d d' Eh Et ZI) as ZI'.
    unfold librepAx in *. rewrite Eh, Et, Eb. destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & _ & H10).
    exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj ZI' H10)))))))))).
  Qed.
  Theorem lr_vmA_ok : forall m d d' ps LA LBL, LR m d ps LA LBL -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena d -> LR m d' ps LA LBL.
  Proof. intros m d d' ps LA LBL [HA H] Eh Et Eb _. exists HA. eapply lrx_vmA; eassumption. Qed.

  Theorem lrx_clearA : forall m d ps LA LBL HA i, LX m d ps LA LBL HA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.lib_payload (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p (nth i (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty)) = false ->
      LX m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.hclr (N.of_nat i) d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.set_nth i ps 0) LA LBL HA.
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
      + rewrite nth_set_nth_same in HLj by lia. discriminate HLj.
      + rewrite nth_set_nth_other in HLj by exact NE; rewrite nth_set_nth_other in Hs by exact NE. exact (AP j a Hj HLj Hs).
    - intros j a bs Hj HBj Hs. destruct (Nat.eq_dec j i) as [->|NE].
      + rewrite nth_set_nth_same in HBj by lia. destruct HBj as [E|E]; discriminate E.
      + rewrite nth_set_nth_other in HBj by exact NE; rewrite nth_set_nth_other in Hs by exact NE. exact (BT j a bs Hj HBj Hs).
  Qed.
  Theorem lr_clearA_ok : forall m d ps LA LBL i, LR m d ps LA LBL -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.lib_payload (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN i (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty)) = false ->
      LR m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.hclr i d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.set_nthN i ps 0) LA LBL.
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
    destruct (h_p (nth i (d_h d) h_empty)) as [[bs|bs|z ds|z st]|]; try exact I.
    - destruct R as (N1 & BY & IA). split; [exact N1| split; [exact BY| apply in_lib_arenaA_cons; assumption]].
    - destruct R as (N1 & BY & IA). split; [exact N1| split; [exact BY| apply in_lib_arenaA_cons; assumption]].
    - destruct R as [IA SRd]. split; [apply in_lib_arenaA_cons; assumption| exact SRd].
    - destruct R as [IA SRi]. split; [apply in_lib_arenaA_cons; assumption| exact SRi].
  Qed.
  Theorem lr_arenaA_ok : forall m d ps LA LBL b p A n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena d = (p, n) :: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena b -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h b -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t b ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks b -> LR m b ps LA LBL -> LR m d ps ((p, A, n) :: LA) LBL.
  Proof.
    intros m d ps LA LBL b p A n Ea Eh Et Eb [HA H]. exists HA. eapply lrx_vmA; [apply lrx_arenaA; exact H| auto| auto| auto].
  Qed.

  Theorem lrx_beginA : forall (HA : Z -> option Z) m d ps (p1 p2 p3 p4 : aptrA) (A1 A2 A3 A4 : Z),
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.begun_okA d -> ps = repeat 0 16%nat -> length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) = 16%nat ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt_win (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_make (Z.of_N OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.SC_WIN) 0 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_in [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (A1 + 16))] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_out [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (A2 + 16))] ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_dict [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (A3 + 16))] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_win [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (A4 + 16))] ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_fa_ready [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 (Z_to_bv 8 1)] ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ihdr [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 48 (repeat (Z_to_bv 8 0) 48)] ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (A4 + 16) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))] ->
      (exists armed, 0 <= armed < 256 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_dsl_alloc_armed [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 (Z_to_bv 8 armed)]) ->
      LX m d ps [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] [] HA.
  Proof.
    intros HA m d ps p1 p2 p3 p4 A1 A2 A3 A4 (HE & HB & HH & HI & HIH & HN) -> H16 HW S1 S2 S3 S4 FA IH WIN ARM.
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
    - intros i a Hi HLi. rewrite E in HLi. discriminate HLi.
  Qed.
  Theorem lr_beginA_ok : forall m d ps (p1 p2 p3 p4 : aptrA) (A1 A2 A3 A4 : Z),
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.begun_okA d -> ps = repeat 0 16%nat -> length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) = 16%nat ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt_win (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_make (Z.of_N OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.SC_WIN) 0 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_in [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (A1 + 16))] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_out [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (A2 + 16))] ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_dict [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (A3 + 16))] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_win [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (A4 + 16))] ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_fa_ready [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 (Z_to_bv 8 1)] ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ihdr [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 48 (repeat (Z_to_bv 8 0) 48)] ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (A4 + 16) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))] ->
      (exists armed, 0 <= armed < 256 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_dsl_alloc_armed [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 (Z_to_bv 8 armed)]) ->
      LR m d ps [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] [].
  Proof. intros. exists (fun _ => None). eapply lrx_beginA; eassumption. Qed.

  Theorem lr_emptyA_ok : forall m d ps LA LBL, LR m d ps LA LBL -> Forall (fun e => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_kind e = 0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) ->
      LBL = [] /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d = [].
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
      (exists armed, 0 <= armed < 256 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_dsl_alloc_armed [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 (Z_to_bv 8 armed)])
      /\ (exists cs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size cs = 48%nat /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ihdr cs)
      /\ (exists w, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_in [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w]) /\ (exists w, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_out [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w])
      /\ (exists w, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_dict [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w]) /\ (exists w, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_win [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w]).
  Proof.
    intros m d ps LA LBL (HA & ST & (TR & SL) & _). destruct ST as [(AR & W1 & W2 & W3 & W4) FA].
    split; [exact AR| split; [exact (TRC _ _ _ _ TR)| split; [exact W1| split; [exact W2| split; [exact W3| exact W4]]]]].
  Qed.
  Theorem lr_fa_readyA_ok : forall m d ps LA LBL, LR m d ps LA LBL -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_fa_ready [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 (Z_to_bv 8 1)].
  Proof. intros m d ps LA LBL (HA & ST & _). exact (proj2 ST). Qed.

  Theorem lr_bytesA_ok : forall m d ps LA LBL i o bs, LR m d ps LA LBL -> (i < 16)%N ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN i (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty) = Some o -> (o = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_raw bs \/ o = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_zbuf bs) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_n (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN i (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength bs /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN i ps 0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes bs)
      /\ exists p A t, In (p, A, t) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.lib_arenaA LA) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN i ps 0 = A + 16 /\ 16 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength bs <= t.
  Proof.
    intros m d ps LA LBL i o bs (HA & ST & (TR & SL) & _) Hi Ho HO. rewrite !nthN_nth in *.
    destruct (SL (N.to_nat i) ltac:(lia)) as (K & HP & R). rewrite Ho in R.
    destruct HO as [-> | ->]; destruct R as (N1 & BY & ([[p A] t] & Hin & E & Rr));
      (split; [exact N1| split; [exact BY| exists p, A, t; split; [apply pay_arenaA_sub; exact Hin|]]]);
      unfold ab3_addr, ab3_size in *; cbn [fst snd] in *; split; lia.
  Qed.

  Ltac kiffA := split; [intros X; first [discriminate X| repeat eexists; reflexivity]
                       | intros X; decompose [ex] X; first [discriminate| reflexivity]].
  Theorem lr_kindsA_ok : forall m d ps LA LBL e, LR m d ps LA LBL -> In e (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) ->
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_kind e = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_DEF <-> exists z ds, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p e = Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_def z ds))
      /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_kind e = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_INF <-> exists z st, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p e = Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_inf z st))
      /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_kind e = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p e = None) /\ (exists pv, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.hpA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p e) pv /\ 0 <= pv < 2^64)
      /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_kind e = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_RAW <-> exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p e = Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_raw bs))
      /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_kind e = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_ZBUF <-> exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p e = Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_zbuf bs)).
  Proof.
    intros m d ps LA LBL e (HA & ST & (TR & SL) & LB & PM & AP & HL & H16 & P16 & DW) He.
    destruct (In_nth _ _ h_empty He) as (i & Hi & <-).
    destruct (SL i ltac:(lia)) as (K & HP & _). rewrite K. clear K.
    destruct (h_p (nth i (d_h d) h_empty)) as [[bs|bs|z ds|z st]|]; cbn [kind_ofA hpA] in HP |- *;
      cbv [K_DEF K_INF K_RAW K_ZBUF];
      (split; [kiffA|]); (split; [kiffA|]); (split; [intros X; first [discriminate X| reflexivity]|]);
      (split; [first [exists (nth i ps 0); split; [exact HP| lia]| exists 0; split; [reflexivity| lia]]|]); (split; kiffA).
  Qed.

  Theorem lr_zstrmA_ok : forall m d ps LA LBL i o, LR m d ps LA LBL -> (i < 16)%N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN i (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty) = Some o ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.lib_payload (Some o) = true -> exists p A t, In (p, A, t) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.lib_arenaA LA) /\ A + 16 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN i ps 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN i ps 0 + 112 <= A + t.
  Proof.
    intros m d ps LA LBL i o (HA & ST & (TR & SL) & _) Hi Ho HLp. rewrite !nthN_nth in *.
    destruct (SL (N.to_nat i) ltac:(lia)) as (K & HP & R). rewrite Ho in R.
    destruct o as [bs|bs|z ds|z st]; try discriminate HLp; destruct R as [([[p A] t] & Hin & E & Rr) _];
      exists p, A, t; (split; [apply pay_arenaA_sub; exact Hin|]); unfold ab3_addr, ab3_size in *; cbn [fst snd] in *; lia.
  Qed.

  (** filing a byte object into an empty slot (U's lu_file_bytes) *)
  Theorem lu_file_bytesA : forall m d ps LA LBL HA i kind o bs pv n,
      LX m d ps LA LBL HA -> (i < 16)%nat -> nth i (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty ->
      (kind = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_RAW /\ o = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_raw bs) \/ (kind = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_ZBUF /\ o = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_zbuf bs) -> n = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength bs -> 0 < pv < 2^64 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes bs) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.in_lib_arenaA LA pv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength bs) ->
      (forall j, (j < 16)%nat -> j <> i -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p (nth j (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty) <> None -> nth j ps 0 <> pv) ->
      (forall a, pv <= a < pv + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength bs -> tfpA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d) LA HA a -> False) ->
      LX m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_h d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.set_nth i (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) {| OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_kind := kind; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p := Some o; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_n := n |})) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.set_nth i ps pv) LA LBL HA.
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
      + rewrite nth_set_nth_same in HLj by lia. cbn [h_p] in HLj. destruct HK as [[_ ->]|[_ ->]]; discriminate HLj.
      + rewrite nth_set_nth_other in HLj by exact NE; rewrite nth_set_nth_other in Hs by exact NE. exact (AP j a Hj HLj Hs).
    - intros j a bs' Hj HBj Hs. destruct (Nat.eq_dec j i) as [->|NE].
      + rewrite nth_set_nth_same in HBj by lia. rewrite nth_set_nth_same in Hs by lia. cbn [h_p] in HBj.
        destruct HK as [[_ ->]|[_ ->]]; destruct HBj as [E|E]; inversion E; subst; exact (NT a Hs).
      + rewrite nth_set_nth_other in HBj by exact NE; rewrite nth_set_nth_other in Hs by exact NE. exact (BT j a bs' Hj HBj Hs).
  Qed.

  (* ------------------------------------------------------------------- *)
  (** *** the update laws (U's lu_replace / lu_same / lu_kill)            *)
  (* ------------------------------------------------------------------- *)
  Lemma slot_repA_map : forall m L L' HA LA pv e, SR m L HA LA pv e ->
    (forall b, In b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.obj_blksA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p e)) -> L' b = L b) -> SR m L' HA LA pv e.
  Proof.
    intros m L L' HA LA pv e (K & HP & R) HL. split; [exact K|]. split; [exact HP|].
    destruct (h_p e) as [[bs|bs|z ds|z st]|]; try exact R.
    - destruct R as [IA SRd]. split; [exact IA|]. eapply SDM; [exact SRd|]. intros b Hb. apply HL. exact Hb.
    - destruct R as [IA SRi]. split; [exact IA|]. eapply SIM; [exact SRi|]. intros b Hb. apply HL. exact Hb.
  Qed.
  Lemma slot_repA_frame : forall m m' L HA LA pv e, SR m L HA LA pv e -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.keepsA m m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.slot_fpA L pv e) ->
    SR m' L HA LA pv e.
  Proof.
    intros m m' L HA LA pv e (K & HP & R) AG. split; [exact K|]. split; [exact HP|]. unfold slot_fpA in AG.
    destruct (h_p e) as [[bs|bs|z ds|z st]|]; try exact I.
    - destruct R as (N1 & BY & IA). split; [exact N1|]. split; [| exact IA]. eapply bytes_keepA; [exact BY|].
      intros a Ha0 Ha. apply (AG a Ha0). rewrite length_to_bytesA in Ha. exact Ha.
    - destruct R as (N1 & BY & IA). split; [exact N1|]. split; [| exact IA]. eapply bytes_keepA; [exact BY|].
      intros a Ha0 Ha. apply (AG a Ha0). rewrite length_to_bytesA in Ha. exact Ha.
    - destruct R as [IA SRd]. split; [exact IA|]. eapply SDF; [exact SRd| exact AG].
    - destruct R as [IA SRi]. split; [exact IA|]. eapply SIF; [exact SRi| exact AG].
  Qed.

  Theorem lu_replaceA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.LU_REPLACE_A srep_defA srep_infA trepA tfpA.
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
    - assert (K : forall X cs, rw_cells psegs m X cs -> (forall a, X <= a < X + Z.of_nat (cells_size cs) -> statics_rngA a) ->
                    rw_cells psegs m' X cs).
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

  Theorem lu_sameA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.LU_SAME_A srep_defA srep_infA trepA tfpA.
  Proof.
    intros RL m m' d ps LA LBL HA i e' pv' LX Hi Hperm AG SR' APn NW ZOK BTn.
    pose proof (lu_replaceA RL m m' d ps LA LBL HA i e' pv' [] [] LX Hi I ltac:(intros b x Hb; destruct Hb) Hperm AG SR'
                  APn NW ZOK BTn) as R.
    cbn [map app] in R. replace (sd_blocks (sd_h d (set_nth i (d_h d) e')) (d_blocks d)) with (sd_h d (set_nth i (d_h d) e')) in R
      by (destruct d; reflexivity).
    exact R.
  Qed.

  Theorem lu_killA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.LU_KILL_A srep_defA srep_infA trepA tfpA.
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
      + rewrite nth_set_nth_same in HLj by lia. discriminate HLj.
      + rewrite nth_set_nth_other in HLj by exact NE; rewrite nth_set_nth_other in Hs by exact NE. exact (AP j a Hj HLj Hs).
    - intros j a bs Hj HBj Hs. destruct (Nat.eq_dec j i) as [->|NE].
      + rewrite nth_set_nth_same in HBj by lia. destruct HBj as [E|E]; discriminate E.
      + rewrite nth_set_nth_other in HBj by exact NE; rewrite nth_set_nth_other in Hs by exact NE. exact (BT j a bs Hj HBj Hs).
  Qed.

  (** the record *)
  Theorem lib_lawsA_ok : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lib_lawsA LR OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.hpA.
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

  (* ------------------------------------------------------------------- *)
  (** *** at a fixed header map (U's route X, Section AtH)                *)
  (* ------------------------------------------------------------------- *)
  Section AtH.
    Variable HA : Z -> option Z.
    #[local] Notation LH := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepAH srep_defA srep_infA trepA tfpA HA).
    Theorem lib_lawsAH_ok : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lib_lawsA LH OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.hpA.
    Proof.
      constructor.
      - intros m m' d ps LA LBL H AG _.
        eapply (lrx_frame_genA (fun a => A_DSLC_LO <= a < A_DSLC_HI)); [exact statics_rngA_dslc| exact ihdr_rangeA_dslc| exact H|].
        exact AG.
      - intros m m' d ps LA LBL H AG _.
        eapply (lrx_frame_genA (fun a => (AddrAU.d_fa_ready <= a < AddrAU.d_sc_win + 32)
                                         \/ (AddrAU.d_dsl_alloc_armed <= a < AddrAU.d_dsl_alloc_armed + 32)));
          [exact statics_rngA_fine| exact ihdr_rangeA_fine| exact H|].
        intros a Ha0 R. apply (AG a Ha0).
        destruct R as [R|[R|[[R|R]|R]]]; [left| right; left| right; right; left| right; right; right; left
                                          | right; right; right; right]; exact R.
      - intros m d d' ps LA LBL H Eh Et Eb _. eapply lrx_vmA; eassumption.
      - intros m d ps LA LBL b p A n Ea Eh Et Eb H. eapply lrx_vmA; [apply lrx_arenaA; exact H| auto| auto| auto].
      - intros m d ps LA LBL i H NL. rewrite nthN_nth in NL.
        pose proof (lrx_clearA m d ps LA LBL HA (N.to_nat i) H NL) as R. rewrite N2Nat.id in R. rewrite set_nthN_set_nth.
        exact R.
      - intros. eapply lrx_beginA; eassumption.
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

    (** THE FILE LAW at a fixed header map: the         's tables at the older arena list bound the tables' footprint at
        the present one (TREP_ARENA_A), and there it is ihdr or the older library arena, which the fresh payload misses *)
    Theorem lrH_fileA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lr_file_stmtA LH.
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

(** an arm's invariant opens at a header map and closes from it *)
Lemma MemInvAc_openA : forall {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} srep_defA srep_infA trepA tfpA AI glob_shzA F RNG d s m c,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.MemInvAc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepA srep_defA srep_infA trepA tfpA) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.hpA AI glob_shzA F RNG d s m c ->
  exists HA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.MemInvAc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepAH srep_defA srep_infA trepA tfpA HA) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.hpA AI glob_shzA F RNG d s m c.
Proof.
  intros rc srep_defA srep_infA trepA tfpA AI glob_shzA F RNG d s m c (LA & LBL & errv & H).
  repeat lazymatch type of H with _ /\ _ => let X := fresh "C" in destruct H as [X H] end.
  lazymatch goal with X : librepA _ _ _ _ _ _ _ _ _ |- _ => destruct X as [HA HX] end.
  exists HA, LA, LBL, errv. repeat (split; [assumption|]). assumption.
Qed.
Lemma MemInvAc_closeA : forall {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} srep_defA srep_infA trepA tfpA HA AI glob_shzA F RNG d s m c,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.MemInvAc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepAH srep_defA srep_infA trepA tfpA HA) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.hpA AI glob_shzA F RNG d s m c ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.MemInvAc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepA srep_defA srep_infA trepA tfpA) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.hpA AI glob_shzA F RNG d s m c.
Proof.
  intros rc srep_defA srep_infA trepA tfpA HA AI glob_shzA F RNG d s m c (LA & LBL & errv & H). exists LA, LBL, errv.
  repeat lazymatch type of H with _ /\ _ => let X := fresh "C" in destruct H as [X H] end.
  repeat (split; [first [assumption| exists HA; assumption]|]). assumption.
Qed.

(** [LIB_LAWS_A] *)
Theorem LIB_LAWS_A_ok : forall srep_defA srep_infA trepA tfpA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.LIB_LAWS_A srep_defA srep_infA trepA tfpA.
Proof.
  intros srep_defA srep_infA trepA tfpA (SDF & SIF & SDM & SIM & TRF & TFP & TRA & TRC & TRB & TRT).
  eapply lib_lawsA_ok; eassumption.
Qed.
(** [LIB_LAWS_AH] and [LR_FILE_AH] *)
Theorem LIB_LAWS_AH_ok : forall srep_defA srep_infA trepA tfpA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.LIB_LAWS_AH srep_defA srep_infA trepA tfpA.
Proof.
  intros srep_defA srep_infA trepA tfpA (SDF & SIF & SDM & SIM & TRF & TFP & TRA & TRC & TRB & TRT) HA.
  eapply lib_lawsAH_ok; eassumption.
Qed.
Theorem LR_FILE_AH_ok : forall srep_defA srep_infA trepA tfpA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.LR_FILE_AH srep_defA srep_infA trepA tfpA.
Proof.
  intros srep_defA srep_infA trepA tfpA (SDF & SIF & SDM & SIM & TRF & TFP & TRA & TRC & TRB & TRT) HA.
  eapply lrH_fileA; eassumption.
Qed.

(** the update laws *)
Theorem LU_REPLACE_A_ok : forall srep_defA srep_infA trepA tfpA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.LU_REPLACE_A srep_defA srep_infA trepA tfpA.
Proof.
  intros srep_defA srep_infA trepA tfpA RL. pose proof RL as (SDF & SIF & SDM & SIM & TRF & TFP & TRA & TRC & TRB & TRT).
  revert RL. eapply lu_replaceA; eassumption.
Qed.
Theorem LU_SAME_A_ok : forall srep_defA srep_infA trepA tfpA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.LU_SAME_A srep_defA srep_infA trepA tfpA.
Proof.
  intros srep_defA srep_infA trepA tfpA RL. pose proof RL as (SDF & SIF & SDM & SIM & TRF & TFP & TRA & TRC & TRB & TRT).
  revert RL. eapply lu_sameA; eassumption.
Qed.
Theorem LU_KILL_A_ok : forall srep_defA srep_infA trepA tfpA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.LU_KILL_A srep_defA srep_infA trepA tfpA.
Proof.
  intros srep_defA srep_infA trepA tfpA RL. pose proof RL as (SDF & SIF & SDM & SIM & TRF & TFP & TRA & TRC & TRB & TRT).
  revert RL. eapply lu_killA; eassumption.
Qed.

(** [ARM_OF_H_A]: open the map at entry, close the post with it (U's arm_stmtUx_of_H).
    r2 (         ): LibRepA's ARM_OF_H_A is over ArmStmtA.arm_stmtAxB (                   re-design: the 11-15 arm_stmtAx
    premises + exit_kitA, sm_free, trrec_okA, BudDef.bud_pre; the post + BudDef.bud_post; arm_postA's r2 register file of
    21 words), so the 11-15 proof's intro pattern and post destructuring follow the r2 forms; the steps are the 11-15 ones
    (open MemInvAc at a map with MemInvAc_openA, run the arm at that map, close the post with MemInvAc_closeA) *)
Theorem ARM_OF_H_A_ok : forall {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} srep_defA srep_infA trepA tfpA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.ARM_OF_H_A srep_defA srep_infA trepA tfpA.
Proof.
  intros rc srep_defA srep_infA trepA tfpA RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA k AH.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.arm_stmtAxB in *. intros until m.
  intros AOK S1 TOP FP [c MI] PS PSC DI AR RV NOK NLE NSK NB Egp Etp Es6 Es4 FC EK SM2 TRR BP.
  destruct (MemInvAc_openA _ _ _ _ _ _ _ _ _ _ _ _ MI) as [HA MIh].
  eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono;
    [eapply (AH HA); try eassumption; exists c; exact MIh|].
  intros [rcv d'] s' RNG' ms' (LE & P & BPOST). split; [exact LE|]. split; [|exact BPOST].
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.arm_postA in P |- *.
  destruct P as (ra' & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & s2' & s3' & s4' & s6' & s9' & t3' & t4' & t5' & t6'
                 & FR' & fc' & m' & E & F0 & [c' MI'] & REST).
  exists ra', t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', s2', s3', s4', s6', s9', t3', t4', t5', t6', FR', fc', m'.
  split; [exact E|]. split; [exact F0|].
  split; [exists c'; exact (MemInvAc_closeA _ _ _ _ _ _ _ _ _ _ _ _ _ MI')| exact REST].
Qed.
