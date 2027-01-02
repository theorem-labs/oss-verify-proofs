(*      (           ),         A_close's pure list lemmas lb_remove_subC / lrem_lb_remove and their 5 helpers, copied
   unchanged from D17b/DU/Sp/A_close.v, so that ZdEndWalk1U (KILL_DEF chain) no longer needs the 11-15 U-frame kits
   (A_close stays unbuilt: r2's DU image uses the P frame). *)

From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import list.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState KEv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require PSpFrame.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma bptr_eqb_trueC : forall p q : bptr, bptr_eqb p q = true -> p = q.
Proof.
  intros [c1 z1] [c2 z2] E. unfold bptr_eqb in E. cbn in E. apply andb_prop in E. destruct E as [E1 E2].
  apply KEv.aptr_eqb_eq in E1. apply Z.eqb_eq in E2. subst. reflexivity.
Qed.

Lemma bptr_eqb_reflC : forall p, bptr_eqb p p = true.
Proof. intros [[r o] z]. unfold bptr_eqb, Spec.Malloc.aptr_eqb. cbn. rewrite N.eqb_refl, !Z.eqb_refl. reflexivity. Qed.

Lemma lb_remove_hitC : forall b LB, lb_remove (blk_id b) (b :: LB) = lb_remove (blk_id b) LB.
Proof.
  intros b LB. unfold lb_remove. rewrite filter_cons. destruct (decide _) as [Y|N]; [| reflexivity].
  exfalso. rewrite bptr_eqb_reflC in Y. exact Y.
Qed.

Lemma lb_remove_missC : forall b p LB, blk_id b <> p -> lb_remove p (b :: LB) = b :: lb_remove p LB.
Proof.
  intros b p LB NE. unfold lb_remove. rewrite filter_cons. destruct (decide _) as [Y|N]; [reflexivity|].
  exfalso. apply N. destruct (bptr_eqb (blk_id b) p) eqn:E; [apply bptr_eqb_trueC in E; contradiction| exact I].
Qed.

Lemma lb_remove_notinC : forall p LB, ~ In p (map blk_id LB) -> lb_remove p LB = LB.
Proof.
  intros p LB. induction LB as [|b LB IH]; intros H; [reflexivity|].
  cbn [map In] in H. rewrite lb_remove_missC by (intros E; apply H; left; exact E). f_equal. apply IH. intros H'. apply H. right. exact H'.
Qed.

Lemma lb_remove_inC : forall p b LBL, In b LBL -> blk_id b <> p -> In b (lb_remove p LBL).
Proof.
  intros p b LBL. induction LBL as [|b0 LBL IH]; intros Hb E; [destruct Hb|].
  destruct (bptr_eqb (blk_id b0) p) eqn:E0.
  - apply bptr_eqb_trueC in E0. subst p. rewrite lb_remove_hitC. destruct Hb as [<-|Hb]; [exfalso; apply E; reflexivity| apply IH; assumption].
  - rewrite lb_remove_missC by (intros E'; rewrite E', bptr_eqb_reflC in E0; discriminate). destruct Hb as [<-|Hb]; [left; reflexivity| right; apply IH; assumption].
Qed.

Lemma lb_remove_subC : forall p b LBL, In b (lb_remove p LBL) -> In b LBL.
Proof.
  intros p b LBL. induction LBL as [|b0 LBL IH]; intros Hb; [exact Hb|].
  destruct (bptr_eqb (blk_id b0) p) eqn:E0.
  - apply bptr_eqb_trueC in E0. subst p. rewrite lb_remove_hitC in Hb. right. apply IH. exact Hb.
  - rewrite lb_remove_missC in Hb by (intros E'; rewrite E', bptr_eqb_reflC in E0; discriminate). destruct Hb as [<-|Hb]; [left; reflexivity| right; apply IH; exact Hb].
Qed.

Lemma lrem_lb_remove : forall b (bl : list (N * (bptr * Z))) LBL blk,
  lbl_rel bl LBL -> bmap bl LBL b = Some blk -> List.NoDup (map blk_id LBL) -> lrem b bl LBL = lb_remove (blk_id blk) LBL.
Proof.
  induction bl as [|[i [p n]] bl IH]; intros [|blk0 LBL] blk Hr Hm ND; cbn [lbl_rel bmap lrem] in Hr, Hm |- *; try contradiction; try discriminate Hm.
  cbn [map] in ND. inversion ND as [|x l NI ND']; subst.
  destruct (N.eqb_spec i b) as [->|NE].
  - injection Hm as <-. rewrite lb_remove_hitC. symmetry. apply lb_remove_notinC. exact NI.
  - rewrite lb_remove_missC; [f_equal; apply IH; [tauto| exact Hm| exact ND']|].
    intros E. apply NI. rewrite E. apply in_map. eapply bmap_In. exact Hm.
Qed.
