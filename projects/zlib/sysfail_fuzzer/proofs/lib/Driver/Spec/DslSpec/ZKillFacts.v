(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState Deflate InflateState Inflate.
Import -(notations) ZIface DeflateState Deflate InflateState Inflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KEv KEvP ModelInv LB_Tables LB_Inv LB_StmtA LB_Raw LB_Logic LB_Alloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts DslLogic VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimDFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpinePure. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LiveD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD ZLogFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export ZArmsD.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).

 
Definition dend_log (ds : deflate_state) : list zev := if deflateStateCheck ds then [] else dend_frees ds.
Definition iend_log (st : inflate_state) : list zev := if inflateStateCheck st then [] else iend_frees st.
Definition kill_effect_def (ds : deflate_state) (d : DS) : DS := zapply (rev (dend_log ds)) [] (d_alloc_n d) d.
Definition kill_effect_inf (st : inflate_state) (d : DS) : DS := zapply (rev (iend_log st)) [] (d_alloc_n d) d.

Lemma rapply_frees_incl : forall l ps bs, frees_onlyZ l -> incl (rapply l ps bs) bs.
Proof.
  induction l as [|e l IH]; intros ps bs Hl; cbn; [apply incl_refl|].
  apply Forall_cons_iff in Hl as [He Hl]. destruct e as [b r| t| b]; [destruct He| apply IH; exact Hl|].
  destruct (blk_lookup b bs) eqn:HL; [| apply IH; exact Hl].
  eapply incl_tran; [apply IH; exact Hl|]. clear -HL. revert HL. induction bs as [|[b' pq] bs IH]; cbn; intros HL; [discriminate|].
  destruct (b' =? b)%N; [apply incl_tl, incl_refl|]. intros x [<-|Hx]; [left; reflexivity| right; apply IH; [exact HL| exact Hx]].
Qed.

 
Lemma In_blk_remove (x b : N) (bs : list (N * (bptr * Z))) : In x (map fst (blk_remove b bs)) -> In x (map fst bs).
Proof.
  induction bs as [|[b' pq] bs IH]; cbn; intros Hin; [exact Hin|].
  destruct (b' =? b)%N; [right; exact Hin| destruct Hin as [Hin|Hin]; [left; exact Hin| right; apply IH; exact Hin]].
Qed.
Lemma ids_ok_remove b (bs : list (N * (bptr * Z))) n : ids_ok bs n -> ids_ok (blk_remove b bs) n.
Proof.
  induction bs as [|[b' pq] bs IH]; cbn; intros [F D]; [split; constructor|].
  apply Forall_cons_iff in F as [F1 F2]. inversion D as [|x l D1 D2]; subst.
  destruct (b' =? b)%N; [split; [exact F2| exact D2]|].
  destruct (IH (conj F2 D2)) as [F' D']. split; [constructor; [exact F1| exact F']|].
  cbn [map fst]. constructor; [| exact D']. intros Hin. apply D1. exact (In_blk_remove _ b _ Hin).
Qed.
Lemma ids_ok_rapply_frees : forall l ps (bs : list (N * (bptr * Z))) n, frees_onlyZ l -> ids_ok bs n -> ids_ok (rapply l ps bs) n.
Proof.
  induction l as [|e l IH]; intros ps bs n Hl Hb; cbn; [exact Hb|].
  apply Forall_cons_iff in Hl as [He Hl]. destruct e as [b r| tk| b]; [destruct He| apply IH; assumption|].
  apply IH; [exact Hl|]. destruct (blk_lookup b bs); [apply ids_ok_remove; exact Hb| exact Hb].
Qed.
Lemma dinv_zapply : forall l ps (d : DS), frees_onlyZ l -> dinv d -> dinv (zapply l ps (d_alloc_n d) d).
Proof.
  intros l ps d Hl [W L A H00 HBY HID]. unfold zapply. destruct W; constructor; [constructor| | | | |]; cbn in *; try assumption.
  apply ids_ok_rapply_frees; [exact Hl| exact HID].
Qed.
Lemma kill_frame_zapply : forall l (d : DS), frees_onlyZ l -> kill_frame d (zapply l [] (d_alloc_n d) d).
Proof.
  intros l d Hl. split; [unfold zapply; destruct d; reflexivity|]. unfold zapply. cbn. destruct d; cbn. apply rapply_frees_incl. exact Hl.
Qed.
Lemma dheld_hclr : forall i (d : DS), dheld (hclr i d) = dheld d.   Proof. intros i d. destruct d; reflexivity. Qed.
Lemma held_hclr : forall i (d : DS), held (hclr i d) = held d.     Proof. intros i d. destruct d; reflexivity. Qed.
Lemma alloc_n_hclr : forall i (d : DS), d_alloc_n (hclr i d) = d_alloc_n d.  Proof. intros i d. destruct d; reflexivity. Qed.

Lemma frees_onlyZ_app l1 l2 : frees_onlyZ l1 -> frees_onlyZ l2 -> frees_onlyZ (l1 ++ l2).
Proof. intros H1 H2. unfold frees_onlyZ. apply Forall_app. auto. Qed.
Lemma frees_onlyZ_rev l : frees_onlyZ l -> frees_onlyZ (rev l).
Proof. intros H. unfold frees_onlyZ. apply Forall_rev. exact H. Qed.
Lemma frees_only_Z l : frees_only l -> frees_onlyZ l.
Proof. intros H. eapply Forall_impl; [| exact H]. intros [| |]; cbn; tauto. Qed.
Lemma frees_only_P l : frees_only l -> Forall req_okP l.
Proof. intros H. eapply Forall_impl; [| exact H]. intros [| |]; cbn; tauto. Qed.
Lemma dend_log_frees ds : frees_only (dend_log ds).
Proof. unfold dend_log. destruct (deflateStateCheck ds); [constructor| apply dend_frees_only]. Qed.
Lemma iend_log_frees st : frees_only (iend_log st).
Proof. unfold iend_log. destruct (inflateStateCheck st); [constructor| apply iend_frees_only]. Qed.

 
Lemma deflateEnd_run : forall z ds (d : DS), exists r,
  (fun hk => deflateEnd_m hk ds (mkZCall [] 0 z)) (hooksD req_fa G0) (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) [])
  = Prog.MRet (r, mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) (dend_log ds ++ [])).
Proof.
  intros z ds d. destruct (deflateEnd_log req_fa G0 ds (mkZCall [] 0 z) (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) [])) as [r Hr].
  exists r. cbv beta. rewrite Hr. unfold dend_log. destruct (deflateStateCheck ds); reflexivity.
Qed.
Lemma inflateEnd_run : forall z st (d : DS), exists r,
  (fun hk => inflateEnd_m hk st (mkZCall [] 0 z)) (hooksD req_fa G0) (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) [])
  = Prog.MRet (r, mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) (iend_log st ++ [])).
Proof.
  intros z st d. destruct (inflateEnd_log req_fa G0 st (mkZCall [] 0 z) (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) [])) as [r Hr].
  exists r. cbv beta. rewrite Hr. unfold iend_log. destruct (inflateStateCheck st); reflexivity.
Qed.

Lemma rapply_frees_nil : forall l ps bs, frees_onlyZ l -> rapply l ps bs = rapply l [] bs.
Proof.
  induction l as [|e l IH]; intros ps bs Hl; cbn; [reflexivity|].
  apply Forall_cons_iff in Hl as [He Hl]. destruct e as [b r| t| b]; [destruct He| apply IH; exact Hl| apply IH; exact Hl].
Qed.

 
Lemma dspecP_at : forall {A} (m : MDP A) X (d0 : DS) (Q : A -> DS -> assn PState),
  dspecP (atG X d0) m (fun a d s mo => Q a d s mo) -> mspecP (GI (dheld d0 ++ X)) (m d0) (fun r => Q (fst r) (snd r)).
Proof. intros A m X d0 Q Hm. eapply mspecP_pre; [exact (Hm d0)| intros s mo HG; split; [reflexivity| exact HG]]. Qed.
Lemma dspecL_at : forall {A} (m : MDP A) X (d0 : DS) (Q : A -> DS -> assn PState),
  dspecL (atQ X d0) m (fun a d s mo => Q a d s mo) -> callerX X -> mspecL LBUDGET (QD X d0) (m d0) (fun r => Q (fst r) (snd r)).
Proof. intros A m X d0 Q Hm HX. eapply mspecL_pre; [exact (Hm d0)| intros s mo HQ; split; [reflexivity| split; [exact HQ| exact HX]]]. Qed.

Section Kills.
  Variable libinv : DS -> Prop.
   
  Hypothesis LIBK_def : forall (d : DS) i z ds, dinv d -> libinv d -> h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
    libinv (kill_effect_def ds (hclr i d)).
  Hypothesis LIBK_inf : forall (d : DS) i z st, dinv d -> libinv d -> h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
    libinv (kill_effect_inf st (hclr i d)).

  #[local] Abbreviation KPOST X i d := (fun (_ : unit) (d' : DS) (s : PState) (mo : Model) => GI (dheld d' ++ X) s mo /\ dinv d' /\ libinv d' /\ kill_frame (hclr i d) d').
  #[local] Abbreviation KPOSTL X i d := (fun (_ : unit) (d' : DS) (s : PState) (mo : Model) => QD X d' s mo /\ dinv d' /\ libinv d' /\ kill_frame (hclr i d) d').

  Lemma zapply_kill_def ds ps i (d : DS) :
    zapply (rev (dend_log ds ++ [])) ps (d_alloc_n (hclr i d)) (hclr i d) = kill_effect_def ds (hclr i d).
  Proof. unfold kill_effect_def, zapply. rewrite app_nil_r, (rapply_frees_nil _ ps); [reflexivity| apply frees_onlyZ_rev, frees_only_Z, dend_log_frees]. Qed.
  Lemma zapply_kill_inf st ps i (d : DS) :
    zapply (rev (iend_log st ++ [])) ps (d_alloc_n (hclr i d)) (hclr i d) = kill_effect_inf st (hclr i d).
  Proof. unfold kill_effect_inf, zapply. rewrite app_nil_r, (rapply_frees_nil _ ps); [reflexivity| apply frees_onlyZ_rev, frees_only_Z, iend_log_frees]. Qed.

  Theorem AK_specP_def_ok : forall z ds (d : DS) (X : list bptr) i, dinv d -> libinv d ->
      h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
      mspecP (GI (dheld d ++ X)) (zkillD_defP z ds (hclr i d))
             (fun r s mo => GI (dheld (snd r) ++ X) s mo /\ dinv (snd r) /\ libinv (snd r) /\ kill_frame (hclr i d) (snd r)).
  Proof.
    intros z ds d X i Hd Hl Hp. unfold zkillD_defP, zkillD_def. rewrite <- (dheld_hclr i d).
    destruct (deflateEnd_run z ds (hclr i d)) as [r Hr].
    apply (dspecP_at _ X (hclr i d) (KPOST X i d)). eapply dspecP_bind.
    { eapply zliftD_G; [exact Hr|]. cbn [zg_log]. rewrite app_nil_r. apply frees_only_P. apply dend_log_frees. }
    intros r'. cbv beta. cbn [zg_log zg_tick]. unfold ret. apply dspecP_ret. intros d1 s mo (-> & (ps & _ & ->) & HG). rewrite zapply_kill_def in HG |- *.
    split; [exact HG|]. split; [unfold kill_effect_def; apply dinv_zapply; [apply frees_onlyZ_rev, frees_only_Z, dend_log_frees| apply dinv_clear_slot; exact Hd]|].
    split; [eapply LIBK_def; eassumption|]. unfold kill_effect_def. apply kill_frame_zapply. apply frees_onlyZ_rev, frees_only_Z, dend_log_frees.
  Qed.

  Theorem AK_specP_inf_ok : forall z st (d : DS) (X : list bptr) i, dinv d -> libinv d ->
      h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
      mspecP (GI (dheld d ++ X)) (zkillD_infP z st (hclr i d))
             (fun r s mo => GI (dheld (snd r) ++ X) s mo /\ dinv (snd r) /\ libinv (snd r) /\ kill_frame (hclr i d) (snd r)).
  Proof.
    intros z st d X i Hd Hl Hp. unfold zkillD_infP, zkillD_inf. rewrite <- (dheld_hclr i d).
    destruct (inflateEnd_run z st (hclr i d)) as [r Hr].
    apply (dspecP_at _ X (hclr i d) (KPOST X i d)). eapply dspecP_bind.
    { eapply zliftD_G; [exact Hr|]. cbn [zg_log]. rewrite app_nil_r. apply frees_only_P. apply iend_log_frees. }
    intros r'. cbv beta. cbn [zg_log zg_tick]. unfold ret. apply dspecP_ret. intros d1 s mo (-> & (ps & _ & ->) & HG). rewrite zapply_kill_inf in HG |- *.
    split; [exact HG|]. split; [unfold kill_effect_inf; apply dinv_zapply; [apply frees_onlyZ_rev, frees_only_Z, iend_log_frees| apply dinv_clear_slot; exact Hd]|].
    split; [eapply LIBK_inf; eassumption|]. unfold kill_effect_inf. apply kill_frame_zapply. apply frees_onlyZ_rev, frees_only_Z, iend_log_frees.
  Qed.

  Theorem AK_live_def_ok : forall z ds (d : DS) (X : list (bptr * Z)) i, dinv d -> libinv d -> callerX X ->
      h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
      mspecL LBUDGET (QD X d) (zkillD_defP z ds (hclr i d))
             (fun r s mo => QD X (snd r) s mo /\ dinv (snd r) /\ libinv (snd r) /\ kill_frame (hclr i d) (snd r)).
  Proof.
    intros z ds d X i Hd Hl HX Hp. unfold zkillD_defP, zkillD_def.
    replace (QD X d) with (QD X (hclr i d)) by (unfold QD; rewrite held_hclr; reflexivity).
    destruct (deflateEnd_run z ds (hclr i d)) as [r Hr].
    apply (dspecL_at _ X (hclr i d) (KPOSTL X i d)); [| exact HX]. eapply dspecL_bind.
    { eapply zliftD_frees_L; [exact Hr|]. cbn [zg_log]. rewrite app_nil_r. apply frees_only_Z. apply dend_log_frees. }
    intros r'. cbv beta. cbn [zg_log zg_tick]. unfold ret. apply dspecL_ret. intros d1 s mo (-> & -> & [HQ _]). rewrite zapply_kill_def in HQ |- *.
    split; [exact HQ|]. split; [unfold kill_effect_def; apply dinv_zapply; [apply frees_onlyZ_rev, frees_only_Z, dend_log_frees| apply dinv_clear_slot; exact Hd]|].
    split; [eapply LIBK_def; eassumption|]. unfold kill_effect_def. apply kill_frame_zapply. apply frees_onlyZ_rev, frees_only_Z, dend_log_frees.
  Qed.

  Theorem AK_live_inf_ok : forall z st (d : DS) (X : list (bptr * Z)) i, dinv d -> libinv d -> callerX X ->
      h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
      mspecL LBUDGET (QD X d) (zkillD_infP z st (hclr i d))
             (fun r s mo => QD X (snd r) s mo /\ dinv (snd r) /\ libinv (snd r) /\ kill_frame (hclr i d) (snd r)).
  Proof.
    intros z st d X i Hd Hl HX Hp. unfold zkillD_infP, zkillD_inf.
    replace (QD X d) with (QD X (hclr i d)) by (unfold QD; rewrite held_hclr; reflexivity).
    destruct (inflateEnd_run z st (hclr i d)) as [r Hr].
    apply (dspecL_at _ X (hclr i d) (KPOSTL X i d)); [| exact HX]. eapply dspecL_bind.
    { eapply zliftD_frees_L; [exact Hr|]. cbn [zg_log]. rewrite app_nil_r. apply frees_only_Z. apply iend_log_frees. }
    intros r'. cbv beta. cbn [zg_log zg_tick]. unfold ret. apply dspecL_ret. intros d1 s mo (-> & -> & [HQ _]). rewrite zapply_kill_inf in HQ |- *.
    split; [exact HQ|]. split; [unfold kill_effect_inf; apply dinv_zapply; [apply frees_onlyZ_rev, frees_only_Z, iend_log_frees| apply dinv_clear_slot; exact Hd]|].
    split; [eapply LIBK_inf; eassumption|]. unfold kill_effect_inf. apply kill_frame_zapply. apply frees_onlyZ_rev, frees_only_Z, iend_log_frees.
  Qed.
End Kills.
