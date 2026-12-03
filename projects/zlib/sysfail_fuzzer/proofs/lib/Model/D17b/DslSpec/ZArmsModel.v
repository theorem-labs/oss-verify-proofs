(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState Deflate InflateState Inflate.
Import -(notations) ZIface DeflateState Deflate InflateState Inflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KEv ModelInv LB_Tables LB_Inv LB_StmtA LB_Raw LB_Logic LB_Alloc RSim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslLogic. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimDFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import SpinePure. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import LiveD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ArmKitP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import MutateFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import MutateFactsL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import RSimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DslSpec Require Import EquivD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZArmsFactsP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZArmsFactsL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DslSpec Require Import ZArmsFactsR. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZKillFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DslSpec Require Import ZArmsFacts12. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DslSpec Require Import ZLogCompress. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DslSpec Require Import ZLogUncompress. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DslSpec Require Import ZTopDsl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DslSpec Require ZSerPub.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU Require DUImg.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import TopLevel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Export ZArmsGen.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).

 
Definition ZSTEP : N -> MDP Z := z_stepD_allP.
Definition ZKD : zstrm -> deflate_state -> MDP unit := zkillD_defP.
Definition ZKI : zstrm -> inflate_state -> MDP unit := zkillD_infP.
 
Definition ZSD (t : zt) (n : Z) (z : zstrm) (ds : deflate_state) : list Z := ZSerPub.ser_def_pub n z ds (hd_lookup (zt_heads t) (ds_gzhead ds)).
Definition ZSI (t : zt) (n : Z) (z : zstrm) (st : inflate_state) : list Z := ZSerPub.ser_inf_pub n z st.
 
Definition ZDUMMY : N -> MDP Z := fun _ => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret 0.

Section Model.
  

  Variable OI : zobj -> Prop.
  Hypothesis OI_def : forall z ds, OI (ZO_def z ds) -> deflateStateCheck ds = false.
  Hypothesis OI_inf : forall z st, OI (ZO_inf z st) -> inflateStateCheck st = false.
   
  Hypothesis OI_OKH : forall o, OI o -> OIdef.OI_D o.
  Definition libinv : DS -> Prop := libinvD OI.
   
  Lemma LIBINV_OKH : forall d, libinv d -> OKH (d_h d).
  Proof.
    intros d (_ & O & _). unfold OKH. eapply Forall_impl; [| exact O]. intros e He.
    destruct (h_p e) as [o|] eqn:Ep; [| exact I].
    destruct (lib_payload (Some o)) eqn:El; [exact (OI_OKH o (He o Ep El))|].
    destruct o; cbn in El |- *; try discriminate El; exact I.
  Qed.
  Lemma LI_vm : forall d d', libinv d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d -> libinv d'.
  Proof. exact (LI_vm_ok OI). Qed.
  Lemma LI_clear : forall d i, libinv d -> lib_payload (h_p (nthN i (d_h d) h_empty)) = false -> libinv (hclr i d).
  Proof. exact (LI_clear_ok OI). Qed.
  Lemma LI_put : forall d i e, libinv d -> nthN i (d_h d) h_empty = h_empty -> lib_payload (h_p e) = false -> h_kind e <> 0 ->
      libinv (sd_h d (set_nthN i (d_h d) e)).
  Proof. exact (LI_put_ok OI). Qed.
  Lemma LI_empty : forall d, libinv d -> Forall (fun e => lib_payload (h_p e) = false) (d_h d) -> d_blocks d = [].
  Proof. exact (LI_empty_ok OI). Qed.
  Lemma LI_init : forall d, Forall (fun e => lib_payload (h_p e) = false) (d_h d) -> d_blocks d = [] -> libinv d.
  Proof. exact (LI_init_ok OI). Qed.
  Lemma LI_facts : forall d, dinv d -> libinv d -> lib_facts (d_blocks d).
  Proof. exact (LI_facts_ok OI). Qed.
  Lemma LIBK_def : forall (d : DS) i z ds, dinv d -> libinv d -> h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
    libinv (kill_effect_def ds (hclr i d)).
  Proof. exact (LIBK_def_ok OI OI_def). Qed.
  Lemma LIBK_inf : forall (d : DS) i z st, dinv d -> libinv d -> h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
    libinv (kill_effect_inf st (hclr i d)).
  Proof. exact (LIBK_inf_ok OI OI_inf). Qed.
  Lemma AK_specP_def : forall z ds (d : DS) (X : list bptr) i, dinv d -> libinv d ->
      h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
      mspecP (GI (dheld d ++ X)) (ZKD z ds (hclr i d))
             (fun r s mo => GI (dheld (snd r) ++ X) s mo /\ dinv (snd r) /\ libinv (snd r) /\ kill_frame (hclr i d) (snd r)).
  Proof. exact (AK_specP_def_ok libinv LIBK_def). Qed.
  Lemma AK_live_def : forall z ds (d : DS) (X : list (bptr * Z)) i, dinv d -> libinv d -> callerX X ->
      h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
      mspecL LBUDGET (QD X d) (ZKD z ds (hclr i d))
             (fun r s mo => QD X (snd r) s mo /\ dinv (snd r) /\ libinv (snd r) /\ kill_frame (hclr i d) (snd r)).
  Proof. exact (AK_live_def_ok libinv LIBK_def). Qed.
  Lemma AK_specP_inf : forall z st (d : DS) (X : list bptr) i, dinv d -> libinv d ->
      h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
      mspecP (GI (dheld d ++ X)) (ZKI z st (hclr i d))
             (fun r s mo => GI (dheld (snd r) ++ X) s mo /\ dinv (snd r) /\ libinv (snd r) /\ kill_frame (hclr i d) (snd r)).
  Proof. exact (AK_specP_inf_ok libinv LIBK_inf). Qed.
  Lemma AK_live_inf : forall z st (d : DS) (X : list (bptr * Z)) i, dinv d -> libinv d -> callerX X ->
      h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
      mspecL LBUDGET (QD X d) (ZKI z st (hclr i d))
             (fun r s mo => QD X (snd r) s mo /\ dinv (snd r) /\ libinv (snd r) /\ kill_frame (hclr i d) (snd r)).
  Proof. exact (AK_live_inf_ok libinv LIBK_inf). Qed.

   
  Lemma arm_frame_refl : forall d, d_pc d <= d_fe d -> arm_frame d d.
  Proof. intros d Hpc. apply (mf_arm_frame 0); [apply mf_refl; lia| cbv; discriminate]. Qed.

  Lemma AM0 : arm_model ZDUMMY ZKD ZKI libinv.
  Proof.
    constructor; try exact LI_vm; try exact LI_clear; try exact LI_put; try exact LI_empty; try exact LI_init; try exact LI_facts;
      try exact AK_specP_def; try exact AK_live_def; try exact AK_specP_inf; try exact AK_live_inf.
    - intros k d X _ _ Hd Hl (Hpc & _ & _). unfold ZDUMMY, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret, retD. apply mspecP_ret. intros s mo HG. cbn beta iota.
      split; [exact HG|]. split; [exact Hd|]. split; [exact Hl|]. split; [apply arm_frame_refl; exact Hpc| lia].
    - intros k d X _ _ Hd Hl (Hpc & _ & _) HX. unfold ZDUMMY, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret, retD. apply mspecL_ret. intros s mo HQ. cbn beta iota.
      split; [exact HQ|]. split; [exact Hd|]. split; [exact Hl|]. split; [apply arm_frame_refl; exact Hpc| lia].
  Qed.

   
  Definition armP (k : N) : Prop := forall (d : DS) (X : list bptr), dinv d -> libinv d -> arm_room d ->
    mspecP (GI (dheld d ++ X)) (ZSTEP k d)
           (fun r s mo => let '(rc, d') := r in GI (dheld d' ++ X) s mo /\ dinv d' /\ libinv d' /\ arm_frame d d' /\ 0 <= rc <= 2).
  Definition armL (k : N) : Prop := forall (d : DS) (X : list (bptr * Z)), dinv d -> libinv d -> arm_room d -> callerX X ->
    mspecL LBUDGET (QD X d) (ZSTEP k d)
           (fun r s mo => let '(rc, d') := r in QD X d' s mo /\ dinv d' /\ libinv d' /\ arm_frame d d' /\ 0 <= rc <= 2).
  

  Definition arm_done (k : N) : bool := ((k =? 1) || (k =? 2) || (k =? 26))%N%bool.
  #[local] Definition LOGC2 : LOGC2_stmt := ZLogCompress.LOGC2.    
  #[local] Definition LOGU2 : LOGU2_stmt := ZLogUncompress.LOGU2.    
  Hypothesis ARMS_P : forall k, (k < 28)%N -> k <> 27%N -> arm_done k = false -> armP k.
  Hypothesis ARMS_L : forall k, (k < 28)%N -> k <> 27%N -> arm_done k = false -> armL k.

  Lemma armP_26 : armP 26.
  Proof.
    intros d X Hd Hl Hr. unfold ZSTEP, z_stepD_allP. cbn [z_stepD_all]. rewrite op_checksum_hand.
    exact (checksum_specP ZDUMMY ZKD ZKI libinv AM0 d X Hd Hl Hr).
  Qed.
  Lemma armL_26 : armL 26.
  Proof.
    intros d X Hd Hl Hr HX. unfold ZSTEP, z_stepD_allP. cbn [z_stepD_all]. rewrite op_checksum_hand.
    exact (checksum_specL ZDUMMY ZKD ZKI libinv AM0 d X Hd Hl Hr HX).
  Qed.
  Lemma armP_1 : armP 1.
  Proof.
    intros d X Hd Hl Hr. unfold ZSTEP, z_stepD_allP. cbn [z_stepD_all]. rewrite op_compress_hand.
    exact (compress_specP ZDUMMY libinv AM0 LOGC2 d X Hd Hl Hr).
  Qed.
  Lemma armL_1 : armL 1.
  Proof.
    intros d X Hd Hl Hr HX. unfold ZSTEP, z_stepD_allP. cbn [z_stepD_all]. rewrite op_compress_hand.
    exact (compress_specL ZDUMMY libinv AM0 LOGC2 d X Hd Hl Hr HX).
  Qed.
  Lemma armP_2 : armP 2.
  Proof.
    intros d X Hd Hl Hr. unfold ZSTEP, z_stepD_allP. cbn [z_stepD_all]. rewrite op_uncompress_hand.
    exact (uncompress_specP ZDUMMY libinv AM0 LOGU2 d X Hd Hl Hr).
  Qed.
  Lemma armL_2 : armL 2.
  Proof.
    intros d X Hd Hl Hr HX. unfold ZSTEP, z_stepD_allP. cbn [z_stepD_all]. rewrite op_uncompress_hand.
    exact (uncompress_specL ZDUMMY libinv AM0 LOGU2 d X Hd Hl Hr HX).
  Qed.

   
  Theorem AM : arm_model ZSTEP ZKD ZKI libinv.
  Proof.
    constructor; try exact LI_vm; try exact LI_clear; try exact LI_put; try exact LI_empty; try exact LI_init; try exact LI_facts;
      try exact AK_specP_def; try exact AK_live_def; try exact AK_specP_inf; try exact AK_live_inf.
    - intros k d X Hk Hne.
      destruct (N.eq_dec k 1) as [->|N1]; [exact (armP_1 d X)|]. destruct (N.eq_dec k 2) as [->|N2]; [exact (armP_2 d X)|].
      destruct (N.eq_dec k 26) as [->|N26]; [exact (armP_26 d X)|].
      apply (ARMS_P k Hk Hne). unfold arm_done. rewrite !(proj2 (N.eqb_neq _ _)) by assumption. reflexivity.
    - intros k d X Hk Hne.
      destruct (N.eq_dec k 1) as [->|N1]; [exact (armL_1 d X)|]. destruct (N.eq_dec k 2) as [->|N2]; [exact (armL_2 d X)|].
      destruct (N.eq_dec k 26) as [->|N26]; [exact (armL_26 d X)|].
      apply (ARMS_L k Hk Hne). unfold arm_done. rewrite !(proj2 (N.eqb_neq _ _)) by assumption. reflexivity.
  Qed.

   
  Definition armR (k : N) : Prop := RSDPo (ZSTEP k) (ZSTEP k).    
  Hypothesis ARMS_R : forall k, (k < 28)%N -> k <> 27%N -> arm_done k = false -> armR k.
   
  Lemma KILL_R_def : forall z ds, RSDP (ZKD z ds) (ZKD z ds).  Proof. exact zkillD_def_RP. Qed.
  Lemma KILL_R_inf : forall z st, RSDP (ZKI z st) (ZKI z st).  Proof. exact zkillD_inf_RP. Qed.

  Lemma armR_26 : armR 26.
  Proof. unfold armR, ZSTEP, z_stepD_allP. cbn [z_stepD_all]. rewrite op_checksum_hand. apply RSDPo_of. exact checksum_RP. Qed.
  Lemma armR_1 : armR 1.
  Proof. unfold armR, ZSTEP, z_stepD_allP. cbn [z_stepD_all]. rewrite op_compress_hand. apply RSDPo_of. exact (compress_RP LOGC2). Qed.
  Lemma armR_2 : armR 2.
  Proof. unfold armR, ZSTEP, z_stepD_allP. cbn [z_stepD_all]. rewrite op_uncompress_hand. apply RSDPo_of. exact (uncompress_RP LOGU2). Qed.

  Theorem AR : arm_rsim ZSTEP ZKD ZKI.
  Proof.
    constructor; [| exact KILL_R_def| exact KILL_R_inf].
    intros k Hk Hne.
    destruct (N.eq_dec k 1) as [->|N1]; [exact armR_1|]. destruct (N.eq_dec k 2) as [->|N2]; [exact armR_2|].
    destruct (N.eq_dec k 26) as [->|N26]; [exact armR_26|].
    apply (ARMS_R k Hk Hne). unfold arm_done. rewrite !(proj2 (N.eqb_neq _ _)) by assumption. reflexivity.
  Qed.

   
  Theorem zc_dsl_ubsan_model :
    plainD_impl_stmt ZSTEP ZKD ZKI ZSD ZSI -> ubsanD_impl_stmt ZSTEP ZKD ZKI ZSD ZSI ->
    strong_universal_error_free_T_scfg_budgets alloc_forced_cfg ShippedBudgets.lim_source ShippedBudgets.lim_target
      (mkImage DPImg.psegs DPImg.p_init_pc DPImg.p_phdrs) (mkImage DUImg.usegs DUImg.u_init_pc DUImg.u_phdrs).
  Proof. intros PI UI. exact (zc_dsl_ubsan_M ZSTEP ZKD ZKI ZSD ZSI libinv AM AR LIBINV_OKH PI UI). Qed.
End Model.
