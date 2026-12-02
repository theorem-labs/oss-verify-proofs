(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface GzHeader DeflateState InflateState Deflate DeflateApi2 DeflateGz DeflInitLib DeflateHdrpDef.
Import -(notations) ZIface GzHeader DeflateState InflateState Deflate DeflateApi2 DeflateGz DeflInitLib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts ByteFacts DslMonad DslPrimD ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsGen. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import BudApi.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateInv Api14.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import BudKeepB. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import BudKeepC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiDefU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdRdiBlkDefU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd Require ZdRdiSymLoU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require BlkApi.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Export BlkKeepOps.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

 
Ltac kk_tail :=
  repeat lazymatch goal with
         | |- dT dblk (bindD _ _) _ => eapply (dT_bind _ _ _ (fun _ => dblk)); [solve [apply KR_dblk; kr_tac]| intros ?]
         | |- dT _ (if _ then _ else _) _ => apply dT_if
         | |- dT _ (match ?x with _ => _ end) _ => destruct x eqn:?
         | |- dT _ (DslPrimD.ret _) _ => apply dT_ret; auto
         | |- dT _ (retD _) _ => apply dT_ret; auto
         | |- dT _ (let _ := _ in _) _ => cbv zeta
         end.

Section BlkPush.
  Context {St ptr : Type}.
  #[local] Abbreviation DS := (dstate ptr zt zobj).
  #[local] Abbreviation MD := (DslMonad.MD St ptr zt zobj).
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  #[local] Abbreviation KILLD := (z_killS (zkillD_def dmalloc dfree) (zkillD_inf dmalloc dfree) (zkillD_gz dmalloc dfree)).
  #[local] Abbreviation ZS := (z_stepD_all dmalloc dfree get_so set_so).
  #[local] Abbreviation DBLK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdRdiBlkDefU.dsk_blk.
  #[local] Abbreviation DRDI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiDefU.dsk_rdi.

   
  Lemma dT_want_def_psk : forall B, 0 <= B ->
    dT (fun d => (dbud B d /\ PSd d /\ SB d) /\ dblk d) (want_def dmalloc dfree get_so set_so)
       (fun w d => ((dbud B d /\ SB d) /\ WB B w /\ WP w d) /\ (dblk d /\ WK w)).
  Proof.
    intros B HB. apply dT_and.
    - eapply dT_conseq; [apply (dT_want_def_ps dmalloc dfree get_so set_so B HB)| intros d [Hb _]; exact Hb| intros a d H; exact H].
    - eapply dT_conseq; [apply (dT_want_def_blk dmalloc dfree get_so set_so)| intros d [_ Hk]; exact Hk| intros a d H; exact H].
  Qed.

  

  Lemma kk_op13 : forall B, BUD_F <= B ->
    dT (fun d => (dbud B d /\ PSd d /\ SB d) /\ dblk d) (ZS 13) (fun _ => dblk).
  Proof.
    intros B HB. assert (H0 : 0 <= B) by (unfold BUD_F in HB; lia).
    cbn [z_stepD_all]. unfold op_def_reset_r2, znote. cbv zeta.
    eapply dT_bind; [apply (dT_want_def_psk B H0)| intros w]. cbv beta.
    destruct w as [[[[slot hn] z] ds]|]; cbn [WB WP WK].
    2: { apply (dT_conseq _ dblk _ (fun _ => dblk)); [| intros d [_ [Kd _]]; exact Kd| auto].
         kk_tail. }
    apply (dT_conseq _ (fun d => dblk d /\ (DBLK ds /\ DRDI ds z)) _ (fun _ => dblk));
      [| intros d [[_ [_ Pd]] [Kd Wk]]; split; [exact Kd| split; [exact Wk| exact (proj1 (proj2 Pd))]]| auto].
    apply dT_pre_and. intros [WKw RD].
     
    assert (BND : forall ds' zr, Api14.deflateReset14_m ds (mkZCall [] 0 z) = (ds', zr) -> DBLK ds').
    { intros ds' zr E.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdRdiSymLoU.blk_reset14 ds (mkZCall [] 0 z) WKw) as R.
      rewrite E in R. cbn [fst] in R. exact R. }
    destruct (Api14.deflateReset14_m ds (mkZCall [] 0 z)) as [ds' zr] eqn:E. cbv beta iota zeta.
    eapply (dT_bind _ _ _ (fun _ => dblk));
      [apply dT_hstore_blk; intros z' ds'' Ehs; injection Ehs as <- <-; exact (BND _ _ eq_refl)| intros ?].
    kk_tail.
  Qed.

  

  Lemma kk_op10 : forall B, BUD_F <= B ->
    dT (fun d => (dbud B d /\ PSd d /\ SB d) /\ dblk d) (ZS 10) (fun _ => dblk).
  Proof.
    intros B HB. assert (H0 : 0 <= B) by (unfold BUD_F in HB; lia).
    cbn [z_stepD_all]. unfold op_def_push_r2, znote, zreport. cbv zeta.
    eapply dT_bind; [apply (dT_want_def_psk B H0)| intros w]. cbv beta.
    destruct w as [[[[slot hn] z] ds]|]; cbn [WB WP WK].
    2: { apply (dT_conseq _ dblk _ (fun _ => dblk)); [| intros d [_ [Kd _]]; exact Kd| auto].
         kk_tail. }
    set (J := fun d : DS => dblk d /\ Pdef (d_t d) z ds).
    assert (TJ : tri J).
    { intros d d' [Kd Pd] E1 E2 E3. split; [eapply dblk_eqh; [exact Kd| exact E1]| rewrite E2; exact Pd]. }
    apply (dT_conseq _ (fun d => (J d /\ SB d) /\ DBLK ds) _ (fun _ => dblk));
      [| intros d [[[_ Sd] [_ Pd]] [Kd Wk]]; split; [split; [split; assumption| exact Sd]| exact Wk]| auto].
    apply dT_pre_and. intros WKw.
     
    eapply dT_bind; [apply dT_tget_val| intros t]. cbv beta.
    set (J1 := fun d : DS => J d /\ t = d_t d).
    assert (TJ1 : tri J1).
    { intros d d' [Jd Et] E1 E2 E3. split; [exact (TJ d d' Jd E1 E2 E3)| rewrite E2; exact Et]. }
    apply (dT_conseq _ (fun d => J1 d /\ SB d) _ (fun _ => dblk));
      [| intros d [[Jd Sd] Et]; split; [split; assumption| exact Sd]| auto].
    destruct (negb (zt_in_ok t && zt_out_ok t)).
    { apply dT_ret. intros d [[[Kd _] _] _]. exact Kd. }
     
    eapply dT_bind; [apply (dT_stage_val _ _ J1 TJ1)| intros inb]. cbv beta. apply dT_pre_and. intros [IB IL].
    assert (TJS : tri (fun d => J1 d /\ SB d)).
    { intros d d' [Jd [S1 S2]] E1 E2 E3. split; [exact (TJ1 d d' Jd E1 E2 E3)|]. unfold SB. rewrite E1, E3. split; assumption. }
    eapply dT_bind; [apply dT_and; [apply (dT_KT _ _ TJS (KT_bounded _))| apply dT_bounded_val]| intros oc].
    cbv beta. apply dT_pre_and. intros OC.
    eapply dT_bind; [apply (dT_KT _ _ TJS (KT_choice _))| intros fl].
    eapply dT_bind; [apply (dT_hdget_val _ _ TJS)| intros gzh]. cbv beta.
    apply dT_at. intros dc [[[[Kc Pc] Etc] Sc] Eg].
     
    destruct (deflate_gm gzh ds (mkZCall inb (Z.of_N oc) z) (def_flushes fl)) as [ds' zr] eqn:EG.
     
    assert (BND : DBLK ds').
    { destruct Pc as (R4 & RD & _).
      assert (F0 : 0 <= def_flushes fl) by (pose proof (def_flushes_range fl) as FR; unfold Z_NO_FLUSH in FR; lia).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdRdiSymLoU.blk_deflate_gm gzh ds z
                    (mkZCall inb (Z.of_N oc) z) (def_flushes fl) F0 RD WKw) as C.
      rewrite EG in C. cbn [fst] in C. exact C. }
    apply (dT_conseq _ dblk _ (fun _ => dblk)); [| intros d Ed; subst d; exact Kc| auto].
    eapply (dT_bind _ _ _ (fun _ => dblk));
      [apply dT_hstore_blk; intros z' ds'' Ehs; injection Ehs as <- <-; exact BND| intros ?].
    kk_tail.
  Qed.

  

  Lemma kk_op4 : forall B, BUD_F <= B ->
    dT (fun d => (dbud B d /\ PSd d /\ SB d) /\ dblk d) (ZS 4) (fun _ => dblk).
  Proof.
    intros B HB. assert (H0 : 0 <= B) by (unfold BUD_F in HB; lia).
    cbn [z_stepD_all]. unfold op_def_params_r2, znote, zreport. cbv zeta.
    eapply dT_bind; [apply (dT_want_def_psk B H0)| intros w]. cbv beta.
    destruct w as [[[[slot hn] z] ds]|]; cbn [WB WP WK].
    2: { apply (dT_conseq _ dblk _ (fun _ => dblk)); [| intros d [_ [Kd _]]; exact Kd| auto].
         kk_tail. }
    set (J := fun d : DS => dblk d /\ Pdef (d_t d) z ds).
    assert (TJ : tri J).
    { intros d d' [Kd Pd] E1 E2 E3. split; [eapply dblk_eqh; [exact Kd| exact E1]| rewrite E2; exact Pd]. }
    apply (dT_conseq _ (fun d => J d /\ DBLK ds) _ (fun _ => dblk));
      [| intros d [[_ [_ Pd]] [Kd Wk]]; split; [split; assumption| exact Wk]| auto].
    apply dT_pre_and. intros WKw.
    eapply dT_bind; [apply (dT_KT _ _ TJ (KT_choice _))| intros lv].
    eapply dT_bind; [apply (dT_KT _ _ TJ (KT_choice _))| intros stc].
    eapply dT_bind; [apply (dT_KT _ _ TJ KT_tget)| intros t].
    destruct (negb (zt_out_ok t)).
    { apply dT_ret. intros d [Kd _]. exact Kd. }
     
    eapply (dT_bind _ _ _ (fun _ => J)).
    { unfold hstore, DslPrimD.modify. apply dT_modify. intros d [Kd Pd].
      split; [apply dblk_set; [exact Kd| cbn; intros z' ds' E; injection E as <- <-; exact WKw]| destruct d; exact Pd]. }
    intros ?.
    eapply dT_bind; [apply dT_and; [apply (dT_KT _ _ TJ (KT_bounded _))| apply dT_bounded_val]| intros oc].
    cbv beta. apply dT_pre_and. intros OC.
    

    eapply dT_bind; [apply (dT_hdget_val _ _ TJ)| intros gzh]. cbv beta.
    apply dT_at. intros dc [[Kc Pc] Eg].
    destruct (deflateParams_pm gzh ds (mkZCall [] (Z.of_N oc) z) (-1 + Z.of_N lv) (Z.of_N stc)) as [ds' zr] eqn:EP.
     
    assert (BND : DBLK ds').
    { assert (OCZ : 0 <= Z.of_N oc <= 16384) by (unfold SC_OUT in OC; lia).
      destruct Pc as (R4 & RD & TI & TO & DT & HD & HF1 & HF2). rewrite <- Eg in HD, HF1, HF2.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.BlkApi.blk_params_pm gzh ds z (Z.of_N oc)
                    (-1 + Z.of_N lv) (Z.of_N stc) R4 RD TI TO DT
                    ltac:(change (2 ^ 31) with 2147483648; lia) HD HF1 HF2 WKw) as C.
      rewrite EP in C. cbn [fst] in C. exact C. }
    apply (dT_conseq _ dblk _ (fun _ => dblk)); [| intros d Ed; subst d; exact Kc| auto].
    destruct (deflatePending14_m ds') as [[x1 x2] x3].
    eapply (dT_bind _ _ _ (fun _ => dblk));
      [apply dT_hstore_blk; intros z' ds'' Ehs; injection Ehs as <- <-; exact BND| intros ?].
    kk_tail.
  Qed.

  

  Lemma kk_op6 : forall B, BUD_F <= B ->
    dT (fun d => (dbud B d /\ PSd d /\ SB d) /\ dblk d) (ZS 6) (fun _ => dblk).
  Proof.
    intros B HB. assert (H0 : 0 <= B) by (unfold BUD_F in HB; lia).
    cbn [z_stepD_all]. unfold op_def_setdict, znote. cbv zeta.
    eapply dT_bind; [apply (dT_want_def_psk B H0)| intros w]. cbv beta.
    destruct w as [[[[slot hn] z] ds]|]; cbn [WB WP WK].
    2: { apply (dT_conseq _ dblk _ (fun _ => dblk)); [| intros d [_ [Kd _]]; exact Kd| auto].
         kk_tail. }
    apply (dT_conseq _ (fun d => dblk d /\ (DBLK ds /\ DRDI ds z)) _ (fun _ => dblk));
      [| intros d [[_ [_ Pd]] [Kd Wk]]; split; [exact Kd| split; [exact Wk| exact (proj1 (proj2 Pd))]]| auto].
    apply dT_pre_and. intros [WKw RD].
     
    eapply (dT_bind _ _ _ (fun _ => dblk)); [solve [apply KR_dblk; kr_tac]| intros t].
    destruct (negb (zt_dict_ok t)); [apply dT_ret; auto|].
     
    eapply (dT_bind _ _ _ (fun _ => dblk)); [solve [apply KR_dblk; kr_tac]| intros dd].
    destruct (Api14.deflateSetDictionary14_m ds (mkZCall [] 0 z) dd) as [ds' zr] eqn:E. cbv beta iota zeta.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdRdiSymLoU.blk_setdict14 ds z (mkZCall [] 0 z) dd RD WKw) as R.
    rewrite E in R. cbn [fst] in R.
    eapply (dT_bind _ _ _ (fun _ => dblk));
      [apply dT_hstore_blk; intros z' ds'' Ehs; injection Ehs as <- <-; exact R| intros ?].
    kk_tail.
  Qed.
End BlkPush.
