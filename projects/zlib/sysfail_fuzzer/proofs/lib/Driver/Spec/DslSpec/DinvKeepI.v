(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState Trees DeflateLz Deflate
     DeflateParams InflateState Inflate InflateSync Uncompr ZChecksum GzHeader ZApiMisc DeflateApi2 InflateApi2 DeflateGz InflateHead InfBack.
Import -(notations) ZIface DeflateState Trees DeflateLz Deflate DeflateParams InflateState Inflate InflateSync Uncompr ZChecksum GzHeader ZApiMisc
     DeflateApi2 InflateApi2 DeflateGz InflateHead InfBack.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Api14.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzCloseRunS GzCloseRunNoWf.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts ByteFacts VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimDFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpinePure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZLogFacts.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BudKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import DinvLift DinvKeepD DinvKeepW DinvKeepA DinvKeepB.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DinvKeepGz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZLogDefInit.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).

 
 
 
 
Lemma ireset2_none : forall {St} (hk : zhooks St) s z wb (g : St), is_window_blk s = None ->
  exists r, inflateReset2 ivar_16 hk s z wb g = Prog.MRet (r, g).
Proof.
  intros St hk s z wb g Hw. unfold inflateReset2.
  destruct (inflateStateCheck s); [eexists; reflexivity|].
  destruct (wb <? 0); cbv beta iota zeta.
  - destruct (wb <? -15); [eexists; reflexivity|].
    destruct (negb (- wb =? 0) && ((- wb <? 8) || (15 <? - wb)))%bool; [eexists; reflexivity|].
    rewrite Hw. eexists; reflexivity.
  - destruct (negb (_ =? 0) && _)%bool; [eexists; reflexivity|]. rewrite Hw. eexists; reflexivity.
Qed.

 
Lemma m32_1 : forall t, 0 <= t -> t + 1 < 2^32 -> m32 (t + 1) = t + 1.
Proof. intros t H1 H2. exact (ticks_eq 1 t H1 ltac:(lia)). Qed.

Lemma logD_iinit : forall zc wb, logD 1 req_fa G0 (fun hk => inflateInit2_m ivar_16 hk zc wb).
Proof.
  intros zc wb t sc cf a g' Ht Hr E. cbv beta in E.
  change (mkG t sc cf []) with (ZLogDefInit.ggh t sc cf 0 []) in E.
  unfold inflateInit2_m in E. cbv zeta in E.
  rewrite (ZLogFacts.sbind_run _ _ _ _ _ (ZLogDefInit.zalloc_ggh req_fa t sc cf 0 [] 1 SIZEOF_inflate_state)) in E.
  unfold ZLogDefInit.ggr in E. destruct (ZLogDefInit.gden t sc cf 0) eqn:F0; cbv beta iota in E.
  - rewrite ZLogFacts.sret_run in E. injection E as Ea Eg. subst a g'.
    cbn [ZLogDefInit.ggh zg_tick zg_log]. unfold ZLogDefInit.gtk. rewrite ticks_eq by lia.
    split; [lia| left]. unfold ZLogDefInit.gev. rewrite F0. split; cbn; constructor.
  - match type of E with context [ZIface.sbind (inflateReset2 ?iv ?hk ?s ?z ?w) ?f ?g] =>
      destruct (ireset2_none hk s z w g eq_refl) as [r Er]; rewrite (ZLogFacts.sbind_run _ _ _ _ _ Er) in E end.
    destruct r as [[s' z'] ret]. cbv beta iota in E.
    destruct (negb (ret =? Z_OK)).
    + rewrite (ZLogFacts.sbind_run _ _ _ _ _ (ZLogFacts.zfree_run req_fa G0 _ _)) in E. rewrite ZLogFacts.sret_run in E.
      injection E as Ea Eg. subst a g'.
      cbn [ZLogDefInit.ggh zg_tick zg_log]. unfold ZLogDefInit.gtk. rewrite ?ticks_eq by lia. rewrite ?m32_1 by lia.
      split; [lia| left]. unfold ZLogDefInit.gev. rewrite F0. unfold ZLogDefInit.gtk. cbn [rev app za_list ticks].
      split; [constructor; [lia| constructor]| constructor; [intros [] | constructor]].
    + rewrite ZLogFacts.sret_run in E. injection E as Ea Eg. subst a g'.
      cbn [ZLogDefInit.ggh zg_tick zg_log]. unfold ZLogDefInit.gtk. rewrite ?ticks_eq by lia. rewrite ?m32_1 by lia.
      split; [lia| left]. unfold ZLogDefInit.gev. rewrite F0. unfold ZLogDefInit.gtk. cbn [rev app za_list ticks].
      split; [constructor; [lia| constructor]| constructor; [intros [] | constructor]].
Qed.

 
 
 
Lemma kB_inf : 1 <= K_INF <= 64.   Proof. cbv; split; discriminate. Qed.
Lemma hb_inf : forall kind z st n, hbytes_ok {| h_kind := kind; h_p := Some (ZO_inf z st); h_n := n |}.
Proof. intros kind z st n bs [E|E]; cbn in E; discriminate E. Qed.
Lemma gz_inf : forall z st g, ZO_inf z st = ZO_gz g -> GzCloseRunS.gzclose_ok g.
Proof. intros z st g E. discriminate E. Qed.
Lemma gz_infS : forall z st g, Some (ZO_inf z st) = Some (ZO_gz g) -> GzCloseRunS.gzclose_ok g.
Proof. intros z st g E. discriminate E. Qed.

Lemma iwb_of_range : forall base mode, 8 <= base <= 15 -> -15 <= iwb_of base mode <= 47.
Proof.
  intros base mode H. unfold iwb_of.
  destruct (mode =? 0)%N; [lia|]. destruct (mode =? 1)%N; [lia|]. destruct (mode =? 2)%N; [lia|]. destruct (mode =? 3)%N; lia.
Qed.
Lemma want_inf_n : forall (bs md : N), (bs < 8)%N -> 0 <= iwb_of (8 + Z.of_N bs) md + WB_BIAS < 2^64.
Proof. intros bs md Hb. apply wb_n_range. pose proof (iwb_of_range (8 + Z.of_N bs) md ltac:(lia)). lia. Qed.
Lemma inf_new_n : forall (plain : bool) (bs md : N), (bs < 8)%N ->
  0 <= (if plain then 15 else iwb_of (8 + Z.of_N bs) md) + WB_BIAS < 2^64.
Proof. intros plain bs md Hb. apply wb_n_range. destruct plain; [lia|]. pose proof (iwb_of_range (8 + Z.of_N bs) md ltac:(lia)). lia. Qed.

Lemma WP_ib_put : forall id b, WP 0 (@ib_put PState bptr id b) (fun _ => True).
Proof. intros id b. unfold ib_put. eapply WP_bind0; [lia| exact WP_tget|]. intros t _. apply WP_tput. Qed.

 
 
 
Definition WINF (w : option infh) : Prop := forall slot hn z st, w = Some (slot, hn, z, st) -> 0 <= hn < 2^64.
Lemma WINF_None : WINF None.  Proof. intros slot hn z st E. discriminate E. Qed.

Lemma WP_want_inf : KGZ_J -> WP 17 (@want_inf PState bptr raw_malloc raw_free ps_so set_so_ps) WINF.
Proof.
  intros KG k d0 d1 W1 Hk. unfold want_inf.
  st ltac:(apply WP_hget). intros g d2 Hg W2.
  destruct g as [[slot e]|].
  - destruct (h_p e) as [o|] eqn:Ep; [destruct o as [bs|bs|z ds|z st|gg|fd]|]; lf; try exact WINF_None.
    intros slot' hn z' st' E. injection E as <- <- <- <-. exact (proj1 (Hg slot e eq_refl)).
  - st ltac:(apply WP_zalloc). intros ok d3 _ W3.
    destruct (negb ok); [lf; exact WINF_None|].
    st ltac:(apply WP_choice). intros bs d4 Hbs W4.
    st ltac:(apply WP_choice). intros md d5 _ W5.
    st ltac:(apply WP_zlift; [apply logD_iinit| lia]). intros r d6 _ W6.
    destruct r as [os zr].
    st ltac:(apply WP_znote). intros [] d7 _ W7.
    destruct os as [st|]; [| lf; exact WINF_None].
    destruct (zr_rc zr =? Z_OK); [| lf; exact WINF_None].
    st ltac:(apply WP_hput; [exact KG| exact kB_inf| apply want_inf_n; apply Hbs; discriminate| apply hb_inf| apply gz_infS]).
    intros slot d8 _ W8.
    lf. intros slot' hn z' st' E. injection E as _ <- _ _. apply want_inf_n. apply Hbs. discriminate.
Qed.

Ltac stwi KG := st ltac:(apply WP_want_inf; exact KG).

 
 
 
 
Lemma op14_WP : KGZ_J -> WP 17 (z_stepD_allP 14) (fun _ => True).
Proof.
  intros KG k d0 d1 W1 Hk. unfold z_stepD_allP, z_stepD_all, op_inf_new.
  st ltac:(apply WP_choice). intros bs d2 Hbs W2.
  st ltac:(apply WP_choice). intros md d3 _ W3.
  st ltac:(apply WP_flag). intros plain d4 _ W4.
  st ltac:(apply WP_zalloc). intros ok d5 _ W5.
  destruct (negb ok); [unfold DslPrimD.ret; lf; exact I|].
  st ltac:(apply WP_zlift; [apply logD_iinit| lia]). intros r d6 _ W6.
  destruct r as [os zr].
  st ltac:(apply WP_znote). intros [] d7 _ W7.
  destruct os as [st|].
  - destruct (zr_rc zr =? Z_OK).
    + st ltac:(apply WP_hput; [exact KG| exact kB_inf| apply inf_new_n; apply Hbs; discriminate| apply hb_inf| apply gz_infS]).
      intros slot d8 _ W8. unfold DslPrimD.ret. lf. exact I.
    + st ltac:(apply WP_note_msg). intros [] d8 _ W8. unfold DslPrimD.ret. lf. exact I.
  - st ltac:(apply WP_note_msg). intros [] d8 _ W8. unfold DslPrimD.ret. lf. exact I.
Qed.

 
Lemma op17_WP : KGZ_J -> WP 34 (z_stepD_allP 17) (fun _ => True).
Proof.
  intros KG k d0 d1 W1 Hk. unfold z_stepD_allP, z_stepD_all, op_inf_getdict.
  stwi KG. intros w d2 Hw W2.
  st ltac:(apply WP_tget). intros t d3 _ W3.
  destruct w as [[[[slot hn] z] st]|]; [| unfold DslPrimD.ret; lf; exact I].
  destruct (negb (zt_dict_ok t)); [unfold DslPrimD.ret; lf; exact I|].
  match goal with |- context [inflateGetDictionary_m ?a] => destruct (inflateGetDictionary_m a) as [rc dd] end.
  st ltac:(apply WP_znote). intros [] d4 _ W4.
  eapply (stepP _ _ 16 _ _ _ (fun _ => True)); [| eassumption| rm|].
  { destruct (_ && _)%bool.
    - eapply (WP_bindj _ _ 1 15 16); [lia| lia| unfold GZCLOSE_TICKS_S; lia| apply WP_report|].
      intros _ _. apply WP_keep; [exact KG| exact kB_raw| left; reflexivity].
    - unfold DslPrimD.ret. apply WP_retj; [lia| exact I]. }
  intros _ d5 _ W5. unfold DslPrimD.ret. lf. exact I.
Qed.



Lemma op18_WP : KGZ_J -> WP 18 (z_stepD_allP 18) (fun _ => True).
Proof.
  intros KG k d0 d1 W1 Hk. unfold z_stepD_allP, z_stepD_all, op_inf_header.
  stwi KG. intros w d2 Hw W2.
  destruct w as [[[[slot hn] z] st]|]; [| unfold DslPrimD.ret; lf; exact I].
  pose proof (Hw slot hn z st eq_refl) as Hn.
  st ltac:(apply WP_zalloc). intros ok d3 _ W3.
  destruct (negb ok); [unfold DslPrimD.ret; lf; exact I|].
  st ltac:(apply WP_bounded). intros em d4 _ W4.
  st ltac:(apply WP_bounded). intros nm d5 _ W5.
  st ltac:(apply WP_bounded). intros cm d6 _ W6.
  eapply (stepP _ _ 0 _ _ _ (fun _ => True)); [| eassumption| rm|].
  { destruct (em =? 0)%N; [unfold DslPrimD.ret; apply WP_ret; exact I| apply WP_zalloc]. }
  intros eok d7 _ W7.
  eapply (stepP _ _ 0 _ _ _ (fun _ => True)); [| eassumption| rm|].
  { destruct (nm =? 0)%N; [unfold DslPrimD.ret; apply WP_ret; exact I| apply WP_zalloc]. }
  intros nok d8 _ W8.
  eapply (stepP _ _ 0 _ _ _ (fun _ => True)); [| eassumption| rm|].
  { destruct (cm =? 0)%N; [unfold DslPrimD.ret; apply WP_ret; exact I| apply WP_zalloc]. }
  intros cok d9 _ W9.
  st ltac:(apply WP_hd_new). intros hid d10 _ W10.
  st ltac:(apply WP_ib_put). intros [] d11 _ W11.
  match goal with |- context [inflateGetHeader_m ?a ?b ?c] => destruct (inflateGetHeader_m a b c) as [[st' rc] h'] end.
  st ltac:(apply WP_hd_put). intros [] d12 _ W12.
  st ltac:(apply WP_hstore; [exact kB_inf| exact Hn| apply hb_inf| apply gz_inf]). intros [] d13 _ W13.
  st ltac:(apply WP_znote). intros [] d14 _ W14.
  destruct (rc =? Z_OK); [| unfold DslPrimD.ret; lf; exact I].
  st ltac:(apply WP_tget). intros t d15 _ W15.
  st ltac:(apply WP_tput). intros [] d16 _ W16.
  unfold DslPrimD.ret. lf. exact I.
Qed.

 
Lemma op19_WP : KGZ_J -> WP 18 (z_stepD_allP 19) (fun _ => True).
Proof.
  intros KG k d0 d1 W1 Hk. unfold z_stepD_allP, z_stepD_all, op_inf_prime.
  stwi KG. intros w d2 Hw W2.
  st ltac:(apply WP_choice). intros b d3 _ W3.
  st ltac:(apply WP_u16). intros value d4 _ W4.
  destruct w as [[[[slot hn] z] st]|]; [| unfold DslPrimD.ret; lf; exact I].
  pose proof (Hw slot hn z st eq_refl) as Hn.
  match goal with |- context [inflatePrime_m ?a ?b ?c] => destruct (inflatePrime_m a b c) as [st' rc] end.
  st ltac:(apply WP_hstore; [exact kB_inf| exact Hn| apply hb_inf| apply gz_inf]). intros [] d5 _ W5.
  st ltac:(apply WP_znote). intros [] d6 _ W6.
  unfold DslPrimD.ret. lf. exact I.
Qed.

 
Lemma op21_WP : KGZ_J -> WP 18 (z_stepD_allP 21) (fun _ => True).
Proof.
  intros KG k d0 d1 W1 Hk. unfold z_stepD_allP, z_stepD_all, op_inf_query_r2.
  stwi KG. intros w d2 Hw W2.
  destruct w as [[[[slot hn] z] st]|]; [| unfold DslPrimD.ret; lf; exact I].
  st ltac:(apply WP_znote). intros [] d3 _ W3.
  unfold DslPrimD.ret. lf. exact I.
Qed.

 
 
 
Ltac adI opW j := intros RUN d s (D & R & Hp);
  exact (WP_dinv j _ _ d (opW (DinvKeepGz.KGZ_J_of_run RUN)) ltac:(cbv [ARM_TICKS_MAX]; lia) D (DPRE_okg d Hp) R d s eq_refl).

Lemma ad_step_14 : GzCloseRunNoWf.gzclose_run_nowf_stmt -> keeps_dinv (fun d => dinv d /\ arm_room d /\ DPRE d) (z_stepD_allP 14).
Proof. adI op14_WP 17. Qed.
Lemma ad_step_17 : GzCloseRunNoWf.gzclose_run_nowf_stmt -> keeps_dinv (fun d => dinv d /\ arm_room d /\ DPRE d) (z_stepD_allP 17).
Proof. adI op17_WP 34. Qed.
Lemma ad_step_18 : GzCloseRunNoWf.gzclose_run_nowf_stmt -> keeps_dinv (fun d => dinv d /\ arm_room d /\ DPRE d) (z_stepD_allP 18).
Proof. adI op18_WP 18. Qed.
Lemma ad_step_19 : GzCloseRunNoWf.gzclose_run_nowf_stmt -> keeps_dinv (fun d => dinv d /\ arm_room d /\ DPRE d) (z_stepD_allP 19).
Proof. adI op19_WP 18. Qed.
Lemma ad_step_21 : GzCloseRunNoWf.gzclose_run_nowf_stmt -> keeps_dinv (fun d => dinv d /\ arm_room d /\ DPRE d) (z_stepD_allP 21).
Proof. adI op21_WP 18. Qed.
