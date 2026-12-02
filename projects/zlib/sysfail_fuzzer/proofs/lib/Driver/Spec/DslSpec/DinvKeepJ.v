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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import DinvLift DinvKeepD DinvKeepW DinvKeepA DinvKeepB DinvKeepI.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DinvKeepGz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).
#[local] Abbreviation HK := (hooksD req_fa G0).

 
 
 
Lemma za_list_app : forall l1 l2, za_list (l1 ++ l2) = za_list l1 ++ za_list l2.
Proof. induction l1 as [|[b r|t|b] l1 IH]; intros l2; cbn; [reflexivity| rewrite IH; reflexivity| exact (IH l2)| exact (IH l2)]. Qed.

Lemma NoDup_app_dis : forall (l1 l2 : list N), List.NoDup l1 -> List.NoDup l2 -> (forall x, In x l1 -> ~ In x l2) ->
  List.NoDup (l1 ++ l2).
Proof.
  induction l1 as [|x l1 IH]; intros l2 N1 N2 D; cbn; [exact N2|]. inversion N1 as [|? ? Hx N1']; subst.
  constructor; [| apply IH; [exact N1'| exact N2| intros y Hy; apply D; right; exact Hy]].
  intros Hin. apply in_app_or in Hin as [H|H]; [exact (Hx H)| exact (D x (or_introl eq_refl) H)].
Qed.

 
Definition AL (n : Z) (g g' : zghost) : Prop :=
  zg_tick g <= zg_tick g' <= zg_tick g + n /\
  exists l, zg_log g' = l ++ zg_log g /\ logIdsOK (zg_tick g) (zg_tick g') (rev l).

Definition RA {A} (n : Z) (m : SM zghost A) : Prop :=
  forall g a g', 0 <= zg_tick g -> zg_tick g + n < 2^31 -> m g = Prog.MRet (a, g') -> AL n g g'.

Lemma AL_trans : forall n1 n2 g g1 g2, AL n1 g g1 -> AL n2 g1 g2 -> AL (n1 + n2) g g2.
Proof.
  intros n1 n2 g g1 g2 (T1 & l1 & E1 & F1 & D1) (T2 & l2 & E2 & F2 & D2). split; [lia|].
  exists (l2 ++ l1). split; [rewrite E2, E1, app_assoc; reflexivity|].
  unfold logIdsOK. rewrite rev_app_distr, za_list_app. split.
  - apply Forall_app. split; [eapply Forall_impl; [| exact F1]| eapply Forall_impl; [| exact F2]]; cbv beta; intros b Hb; lia.
  - apply NoDup_app_dis; [exact D1| exact D2|]. intros x H1 H2.
    pose proof (proj1 (Forall_forall _ _) F1 x H1). pose proof (proj1 (Forall_forall _ _) F2 x H2). cbv beta in *. lia.
Qed.

Lemma RA_mono : forall {A} n n' (m : SM zghost A), RA n m -> n <= n' -> RA n' m.
Proof.
  intros A n n' m H Hn g a g' H0 Hr E. destruct (H g a g' H0 ltac:(lia) E) as (T & R). split; [lia| exact R].
Qed.

Lemma RA_ret : forall {A} n (a : A), 0 <= n -> RA n (ZIface.sret a).
Proof.
  intros A n a Hn g a' g' H0 Hr E. unfold ZIface.sret in E. injection E as _ <-. split; [lia|].
  exists []. split; [reflexivity| split; constructor].
Qed.

Lemma RA_bind : forall {A B} (m : SM zghost A) (f : A -> SM zghost B) j1 j2 j, 0 <= j1 -> 0 <= j2 -> j1 + j2 <= j ->
  RA j1 m -> (forall a, RA j2 (f a)) -> RA j (ZIface.sbind m f).
Proof.
  intros A B m f j1 j2 j H1 H2 H3 Hm Hf g b g2 H0 Hr E. unfold ZIface.sbind in E.
  destruct (m g) as [[a g1]|bs k|c|k] eqn:Em; cbn in E; try discriminate E.
  pose proof (Hm g a g1 H0 ltac:(lia) Em) as A1. pose proof A1 as (T1 & _).
  pose proof (Hf a g1 b g2 ltac:(lia) ltac:(lia) E) as A2.
  pose proof (AL_trans j1 j2 g g1 g2 A1 A2) as A3. destruct A3 as (T3 & R3). split; [lia| exact R3].
Qed.

Lemma RA_zfree : forall n b, 0 <= n -> RA n (ZIface.zfree HK b).
Proof.
  intros n b Hn g a g' H0 Hr E. rewrite ZLogFacts.zfree_run in E. injection E as _ <-. unfold AL. cbn [zg_tick zg_log].
  split; [lia|].
  exists [ZF b]. split; [reflexivity| split; constructor].
Qed.

Lemma RA_zalloc : forall n items size, 1 <= n -> RA n (ZIface.zalloc HK items size).
Proof.
  intros n items size Hn g a g' H0 Hr E. rewrite ZLogFacts.zalloc_run in E. cbv zeta in E.
  destruct (aef_bit _ _ _) in E; injection E as _ <-; unfold AL; cbn [zg_tick zg_log]; rewrite m32_1 by lia; split; try lia.
  - exists [ZD (zg_tick g)]. split; [reflexivity| split; constructor].
  - exists [ZA (Z.to_N (zg_tick g)) (req_fa items size)]. split; [reflexivity|]. cbn [rev app za_list].
    split; [constructor; [lia| constructor]| constructor; [intros []| constructor]].
Qed.

Lemma RA_try_free : forall n ob, 0 <= n -> RA n (Deflate.try_free HK ob).
Proof. intros n ob Hn. unfold Deflate.try_free. destruct ob; [apply RA_zfree; exact Hn| apply RA_ret; exact Hn]. Qed.

 
Lemma logD_of_RA : forall {A} n req garb (m : zhooks zghost -> SM zghost A), RA n (m (hooksD req garb)) -> logD n req garb m.
Proof.
  intros A n req garb m H t sc cf a g' Ht Hr E. destruct (H (mkG t sc cf []) a g' Ht Hr E) as (T & l & El & Hids).
  cbn [zg_tick zg_log] in T, El, Hids. rewrite app_nil_r in El. rewrite El. split; [exact T| left; exact Hids].
Qed.

 
Ltac rb j1 j2 := eapply (RA_bind _ _ j1 j2); [lia| lia| lia| |].
Ltac rpure := cbv zeta; repeat (match goal with |- RA _ (if ?c then _ else _) => destruct c end); apply RA_ret; lia.

 
 
 
 
Lemma RA_resetH : forall s z, RA 0 (InflateSync.inflateResetH_m HK s z).
Proof.
  intros s z. unfold InflateSync.inflateResetH_m, InflateSync.inflateResetH.
  destruct (inflateStateCheck s); [apply RA_ret; lia|].
  rb 0 0; [| intros s1; rpure].
  destruct (negb _); [| apply RA_ret; lia].
  rb 0 0; [| intros s2; rpure].
  destruct (is_window_blk s); [rb 0 0; [apply RA_zfree; lia| intros _; rpure]| apply RA_ret; lia].
Qed.

Lemma RA_reset2 : forall s z wb, RA 0 (inflateReset2_m HK s z wb).
Proof.
  intros s z wb. unfold inflateReset2_m, inflateReset2.
  destruct (inflateStateCheck s); [apply RA_ret; lia|].
  destruct (wb <? 0); cbv beta iota zeta.
  - destruct (wb <? -15); [apply RA_ret; lia|].
    destruct (negb (- wb =? 0) && ((- wb <? 8) || (15 <? - wb)))%bool; [apply RA_ret; lia|].
    rb 0 0; [| intros s1; rpure].
    destruct (is_window_blk s); [destruct (negb _); [rb 0 0; [apply RA_zfree; lia| intros _; rpure]| apply RA_ret; lia]| apply RA_ret; lia].
  - destruct (negb (_ =? 0) && _)%bool; [apply RA_ret; lia|].
    rb 0 0; [| intros s1; rpure].
    destruct (is_window_blk s); [destruct (negb _); [rb 0 0; [apply RA_zfree; lia| intros _; rpure]| apply RA_ret; lia]| apply RA_ret; lia].
Qed.

Lemma RA_sync : forall iv s zc, RA 0 (InflateSync.V14.inflateSync_m iv HK s zc).
Proof.
  intros iv s zc. unfold InflateSync.V14.inflateSync_m. cbv zeta.
  destruct (inflateStateCheck s); [apply RA_ret; lia|].
  destruct (_ && _)%bool; [apply RA_ret; lia|].
  destruct (InflateSync.V14.syncsearch _ _) as [got len]. cbv beta iota zeta.
  destruct (negb _); [apply RA_ret; lia|].
  rb 0 0.
  - unfold InflateSync.inflateResetH.
    destruct (inflateStateCheck _); [apply RA_ret; lia|].
    rb 0 0; [| intros s1; rpure].
    destruct (negb _); [| apply RA_ret; lia].
    rb 0 0; [| intros s2; rpure].
    destruct (is_window_blk _); [rb 0 0; [apply RA_zfree; lia| intros _; rpure]| apply RA_ret; lia].
  - intros [[s1 z1] r1]. cbv beta iota zeta.
    rb 0 0; [| intros s2; rpure].
    destruct (_ =? 0); [| apply RA_ret; lia].
    rb 0 0; [| intros s3; rpure].
    destruct (is_window_blk _); [rb 0 0; [apply RA_zfree; lia| intros _; rpure]| apply RA_ret; lia].
Qed.

Lemma RA_backend : forall s z, RA 0 (inflateBackEnd_m HK s z).
Proof. intros s z. unfold inflateBackEnd_m. rb 0 0; [apply RA_zfree; lia| intros _; apply RA_ret; lia]. Qed.

 
Lemma RA_updatewindow : forall s src e copy, RA 1 (updatewindow HK s src e copy).
Proof.
  intros s src e copy. unfold updatewindow.
  rb 1 0.
  - destruct (is_window_blk s); [apply RA_ret; lia|]. rb 1 0; [apply RA_zalloc; lia| intros r; apply RA_ret; lia].
  - intros [s1|]; [rpure| apply RA_ret; lia].
Qed.

Lemma RA_setdict : forall s zc dict, RA 1 (inflateSetDictionary_m HK s zc dict).
Proof.
  intros s zc dict. unfold inflateSetDictionary_m. cbv zeta.
  destruct (inflateStateCheck s); [apply RA_ret; lia|].
  destruct (_ && _)%bool; [apply RA_ret; lia|].
  destruct (if is_mode s =? DICT then _ else false); [apply RA_ret; lia|].
  rb 1 0; [apply RA_updatewindow| intros [s1|]; apply RA_ret; lia].
Qed.

Lemma RA_inflate_hm : forall iv s zc flush hd, RA 1 (inflate_hm iv HK s zc flush hd).
Proof.
  intros iv s zc flush hd. unfold inflate_hm. cbv zeta.
  destruct (inflateStateCheck s); [apply RA_ret; lia|].
  destruct (inf_loop_h _ _ _) as [stop [w hd1]]. cbv beta iota zeta.
  destruct stop; try (apply RA_ret; lia).
  rb 1 0; [| intros r; apply RA_ret; lia].
  unfold inf_leave_h. cbv zeta.
  destruct (if negb (Z.land _ 4 =? 0) && _ then _ else _) as [s2 c2].
  rb 1 0; [| intros [s3|]; apply RA_ret; lia].
  destruct (_ || _)%bool; [apply RA_updatewindow| apply RA_ret; lia].
Qed.

Lemma RA_backinit : forall z wb wn, RA 1 (inflateBackInit_m HK z wb wn).
Proof.
  intros z wb wn. unfold inflateBackInit_m.
  destruct (_ || _ || _)%bool; [apply RA_ret; lia|]. cbv zeta.
  rb 1 0; [apply RA_zalloc; lia| intros [[b g]|]; apply RA_ret; lia].
Qed.

 
Lemma RA_icopy : forall s, RA 2 (Api14.inflateCopy14_m HK s).
Proof.
  intros s. unfold Api14.inflateCopy14_m.
  destruct (inflateStateCheck s); [apply RA_ret; lia|].
  rb 1 1; [apply RA_zalloc; lia|]. intros [[b g]|]; [| apply RA_ret; lia].
  destruct (is_window_blk s); [| apply RA_ret; lia].
  rb 1 0; [apply RA_zalloc; lia|]. intros [[wb g2]|]; [apply RA_ret; lia|].
  rb 0 0; [apply RA_zfree; lia| intros _; apply RA_ret; lia].
Qed.

Lemma RA_dcopy : forall s, RA 5 (Api14.deflateCopy14_m HK s).
Proof.
  intros s. unfold Api14.deflateCopy14_m.
  destruct (deflateStateCheck s); [apply RA_ret; lia|].
  rb 1 4; [apply RA_zalloc; lia|]. intros [[b0 g0]|]; [| apply RA_ret; lia].
  rb 1 3; [apply RA_zalloc; lia|]. intros rw.
  rb 1 2; [apply RA_zalloc; lia|]. intros rp.
  rb 1 1; [apply RA_zalloc; lia|]. intros rh.
  rb 1 0; [apply RA_zalloc; lia|]. intros rb'.
  destruct rw as [[bw gw]|]; [destruct rp as [[bp gp]|]; [destruct rh as [[bh gh]|]; [destruct rb' as [[bb gb]|]|]|]|];
    try (cbv zeta; apply RA_ret; lia);
    repeat (rb 0 0; [apply RA_try_free; lia| intros _]); try (rb 0 0; [apply RA_zfree; lia| intros _]); apply RA_ret; lia.
Qed.

 
 
 
Lemma logD_resetH : forall s z, logD 0 req_fa G0 (fun hk => InflateSync.inflateResetH_m hk s z).
Proof. intros s z. apply logD_of_RA. exact (RA_resetH s z). Qed.
Lemma logD_reset2 : forall s z wb, logD 0 req_fa G0 (fun hk => inflateReset2_m hk s z wb).
Proof. intros s z wb. apply logD_of_RA. exact (RA_reset2 s z wb). Qed.
Lemma logD_sync : forall iv s zc, logD 0 req_fa G0 (fun hk => InflateSync.V14.inflateSync_m iv hk s zc).
Proof. intros iv s zc. apply logD_of_RA. exact (RA_sync iv s zc). Qed.
Lemma logD_setdict : forall s zc dict, logD 1 req_fa G0 (fun hk => inflateSetDictionary_m hk s zc dict).
Proof. intros s zc dict. apply logD_of_RA. exact (RA_setdict s zc dict). Qed.
Lemma logD_inflate_hm : forall iv s zc flush hd, logD 1 req_fa G0 (fun hk => inflate_hm iv hk s zc flush hd).
Proof. intros iv s zc flush hd. apply logD_of_RA. exact (RA_inflate_hm iv s zc flush hd). Qed.
Lemma logD_backinit : forall z wb wn, logD 1 req_fa G0 (fun hk => inflateBackInit_m hk z wb wn).
Proof. intros z wb wn. apply logD_of_RA. exact (RA_backinit z wb wn). Qed.
Lemma logD_backend : forall s z, logD 0 req_fa G0 (fun hk => inflateBackEnd_m hk s z).
Proof. intros s z. apply logD_of_RA. exact (RA_backend s z). Qed.
Lemma logD_icopy : forall s, logD 2 req_fa G0 (fun hk => Api14.inflateCopy14_m hk s).
Proof. intros s. apply logD_of_RA. exact (RA_icopy s). Qed.
Lemma logD_dcopy : forall s, logD 5 req_fa G0 (fun hk => Api14.deflateCopy14_m hk s).
Proof. intros s. apply logD_of_RA. exact (RA_dcopy s). Qed.

 
 
 
Lemma WP_hd_put_sync : forall id h, WP 0 (@hd_put_sync PState bptr id h) (fun _ => True).
Proof.
  intros id h. unfold hd_put_sync, DslPrimD.ret. destruct (id =? 0); [apply WP_ret; exact I|].
  eapply WP_bind0; [lia| apply WP_hd_put|]. intros _ _. eapply WP_bind0; [lia| exact WP_tget|]. intros t _. apply WP_tput.
Qed.

Lemma WP_report_ihdr : forall what, WP 4 (@report_ihdr PState bptr ps_so set_so_ps what) (fun _ => True).
Proof.
  intros what. unfold report_ihdr, DslPrimD.ret. eapply WP_bind0; [lia| exact WP_tget|]. intros t _.
  destruct (zt_ihdr t =? 0); [apply WP_retj; [lia| exact I]|]. cbv zeta.
  eapply (WP_bindj _ _ 1 3 4); [lia| lia| lia| apply WP_znote|]. intros _ _.
  eapply (WP_bindj _ _ 1 2 3); [lia| lia| lia| destruct (ib_extra _); [apply WP_report| apply WP_retj; [lia| exact I]]|]. intros _ _.
  eapply (WP_bindj _ _ 1 1 2); [lia| lia| lia| destruct (ib_name _); [apply WP_report| apply WP_retj; [lia| exact I]]|]. intros _ _.
  destruct (ib_comm _); [apply WP_report| apply WP_retj; [lia| exact I]].
Qed.

 
 
 
 
Lemma op12_WP : KGZ_J -> WP 42 (z_stepD_allP 12) (fun _ => True).
Proof.
  intros KG k d0 d1 W1 Hk. unfold z_stepD_allP, z_stepD_all, op_def_copy.
  stw KG. intros w d2 Hw W2.
  destruct w as [[[[slot hn] z] ds]|]; [| unfold DslPrimD.ret; lf; exact I].
  pose proof (Hw slot hn z ds eq_refl) as Hn.
  st ltac:(apply WP_zalloc). intros ok d3 _ W3.
  destruct (negb ok); [unfold DslPrimD.ret; lf; exact I|].
  st ltac:(apply WP_zlift; [apply logD_dcopy| lia]). intros r d4 _ W4.
  destruct r as [od rc].
  st ltac:(apply WP_znote). intros [] d5 _ W5.
  destruct od as [dd|]; [| unfold DslPrimD.ret; lf; exact I].
  destruct (rc =? Z_OK); [| unfold DslPrimD.ret; lf; exact I].
  st ltac:(apply WP_hput; [exact KG| exact kB_def| exact Hn| apply hb_def| apply gz_defS]).
  intros slot' d6 _ W6. unfold DslPrimD.ret. lf. exact I.
Qed.

 
Lemma op15_WP : KGZ_J -> WP 18 (z_stepD_allP 15) (fun _ => True).
Proof.
  intros KG k d0 d1 W1 Hk. unfold z_stepD_allP, z_stepD_all, op_inf_reset_r2.
  stwi KG. intros w d2 Hw W2.
  st ltac:(apply WP_choice). intros which d3 _ W3.
  destruct w as [[[[slot hn] z] st]|]; [| unfold DslPrimD.ret; lf; exact I].
  pose proof (Hw slot hn z st eq_refl) as Hn.
  eapply (stepP _ _ 0 _ _ _ (fun r => forall st' z' rc wb' hn', r = (st', z', rc, wb', hn') -> 0 <= hn' < 2^64));
    [| eassumption| rm|].
  { unfold DslPrimD.ret. destruct (which =? 0)%N.
    - eapply WP_bind0; [lia| apply WP_zlift; [apply logD_resetH| lia]|]. intros [[st' z'] rc] _.
      apply WP_ret. intros st'' z'' rc'' wb' hn' E. injection E as _ _ _ _ <-. exact Hn.
    - eapply WP_bind0; [lia| apply WP_choice|]. intros bs Hbs.
      eapply WP_bind0; [lia| apply WP_choice|]. intros md _.
      eapply WP_bind0; [lia| apply WP_zlift; [apply logD_reset2| lia]|]. intros [[st' z'] rc] _.
      destruct (rc =? Z_OK).
      + apply WP_ret. intros st'' z'' rc'' wb' hn' E. injection E as _ _ _ _ <-. apply want_inf_n. apply Hbs. discriminate.
      + apply WP_ret. intros st'' z'' rc'' wb' hn' E. injection E as _ _ _ _ <-. exact Hn. }
  intros r d4 Hr W4.
  destruct r as [[[[st' z'] rc] wb'] hn'].
  st ltac:(apply WP_hstore; [exact kB_inf| exact (Hr st' z' rc wb' hn' eq_refl)| apply hb_inf| apply gz_inf]). intros [] d5 _ W5.
  st ltac:(apply WP_znote). intros [] d6 _ W6.
  unfold DslPrimD.ret. lf. exact I.
Qed.

 
Lemma op16_WP : KGZ_J -> WP 20 (z_stepD_allP 16) (fun _ => True).
Proof.
  intros KG k d0 d1 W1 Hk. unfold z_stepD_allP, z_stepD_all, op_inf_setdict.
  stwi KG. intros w d2 Hw W2.
  st ltac:(apply WP_tget). intros t d3 _ W3.
  destruct w as [[[[slot hn] z] st]|]; [| unfold DslPrimD.ret; lf; exact I].
  pose proof (Hw slot hn z st eq_refl) as Hn.
  destruct (negb (zt_dict_ok t)); [unfold DslPrimD.ret; lf; exact I|].
  st ltac:(apply WP_stage). intros dd d4 _ W4.
  st ltac:(apply WP_zlift; [apply logD_setdict| lia]). intros r d5 _ W5.
  destruct r as [st' zr].
  st ltac:(apply WP_hstore; [exact kB_inf| exact Hn| apply hb_inf| apply gz_inf]). intros [] d6 _ W6.
  st ltac:(apply WP_znote). intros [] d7 _ W7.
  st ltac:(apply WP_note_msg). intros [] d8 _ W8.
  unfold DslPrimD.ret. lf. exact I.
Qed.



Lemma op20_WP : KGZ_J -> WP 41 (z_stepD_allP 20) (fun _ => True).
Proof.
  intros KG k d0 d1 W1 Hk. unfold z_stepD_allP, z_stepD_all, op_inf_push.
  stwi KG. intros w d2 Hw W2.
  st ltac:(apply WP_tget). intros t d3 _ W3.
  destruct w as [[[[slot hn] z] st]|]; [| unfold DslPrimD.ret; lf; exact I].
  pose proof (Hw slot hn z st eq_refl) as Hn.
  destruct (negb _); [unfold DslPrimD.ret; lf; exact I|].
  st ltac:(apply WP_stage). intros inb d4 _ W4.
  st ltac:(apply WP_bounded). intros oc d5 _ W5.
  st ltac:(apply WP_choice). intros fl d6 _ W6.
  st ltac:(apply WP_hd_get). intros hd d7 _ W7.
  st ltac:(apply WP_zlift; [apply logD_inflate_hm| lia]). intros r d8 _ W8.
  destruct r as [[st' zr] hd'].
  st ltac:(apply WP_hd_put_sync). intros [] d9 _ W9.
  st ltac:(apply WP_hstore; [exact kB_inf| exact Hn| apply hb_inf| apply gz_inf]). intros [] d10 _ W10.
  st ltac:(apply WP_znote). intros [] d11 _ W11.
  st ltac:(apply WP_report). intros [] d12 _ W12.
  st ltac:(apply WP_note_counters). intros [] d13 _ W13.
  st ltac:(apply WP_note_msg). intros [] d14 _ W14.
  st ltac:(apply WP_report_ihdr). intros [] d15 _ W15.
  st ltac:(apply WP_keep; [exact KG| exact kB_raw| left; reflexivity]). intros [] d16 _ W16.
  unfold DslPrimD.ret. lf. exact I.
Qed.

 
Lemma op22_WP : KGZ_J -> WP 19 (z_stepD_allP 22) (fun _ => True).
Proof.
  intros KG k d0 d1 W1 Hk. unfold z_stepD_allP, z_stepD_all, op_inf_sync_r2.
  stwi KG. intros w d2 Hw W2.
  st ltac:(apply WP_tget). intros t d3 _ W3.
  destruct w as [[[[slot hn] z] st]|]; [| unfold DslPrimD.ret; lf; exact I].
  pose proof (Hw slot hn z st eq_refl) as Hn.
  destruct (negb (zt_in_ok t)); [unfold DslPrimD.ret; lf; exact I|].
  st ltac:(apply WP_stage). intros inb d4 _ W4.
  st ltac:(apply WP_zlift; [apply logD_sync| lia]). intros r d5 _ W5.
  destruct r as [st' zr].
  st ltac:(apply WP_hstore; [exact kB_inf| exact Hn| apply hb_inf| apply gz_inf]). intros [] d6 _ W6.
  st ltac:(apply WP_znote). intros [] d7 _ W7.
  st ltac:(apply WP_note_msg). intros [] d8 _ W8.
  unfold DslPrimD.ret. lf. exact I.
Qed.

 
Lemma op23_WP : KGZ_J -> WP 35 (z_stepD_allP 23) (fun _ => True).
Proof.
  intros KG k d0 d1 W1 Hk. unfold z_stepD_allP, z_stepD_all, op_inf_copy.
  stwi KG. intros w d2 Hw W2.
  destruct w as [[[[slot hn] z] st]|]; [| unfold DslPrimD.ret; lf; exact I].
  pose proof (Hw slot hn z st eq_refl) as Hn.
  st ltac:(apply WP_zalloc). intros ok d3 _ W3.
  destruct (negb ok); [unfold DslPrimD.ret; lf; exact I|].
  st ltac:(apply WP_zlift; [apply logD_icopy| lia]). intros r d4 _ W4.
  destruct r as [od rc].
  st ltac:(apply WP_znote). intros [] d5 _ W5.
  destruct od as [dd|]; [| unfold DslPrimD.ret; lf; exact I].
  destruct (rc =? Z_OK); [| unfold DslPrimD.ret; lf; exact I].
  st ltac:(apply WP_hput; [exact KG| exact kB_inf| exact Hn| apply hb_inf| apply gz_infS]).
  intros slot' d6 _ W6. unfold DslPrimD.ret. lf. exact I.
Qed.



Lemma op24_WP : KGZ_J -> WP 4 (z_stepD_allP 24) (fun _ => True).
Proof.
  intros KG k d0 d1 W1 Hk. unfold z_stepD_allP, z_stepD_all, op_inf_back.
  st ltac:(apply WP_choice). intros wbc d2 _ W2.
  st ltac:(apply WP_flag). intros prefeed d3 _ W3.
  st ltac:(apply WP_tget). intros t d4 _ W4.
  destruct (negb _); [unfold DslPrimD.ret; lf; exact I|].
  st ltac:(apply WP_stage). intros inb d5 _ W5.
  st ltac:(apply WP_zlift; [apply logD_backinit| lia]). intros r d6 _ W6.
  destruct r as [[os z1] rc0].
  destruct os as [st|].
  - destruct (negb (rc0 =? Z_OK)).
    + st ltac:(apply WP_znote). intros [] d7 _ W7. unfold DslPrimD.ret. lf. exact I.
    + st ltac:(apply WP_tget). intros t1 d7 _ W7. cbv zeta.
      st ltac:(apply WP_tput). intros [] d8 _ W8.
      st ltac:(apply WP_zlift; [apply logD_backend| lia]). intros e d9 _ W9.
      destruct e as [z2 rce].
      st ltac:(apply WP_znote). intros [] d10 _ W10.
      st ltac:(apply WP_znote). intros [] d11 _ W11.
      unfold DslPrimD.ret. lf. exact I.
  - st ltac:(apply WP_znote). intros [] d7 _ W7. unfold DslPrimD.ret. lf. exact I.
Qed.

 
 
 
Ltac adJ opW j := intros RUN d s (D & R & Hp);
  exact (WP_dinv j _ _ d (opW (DinvKeepGz.KGZ_J_of_run RUN)) ltac:(cbv [ARM_TICKS_MAX]; lia) D (DPRE_okg d Hp) R d s eq_refl).

Lemma ad_step_12 : GzCloseRunNoWf.gzclose_run_nowf_stmt -> keeps_dinv (fun d => dinv d /\ arm_room d /\ DPRE d) (z_stepD_allP 12).
Proof. adJ op12_WP 42. Qed.
Lemma ad_step_15 : GzCloseRunNoWf.gzclose_run_nowf_stmt -> keeps_dinv (fun d => dinv d /\ arm_room d /\ DPRE d) (z_stepD_allP 15).
Proof. adJ op15_WP 18. Qed.
Lemma ad_step_16 : GzCloseRunNoWf.gzclose_run_nowf_stmt -> keeps_dinv (fun d => dinv d /\ arm_room d /\ DPRE d) (z_stepD_allP 16).
Proof. adJ op16_WP 20. Qed.
Lemma ad_step_20 : GzCloseRunNoWf.gzclose_run_nowf_stmt -> keeps_dinv (fun d => dinv d /\ arm_room d /\ DPRE d) (z_stepD_allP 20).
Proof. adJ op20_WP 41. Qed.
Lemma ad_step_22 : GzCloseRunNoWf.gzclose_run_nowf_stmt -> keeps_dinv (fun d => dinv d /\ arm_room d /\ DPRE d) (z_stepD_allP 22).
Proof. adJ op22_WP 19. Qed.
Lemma ad_step_23 : GzCloseRunNoWf.gzclose_run_nowf_stmt -> keeps_dinv (fun d => dinv d /\ arm_room d /\ DPRE d) (z_stepD_allP 23).
Proof. adJ op23_WP 35. Qed.
Lemma ad_step_24 : GzCloseRunNoWf.gzclose_run_nowf_stmt -> keeps_dinv (fun d => dinv d /\ arm_room d /\ DPRE d) (z_stepD_allP 24).
Proof. adJ op24_WP 4. Qed.
