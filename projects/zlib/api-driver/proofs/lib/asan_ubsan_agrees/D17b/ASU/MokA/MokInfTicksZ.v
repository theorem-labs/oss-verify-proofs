                                                                                                                     
                                                                                                                     
                                                                                           
                                                                                                                      
                                                           
                                                                             
                                                                                 
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface InflateState Inflate InflateApi2 InflateHead
  InflateLeave.
Import -(notations) ZIface InflateState Inflate InflateApi2 InflateHead InflateLeave.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZLogFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZLiftFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZLogDefInit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZArmsInf3.
Import ListNotations.
Open Scope Z_scope.

                                                     
Lemma inf_leave_h_tick : forall t sc cf flush w,
  exists r g', inf_leave_h (ZHooksD.hooksD ZHooksD.req_fa ZHooksD.G0) flush w (ZLogDefInit.ggh t sc cf 0 [])
                 = Prog.MRet (r, g')
    /\ exists k, ZHooksD.zg_tick g' = ZLiftFacts.ticks k t /\ Z.of_nat k <= 1.
Proof.
  intros t sc cf flush [s c r]. unfold inf_leave_h. rewrite RESTORE_eq. cbn [w_s w_c w_r]. cbv zeta.
  match goal with |- context [match (if ?b then _ else _) with pair _ _ => _ end] => destruct b end; cbv beta iota.
  all: match goal with |- context [if ?b then updatewindow _ _ _ _ _ else _] => destruct b end.
                        
  all: try solve [
    rewrite (ZLogFacts.sbind_run _ _ (ZLogDefInit.ggh t sc cf 0 []) _ (ZLogDefInit.ggh t sc cf 0 [])) by reflexivity;
    cbv beta iota; unfold ZIface.sret;
    eexists _, _; split; [reflexivity| exists 0%nat; split; [reflexivity| lia]] ].
                                                         
  all: unfold ZIface.sbind at 1; rewrite (ZArmsInf3.updatewindow_ggh ZHooksD.req_fa t sc cf 0 []);
       match goal with |- context [match is_window_blk ?S with Some _ => _ | None => _ end] =>
         destruct (is_window_blk S) end;
       [| destruct (ZLogDefInit.ggr t sc cf 0) as [[b g]|]]; cbn [Prog.mbind fst snd]; unfold ZIface.sret.
  all: eexists _, _; split; [reflexivity|].
  all: first [ exists 0%nat; split; [reflexivity| lia] | exists 1%nat; split; [reflexivity| lia] ].
Qed.

                                                                                  
Lemma inflate_hm_ticks : forall st zc flush hd t sc cf a g,
  inflate_hm ivar_16 (ZHooksD.hooksD ZHooksD.req_fa ZHooksD.G0) st zc flush hd (ZHooksD.mkG t sc cf []) = Prog.MRet (a, g) ->
  exists k, ZHooksD.zg_tick g = ZLiftFacts.ticks k t /\ Z.of_nat k <= 1.
Proof.
  intros st zc flush hd t sc cf a g E. change (ZHooksD.mkG t sc cf []) with (ZLogDefInit.ggh t sc cf 0 []) in E.
  unfold inflate_hm in E. destruct (inflateStateCheck st); cbv beta iota zeta in E.
  { unfold ZIface.sret in E. injection E as _ <-. exists 0%nat. split; [reflexivity| lia]. }
  match type of E with context [inf_loop_h ?iv ?fl ?x] => destruct (inf_loop_h iv fl x) as [stop [w1 hd1]] end.
  cbv beta iota in E.
  destruct stop as [|rc].
  - destruct (inf_leave_h_tick t sc cf flush w1) as (r & g' & E1 & k & Hk & Hk1).
    unfold ZIface.sbind in E. rewrite E1 in E. cbn [Prog.mbind] in E. unfold ZIface.sret in E.
    injection E as _ <-. exists k. split; [exact Hk| exact Hk1].
  - unfold ZIface.sret in E. injection E as _ <-. exists 0%nat. split; [reflexivity| lia].
Qed.

                                                               
Lemma inflateSetDictionary_ticks : forall st zc dict t sc cf a g,
  inflateSetDictionary_m (ZHooksD.hooksD ZHooksD.req_fa ZHooksD.G0) st zc dict (ZHooksD.mkG t sc cf []) = Prog.MRet (a, g) ->
  exists k, ZHooksD.zg_tick g = ZLiftFacts.ticks k t /\ Z.of_nat k <= 1.
Proof.
  intros st zc dict t sc cf a g E. change (ZHooksD.mkG t sc cf []) with (ZLogDefInit.ggh t sc cf 0 []) in E.
  unfold inflateSetDictionary_m in E. cbv zeta in E.
  repeat (match type of E with context [if ?b then _ else _] => destruct b end; cbv beta iota in E).
  all: first
    [ (unfold ZIface.sret in E; injection E as _ <-; exists 0%nat; split; [reflexivity| lia])
    | (unfold ZIface.sbind in E; rewrite (ZArmsInf3.updatewindow_ggh ZHooksD.req_fa t sc cf 0 []) in E;
       destruct (is_window_blk st); [| destruct (ZLogDefInit.ggr t sc cf 0) as [[b g0]|]];
       cbn [Prog.mbind fst snd] in E; cbv beta iota in E; unfold ZIface.sret in E; injection E as _ <-;
       first [ exists 0%nat; split; [reflexivity| lia] | exists 1%nat; split; [reflexivity| lia] ]) ].
Qed.

                                                                    
Lemma inflateCopy_ticks : forall st t sc cf a g,
  Api14.inflateCopy14_m (ZHooksD.hooksD ZHooksD.req_fa ZHooksD.G0) st (ZHooksD.mkG t sc cf []) = Prog.MRet (a, g) ->
  exists k, ZHooksD.zg_tick g = ZLiftFacts.ticks k t /\ Z.of_nat k <= 2.
Proof.
                                                                                                         
  intros st t sc cf a g E. change (ZHooksD.mkG t sc cf []) with (ZLogDefInit.ggh t sc cf 0 []) in E.
  unfold Api14.inflateCopy14_m in E. destruct (inflateStateCheck st); cbv beta iota in E.
  { unfold ZIface.sret in E. injection E as _ <-. exists 0%nat. split; [reflexivity| lia]. }
  unfold ZIface.sbind at 1 in E. rewrite (ZLogDefInit.zalloc_ggh ZHooksD.req_fa t sc cf 0 []) in E.
  cbn [Prog.mbind fst snd] in E.
  destruct (ZLogDefInit.ggr t sc cf 0) as [[b gb]|]; cbv beta iota in E.
  2: { unfold ZIface.sret in E. injection E as _ <-. exists 1%nat. split; [reflexivity| lia]. }
  destruct (is_window_blk st) as [w|]; cbv beta iota in E.
  2: { unfold ZIface.sret in E. injection E as _ <-. exists 1%nat. split; [reflexivity| lia]. }
  unfold ZIface.sbind at 1 in E. rewrite (ZLogDefInit.zalloc_ggh ZHooksD.req_fa t sc cf 1 _) in E.
  cbn [Prog.mbind fst snd] in E.
  destruct (ZLogDefInit.ggr t sc cf 1) as [[b2 g2]|]; cbv beta iota in E.
  - unfold ZIface.sret in E. injection E as _ <-. exists 2%nat. split; [reflexivity| lia].
  - unfold ZIface.sbind in E. rewrite ZLogFacts.zfree_run in E. cbn [Prog.mbind fst snd] in E. cbv beta iota in E.
    unfold ZIface.sret in E. injection E as _ <-. exists 2%nat. split; [reflexivity| lia].
Qed.
