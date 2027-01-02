(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD ZLiftFacts.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS SysState.
Import ListNotations.
Open Scope Z_scope.



Fixpoint gz_events_ok (t : Z) (own granted : list N) (es : list ZHooksD.zev) : Prop :=
  match es with
  | [] => True
  | ZHooksD.ZA b _ :: es' => b = Z.to_N t /\ gz_events_ok (DslBytes.m32 (t + 1)) own (b :: granted) es'
  | ZHooksD.ZD i :: es' => i = t /\ gz_events_ok (DslBytes.m32 (t + 1)) own granted es'
  | ZHooksD.ZF b :: es' => (In b own \/ In b granted) /\ gz_events_ok t own granted es'
  end.
 
Fixpoint gz_ntick (es : list ZHooksD.zev) : nat :=
  match es with [] => O | ZHooksD.ZF _ :: es' => gz_ntick es' | _ :: es' => S (gz_ntick es') end.
 
Fixpoint gz_granted (es : list ZHooksD.zev) : list N :=
  match es with [] => [] | ZHooksD.ZA b _ :: es' => b :: gz_granted es' | _ :: es' => gz_granted es' end.
Fixpoint gz_freed (es : list ZHooksD.zev) : list N :=
  match es with [] => [] | ZHooksD.ZF b :: es' => b :: gz_freed es' | _ :: es' => gz_freed es' end.




Fixpoint gz_rem1 (b : N) (l : list N) : list N :=
  match l with [] => [] | x :: l' => if N.eqb x b then l' else x :: gz_rem1 b l' end.
Definition gz_kept (own : list N) (es : list ZHooksD.zev) : list N :=
  fold_left (fun live e => match e with
                           | ZHooksD.ZA b _ => live ++ [b]
                           | ZHooksD.ZF b => gz_rem1 b live
                           | ZHooksD.ZD _ => live
                           end) es own.
Lemma gz_kept_app : forall own es1 es2, gz_kept own (es1 ++ es2) = gz_kept (gz_kept own es1) es2.
Proof. intros own es1 es2. unfold gz_kept. apply fold_left_app. Qed.


Fixpoint gz_peak (cur : Z) (es : list ZHooksD.zev) : Z :=
  match es with
  | [] => cur
  | ZHooksD.ZA _ _ :: es' => Z.max cur (gz_peak (cur + 1) es')
  | ZHooksD.ZF _ :: es' => Z.max cur (gz_peak (cur - 1) es')
  | ZHooksD.ZD _ :: es' => Z.max cur (gz_peak cur es')
  end.



Definition gz_runS {A : Type} (n j : Z) (garb : Z -> Z -> Z)
    (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) (own : list N) (R : A -> list N -> Prop) : Prop :=
  forall gh, ZHooksS.gs_log gh = [] -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
    exists a gh', m (ZHooksS.hooksS garb) gh = Prog.MRet (a, gh')
      /\ ZHooksS.gs_sched32 gh' = ZHooksS.gs_sched32 gh /\ ZHooksS.gs_cfg gh' = ZHooksS.gs_cfg gh
      /\ gz_events_ok (ZHooksS.gs_tick gh) own [] (rev (ZHooksS.gs_log gh'))
      /\ ZHooksS.gs_tick gh' = ZLiftFacts.ticks (gz_ntick (ZHooksS.gs_log gh')) (ZHooksS.gs_tick gh)
      /\ Z.of_nat (gz_ntick (ZHooksS.gs_log gh')) <= n
      /\ Forall ZLiftFacts.req_okT (ZHooksS.gs_log gh')
      /\ gz_peak 0 (rev (ZHooksS.gs_log gh')) <= j
      /\ SysState.sys_wf (ZHooksS.gs_sys gh')
      /\ R a (gz_kept own (rev (ZHooksS.gs_log gh'))).



Definition gz_totalS {A : Type} (garb : Z -> Z -> Z)
    (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) : Prop :=
  forall gh, ZHooksS.gs_log gh = [] ->
    exists a gh', m (ZHooksS.hooksS garb) gh = Prog.MRet (a, gh') /\ Forall ZLiftFacts.req_okT (ZHooksS.gs_log gh').
