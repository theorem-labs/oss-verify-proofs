(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState GzStateS ZHooksS GzqS GzqM GzFlushM GzSeekM GzOpenM GzDopenM
     GzBufferS GzSetparamsM GzWrite_m GzPut_m GzPrintf_m GzErrorS StrError GzCloseM GzReadM GzReadFuel GzRdOpsM GzGetsM GzRdSFuel.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts DslMonad DslPrimD ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen OIdef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGzqS ArmsGz4951S GzCfgArmsS GzOpenArmS GzWriteArmS GzPutArmsS
     GzPrintfArmS GzCloseArmS GzReadArmS GzRdArmsS GzGetsArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SysWfKeepD EaKeepD.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Class ReadRule := good : GzStateS.gzst -> Prop.

Module Table.
Section WithReadRule.
  Context `{rule : ReadRule}.
Section Logic.
  Context {St ptr : Type}.
  #[local] Abbreviation DS := (dstate ptr zt zobj).
  #[local] Abbreviation MD := (DslMonad.MD St ptr zt zobj).

  Definition eag (h : list (handle zobj)) : Prop :=
    forall i g, h_p (nthN i h h_empty) = Some (ZO_gz g) -> GzStateS.gz_mode g = GzStateS.GZ_READ -> good g.
  Definition KEA {A} (m : MD A) : Prop := KHQ (fun h _ => eag h) m.
   
  Definition keeps_ea {A} (P : DS -> Prop) (m : MD A) : Prop := dT P m (fun _ d => eag (d_h d)).

  Lemma keeps_ea_of_KEA : forall {A} (P : DS -> Prop) (m : MD A), (forall d, P d -> eag (d_h d)) -> KEA m -> keeps_ea P m.
  Proof. intros A P m HP H. eapply dT_conseq; [exact H| exact HP| auto]. Qed.

   
  Lemma eag_set : forall h i e, eag h ->
    (forall g, h_p e = Some (ZO_gz g) -> GzStateS.gz_mode g = GzStateS.GZ_READ -> good g) -> eag (set_nthN i h e).
  Proof.
    intros h i e H He j g Hs M.
    destruct (nthN_set_nthN_cases h i j e h_empty) as [E|E]; rewrite E in Hs; [exact (He g Hs M)| exact (H j g Hs M)].
  Qed.
   
  Lemma eag_clear : forall h i, eag h -> eag (set_nthN i h h_empty).
  Proof. intros h i H. apply eag_set; [exact H| intros g Hg; discriminate Hg]. Qed.
  Lemma KEA_modify_set : forall i (e : DS -> handle zobj),
    (forall d g, h_p (e d) = Some (ZO_gz g) -> GzStateS.gz_mode g = GzStateS.GZ_READ -> good g) ->
    KEA (modifyD (fun d => sd_h d (set_nthN i (d_h d) (e d)))).
  Proof. intros i e He. apply KHQ_modify_set. intros d H. apply eag_set; [exact H| apply He]. Qed.
End Logic.
Section Sites.
  Context {St ptr : Type}.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  #[local] Abbreviation KILL := (z_killS (zkillD_def dmalloc dfree) (zkillD_inf dmalloc dfree) (zkillD_gz dmalloc dfree)).

   
  Lemma KEA_kill : forall kind p n, KEA (KILL kind p n).
  Proof. intros kind p n. apply KHQ_of_KH; [intros h S S' H; exact H| apply KH_kill]. Qed.

   
  Lemma KEA_hclear : forall slot, KEA (dsl_hclear (St:=St) KILL slot).
  Proof.
    intros slot. unfold dsl_hclear, DslPrimD.ret, DslPrimD.modify.
    apply KHQ_bind; [apply KHQ_of_KHS, KHS_handle_at| intros e].
    apply KHQ_if; [apply KHQ_ret|].
    apply KHQ_bind; [apply (KEA_modify_set slot (fun _ => h_empty)); cbn; intros _ g Hg; discriminate Hg| intros _].
    apply KEA_kill.
  Qed.

   
  Lemma KEA_hput : forall (L : dsl_limits) kind p n,
    (forall g, p = Some (ZO_gz g) -> GzStateS.gz_mode g = GzStateS.GZ_READ -> good g) ->
    KEA (dsl_hput (St:=St) L KILL kind p n).
  Proof.
    intros L kind p n Hp. unfold dsl_hput, DslPrimD.ret, DslPrimD.modify.
    apply KHQ_bind; [apply KHQ_of_KHS, KHS_choice| intros slot].
    apply KHQ_bind; [apply KEA_hclear| intros _].
    apply KHQ_bind; [apply (KEA_modify_set slot (fun _ => {| h_kind := kind; h_p := p; h_n := n |})); cbn;
                     intros _ g Hg M; exact (Hp g Hg M)| intros _].
    apply KHQ_ret.
  Qed.

   
  Lemma KEA_hdrop : forall (L : dsl_limits) kind, KEA (dsl_hdrop (St:=St) L KILL kind).
  Proof.
    intros L kind. unfold dsl_hdrop, DslPrimD.ret.
    apply KHQ_bind; [apply KHQ_of_KHS, KHS_choice| intros start].
    apply KHQ_bind; [apply KHQ_get| intros d].
    destruct (hscan _ _ _ _ _ _); [| apply KHQ_ret].
    apply KHQ_bind; [apply KEA_hclear| intros _]. apply KHQ_ret.
  Qed.
End Sites.
Definition eaR (g : GzStateS.gzst) : Prop :=
  GzStateS.gz_mode g = GzStateS.GZ_READ -> good g.
 
Definition opq (r : option GzStateS.gzst) : Prop :=
  forall g, r = Some g -> good g.
 
Definition eares {A} (Q : A -> Prop) (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) : Prop :=
  forall garb gh a gh', m (ZHooksS.hooksS garb) gh = Prog.MRet (a, gh') -> Q a.
 
Definition eakeep {A} (g : GzStateS.gzst) (out : A -> GzStateS.gzst)
    (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) : Prop :=
  eaR g -> forall garb gh a gh', m (ZHooksS.hooksS garb) gh = Prog.MRet (a, gh') -> eaR (out a).

Section Tools.
  Context {St ptr : Type}.
  #[local] Abbreviation DS := (dstate ptr zt zobj).
  #[local] Abbreviation MD := (DslMonad.MD St ptr zt zobj).
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.

   
  Lemma dT_pre_constE : forall {A} (m : MD A) (P : DS -> Prop) (C : Prop) Q,
    (C -> dT P m Q) -> dT (fun d => P d /\ C) m Q.
  Proof. intros A m P C Q H d s [HP HC]. exact (H HC d s HP). Qed.

   
  Lemma KEA_ret : forall {A} (a : A), KEA (St:=St) (ptr:=ptr) (retD a).
  Proof. intros A a. apply KHQ_ret. Qed.
  Lemma KEA_bind : forall {A B} (m : MD A) (f : A -> MD B), KEA m -> (forall a, KEA (f a)) -> KEA (bindD m f).
  Proof. intros A B m f Hm Hf. apply KHQ_bind; assumption. Qed.
  Lemma KEA_if : forall {A} (b : bool) (m1 m2 : MD A), KEA m1 -> KEA m2 -> KEA (if b then m1 else m2).
  Proof. intros A [|] m1 m2 H1 H2; assumption. Qed.
  Lemma KEA_of_KHS : forall {A} (m : MD A), KHS m -> KEA m.
  Proof. intros A m H. apply KHQ_of_KHS. exact H. Qed.
  Lemma KEA_of_KH : forall {A} (m : MD A), KH m -> KEA m.
  Proof. intros A m H. apply KHQ_of_KH; [intros h S S' E; exact E| exact H]. Qed.

   
  Lemma EA_hget : forall (L : dsl_limits) kind,
    dT (fun d : DS => eag (d_h d)) (dsl_hget (St:=St) (ptr:=ptr) (T:=zt) (H:=zobj) L kind)
       (fun w d => eag (d_h d) /\ forall slot e g, w = Some (slot, e) -> h_p e = Some (ZO_gz g) -> eaR g).
  Proof.
    intros L kind. unfold dsl_hget.
    eapply dT_bind with (R := fun _ (d : DS) => eag (d_h d)); [apply KEA_of_KHS, KHS_choice| intros start].
    apply dT_pure. intros d H.
    destruct (hscan _ _ _ _ _ _) as [slot|]; cbn [fst snd]; split; try exact H.
    - intros slot' e g E He. injection E as <- <-. exact (H slot g He).
    - intros slot' e g E. discriminate E.
  Qed.

   
  Lemma EA_lift : forall {A} garb (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) (out : A -> GzStateS.gzst) (C : Prop),
    (C -> forall garb' gh a gh', m (ZHooksS.hooksS garb') gh = Prog.MRet (a, gh') -> eaR (out a)) -> C ->
    dT (fun d : DS => eag (d_h d)) (ZHooksS.zliftS (St:=St) (ptr:=ptr) dmalloc dfree garb m)
       (fun a d => eag (d_h d) /\ eaR (out a)).
  Proof.
    intros A garb m out C Hm HC. unfold ZHooksS.zliftS, DslPrimD.ret, DslPrimD.modify.
    apply dT_at. intros d0 E0.
    eapply dT_bind with (R := fun d (d' : DS) => d = d0 /\ d' = d0); [apply dT_get; intros d ->; split; reflexivity|].
    intros d. apply dT_at. intros d1 [-> ->].
    destruct (m (ZHooksS.hooksS garb) (ZHooksS.gs0 d0)) as [[a gh']|bs k|code|k] eqn:Erun; [| apply dT_unr ..].
    pose proof (Hm HC garb (ZHooksS.gs0 d0) a gh' Erun) as Ea.
    eapply dT_bind with (R := fun _ (d' : DS) => d_h d' = d_h d0).
    - eapply dT_conseq; [exact (KH_replay dmalloc dfree _ (d_h d0))| intros d ->; reflexivity| auto].
    - intros _. eapply dT_bind with (R := fun _ (d' : DS) => eag (d_h d')).
      + apply dT_modify. intros d E. destruct d. cbn in E |- *. rewrite E. exact E0.
      + intros _. apply dT_ret. intros d Hd. split; [exact Hd| exact Ea].
  Qed.

   
  Lemma EA_lift_Q : forall {A} garb (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) (Q : A -> Prop),
    eares Q m ->
    dT (fun d : DS => eag (d_h d)) (ZHooksS.zliftS (St:=St) (ptr:=ptr) dmalloc dfree garb m) (fun a d => eag (d_h d) /\ Q a).
  Proof.
    intros A garb m Q Hm. unfold ZHooksS.zliftS, DslPrimD.ret, DslPrimD.modify.
    apply dT_at. intros d0 E0.
    eapply dT_bind with (R := fun d (d' : DS) => d = d0 /\ d' = d0); [apply dT_get; intros d ->; split; reflexivity|].
    intros d. apply dT_at. intros d1 [-> ->].
    destruct (m (ZHooksS.hooksS garb) (ZHooksS.gs0 d0)) as [[a gh']|bs k|code|k] eqn:Erun; [| apply dT_unr ..].
    pose proof (Hm garb (ZHooksS.gs0 d0) a gh' Erun) as Ea.
    eapply dT_bind with (R := fun _ (d' : DS) => d_h d' = d_h d0).
    - eapply dT_conseq; [exact (KH_replay dmalloc dfree _ (d_h d0))| intros d ->; reflexivity| auto].
    - intros _. eapply dT_bind with (R := fun _ (d' : DS) => eag (d_h d')).
      + apply dT_modify. intros d E. destruct d. cbn in E |- *. rewrite E. exact E0.
      + intros _. apply dT_ret. intros d Hd. split; [exact Hd| exact Ea].
  Qed.

   
  Lemma EA_set_gz : forall slot kind g n, eaR g ->
    KEA (modifyD (St:=St) (fun d : DS => sd_h d (set_nthN slot (d_h d) {| h_kind := kind; h_p := Some (ZO_gz g); h_n := n |}))).
  Proof. intros slot kind g n Eg. apply KEA_modify_set. cbn. intros _ g' Hg'. injection Hg' as <-. exact Eg. Qed.

   
  Lemma KHS_gz_extrasD : forall k, KHS (gz_extrasD (St:=St) (ptr:=ptr) k).
  Proof.
    induction k as [|k IH]; intros h S; cbn [gz_extrasD]; try unfold DslPrimD.ret;
      repeat first [apply KHSa_of, KHS_choice | apply KHSa_of, IH | khs_step].
  Qed.
  Lemma KHS_gz_modeD : KHS (gz_modeD (St:=St) (ptr:=ptr)).
  Proof.
    intros h S. unfold gz_modeD. try unfold DslPrimD.ret. cbv zeta.
    repeat first [apply KHSa_of, KHS_choice | apply KHSa_of, KHS_gz_extrasD | khs_step].
  Qed.

   
  Lemma EA_hstore : forall slot kind g n, eaR g ->
    KEA (ZArmsGen.hstore (St:=St) (ptr:=ptr) slot kind (ZO_gz g) n).
  Proof. intros slot kind g n Eg. unfold ZArmsGen.hstore, DslPrimD.modify. apply KEA_modify_set. cbn. intros _ g' Hg'. injection Hg' as <-. exact Eg. Qed.
End Tools.

 
Ltac kea_frame :=
  first [ apply KEA_ret
        | apply KEA_of_KHS; first [apply KHS_note | apply KHS_report | apply KHS_vnote_v | apply KHS_tget]
        | apply KEA_bind; [| intros ?]
        | apply KEA_if ].

 
 
 
Section Gzq.
  Context {St ptr : Type}.
  #[local] Abbreviation DS := (dstate ptr zt zobj).
  #[local] Abbreviation MD := (DslMonad.MD St ptr zt zobj).
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
   
  Hypothesis EK_gzclearerr : forall g, eakeep g (fun g' => g') (fun hk => GzqM.gzclearerr_hm hk g).
  Hypothesis EK_gzdirect : forall g, eakeep g snd (fun hk => GzqM.gzdirect_hm hk g).

   
  Lemma EA_gzq_handle :
    dT (fun d : DS => eag (d_h d)) (ArmsGzqS.gzq_handle (St:=St) (ptr:=ptr))
       (fun h d => eag (d_h d) /\ forall slot n g, h = Some (slot, n, g) -> eaR g).
  Proof.
    unfold ArmsGzqS.gzq_handle, DslPrimD.ret.
    eapply dT_bind; [apply EA_hget| intros w].
    apply dT_pre_constE. intros Fw.
    destruct w as [[slot e]|].
    - destruct (h_p e) as [o|] eqn:He; [destruct o|];
        apply dT_ret; intros d Hd; (split; [exact Hd|]); intros slot' n' g' E; try discriminate E.
      injection E as <- <- <-. exact (Fw slot e _ eq_refl He).
    - apply dT_ret. intros d Hd. split; [exact Hd| intros slot' n' g' E; discriminate E].
  Qed.

  #[local] Ltac gzq_start :=
    eapply dT_bind; [apply EA_gzq_handle|
      let h := fresh "h" in intros h; apply dT_pre_constE; let Fh := fresh "Fh" in intros Fh;
      destruct h as [[[?slot ?n] ?g]|]; [| apply KEA_ret]].

  Lemma KEA_op52 : KEA (ArmsGzqS.op_gz_tell (St:=St) (ptr:=ptr) get_so set_so).
  Proof. unfold ArmsGzqS.op_gz_tell, znote, DslPrimD.ret. gzq_start. cbv zeta. repeat kea_frame. Qed.
  Lemma KEA_op53 : KEA (ArmsGzqS.op_gz_offset dmalloc dfree get_so set_so).
  Proof.
    unfold ArmsGzqS.op_gz_offset, znote, DslPrimD.ret. gzq_start.
    apply KEA_bind; [| intros r; repeat kea_frame].
    destruct (GzqS.gz_valid g); [apply KEA_of_KH, KH_zliftS| apply KEA_ret].
  Qed.
  Lemma KEA_op54 : KEA (ArmsGzqS.op_gz_eof (St:=St) (ptr:=ptr) get_so set_so).
  Proof. unfold ArmsGzqS.op_gz_eof, znote, DslPrimD.ret. gzq_start. repeat kea_frame. Qed.
  Lemma KEA_op55 : KEA (ArmsGzqS.op_gz_direct dmalloc dfree get_so set_so).
  Proof.
    unfold ArmsGzqS.op_gz_direct, znote, DslPrimD.ret. gzq_start. pose proof (Fh slot n g eq_refl) as Eg.
    eapply dT_bind with (R := fun rg (d : DS) => eag (d_h d) /\ eaR (snd rg));
      [apply (EA_lift dmalloc dfree _ _ snd (eaR g)); [apply EK_gzdirect| exact Eg]| intros [r g1]].
    apply dT_pre_constE. intros E1. cbn [snd] in E1.
    apply KEA_bind; [apply EA_hstore; exact E1| intros _]. repeat kea_frame.
  Qed.
  Lemma KEA_op56 : KEA (ArmsGzqS.op_gz_clearerr dmalloc dfree get_so set_so).
  Proof.
    unfold ArmsGzqS.op_gz_clearerr, znote, DslPrimD.ret. gzq_start. pose proof (Fh slot n g eq_refl) as Eg.
    eapply dT_bind with (R := fun g1 (d : DS) => eag (d_h d) /\ eaR g1);
      [apply (EA_lift dmalloc dfree _ _ (fun g' => g') (eaR g)); [apply EK_gzclearerr| exact Eg]| intros g1].
    apply dT_pre_constE. intros E1.
    apply KEA_bind; [apply EA_hstore; exact E1| intros _]. repeat kea_frame.
  Qed.
  Lemma KEA_op57 : KEA (ArmsGzqS.op_gz_error (St:=St) (ptr:=ptr) get_so set_so).
  Proof.
    unfold ArmsGzqS.op_gz_error, znote, zreport, DslPrimD.ret. gzq_start. cbv zeta.
    repeat first [kea_frame | lazymatch goal with |- KEA (match ?x with _ => _ end) => destruct x end].
  Qed.
End Gzq.

 
Ltac ea_hget :=
  eapply dT_bind; [apply EA_hget|
    let w := fresh "w" in intros w; apply dT_pre_constE; let Fw := fresh "Fw" in intros Fw].
 
Ltac ea_frames :=
  repeat (apply KEA_bind; [apply KEA_of_KHS; first [apply KHS_choice | apply KHS_u16 | apply KHS_u32 | apply KHS_flag
                                                   | apply KHS_cstr | apply KHS_tget | apply KHS_gz_modeD | apply KHS_hget]
                          | intros ?]).
 
Ltac ea_run_store EK :=
  match goal with Fw : forall slot e g, Some (?sl, ?ee) = Some (slot, e) -> _ -> _, He : h_p ?ee = Some (ZO_gz ?gg) |- _ =>
    let Eg := fresh "Eg" in pose proof (Fw sl ee gg eq_refl He) as Eg end;
  eapply dT_bind with (R := fun rg (d : dstate _ zt zobj) => eag (d_h d) /\ eaR (snd rg));
    [eapply EA_lift; [apply EK| eassumption]| let r := fresh "r" in let g1 := fresh "g1" in intros [r g1]];
  apply dT_pre_constE; let E1 := fresh "E1" in intros E1; cbn [snd] in E1;
  apply KEA_bind;
    [first [apply EA_hstore; exact E1
           | try unfold GzWriteArmS.gzw_hstore; try unfold GzPutArmsS.gz_hstore; try unfold GzPrintfArmS.gz_hstore;
             try unfold DslPrimD.modify; apply EA_set_gz; exact E1]
    | intros _];
  repeat kea_frame.

 
 
 
Section Gz4951.
  Context {St ptr : Type}.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  Hypothesis EK_gzflush : forall g fl, eakeep g snd (fun hk => GzFlushM.gzflush_m hk g fl).
  Hypothesis EK_gzseek : forall g off wh, eakeep g snd (fun hk => GzSeekM.gzseek_m hk g off wh).
  Hypothesis EK_gzrewind : forall g, eakeep g snd (fun hk => GzSeekM.gzrewind_m hk g).

  Lemma KEA_op49 : KEA (ArmsGz4951S.op_gz_flush dmalloc dfree get_so set_so).
  Proof.
    unfold ArmsGz4951S.op_gz_flush, znote, DslPrimD.ret. ea_hget. ea_frames. cbv zeta.
    destruct w as [[slot e]|]; [| apply KEA_ret].
    destruct (h_p e) as [o|] eqn:He; [destruct o|]; try apply KEA_ret. ea_run_store EK_gzflush.
  Qed.
  Lemma KEA_op50 : KEA (ArmsGz4951S.op_gz_seek dmalloc dfree get_so set_so).
  Proof.
    unfold ArmsGz4951S.op_gz_seek, znote, DslPrimD.ret. ea_hget. ea_frames. cbv zeta.
    destruct w as [[slot e]|]; [| apply KEA_ret].
    destruct (h_p e) as [o|] eqn:He; [destruct o|]; try apply KEA_ret. ea_run_store EK_gzseek.
  Qed.
  Lemma KEA_op51 : KEA (ArmsGz4951S.op_gz_rewind dmalloc dfree get_so set_so).
  Proof.
    unfold ArmsGz4951S.op_gz_rewind, znote, DslPrimD.ret. ea_hget. cbv zeta.
    destruct w as [[slot e]|]; [| apply KEA_ret].
    destruct (h_p e) as [o|] eqn:He; [destruct o|]; try apply KEA_ret. ea_run_store EK_gzrewind.
  Qed.
End Gz4951.

 
 
 
Section Gz58.
  Context {St ptr : Type}.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).

  Lemma KEA_op58 : KEA (GzCloseArmS.op_gz_close dmalloc dfree get_so set_so).
  Proof.
    unfold GzCloseArmS.op_gz_close, znote, DslPrimD.ret. ea_hget. ea_frames. cbv zeta.
    destruct w as [[slot e]|]; [| apply KEA_ret].
    destruct (h_p e) as [o|] eqn:He; [destruct o|]; try apply KEA_ret.
    apply KEA_bind; [| intros r].
    { apply KEA_of_KH. unfold GzCloseArmS.gzc_call, DslPrimD.ret. repeat first [apply KH_zliftS | apply KH_ret | apply KH_if]. }
    apply KEA_bind; [| intros _].
    { apply KEA_if; [| apply KEA_ret]. unfold DslZlibS.forget_slot, DslPrimD.modify.
      apply (KEA_modify_set slot (fun _ => h_empty)). cbn. intros _ g' Hg'. discriminate Hg'. }
    repeat kea_frame.
  Qed.
End Gz58.

 
 
 
Section Gz3538.
  Context {St ptr : Type}.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  Variable strerror_m : Z -> list Z.
  Variable gz_error_h :
    forall {G : Type}, ZHooksS.gzhooks G -> GzStateS.gzst -> Z -> option (list Z) -> ZIface.SM G GzStateS.gzst.
  Hypothesis EK_gzopen : forall path mode, eares opq (fun hk => GzOpenM.gzopen_m hk path mode).
  Hypothesis EK_gzdopen : forall fd mode, eares opq (fun hk => GzDopenM.gzdopen_m hk fd mode).
  Hypothesis EK_gzbuffer : forall g sz, eaR g -> eaR (snd (GzBufferS.gzbuffer_m g sz)).
  Hypothesis EK_gzsetparams : forall g level strategy,
    eakeep g snd (fun hk => GzSetparamsM.gzsetparams_m hk (gz_error_h hk) strerror_m g level strategy).

   
  Ltac ea_open EK :=
    eapply dT_bind with (R := fun r (d : dstate _ zt zobj) => eag (d_h d) /\ opq r);
      [apply EA_lift_Q; apply EK| let r := fresh "r" in intros r];
    apply dT_pre_constE; let Er := fresh "Er" in intros Er;
    repeat (apply KEA_bind; [apply KEA_of_KHS; first [apply KHS_tget | apply KHS_note] | intros ?]);
    match goal with |- KEA (match ?r with _ => _ end) => destruct r as [?g|] end; [| apply KEA_ret];
    apply KEA_bind; [apply KEA_hput; intros ?g' ?E ?M; injection E as <-; apply Er; reflexivity| intros _]; apply KEA_ret.

  Lemma KEA_op35 : KEA (GzOpenArmS.op_gz_open dmalloc dfree get_so set_so).
  Proof.
    unfold GzOpenArmS.op_gz_open, znote, DslPrimD.ret.
    apply KEA_bind; [apply KEA_of_KHS, KHS_cstr| intros pc].
    destruct pc as [l|]; [| apply KEA_ret]. cbv zeta.
    apply KEA_bind; [apply KEA_of_KHS, KHS_gz_modeD| intros [mode rw]].
    ea_open EK_gzopen.
  Qed.
  Lemma KEA_op36 : KEA (GzCfgArmsS.op_gz_dopen dmalloc dfree get_so set_so).
  Proof.
    unfold GzCfgArmsS.op_gz_dopen, znote, DslPrimD.ret.
    apply KEA_bind; [apply KEA_of_KHS, KHS_choice| intros src].
    apply KEA_bind; [| intros fdo].
    { apply KEA_of_KHS. intros h S. cbv zeta.
      repeat first [apply KHSa_of, KHS_choice | apply KHSa_of, KHS_hget | khs_step]. }
    destruct fdo as [fd|]; [| apply KEA_ret].
    apply KEA_bind; [apply KEA_of_KHS, KHS_gz_modeD| intros [mode rw]].
    ea_open EK_gzdopen.
  Qed.
  Lemma KEA_op37 : KEA (GzCfgArmsS.op_gz_buffer (St:=St) (ptr:=ptr) get_so set_so).
  Proof.
    unfold GzCfgArmsS.op_gz_buffer, znote, DslPrimD.ret. ea_hget. ea_frames. cbv zeta.
    destruct w as [[slot e]|]; [| apply KEA_ret].
    destruct (h_p e) as [o|] eqn:He; [destruct o|]; try apply KEA_ret.
    pose proof (Fw slot e _ eq_refl He) as Eg.
    match goal with |- context [GzBufferS.gzbuffer_m ?gg ?sz] =>
      pose proof (EK_gzbuffer gg sz Eg) as E1; destruct (GzBufferS.gzbuffer_m gg sz) as [r g1] end.
    cbn [snd] in E1.
    apply KEA_bind; [unfold DslPrimD.modify; apply EA_set_gz; exact E1| intros _]. repeat kea_frame.
  Qed.
  Lemma KEA_op38 : KEA (GzCfgArmsS.op_gz_setparams dmalloc dfree get_so set_so strerror_m (@gz_error_h)).
  Proof.
    unfold GzCfgArmsS.op_gz_setparams, znote, DslPrimD.ret. ea_hget. ea_frames. cbv zeta.
    destruct w as [[slot e]|]; [| apply KEA_ret].
    destruct (h_p e) as [o|] eqn:He; [destruct o|]; try apply KEA_ret. ea_run_store EK_gzsetparams.
  Qed.
End Gz3538.

 
 
 
Section Gz4448.
  Context {St ptr : Type}.
  #[local] Abbreviation ZMD := (DslMonad.MD St ptr zt zobj).
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  Variable stageD : N -> Z -> ZMD (list Z).
  Variable sc_io_addr : Z.
  Hypothesis KHS_stageV : forall cap kind, KHS (stageD cap kind).
  Hypothesis EK_gzwrite : forall g a src len,
    eakeep g snd (fun hk => GzWrite_m.gzwrite_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g a src len).
  Hypothesis EK_gzfwrite : forall g a src size nitems, eakeep g snd (fun hk => GzPut_m.gzfwrite_m hk g a src size nitems).
  Hypothesis EK_gzputc : forall g a c, eakeep g snd (fun hk => GzPut_m.gzputc_m hk g a c).
  Hypothesis EK_gzputs : forall g a str, eakeep g snd (fun hk => GzPut_m.gzputs_m hk g a str).
  Hypothesis EK_gzprintf : forall g fmt args, eakeep g snd (fun hk => GzPrintf_m.gzprintf_x hk g fmt args).

  Lemma KEA_op44 : KEA (GzWriteArmS.op_gz_write dmalloc dfree get_so set_so stageD sc_io_addr).
  Proof.
    unfold GzWriteArmS.op_gz_write, GzWriteArmS.gzw_of, znote, DslPrimD.ret. ea_hget.
    apply KEA_bind; [apply KEA_of_KHS, KHS_stageV| intros ?]. apply KEA_bind; [apply KEA_of_KHS, KHS_flag| intros ?]. cbv zeta.
    destruct w as [[slot e]|]; [| apply KEA_ret].
    destruct (h_p e) as [o|] eqn:He; [destruct o|]; try apply KEA_ret. ea_run_store EK_gzwrite.
  Qed.
  Lemma KEA_op45 : KEA (GzPutArmsS.op_gz_fwrite dmalloc dfree get_so set_so stageD sc_io_addr).
  Proof.
    unfold GzPutArmsS.op_gz_fwrite, GzPutArmsS.gz_of, znote, DslPrimD.ret. ea_hget.
    apply KEA_bind; [apply KEA_of_KHS, KHS_stageV| intros ?]. apply KEA_bind; [apply KEA_of_KHS, KHS_choice| intros ?]. apply KEA_bind; [apply KEA_of_KHS, KHS_flag| intros ?]. cbv zeta.
    destruct w as [[slot e]|]; [| apply KEA_ret].
    destruct (h_p e) as [o|] eqn:He; [destruct o|]; try apply KEA_ret. ea_run_store EK_gzfwrite.
  Qed.
  Lemma KEA_op46 : KEA (GzPutArmsS.op_gz_putc dmalloc dfree get_so set_so).
  Proof.
    unfold GzPutArmsS.op_gz_putc, GzPutArmsS.gz_of, znote, DslPrimD.ret. ea_hget.
    apply KEA_bind; [apply KEA_of_KHS, KHS_u16| intros ?]. cbv zeta.
    destruct w as [[slot e]|]; [| apply KEA_ret].
    destruct (h_p e) as [o|] eqn:He; [destruct o|]; try apply KEA_ret. ea_run_store EK_gzputc.
  Qed.
  Lemma KEA_op47 : KEA (GzPutArmsS.op_gz_puts dmalloc dfree get_so set_so).
  Proof.
    unfold GzPutArmsS.op_gz_puts, GzPutArmsS.gz_of, znote, DslPrimD.ret. ea_hget.
    apply KEA_bind; [apply KEA_of_KHS, KHS_cstr| intros ?]. cbv zeta.
    destruct w as [[slot e]|]; [| apply KEA_ret].
    destruct (h_p e) as [o|] eqn:He; [destruct o|]; try apply KEA_ret.
    match goal with |- KEA (match ?so with _ => _ end) => destruct so as [cs|]; [| apply KEA_ret] end.
    cbv zeta. ea_run_store EK_gzputs.
  Qed.
  Lemma KEA_op48 : KEA (GzPrintfArmS.op_gz_printf dmalloc dfree get_so set_so).
  Proof.
    unfold GzPrintfArmS.op_gz_printf, GzPrintfArmS.gz_of, znote, DslPrimD.ret. ea_hget.
    apply KEA_bind; [apply KEA_of_KHS, KHS_choice| intros ?]. apply KEA_bind; [apply KEA_of_KHS, KHS_u32| intros ?]. apply KEA_bind; [apply KEA_of_KHS, KHS_cstr| intros ?]. apply KEA_bind; [apply KEA_of_KHS, KHS_u16| intros ?]. cbv zeta.
    destruct w as [[slot e]|]; [| apply KEA_ret].
    destruct (h_p e) as [o|] eqn:He; [destruct o|]; try apply KEA_ret.
    match goal with |- KEA (match ?so with _ => _ end) => destruct so as [cs|]; [| apply KEA_ret] end.
    cbv zeta. ea_run_store EK_gzprintf.
  Qed.
End Gz4448.

 
 
 
Section Gz3943.
  Context {St ptr : Type}.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  #[local] Abbreviation strerr := StrError.strerror_m.
  #[local] Abbreviation fuelS := GzReadM.GZ_RD_FUEL.
  #[local] Abbreviation look := (fun G => @GzReadFuel.rd_look strerr G).
  #[local] Abbreviation decomp := (fun G => @GzReadFuel.rd_decomp strerr fuelS G).
  Hypothesis EK_gzread : forall len g, eakeep g snd (fun hk => GzReadM.gzread_m strerr (@GzErrorS.gz_error_h)
    (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr fuelS) hk fuelS (GzRdSFuel.GZ_RD_SFUEL g) fuelS len g).
  Hypothesis EK_gzfread : forall size nitems g, eakeep g snd (fun hk => GzRdOpsM.gzfread_m strerr (@GzErrorS.gz_error_h)
    look decomp hk fuelS (GzRdSFuel.GZ_RD_SFUEL g) fuelS size nitems g).
  Hypothesis EK_gzgetc : forall g, eakeep g snd (fun hk => GzRdOpsM.gzgetc_m strerr (@GzErrorS.gz_error_h)
    look decomp hk fuelS (GzRdSFuel.GZ_RD_SFUEL g) fuelS g).
  Hypothesis EK_gzgetc_macro : forall g, eakeep g snd (fun hk => GzRdOpsM.gzgetc_macro_m strerr (@GzErrorS.gz_error_h)
    look decomp hk fuelS (GzRdSFuel.GZ_RD_SFUEL g) fuelS g).
  Hypothesis EK_gzungetc : forall c g, eakeep g snd (fun hk => GzRdOpsM.gzungetc_m strerr (@GzErrorS.gz_error_h)
    look decomp hk (GzRdSFuel.GZ_RD_SFUEL g) fuelS c g).
  Hypothesis EK_gzgets : forall len g, eakeep g snd (fun hk => GzGetsM.gzgets_m strerr (@GzErrorS.gz_error_h)
    (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr fuelS) hk (GzRdSFuel.GZ_RD_SFUEL g) fuelS len g).

   
  Lemma KEA_keep : forall kind p, KEA (ZArmsD.keepD (St:=St) (ptr:=ptr) dmalloc dfree kind p).
  Proof.
    intros kind p. unfold ZArmsD.keepD, DslPrimD.ret. destruct p as [|x p]; [apply KEA_ret|]. cbv zeta.
    apply KEA_bind; [apply KEA_of_KHS, KHS_dup| intros q]. destruct q as [bs|]; [| apply KEA_ret].
    apply KEA_bind; [| intros _; apply KEA_ret].
    apply KEA_hput. intros g E. unfold DslZlibS.obj_of_kind in E. destruct (kind =? K_ZBUF); discriminate E.
  Qed.

  Lemma KEA_op39 : KEA (GzReadArmS.op_gz_read dmalloc dfree get_so set_so).
  Proof.
    unfold GzReadArmS.op_gz_read, znote, zreport, DslPrimD.ret. ea_hget.
    apply KEA_bind; [apply KEA_of_KHS, KHS_bounded| intros ?]. apply KEA_bind; [apply KEA_of_KHS, KHS_flag| intros keepit].
    cbv zeta. destruct w as [[slot e]|]; [| apply KEA_ret].
    destruct (h_p e) as [o|] eqn:He; [destruct o|]; try apply KEA_ret.
    pose proof (Fw slot e _ eq_refl He) as Eg.
    eapply dT_bind with (R := fun rg (d : dstate _ zt zobj) => eag (d_h d) /\ eaR (snd rg));
      [eapply EA_lift; [apply EK_gzread| exact Eg]| intros [[r bytes] g1]].
    apply dT_pre_constE. intros E1. cbn [snd] in E1.
    apply KEA_bind; [apply EA_hstore; exact E1| intros _].
    apply KEA_bind; [apply KEA_of_KHS, KHS_note| intros _].
    apply KEA_bind; [| intros _; apply KEA_ret].
    apply KEA_if; [| apply KEA_ret].
    apply KEA_bind; [apply KEA_of_KHS, KHS_report| intros _].
    apply KEA_if; [apply KEA_keep| apply KEA_ret].
  Qed.

  Lemma KEA_op40 : KEA (GzRdArmsS.op_gz_fread dmalloc dfree get_so set_so strerr (@GzErrorS.gz_error_h) look decomp).
  Proof.
    unfold GzRdArmsS.op_gz_fread, GzRdArmsS.gz_of, znote, zreport, DslPrimD.ret. ea_hget.
    apply KEA_bind; [apply KEA_of_KHS, KHS_choice| intros ?]. apply KEA_bind; [apply KEA_of_KHS, KHS_bounded| intros ?].
    apply KEA_bind; [apply KEA_of_KHS, KHS_flag| intros ?]. cbv zeta.
    destruct w as [[slot e]|]; [| apply KEA_ret].
    destruct (h_p e) as [o|] eqn:He; [destruct o|]; try apply KEA_ret.
    pose proof (Fw slot e _ eq_refl He) as Eg.
    eapply dT_bind with (R := fun rg (d : dstate _ zt zobj) => eag (d_h d) /\ eaR (snd rg));
      [eapply EA_lift; [apply EK_gzfread| exact Eg]| intros [[r bytes] g1]].
    apply dT_pre_constE. intros E1. cbn [snd] in E1.
    apply KEA_bind; [apply EA_hstore; exact E1| intros _]. repeat kea_frame.
  Qed.

  Lemma KEA_op41 : KEA (GzRdArmsS.op_gz_getc dmalloc dfree get_so set_so strerr (@GzErrorS.gz_error_h) look decomp).
  Proof.
    unfold GzRdArmsS.op_gz_getc, GzRdArmsS.gz_of, znote, DslPrimD.ret. ea_hget.
    apply KEA_bind; [apply KEA_of_KHS, KHS_choice| intros v]. cbv zeta.
    destruct w as [[slot e]|]; [| apply KEA_ret].
    destruct (h_p e) as [o|] eqn:He; [destruct o|]; try apply KEA_ret.
    pose proof (Fw slot e _ eq_refl He) as Eg.
    destruct (v =? 0)%N;
      (eapply dT_bind with (R := fun rg (d : dstate _ zt zobj) => eag (d_h d) /\ eaR (snd rg));
        [eapply EA_lift; [first [apply EK_gzgetc_macro | apply EK_gzgetc]| exact Eg]| intros [c g1]];
       apply dT_pre_constE; intros E1; cbn [snd] in E1;
       apply KEA_bind; [apply EA_hstore; exact E1| intros _]; repeat kea_frame).
  Qed.

  Lemma KEA_op42 : KEA (GzRdArmsS.op_gz_ungetc dmalloc dfree get_so set_so strerr (@GzErrorS.gz_error_h) look decomp).
  Proof.
    unfold GzRdArmsS.op_gz_ungetc, GzRdArmsS.gz_of, znote, DslPrimD.ret. ea_hget.
    apply KEA_bind; [apply KEA_of_KHS, KHS_bounded| intros ?]. cbv zeta.
    destruct w as [[slot e]|]; [| apply KEA_ret].
    destruct (h_p e) as [o|] eqn:He; [destruct o|]; try apply KEA_ret.
    pose proof (Fw slot e _ eq_refl He) as Eg.
    eapply dT_bind with (R := fun rg (d : dstate _ zt zobj) => eag (d_h d) /\ eaR (snd rg));
      [eapply EA_lift; [apply EK_gzungetc| exact Eg]| intros [r g1]].
    apply dT_pre_constE. intros E1. cbn [snd] in E1.
    apply KEA_bind; [apply EA_hstore; exact E1| intros _]. repeat kea_frame.
  Qed.

  Lemma KEA_op43 : KEA (GzGetsArmS.op_gz_gets dmalloc dfree get_so set_so).
  Proof.
    unfold GzGetsArmS.op_gz_gets, znote, zreport, DslPrimD.ret. ea_hget.
    apply KEA_bind; [apply KEA_of_KHS, KHS_bounded| intros ?]. cbv zeta.
    destruct w as [[slot e]|]; [| apply KEA_ret].
    destruct (h_p e) as [o|] eqn:He; [destruct o|]; try apply KEA_ret.
    pose proof (Fw slot e _ eq_refl He) as Eg.
    eapply dT_bind with (R := fun rg (d : dstate _ zt zobj) => eag (d_h d) /\ eaR (snd rg));
      [eapply EA_lift; [apply EK_gzgets| exact Eg]| intros [out g1]].
    apply dT_pre_constE. intros E1. cbn [snd] in E1.
    apply KEA_bind; [apply EA_hstore; exact E1| intros _].
    apply KEA_bind; [apply KEA_of_KHS, KHS_note| intros _].
    destruct out as [l|]; repeat kea_frame.
  Qed.
End Gz3943.


End WithReadRule.
End Table.
