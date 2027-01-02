(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Deflate DeflateApi2.
Import -(notations) ZIface DeflateState InflateState Deflate DeflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DslSpec Require BlkApi.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BlkDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import BudKeepB.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section BlkWantS.
  Context {St ptr : Type}.
  #[local] Abbreviation DS := (dstate ptr zt zobj).
  #[local] Abbreviation MD := (DslMonad.MD St ptr zt zobj).
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  #[local] Abbreviation KILLD := (z_killS (zkillD_def dmalloc dfree) (zkillD_inf dmalloc dfree) (zkillD_gz dmalloc dfree)).
  #[local] Abbreviation DBLK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdRdiBlkDefU.dsk_blk.

   
  Lemma dblk_hrel : forall (d d' : DS), dblk d -> hrel d d' -> dblk d'.
  Proof using Type. intros d d' H R i z ds E. destruct (R i z ds E) as [j Ej]. exact (H j z ds Ej). Qed.
   
  Lemma dblk_set : forall (d : DS) i e, dblk d ->
    (forall z ds, h_p e = Some (ZO_def z ds) -> DBLK ds) -> dblk (sd_h d (set_nthN i (d_h d) e)).
  Proof using Type.
    intros d i e H He j z ds Hs. destruct d. cbn in Hs.
    destruct (nthN_set_nthN_cases d_h i j e h_empty) as [E|E]; rewrite E in Hs; [exact (He z ds Hs)| exact (H j z ds Hs)].
  Qed.
   
  Lemma KR_dblk : forall {A} (m : MD A), KR m -> dT dblk m (fun _ => dblk).
  Proof using Type.
    intros A m H. apply dT_at. intros d0 B0. eapply dT_conseq; [exact (H d0)| intros d ->; apply hrel_refl|].
    intros a d R. exact (dblk_hrel d0 d B0 R).
  Qed.

   
  Lemma dT_hget_blk : forall kind, dT dblk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hget (St:=St) (ptr:=ptr) Lz kind)
    (fun g d => dblk d /\ match g with Some (slot, e) => nthN slot (d_h d) h_empty = e | None => True end).
  Proof using Type.
    intros kind. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hget. eapply dT_bind; [apply KR_dblk, KH_KR, KH_choice| intros start].
    apply dT_pure. intros d Bd. destruct (hscan _ _ _ _ _ _); cbn; auto.
  Qed.

  Lemma dT_zlift_blk : forall {A} req garb (m : zhooks zghost -> SM zghost A) (R : A -> Prop),
    (forall t sc cf a g', m (hooksD req garb) (mkG t sc cf []) = Prog.MRet (a, g') -> R a) ->
    dT dblk (ZHooksD.zliftD dmalloc dfree req garb m) (fun a d => dblk d /\ R a).
  Proof using Type.
    intros A req garb m R HR. unfold ZHooksD.zliftD, DslPrimD.ret, DslPrimD.modify.
    apply dT_at. intros d0 B0.
    eapply (dT_bind _ _ _ (fun d1 d => d1 = d0 /\ d = d0)); [apply dT_get; intros d ->; split; reflexivity| intros d1].
    apply dT_at. intros d2 [-> ->].
    destruct (m _ _) as [[a g]|bs k|code|k] eqn:E; [| apply dT_unr ..].
    apply (dT_conseq _ dblk _ (fun a0 d => dblk d /\ R a0)); [| intros d Ed; subst d; exact B0| auto].
    eapply dT_bind; [apply (KR_dblk _ (KH_KR _ (KH_replay dmalloc dfree _)))| intros ?].
    eapply (dT_bind _ _ _ (fun _ => dblk)); [apply dT_modify; intros d Bd; eapply dblk_eqh; [exact Bd| reflexivity]| intros ?].
    apply dT_ret. intros d Bd. split; [exact Bd| exact (HR _ _ _ _ _ E)].
  Qed.

  Lemma dT_hput_blk : forall kind p n, (forall z ds, p = Some (ZO_def z ds) -> DBLK ds) ->
    dT dblk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hput (St:=St) Lz KILLD kind p n) (fun _ => dblk).
  Proof using Type.
    intros kind p n Hp. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hput, DslPrimD.ret, DslPrimD.modify.
    eapply dT_bind; [apply KR_dblk, KH_KR, KH_choice| intros slot].
    eapply dT_bind; [apply KR_dblk, KR_hclear| intros ?].
    eapply (dT_bind _ _ _ (fun _ => dblk)); [| intros ?; apply dT_ret; auto].
    apply dT_modify. intros d Bd. apply dblk_set; [exact Bd|]. cbn. intros z ds E. exact (Hp z ds E).
  Qed.

  Lemma dT_hstore_blk : forall slot kind p n, (forall z ds, p = ZO_def z ds -> DBLK ds) ->
    dT dblk (hstore (St:=St) (ptr:=ptr) slot kind p n) (fun _ => dblk).
  Proof using Type.
    intros slot kind p n Hp. unfold hstore, DslPrimD.modify. apply dT_modify. intros d Bd.
    apply dblk_set; [exact Bd|]. cbn. intros z ds E. injection E as E. exact (Hp z ds E).
  Qed.

   
   
  Definition WK (w : option defh) : Prop :=
    match w with Some (_, _, _, ds) => DBLK ds | None => True end.

  Lemma dT_want_def_blk :
    dT dblk (want_def dmalloc dfree get_so set_so) (fun w d => dblk d /\ WK w).
  Proof using Type.
    unfold want_def, DslPrimD.ret, znote. cbv zeta.
    eapply dT_bind; [apply dT_hget_blk| intros g]. destruct g as [[slot e]|].
    - apply dT_at. intros d0 [Bd Es]. destruct (h_p e) as [[bs|bs|z ds|z st|g|fd]|] eqn:He;    
        apply dT_ret; intros d Ed; subst d; split; try exact Bd; cbn [WK]; try exact I.
      subst e. exact (Bd slot z ds He).
    - apply dT_pre_and. intros _.
      eapply dT_bind; [apply KR_dblk, KH_KR, KH_zalloc| intros ok]. destruct (negb ok); [apply dT_ret; cbn [WK]; auto|].
      repeat (eapply dT_bind; [apply KR_dblk, KH_KR, KH_choice| intros ?]).
      eapply dT_bind; [eapply (dT_zlift_blk _ _ _ (fun a => forall ds, fst a = Some ds -> DBLK ds));
                         intros xt xsc xcf xa xg xE xds;
                         first [ exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DslSpec.BlkApi.blk_init2_run xt xsc xcf _ _ _ _ _ _ xa xg xds xE)
                               | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DslSpec.BlkApi.blk_init2_14_run xt xsc xcf _ _ _ _ _ _ xa xg xds xE) ]
                      | intros r].
      apply dT_pre_and. intros Hr. destruct r as [os zr]. cbn [fst] in Hr.
      eapply dT_bind; [apply KR_dblk, KH_KR, KH_note| intros ?].
      destruct os as [ds|]; [| apply dT_ret; cbn [WK]; auto]. destruct (zr_rc zr =? Z_OK); [| apply dT_ret; cbn [WK]; auto].
      pose proof (Hr ds eq_refl) as H0.
      eapply dT_bind; [apply dT_hput_blk; intros z' ds' E; injection E as _ <-; exact H0| intros slot].
      apply dT_ret. intros d Bd. split; [exact Bd| cbn [WK]; exact H0].
  Qed.
End BlkWantS.
