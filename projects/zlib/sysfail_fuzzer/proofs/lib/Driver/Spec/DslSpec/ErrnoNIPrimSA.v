(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslMonad DslPrimD ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ErrnoNI ErrnoNIKit ZArmsD ZArmsGen.
Import ListNotations.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ErrnoNIKit ErrnoNIPrim ErrnoNISA ErrnoNIKitSA.
Open Scope Z_scope.

#[local] Abbreviation DSA := (dstate AsanCtrl.aptr zt zobj).
#[local] Abbreviation MDPA := (DslMonad.MD ModelA.PStateA AsanCtrl.aptr zt zobj).

Lemma nst_sethA : forall d slot (h : handle zobj),
  ErrnoNISA.nstA d -> ErrnoNIPrim.pok (h_p h) -> ErrnoNISA.nstA (sd_h d (set_nthN slot (d_h d) h)).
Proof.
  intros d slot h Hn Hp (i & g & Hg & Hm & Ha). cbn in Hg.
  destruct (ErrnoNIPrim.nthN_set_nthN (d_h d) slot i h h_empty) as [E|E]; rewrite E in Hg.
  - apply Hn. exists i, g. auto.
  - apply Ha. exact (Hp g Hg Hm).
Qed.

Lemma md_rel2_splitA : forall {A : Type} (P : DSA -> Prop) (C : Prop) (Q : A -> DSA -> Prop) (c : MDPA A),
  (C -> ErrnoNISA.md_rel2A eq P Q c c) -> ErrnoNISA.md_rel2A eq (fun d => P d /\ C) Q c c.
Proof.
  intros A P C Q c H d1 d2 s Hd [E|[HP HC]].
  - pose proof (ErrnoNIKitSA.derr_eqe_eqA d1 d2 Hd E) as ->. apply ErrnoNIKit.teqR_refl. intros [|x]; cbn; [exact I|].
    split; [reflexivity|]. split; [reflexivity|]. split; [apply ErrnoNIKitSA.derr_reflA| left; reflexivity].
  - exact (H HC d1 d2 s Hd (or_intror HP)).
Qed.

Definition md_blindA {A : Type} (c : MDPA A) : Prop :=
  forall P : DSA -> Prop, ErrnoNIKitSA.slotpA P -> ErrnoNISA.md_rel2A eq P (fun _ => P) c c.

Lemma md_blind_rel2A : forall {A : Type} (c : MDPA A) (P : DSA -> Prop),
  md_blindA c -> ErrnoNIKitSA.slotpA P -> ErrnoNISA.md_rel2A eq P (fun _ => P) c c.
Proof. intros A c P H HP. exact (H P HP). Qed.

Lemma md_blind_errno_okA : forall {A : Type} (c : MDPA A), md_blindA c -> ErrnoNISA.md_errno_okA c.
Proof. intros A c H. exact (H _ ErrnoNIKitSA.nst_slotpA). Qed.

Lemma md_blind_retA : forall {A : Type} (a : A), md_blindA (DslMonad.retD a).
Proof. intros A a P HP. apply ErrnoNIKitSA.md_rel2_retA; auto. Qed.

Lemma md_blind_bindA : forall {A B : Type} (m : MDPA A) (f : A -> MDPA B),
  md_blindA m -> (forall a, md_blindA (f a)) -> md_blindA (DslMonad.bindD m f).
Proof.
  intros A B m f Hm Hf P HP. eapply ErrnoNIKitSA.md_rel2_bindA; [exact (Hm P HP)|]. intros a b <-. exact (Hf a P HP).
Qed.

Lemma md_blind_pureA : forall {A : Type} (f : DSA -> A * DSA), ErrnoNIKitSA.pure_blindA f -> md_blindA (DslMonad.pureD f).
Proof. intros A f Hf P HP. apply ErrnoNIKitSA.md_rel2_pure_blindA; assumption. Qed.

Lemma md_blind_modifyA : forall (f : DSA -> DSA), ErrnoNIKitSA.modify_blindA f -> md_blindA (DslMonad.modifyD f).
Proof. intros f Hf P HP. apply ErrnoNIKitSA.md_rel2_modify_blindA; assumption. Qed.

Lemma md_blind_liftPA : forall {A : Type} (m : Monad.M ModelA.PStateA A), md_blindA (DslMonad.liftP m).
Proof. intros A m P HP. apply ErrnoNIKitSA.md_rel2_liftPA. Qed.

Lemma md_blind_unrA : forall {A : Type}, md_blindA (@DslMonad.unrD ModelA.PStateA AsanCtrl.aptr zt zobj A).
Proof. intros A P HP. apply ErrnoNIKitSA.md_rel2_unrA. Qed.

Lemma md_blind_getA : forall {B : Type} (k : DSA -> MDPA B),
  (forall d e, k (ErrnoNIKitSA.feA e d) = k d) -> (forall d, md_blindA (k d)) -> md_blindA (DslMonad.bindD DslMonad.getD k).
Proof.
  intros B k Hk Hb P HP. apply ErrnoNIKitSA.md_rel2_get_blindA; [exact Hk|]. intros d.
  eapply ErrnoNIKitSA.md_rel2_monoA with (P := P) (RA := eq) (Q := fun _ => P); [exact (Hb d P HP)| | auto| auto].
  intros d' [_ H]. exact H.
Qed.

Ltac dsplitA :=
  repeat (first [ match goal with |- context [if ?c then _ else _] => destruct c end
                | match goal with |- context [match ?x with _ => _ end] => destruct x end ]; cbn).

Ltac pblindA := split; [intros ? ?; cbn; dsplitA; reflexivity| intros ?; cbn; dsplitA; split; reflexivity].

Section Prims.
  Variable L : dsl_limits.

  Lemma md_blind_u8A : md_blindA (@DslPrimD.dsl_u8 ModelA.PStateA AsanCtrl.aptr zt zobj).
  Proof. apply md_blind_pureA. pblindA. Qed.

  Lemma md_blind_u16A : md_blindA (@DslPrimD.dsl_u16 ModelA.PStateA AsanCtrl.aptr zt zobj).
  Proof.
    unfold DslPrimD.dsl_u16. apply md_blind_bindA; [exact md_blind_u8A|]. intros a.
    apply md_blind_bindA; [exact md_blind_u8A|]. intros b. apply md_blind_retA.
  Qed.

  Lemma md_blind_u32A : md_blindA (@DslPrimD.dsl_u32 ModelA.PStateA AsanCtrl.aptr zt zobj).
  Proof.
    unfold DslPrimD.dsl_u32. apply md_blind_bindA; [exact md_blind_u16A|]. intros a.
    apply md_blind_bindA; [exact md_blind_u16A|]. intros b. apply md_blind_retA.
  Qed.

  Lemma md_blind_u64A : md_blindA (@DslPrimD.dsl_u64 ModelA.PStateA AsanCtrl.aptr zt zobj).
  Proof.
    unfold DslPrimD.dsl_u64. apply md_blind_bindA; [exact md_blind_u32A|]. intros a.
    apply md_blind_bindA; [exact md_blind_u32A|]. intros b. apply md_blind_retA.
  Qed.

  Lemma md_blind_flagA : md_blindA (@DslPrimD.dsl_flag ModelA.PStateA AsanCtrl.aptr zt zobj).
  Proof.
    unfold DslPrimD.dsl_flag. apply md_blind_getA; [intros d e; reflexivity|]. intros d. cbv beta.
    apply md_blind_bindA.
    - destruct (d_nbits d =? 0).
      + apply md_blind_bindA; [exact md_blind_u8A|]. intros b. apply md_blind_modifyA.
        split; [intros d0 e; reflexivity| intros d0; split; reflexivity].
      + apply md_blind_retA.
    - intros []. apply md_blind_pureA. split; [intros d0 e; reflexivity| intros d0; split; reflexivity].
  Qed.

  Lemma md_blind_choiceA : forall n, md_blindA (@DslPrimD.dsl_choice ModelA.PStateA AsanCtrl.aptr zt zobj n).
  Proof. intros n. unfold DslPrimD.dsl_choice. apply md_blind_bindA; [exact md_blind_u8A|]. intros b. apply md_blind_retA. Qed.

  Lemma md_blind_boundedA : forall cap, md_blindA (@DslPrimD.dsl_bounded ModelA.PStateA AsanCtrl.aptr zt zobj L cap).
  Proof. intros cap. unfold DslPrimD.dsl_bounded. apply md_blind_bindA; [exact md_blind_u16A|]. intros x. apply md_blind_retA. Qed.

  Lemma md_blind_takeA : forall cap, md_blindA (@DslPrimD.dsl_take ModelA.PStateA AsanCtrl.aptr zt zobj L cap).
  Proof.
    intros cap. unfold DslPrimD.dsl_take. apply md_blind_bindA; [apply md_blind_boundedA|]. intros w.
    apply md_blind_pureA. split; [intros d e; reflexivity| intros d; split; reflexivity].
  Qed.

  Lemma md_blind_hget_rawA : forall kind, md_blindA (@DslPrimD.dsl_hget ModelA.PStateA AsanCtrl.aptr zt zobj L kind).
  Proof.
    intros kind. unfold DslPrimD.dsl_hget. apply md_blind_bindA; [apply md_blind_choiceA|]. intros start.
    apply md_blind_pureA. pblindA.
  Qed.

  
End Prims.

Lemma md_blind_fr_availA : md_blindA (@DslPrimD.fr_avail ModelA.PStateA AsanCtrl.aptr zt zobj).
Proof. apply md_blind_pureA. split; [intros d e; reflexivity| intros d; split; reflexivity]. Qed.

Lemma md_blind_get_cfgA : md_blindA (@DslPrimD.get_cfg ModelA.PStateA AsanCtrl.aptr zt zobj).
Proof. apply md_blind_pureA. split; [intros d e; reflexivity| intros d; split; reflexivity]. Qed.

Lemma md_blind_randA : md_blindA (@DslPrimD.dsl_rand ModelA.PStateA AsanCtrl.aptr zt zobj).
Proof. apply md_blind_pureA. split; [intros d e; reflexivity| intros d; split; reflexivity]. Qed.

Lemma md_blind_fillA : forall n, md_blindA (@DslPrimD.dsl_fill ModelA.PStateA AsanCtrl.aptr zt zobj n).
Proof. intros n. apply md_blind_pureA. pblindA. Qed.

Lemma md_blind_get_handlesA : md_blindA (@DslPrimD.get_handles ModelA.PStateA AsanCtrl.aptr zt zobj).
Proof. apply md_blind_pureA. split; [intros d e; reflexivity| intros d; split; reflexivity]. Qed.

Lemma md_blind_handle_atA : forall slot, md_blindA (@DslPrimD.handle_at ModelA.PStateA AsanCtrl.aptr zt zobj slot).
Proof. intros slot. apply md_blind_pureA. split; [intros d e; reflexivity| intros d; split; reflexivity]. Qed.

Lemma md_blind_get_liveA : md_blindA (@DslPrimD.get_live ModelA.PStateA AsanCtrl.aptr zt zobj).
Proof. apply md_blind_pureA. split; [intros d e; reflexivity| intros d; split; reflexivity]. Qed.

Lemma md_blind_foldA : forall bs, md_blindA (@DslPrimD.dsl_fold ModelA.PStateA AsanCtrl.aptr zt zobj bs).
Proof. intros bs. apply md_blind_modifyA. split; [intros d e; reflexivity| intros d; split; reflexivity]. Qed.

Section Arena.
  Variable dmalloc : Z -> Monad.M ModelA.PStateA (option AsanCtrl.aptr).
  Variable L : dsl_limits.

  Lemma md_blind_zallocA : forall n, md_blindA (@DslPrimD.dsl_zalloc ModelA.PStateA AsanCtrl.aptr zt zobj dmalloc L n).
  Proof.
    intros n. unfold DslPrimD.dsl_zalloc. apply md_blind_getA; [intros d e; reflexivity|]. intros d. cbv beta zeta.
    destruct (DSL_BUF_MAX L <? n)%N; [apply md_blind_retA|].
    destruct (DSL_LIVE_MAX L <? Z.to_N (d_live d) + (DSL_ARENA_HDR L + n))%N; [apply md_blind_retA|].
    apply md_blind_bindA; [apply md_blind_liftPA|]. intros [p|]; cbv beta iota; [| apply md_blind_unrA].
    apply md_blind_bindA; [apply md_blind_modifyA; split; [intros d0 e; reflexivity| intros d0; split; reflexivity]|].
    intros []. apply md_blind_retA.
  Qed.

  Lemma md_blind_dupA : forall p extra, md_blindA (@DslPrimD.dsl_dup ModelA.PStateA AsanCtrl.aptr zt zobj dmalloc L p extra).
  Proof.
    intros p extra. unfold DslPrimD.dsl_dup. cbv zeta.
    destruct ((DSL_BUF_MAX L <? lengthN p) || (DSL_BUF_MAX L <? extra) || (DSL_BUF_MAX L <? lengthN p + extra))%N%bool;
      [apply md_blind_retA|].
    apply md_blind_bindA; [apply md_blind_zallocA|]. intros ok. apply md_blind_retA.
  Qed.

  Lemma md_blind_cstrA : forall cap, md_blindA (@DslPrimD.dsl_cstr ModelA.PStateA AsanCtrl.aptr zt zobj dmalloc L cap).
  Proof. intros cap. unfold DslPrimD.dsl_cstr. apply md_blind_bindA; [apply md_blind_takeA|]. intros p. apply md_blind_dupA. Qed.

  Lemma md_blind_bufA : forall cap, md_blindA (@DslPrimD.dsl_buf ModelA.PStateA AsanCtrl.aptr zt zobj dmalloc L cap).
  Proof.
    intros cap. unfold DslPrimD.dsl_buf. apply md_blind_bindA; [apply md_blind_boundedA|]. intros n.
    apply md_blind_bindA; [apply md_blind_zallocA|]. intros [|]; cbv beta iota.
    - apply md_blind_bindA; [apply md_blind_fillA|]. intros bs. apply md_blind_retA.
    - apply md_blind_retA.
  Qed.
End Arena.

Section Output.
  Variables (get_so : ModelA.PStateA -> stdout_st) (set_so : stdout_st -> ModelA.PStateA -> ModelA.PStateA).
  Variable L : dsl_limits.

  Lemma md_blind_emitA : forall bs, md_blindA (@DslPrimD.emitD ModelA.PStateA AsanCtrl.aptr zt zobj get_so set_so bs).
  Proof. intros bs. apply md_blind_liftPA. Qed.

  Lemma md_blind_vnote_vA : forall fold line,
    md_blindA (@DslPrimD.dsl_vnote_v ModelA.PStateA AsanCtrl.aptr zt zobj get_so set_so L fold line).
  Proof.
    intros fold line. unfold DslPrimD.dsl_vnote_v. cbv zeta. apply md_blind_getA; [intros d e; reflexivity|]. intros d.
    cbv beta.
    apply md_blind_bindA; [apply md_blind_modifyA; split; [intros d0 e; reflexivity| intros d0; split; reflexivity]|].
    intros []. destruct (d_terse d); [apply md_blind_retA|].
    destruct (Z.of_N (DSL_OUT_MAX L) <? d_out_written d + zlength (DslPrimD.note_clip L line)); [apply md_blind_retA|].
    apply md_blind_bindA; [apply md_blind_modifyA; split; [intros d0 e; reflexivity| intros d0; split; reflexivity]|].
    intros []. apply md_blind_emitA.
  Qed.

  Lemma md_blind_noteA : forall line, md_blindA (@DslPrimD.dsl_note ModelA.PStateA AsanCtrl.aptr zt zobj get_so set_so L line).
  Proof. intros line. apply md_blind_vnote_vA. Qed.

  Lemma md_blind_vnoteA : forall line, md_blindA (@DslPrimD.dsl_vnote ModelA.PStateA AsanCtrl.aptr zt zobj get_so set_so L line).
  Proof. intros line. apply md_blind_vnote_vA. Qed.

  Lemma md_blind_reportA : forall what rc p, md_blindA (@DslPrimD.dsl_report ModelA.PStateA AsanCtrl.aptr zt zobj get_so set_so L what rc p).
  Proof. intros what rc p. apply md_blind_vnote_vA. Qed.

  Lemma md_blind_emit_rawA : forall bs, md_blindA (@DslPrimD.emit_raw ModelA.PStateA AsanCtrl.aptr zt zobj get_so set_so bs).
  Proof.
    intros bs. unfold DslPrimD.emit_raw.
    apply md_blind_bindA; [apply md_blind_modifyA; split; [intros d e; reflexivity| intros d; split; reflexivity]|].
    intros []. apply md_blind_emitA.
  Qed.

End Output.

Lemma md_blind_znoteA : forall get_so set_so l, md_blindA (@DslZlibDS.znote ModelA.PStateA AsanCtrl.aptr get_so set_so l).
Proof. intros get_so set_so l. exact (md_blind_noteA get_so set_so _ l). Qed.

Lemma md_blind_zreportA : forall get_so set_so what rc p,
  md_blindA (@DslZlibDS.zreport ModelA.PStateA AsanCtrl.aptr get_so set_so what rc p).
Proof. intros get_so set_so what rc p. exact (md_blind_reportA get_so set_so _ what rc p). Qed.

Lemma md_blind_tgetA : forall {B : Type} (k : zt -> MDPA B),
  (forall t e, k (zt_set_errno t e) = k t) -> (forall t, md_blindA (k t)) ->
  md_blindA (DslMonad.bindD (@DslPrimD.tget ModelA.PStateA AsanCtrl.aptr zt zobj) k).
Proof.
  intros B k Hk Hb.
  change (md_blindA (DslMonad.bindD DslMonad.getD (fun d : DSA => k (d_t d)))).
  apply md_blind_getA; [intros d e; exact (Hk (d_t d) e)|]. intros d. apply Hb.
Qed.

Lemma md_blind_tupdateA : forall (f : zt -> zt),
  (forall t e, f (zt_set_errno t e) = zt_set_errno (f t) e) -> (forall t, zt_errno (f t) = zt_errno t) ->
  md_blindA (DslMonad.bindD (@DslPrimD.tget ModelA.PStateA AsanCtrl.aptr zt zobj) (fun t => @DslPrimD.tput ModelA.PStateA AsanCtrl.aptr zt zobj (f t))).
Proof.
  intros f Hc He.
  change (md_blindA (DslMonad.bindD DslMonad.getD (fun d : DSA => DslMonad.modifyD (fun d0 : DSA => sd_t d0 (f (d_t d)))))).
  intros P HP d1 d2 s Hd Hea. apply ErrnoNIKitSA.derr_invA in Hd.
  set (e := zt_errno (d_t d2)) in Hd. clearbody e. subst d2.
  assert (Ht : f (d_t (ErrnoNIKitSA.feA e d1)) = zt_set_errno (f (d_t d1)) e) by exact (Hc (d_t d1) e).
  cbv beta delta [DslMonad.bindD DslMonad.getD DslMonad.modifyD DslMonad.retD Monad.mbind Monad.mret].
  cbn [ITree.ebind ITree.bind fst snd]. rewrite Ht. constructor. cbn [ErrnoNIKit.excR ErrnoNISA.mdleafA fst snd].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  destruct Hea as [E|HP1].
  - left. change (zt_errno (f (d_t d1)) = e). rewrite He. exact E.
  - right. eapply HP; [| exact HP1]. reflexivity.
Qed.

Lemma md_rel2_sethA : forall slot (h : handle zobj),
  ErrnoNISA.md_rel2A eq (fun d => ErrnoNISA.nstA d /\ ErrnoNIPrim.pok (h_p h)) (fun _ => ErrnoNISA.nstA)
    (DslMonad.modifyD (fun d : DSA => sd_h d (set_nthN slot (d_h d) h)))
    (DslMonad.modifyD (fun d : DSA => sd_h d (set_nthN slot (d_h d) h))).
Proof.
  intros slot h. apply ErrnoNIKitSA.md_rel2_modifyA. intros d1 d2 Hd He. apply ErrnoNIKitSA.derr_invA in Hd.
  set (e := zt_errno (d_t d2)) in Hd. clearbody e. subst d2.
  split; [reflexivity|]. destruct He as [E|[Hn Hp]]; [left; exact E| right; apply nst_sethA; assumption].
Qed.

Definition kokA (kill : Z -> option zobj -> Z -> MDPA unit) : Prop := forall k p n, ErrnoNISA.md_errno_okA (kill k p n).

Lemma md_errno_ok_hclearA : forall kill slot, kokA kill ->
  ErrnoNISA.md_errno_okA (@DslPrimD.dsl_hclear ModelA.PStateA AsanCtrl.aptr zt zobj kill slot).
Proof.
  intros kill slot Hk. unfold ErrnoNISA.md_errno_okA, DslPrimD.dsl_hclear.
  eapply ErrnoNIKitSA.md_rel2_bindA; [exact (md_blind_rel2A _ _ (md_blind_handle_atA slot) ErrnoNIKitSA.nst_slotpA)|].
  intros e e' <-. cbv beta. destruct (h_kind e =? 0).
  - apply ErrnoNIKitSA.md_rel2_retA; auto.
  - eapply ErrnoNIKitSA.md_rel2_bindA with (RA := eq) (Q := fun _ => ErrnoNISA.nstA).
    + eapply ErrnoNIKitSA.md_rel2_monoA; [exact (md_rel2_sethA slot h_empty)| | auto| auto].
      intros d H. split; [exact H|]. intros g E. cbn in E. discriminate E.
    + intros [] [] _. exact (Hk _ _ _).
Qed.

Lemma md_rel2_hputA : forall L kill kind p n, kokA kill ->
  ErrnoNISA.md_rel2A eq (fun d => ErrnoNISA.nstA d /\ ErrnoNIPrim.pok p) (fun _ => ErrnoNISA.nstA)
    (@DslPrimD.dsl_hput ModelA.PStateA AsanCtrl.aptr zt zobj L kill kind p n) (@DslPrimD.dsl_hput ModelA.PStateA AsanCtrl.aptr zt zobj L kill kind p n).
Proof.
  intros L kill kind p n Hk. apply md_rel2_splitA. intros Hp. unfold DslPrimD.dsl_hput.
  eapply ErrnoNIKitSA.md_rel2_bindA; [exact (md_blind_rel2A _ _ (md_blind_choiceA _) ErrnoNIKitSA.nst_slotpA)|].
  intros slot slot' <-.
  eapply ErrnoNIKitSA.md_rel2_bindA; [exact (md_errno_ok_hclearA kill slot Hk)|]. intros [] [] _.
  eapply ErrnoNIKitSA.md_rel2_bindA with (RA := eq) (Q := fun _ => ErrnoNISA.nstA).
  - eapply ErrnoNIKitSA.md_rel2_monoA; [exact (md_rel2_sethA slot {| h_kind := kind; h_p := p; h_n := n |})| | auto| auto].
    intros d H. split; [exact H| exact Hp].
  - intros [] [] _. apply ErrnoNIKitSA.md_rel2_retA; auto.
Qed.

Section ArmsD.
  Variable dmalloc : Z -> Monad.M ModelA.PStateA (option AsanCtrl.aptr).
  Variable dfree : AsanCtrl.aptr -> Monad.M ModelA.PStateA unit.

  Lemma md_errno_ok_killDA :
    (forall g, ErrnoNISA.md_errno_okA (@ZArmsD.zkillD_gz ModelA.PStateA AsanCtrl.aptr dmalloc dfree g)) ->
    kokA (DslZlibDS.z_killS (@ZArmsD.zkillD_def ModelA.PStateA AsanCtrl.aptr dmalloc dfree) (@ZArmsD.zkillD_inf ModelA.PStateA AsanCtrl.aptr dmalloc dfree)
                           (@ZArmsD.zkillD_gz ModelA.PStateA AsanCtrl.aptr dmalloc dfree)).
  Proof.
    intros Hg k p n. unfold DslZlibDS.z_killS. destruct p as [o|]; [destruct o|]; cbv beta iota;
      first [ apply Hg
            | (unfold ErrnoNISA.md_errno_okA, ZArmsD.zkillD_def, ZArmsD.zkillD_inf;
               eapply ErrnoNIKitSA.md_rel2_bindA; [apply ErrnoNIKitSA.zliftD_relA; exact ErrnoNIKitSA.nst_slotpA|];
               intros ? ? _; apply ErrnoNIKitSA.md_rel2_retA; auto)
            | (apply ErrnoNIKitSA.md_rel2_retA; auto) ].
  Qed.

End ArmsD.
