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
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).

 
 
 
 
Definition gnst (g : GzStateS.gzst) : Prop := GzStateS.gz_mode g = GzStateS.GZ_READ -> GzStateS.gz_again g = 0.

 
Definition pok (p : option zobj) : Prop := forall g, p = Some (ZO_gz g) -> gnst g.

 
Definition hlink (w : option (N * handle zobj)) (d : DS) : Prop :=
  forall slot e, w = Some (slot, e) -> e = nthN slot (d_h d) h_empty.

Lemma nst_hlink : forall d slot e g,
  ErrnoNIKit.nst d -> e = nthN slot (d_h d) h_empty -> h_p e = Some (ZO_gz g) -> gnst g.
Proof.
  intros d slot e g Hn -> Hp Hm. destruct (Z.eq_dec (GzStateS.gz_again g) 0) as [E|E]; [exact E|].
  exfalso. apply Hn. exists slot, g. auto.
Qed.

Lemma nthN_set_nthN : forall {A : Type} (l : list A) (n i : N) (v dflt : A),
  nthN i (set_nthN n l v) dflt = nthN i l dflt \/ nthN i (set_nthN n l v) dflt = v.
Proof.
  intros A l. induction l as [|x t IH]; intros n i v dflt; cbn; [left; reflexivity|].
  destruct (n =? 0)%N; cbn; destruct (i =? 0)%N; auto.
Qed.

Lemma hset_scan_cases : forall (hs hs' : list (handle zobj)) kind is_old newp n,
  hset_scan hs kind is_old newp n = Some hs' ->
  forall i, nthN i hs' h_empty = nthN i hs h_empty \/ nthN i hs' h_empty = {| h_kind := kind; h_p := newp; h_n := n |}.
Proof.
  intros hs. induction hs as [|e t IH]; intros hs' kind is_old newp n Hs i; cbn in Hs; [discriminate Hs|].
  destruct ((h_kind e =? kind) && is_old (h_p e))%bool.
  - injection Hs as <-. cbn. destruct (i =? 0)%N; auto.
  - destruct (hset_scan t kind is_old newp n) as [t'|] eqn:E; [| discriminate Hs].
    injection Hs as <-. cbn. destruct (i =? 0)%N; [left; reflexivity|]. exact (IH t' kind is_old newp n E (N.pred i)).
Qed.

Lemma nst_seth : forall d slot (h : handle zobj),
  ErrnoNIKit.nst d -> pok (h_p h) -> ErrnoNIKit.nst (sd_h d (set_nthN slot (d_h d) h)).
Proof.
  intros d slot h Hn Hp (i & g & Hg & Hm & Ha). cbn in Hg.
  destruct (nthN_set_nthN (d_h d) slot i h h_empty) as [E|E]; rewrite E in Hg.
  - apply Hn. exists i, g. auto.
  - apply Ha. exact (Hp g Hg Hm).
Qed.

Lemma nst_hset : forall d hs' kind is_old newp n,
  hset_scan (d_h d) kind is_old newp n = Some hs' -> ErrnoNIKit.nst d -> pok newp -> ErrnoNIKit.nst (sd_h d hs').
Proof.
  intros d hs' kind is_old newp n Hs Hn Hp (i & g & Hg & Hm & Ha). cbn in Hg.
  destruct (hset_scan_cases _ _ _ _ _ _ Hs i) as [E|E]; rewrite E in Hg.
  - apply Hn. exists i, g. auto.
  - cbn in Hg. apply Ha. exact (Hp g Hg Hm).
Qed.

 
 
 
 
Lemma md_rel2_split : forall {A : Type} (P : DS -> Prop) (C : Prop) (Q : A -> DS -> Prop) (c : MDP A),
  (C -> ErrnoNIKit.md_rel2 eq P Q c c) -> ErrnoNIKit.md_rel2 eq (fun d => P d /\ C) Q c c.
Proof.
  intros A P C Q c H d1 d2 s Hd [E|[HP HC]].
  - pose proof (ErrnoNIKit.derr_eqe_eq d1 d2 Hd E) as ->. apply ErrnoNIKit.teqR_refl. intros [|x]; cbn; [exact I|].
    split; [reflexivity|]. split; [reflexivity|]. split; [apply ErrnoNIKit.derr_refl| left; reflexivity].
  - exact (H HC d1 d2 s Hd (or_intror HP)).
Qed.

Lemma gs_rel_refl : forall g, ErrnoNIKit.gs_rel g g.
Proof. intros [t s c y e l]. reflexivity. Qed.

 
Lemma sm_rel2_same : forall {A : Type} (Q : A -> Prop) (m : ZIface.SM ZHooksS.zgS A), ErrnoNIKit.sm_rel2 False Q m m.
Proof.
  intros A Q m g1 g2 Hg [E|[]]. pose proof (ErrnoNIKit.gs_rel_eq g1 g2 Hg E) as ->.
  destruct (m g1) as [[a g]| | |]; cbn; auto. split; [reflexivity|]. split; [apply gs_rel_refl| left; reflexivity].
Qed.

 
 
 
Definition md_blind {A : Type} (c : MDP A) : Prop :=
  forall P : DS -> Prop, ErrnoNIKit.slotp P -> ErrnoNIKit.md_rel2 eq P (fun _ => P) c c.

Lemma md_blind_rel2 : forall {A : Type} (c : MDP A) (P : DS -> Prop),
  md_blind c -> ErrnoNIKit.slotp P -> ErrnoNIKit.md_rel2 eq P (fun _ => P) c c.
Proof. intros A c P H HP. exact (H P HP). Qed.

Lemma md_blind_errno_ok : forall {A : Type} (c : MDP A), md_blind c -> ErrnoNIKit.md_errno_ok c.
Proof. intros A c H. exact (H _ ErrnoNIKit.nst_slotp). Qed.

Lemma md_blind_ret : forall {A : Type} (a : A), md_blind (DslMonad.retD a).
Proof. intros A a P HP. apply ErrnoNIKit.md_rel2_ret; auto. Qed.

Lemma md_blind_bind : forall {A B : Type} (m : MDP A) (f : A -> MDP B),
  md_blind m -> (forall a, md_blind (f a)) -> md_blind (DslMonad.bindD m f).
Proof.
  intros A B m f Hm Hf P HP. eapply ErrnoNIKit.md_rel2_bind; [exact (Hm P HP)|]. intros a b <-. exact (Hf a P HP).
Qed.

Lemma md_blind_pure : forall {A : Type} (f : DS -> A * DS), ErrnoNIKit.pure_blind f -> md_blind (DslMonad.pureD f).
Proof. intros A f Hf P HP. apply ErrnoNIKit.md_rel2_pure_blind; assumption. Qed.

Lemma md_blind_modify : forall (f : DS -> DS), ErrnoNIKit.modify_blind f -> md_blind (DslMonad.modifyD f).
Proof. intros f Hf P HP. apply ErrnoNIKit.md_rel2_modify_blind; assumption. Qed.

Lemma md_blind_liftP : forall {A : Type} (m : Monad.M PState A), md_blind (DslMonad.liftP m).
Proof. intros A m P HP. apply ErrnoNIKit.md_rel2_liftP. Qed.

Lemma md_blind_unr : forall {A : Type}, md_blind (@DslMonad.unrD PState bptr zt zobj A).
Proof. intros A P HP. apply ErrnoNIKit.md_rel2_unr. Qed.

Lemma md_blind_get : forall {B : Type} (k : DS -> MDP B),
  (forall d e, k (ErrnoNIKit.fe e d) = k d) -> (forall d, md_blind (k d)) -> md_blind (DslMonad.bindD DslMonad.getD k).
Proof.
  intros B k Hk Hb P HP. apply ErrnoNIKit.md_rel2_get_blind; [exact Hk|]. intros d.
  eapply ErrnoNIKit.md_rel2_mono with (P := P) (RA := eq) (Q := fun _ => P); [exact (Hb d P HP)| | auto| auto].
  intros d' [_ H]. exact H.
Qed.

 
Ltac dsplit :=
  repeat (first [ match goal with |- context [if ?c then _ else _] => destruct c end
                | match goal with |- context [match ?x with _ => _ end] => destruct x end ]; cbn).

Ltac pblind := split; [intros ? ?; cbn; dsplit; reflexivity| intros ?; cbn; dsplit; split; reflexivity].

 
 
 
Section Prims.
  Variable L : dsl_limits.

  Lemma md_blind_u8 : md_blind (@DslPrimD.dsl_u8 PState bptr zt zobj).
  Proof. apply md_blind_pure. pblind. Qed.

  Lemma md_blind_u16 : md_blind (@DslPrimD.dsl_u16 PState bptr zt zobj).
  Proof.
    unfold DslPrimD.dsl_u16. apply md_blind_bind; [exact md_blind_u8|]. intros a.
    apply md_blind_bind; [exact md_blind_u8|]. intros b. apply md_blind_ret.
  Qed.

  Lemma md_blind_u32 : md_blind (@DslPrimD.dsl_u32 PState bptr zt zobj).
  Proof.
    unfold DslPrimD.dsl_u32. apply md_blind_bind; [exact md_blind_u16|]. intros a.
    apply md_blind_bind; [exact md_blind_u16|]. intros b. apply md_blind_ret.
  Qed.

  Lemma md_blind_u64 : md_blind (@DslPrimD.dsl_u64 PState bptr zt zobj).
  Proof.
    unfold DslPrimD.dsl_u64. apply md_blind_bind; [exact md_blind_u32|]. intros a.
    apply md_blind_bind; [exact md_blind_u32|]. intros b. apply md_blind_ret.
  Qed.

  Lemma md_blind_flag : md_blind (@DslPrimD.dsl_flag PState bptr zt zobj).
  Proof.
    unfold DslPrimD.dsl_flag. apply md_blind_get; [intros d e; reflexivity|]. intros d. cbv beta.
    apply md_blind_bind.
    - destruct (d_nbits d =? 0).
      + apply md_blind_bind; [exact md_blind_u8|]. intros b. apply md_blind_modify.
        split; [intros d0 e; reflexivity| intros d0; split; reflexivity].
      + apply md_blind_ret.
    - intros []. apply md_blind_pure. split; [intros d0 e; reflexivity| intros d0; split; reflexivity].
  Qed.

  Lemma md_blind_choice : forall n, md_blind (@DslPrimD.dsl_choice PState bptr zt zobj n).
  Proof. intros n. unfold DslPrimD.dsl_choice. apply md_blind_bind; [exact md_blind_u8|]. intros b. apply md_blind_ret. Qed.

  Lemma md_blind_bounded : forall cap, md_blind (@DslPrimD.dsl_bounded PState bptr zt zobj L cap).
  Proof. intros cap. unfold DslPrimD.dsl_bounded. apply md_blind_bind; [exact md_blind_u16|]. intros x. apply md_blind_ret. Qed.

  Lemma md_blind_take : forall cap, md_blind (@DslPrimD.dsl_take PState bptr zt zobj L cap).
  Proof.
    intros cap. unfold DslPrimD.dsl_take. apply md_blind_bind; [apply md_blind_bounded|]. intros w.
    apply md_blind_pure. split; [intros d e; reflexivity| intros d; split; reflexivity].
  Qed.

  Lemma md_blind_hget_raw : forall kind, md_blind (@DslPrimD.dsl_hget PState bptr zt zobj L kind).
  Proof.
    intros kind. unfold DslPrimD.dsl_hget. apply md_blind_bind; [apply md_blind_choice|]. intros start.
    apply md_blind_pure. pblind.
  Qed.

   
  Lemma md_rel2_hget : forall kind (P : DS -> Prop), ErrnoNIKit.slotp P ->
    ErrnoNIKit.md_rel2 eq P (fun w d => P d /\ hlink w d)
      (@DslPrimD.dsl_hget PState bptr zt zobj L kind) (@DslPrimD.dsl_hget PState bptr zt zobj L kind).
  Proof.
    intros kind P HP. unfold DslPrimD.dsl_hget.
    eapply ErrnoNIKit.md_rel2_bind; [exact (md_blind_rel2 _ P (md_blind_choice _) HP)|]. intros a b <-.
    apply ErrnoNIKit.md_rel2_pure. intros d1 d2 Hd He. apply ErrnoNIKit.derr_inv in Hd.
    set (e := zt_errno (d_t d2)) in Hd. clearbody e. subst d2. cbn.
    destruct (hscan L (N.to_nat (DSL_HANDLES L)) 0 a kind (d_h d1)) as [slot|]; cbn;
      (split; [reflexivity|]); (split; [reflexivity|]);
      (destruct He as [E|E]; [left; exact E| right; split; [exact E|]]).
    - intros s0 e0 H. injection H as <- <-. reflexivity.
    - intros s0 e0 H. discriminate H.
  Qed.
End Prims.

Lemma md_blind_fr_avail : md_blind (@DslPrimD.fr_avail PState bptr zt zobj).
Proof. apply md_blind_pure. split; [intros d e; reflexivity| intros d; split; reflexivity]. Qed.

Lemma md_blind_get_cfg : md_blind (@DslPrimD.get_cfg PState bptr zt zobj).
Proof. apply md_blind_pure. split; [intros d e; reflexivity| intros d; split; reflexivity]. Qed.

Lemma md_blind_rand : md_blind (@DslPrimD.dsl_rand PState bptr zt zobj).
Proof. apply md_blind_pure. split; [intros d e; reflexivity| intros d; split; reflexivity]. Qed.

Lemma md_blind_fill : forall n, md_blind (@DslPrimD.dsl_fill PState bptr zt zobj n).
Proof. intros n. apply md_blind_pure. pblind. Qed.

Lemma md_blind_alloc_deny : md_blind (@DslPrimD.aef_alloc_deny PState bptr zt zobj).
Proof. apply md_blind_pure. split; [intros d e; reflexivity| intros d; split; reflexivity]. Qed.

Lemma md_blind_alloc_count : md_blind (@DslPrimD.aef_alloc_count PState bptr zt zobj).
Proof. apply md_blind_pure. split; [intros d e; reflexivity| intros d; split; reflexivity]. Qed.

Lemma md_blind_get_handles : md_blind (@DslPrimD.get_handles PState bptr zt zobj).
Proof. apply md_blind_pure. split; [intros d e; reflexivity| intros d; split; reflexivity]. Qed.

Lemma md_blind_handle_at : forall slot, md_blind (@DslPrimD.handle_at PState bptr zt zobj slot).
Proof. intros slot. apply md_blind_pure. split; [intros d e; reflexivity| intros d; split; reflexivity]. Qed.

Lemma md_blind_get_live : md_blind (@DslPrimD.get_live PState bptr zt zobj).
Proof. apply md_blind_pure. split; [intros d e; reflexivity| intros d; split; reflexivity]. Qed.

Lemma md_blind_fold : forall bs, md_blind (@DslPrimD.dsl_fold PState bptr zt zobj bs).
Proof. intros bs. apply md_blind_modify. split; [intros d e; reflexivity| intros d; split; reflexivity]. Qed.

 
 
 
Section Arena.
  Variable dmalloc : Z -> Monad.M PState (option bptr).
  Variable L : dsl_limits.

  Lemma md_blind_zalloc : forall n, md_blind (@DslPrimD.dsl_zalloc PState bptr zt zobj dmalloc L n).
  Proof.
    intros n. unfold DslPrimD.dsl_zalloc. apply md_blind_get; [intros d e; reflexivity|]. intros d. cbv beta zeta.
    destruct (DSL_BUF_MAX L <? n)%N; [apply md_blind_ret|].
    destruct (DSL_LIVE_MAX L <? Z.to_N (d_live d) + (DSL_ARENA_HDR L + n))%N; [apply md_blind_ret|].
    apply md_blind_bind; [apply md_blind_liftP|]. intros [p|]; cbv beta iota; [| apply md_blind_unr].
    apply md_blind_bind; [apply md_blind_modify; split; [intros d0 e; reflexivity| intros d0; split; reflexivity]|].
    intros []. apply md_blind_ret.
  Qed.

  Lemma md_blind_dup : forall p extra, md_blind (@DslPrimD.dsl_dup PState bptr zt zobj dmalloc L p extra).
  Proof.
    intros p extra. unfold DslPrimD.dsl_dup. cbv zeta.
    destruct ((DSL_BUF_MAX L <? lengthN p) || (DSL_BUF_MAX L <? extra) || (DSL_BUF_MAX L <? lengthN p + extra))%N%bool;
      [apply md_blind_ret|].
    apply md_blind_bind; [apply md_blind_zalloc|]. intros ok. apply md_blind_ret.
  Qed.

  Lemma md_blind_cstr : forall cap, md_blind (@DslPrimD.dsl_cstr PState bptr zt zobj dmalloc L cap).
  Proof. intros cap. unfold DslPrimD.dsl_cstr. apply md_blind_bind; [apply md_blind_take|]. intros p. apply md_blind_dup. Qed.

  Lemma md_blind_buf : forall cap, md_blind (@DslPrimD.dsl_buf PState bptr zt zobj dmalloc L cap).
  Proof.
    intros cap. unfold DslPrimD.dsl_buf. apply md_blind_bind; [apply md_blind_bounded|]. intros n.
    apply md_blind_bind; [apply md_blind_zalloc|]. intros [|]; cbv beta iota.
    - apply md_blind_bind; [apply md_blind_fill|]. intros bs. apply md_blind_ret.
    - apply md_blind_ret.
  Qed.
End Arena.

 
 
 
Section Output.
  Variables (get_so : PState -> stdout_st) (set_so : stdout_st -> PState -> PState).
  Variable L : dsl_limits.

  Lemma md_blind_emit : forall bs, md_blind (@DslPrimD.emitD PState bptr zt zobj get_so set_so bs).
  Proof. intros bs. apply md_blind_liftP. Qed.

  Lemma md_blind_vnote_v : forall fold line,
    md_blind (@DslPrimD.dsl_vnote_v PState bptr zt zobj get_so set_so L fold line).
  Proof.
    intros fold line. unfold DslPrimD.dsl_vnote_v. cbv zeta. apply md_blind_get; [intros d e; reflexivity|]. intros d.
    cbv beta.
    apply md_blind_bind; [apply md_blind_modify; split; [intros d0 e; reflexivity| intros d0; split; reflexivity]|].
    intros []. destruct (d_terse d); [apply md_blind_ret|].
    destruct (Z.of_N (DSL_OUT_MAX L) <? d_out_written d + zlength (DslPrimD.note_clip L line)); [apply md_blind_ret|].
    apply md_blind_bind; [apply md_blind_modify; split; [intros d0 e; reflexivity| intros d0; split; reflexivity]|].
    intros []. apply md_blind_emit.
  Qed.

  Lemma md_blind_note : forall line, md_blind (@DslPrimD.dsl_note PState bptr zt zobj get_so set_so L line).
  Proof. intros line. apply md_blind_vnote_v. Qed.

  Lemma md_blind_vnote : forall line, md_blind (@DslPrimD.dsl_vnote PState bptr zt zobj get_so set_so L line).
  Proof. intros line. apply md_blind_vnote_v. Qed.

  Lemma md_blind_report : forall what rc p, md_blind (@DslPrimD.dsl_report PState bptr zt zobj get_so set_so L what rc p).
  Proof. intros what rc p. apply md_blind_vnote_v. Qed.

  Lemma md_blind_emit_raw : forall bs, md_blind (@DslPrimD.emit_raw PState bptr zt zobj get_so set_so bs).
  Proof.
    intros bs. unfold DslPrimD.emit_raw.
    apply md_blind_bind; [apply md_blind_modify; split; [intros d e; reflexivity| intros d; split; reflexivity]|].
    intros []. apply md_blind_emit.
  Qed.

End Output.

 
Lemma md_blind_znote : forall get_so set_so l, md_blind (@DslZlibDS.znote PState bptr get_so set_so l).
Proof. intros get_so set_so l. exact (md_blind_note get_so set_so _ l). Qed.

Lemma md_blind_zreport : forall get_so set_so what rc p,
  md_blind (@DslZlibDS.zreport PState bptr get_so set_so what rc p).
Proof. intros get_so set_so what rc p. exact (md_blind_report get_so set_so _ what rc p). Qed.

 
 
 
 
Lemma md_blind_tget : forall {B : Type} (k : zt -> MDP B),
  (forall t e, k (zt_set_errno t e) = k t) -> (forall t, md_blind (k t)) ->
  md_blind (DslMonad.bindD (@DslPrimD.tget PState bptr zt zobj) k).
Proof.
  intros B k Hk Hb.
  change (md_blind (DslMonad.bindD DslMonad.getD (fun d : DS => k (d_t d)))).
  apply md_blind_get; [intros d e; exact (Hk (d_t d) e)|]. intros d. apply Hb.
Qed.

 
Lemma md_blind_tupdate : forall (f : zt -> zt),
  (forall t e, f (zt_set_errno t e) = zt_set_errno (f t) e) -> (forall t, zt_errno (f t) = zt_errno t) ->
  md_blind (DslMonad.bindD (@DslPrimD.tget PState bptr zt zobj) (fun t => @DslPrimD.tput PState bptr zt zobj (f t))).
Proof.
  intros f Hc He.
  change (md_blind (DslMonad.bindD DslMonad.getD (fun d : DS => DslMonad.modifyD (fun d0 : DS => sd_t d0 (f (d_t d)))))).
  intros P HP d1 d2 s Hd Hea. apply ErrnoNIKit.derr_inv in Hd.
  set (e := zt_errno (d_t d2)) in Hd. clearbody e. subst d2.
  assert (Ht : f (d_t (ErrnoNIKit.fe e d1)) = zt_set_errno (f (d_t d1)) e) by exact (Hc (d_t d1) e).
  cbv beta delta [DslMonad.bindD DslMonad.getD DslMonad.modifyD DslMonad.retD Monad.mbind Monad.mret].
  cbn [ITree.ebind ITree.bind fst snd]. rewrite Ht. constructor. cbn [ErrnoNIKit.excR ErrnoNIKit.mdleaf fst snd].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  destruct Hea as [E|HP1].
  - left. change (zt_errno (f (d_t d1)) = e). rewrite He. exact E.
  - right. eapply HP; [| exact HP1]. reflexivity.
Qed.

 
 
 
 
Lemma md_rel2_seth : forall slot (h : handle zobj),
  ErrnoNIKit.md_rel2 eq (fun d => ErrnoNIKit.nst d /\ pok (h_p h)) (fun _ => ErrnoNIKit.nst)
    (DslMonad.modifyD (fun d : DS => sd_h d (set_nthN slot (d_h d) h)))
    (DslMonad.modifyD (fun d : DS => sd_h d (set_nthN slot (d_h d) h))).
Proof.
  intros slot h. apply ErrnoNIKit.md_rel2_modify. intros d1 d2 Hd He. apply ErrnoNIKit.derr_inv in Hd.
  set (e := zt_errno (d_t d2)) in Hd. clearbody e. subst d2.
  split; [reflexivity|]. destruct He as [E|[Hn Hp]]; [left; exact E| right; apply nst_seth; assumption].
Qed.

 
Lemma md_rel2_hstore : forall slot kind (p : zobj) n,
  ErrnoNIKit.md_rel2 eq (fun d => ErrnoNIKit.nst d /\ pok (Some p)) (fun _ => ErrnoNIKit.nst)
    (@ZArmsGen.hstore PState bptr slot kind p n) (@ZArmsGen.hstore PState bptr slot kind p n).
Proof.
  intros slot kind p n. unfold ZArmsGen.hstore.
  exact (md_rel2_seth slot {| h_kind := kind; h_p := Some p; h_n := n |}).
Qed.

 
Lemma md_errno_ok_forget : forall slot,
  ErrnoNIKit.md_errno_ok (@DslPrimD.modify PState bptr zt zobj (fun d => sd_h d (DslZlibS.forget_slot slot (d_h d)))).
Proof.
  intros slot. unfold ErrnoNIKit.md_errno_ok, DslPrimD.modify, DslZlibS.forget_slot.
  eapply ErrnoNIKit.md_rel2_mono; [exact (md_rel2_seth slot h_empty)| | auto| auto].
  intros d H. split; [exact H|]. intros g E. cbn in E. discriminate E.
Qed.

 
Definition kok (kill : Z -> option zobj -> Z -> MDP unit) : Prop := forall k p n, ErrnoNIKit.md_errno_ok (kill k p n).

Lemma md_errno_ok_hclear : forall kill slot, kok kill ->
  ErrnoNIKit.md_errno_ok (@DslPrimD.dsl_hclear PState bptr zt zobj kill slot).
Proof.
  intros kill slot Hk. unfold ErrnoNIKit.md_errno_ok, DslPrimD.dsl_hclear.
  eapply ErrnoNIKit.md_rel2_bind; [exact (md_blind_rel2 _ _ (md_blind_handle_at slot) ErrnoNIKit.nst_slotp)|].
  intros e e' <-. cbv beta. destruct (h_kind e =? 0).
  - apply ErrnoNIKit.md_rel2_ret; auto.
  - eapply ErrnoNIKit.md_rel2_bind with (RA := eq) (Q := fun _ => ErrnoNIKit.nst).
    + eapply ErrnoNIKit.md_rel2_mono; [exact (md_rel2_seth slot h_empty)| | auto| auto].
      intros d H. split; [exact H|]. intros g E. cbn in E. discriminate E.
    + intros [] [] _. exact (Hk _ _ _).
Qed.

Lemma md_rel2_hput : forall L kill kind p n, kok kill ->
  ErrnoNIKit.md_rel2 eq (fun d => ErrnoNIKit.nst d /\ pok p) (fun _ => ErrnoNIKit.nst)
    (@DslPrimD.dsl_hput PState bptr zt zobj L kill kind p n) (@DslPrimD.dsl_hput PState bptr zt zobj L kill kind p n).
Proof.
  intros L kill kind p n Hk. apply md_rel2_split. intros Hp. unfold DslPrimD.dsl_hput.
  eapply ErrnoNIKit.md_rel2_bind; [exact (md_blind_rel2 _ _ (md_blind_choice _) ErrnoNIKit.nst_slotp)|].
  intros slot slot' <-.
  eapply ErrnoNIKit.md_rel2_bind; [exact (md_errno_ok_hclear kill slot Hk)|]. intros [] [] _.
  eapply ErrnoNIKit.md_rel2_bind with (RA := eq) (Q := fun _ => ErrnoNIKit.nst).
  - eapply ErrnoNIKit.md_rel2_mono; [exact (md_rel2_seth slot {| h_kind := kind; h_p := p; h_n := n |})| | auto| auto].
    intros d H. split; [exact H| exact Hp].
  - intros [] [] _. apply ErrnoNIKit.md_rel2_ret; auto.
Qed.

Lemma md_errno_ok_hdrop : forall L kill kind, kok kill ->
  ErrnoNIKit.md_errno_ok (@DslPrimD.dsl_hdrop PState bptr zt zobj L kill kind).
Proof.
  intros L kill kind Hk. unfold ErrnoNIKit.md_errno_ok, DslPrimD.dsl_hdrop.
  eapply ErrnoNIKit.md_rel2_bind; [exact (md_blind_rel2 _ _ (md_blind_choice _) ErrnoNIKit.nst_slotp)|].
  intros a a' <-. apply ErrnoNIKit.md_rel2_get_blind; [intros d e; reflexivity|]. intros d.
  eapply ErrnoNIKit.md_rel2_mono with (P := ErrnoNIKit.nst) (RA := eq) (Q := fun _ => ErrnoNIKit.nst);
    [| intros d' [_ H]; exact H| auto| auto].
  cbv beta. destruct (hscan L (N.to_nat (DSL_HANDLES L)) 0 a kind (d_h d)) as [slot|].
  - eapply ErrnoNIKit.md_rel2_bind; [exact (md_errno_ok_hclear kill slot Hk)|]. intros [] [] _.
    apply ErrnoNIKit.md_rel2_ret; auto.
  - apply ErrnoNIKit.md_rel2_ret; auto.
Qed.

Lemma md_rel2_hset : forall kind is_old newp n,
  ErrnoNIKit.md_rel2 eq (fun d => ErrnoNIKit.nst d /\ pok newp) (fun _ => ErrnoNIKit.nst)
    (@DslPrimD.dsl_hset PState bptr zt zobj kind is_old newp n) (@DslPrimD.dsl_hset PState bptr zt zobj kind is_old newp n).
Proof.
  intros kind is_old newp n. unfold DslPrimD.dsl_hset. apply ErrnoNIKit.md_rel2_pure. intros d1 d2 Hd He.
  apply ErrnoNIKit.derr_inv in Hd. set (e := zt_errno (d_t d2)) in Hd. clearbody e. subst d2.
  change (d_h (ErrnoNIKit.fe e d1)) with (d_h d1).
  destruct (hset_scan (d_h d1) kind is_old newp n) as [hs|] eqn:Hs; cbn [fst snd];
    (split; [reflexivity|]); (split; [reflexivity|]).
  - destruct He as [E|[Hn Hp]]; [left; exact E| right; eapply nst_hset; eassumption].
  - destruct He as [E|[Hn _]]; [left; exact E| right; exact Hn].
Qed.

 
 
 
Section ArmsD.
  Variable dmalloc : Z -> Monad.M PState (option bptr).
  Variable dfree : bptr -> Monad.M PState unit.

  Lemma md_errno_ok_killD :
    (forall g, ErrnoNIKit.md_errno_ok (@ZArmsD.zkillD_gz PState bptr dmalloc dfree g)) ->
    kok (DslZlibDS.z_killS (@ZArmsD.zkillD_def PState bptr dmalloc dfree) (@ZArmsD.zkillD_inf PState bptr dmalloc dfree)
                           (@ZArmsD.zkillD_gz PState bptr dmalloc dfree)).
  Proof.
    intros Hg k p n. unfold DslZlibDS.z_killS. destruct p as [o|]; [destruct o|]; cbv beta iota;
      first [ apply Hg
            | (unfold ErrnoNIKit.md_errno_ok, ZArmsD.zkillD_def, ZArmsD.zkillD_inf;
               eapply ErrnoNIKit.md_rel2_bind; [apply ErrnoNIKit.zliftD_rel; exact ErrnoNIKit.nst_slotp|];
               intros ? ? _; apply ErrnoNIKit.md_rel2_ret; auto)
            | (apply ErrnoNIKit.md_rel2_ret; auto) ].
  Qed.

  Lemma md_errno_ok_keepD :
    kok (DslZlibDS.z_killS (@ZArmsD.zkillD_def PState bptr dmalloc dfree) (@ZArmsD.zkillD_inf PState bptr dmalloc dfree)
                           (@ZArmsD.zkillD_gz PState bptr dmalloc dfree)) ->
    forall kind p, ErrnoNIKit.md_errno_ok (@ZArmsD.keepD PState bptr dmalloc dfree kind p).
  Proof.
    intros Hk kind p. unfold ErrnoNIKit.md_errno_ok, ZArmsD.keepD.
    destruct p as [|b p']; [apply ErrnoNIKit.md_rel2_ret; auto|]. cbv zeta.
    eapply ErrnoNIKit.md_rel2_bind; [exact (md_blind_rel2 _ _ (md_blind_dup dmalloc _ _ _) ErrnoNIKit.nst_slotp)|].
    intros q q' <-. destruct q as [bs|]; [| apply ErrnoNIKit.md_rel2_ret; auto].
    eapply ErrnoNIKit.md_rel2_bind with (RA := eq) (Q := fun _ => ErrnoNIKit.nst).
    - eapply ErrnoNIKit.md_rel2_mono; [exact (md_rel2_hput _ _ kind _ _ Hk)| | auto| auto].
      intros d H. split; [exact H|]. intros g E. unfold obj_of_kind in E. destruct (kind =? K_ZBUF); discriminate E.
    - intros ? ? _. apply ErrnoNIKit.md_rel2_ret; auto.
  Qed.
End ArmsD.
