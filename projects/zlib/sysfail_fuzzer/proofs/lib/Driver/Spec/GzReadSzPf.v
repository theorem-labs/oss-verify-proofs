(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS StrError GzErrorS GzReadM GzReadFuel GzRunFacts GzReadRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadRunPd.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation strerr := StrError.strerror_m.
#[local] Abbreviation gzerr := (@GzErrorS.gz_error_h).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).

 
Definition SZ0 (g : gzst) : Prop := gz_size g = 0 -> gz_how g = LOOK /\ gz_again g = 0.

 
Definition gz_look_runSZ_stmt : Prop :=
  forall g, GzReadRun.gz_rinvE g -> GzReadRun.gz_rdW g -> SZ0 g ->
    GzRunFacts.gz_runL 4 4 ZHooksD.G0 (fun hk => GzReadFuel.rd_look strerr hk g) (gz_blks g)
      (fun r k => GzReadRun.rrelW g r k /\ SZ0 (snd r) /\ (0 < gz_size g -> 0 < gz_size (snd r))
                  /\ (gz_size (snd r) = 0 -> GzReadM.gz_serious (snd r) = true)).

Definition gz_fetch_runSZ_stmt : Prop :=
  forall g f, GzReadRun.gz_rinvE g -> GzReadRun.gz_rdW g -> SZ0 g ->
    GzRunFacts.gz_runL 5 5 ZHooksD.G0
      (fun hk => GzReadM.gz_fetch_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk f g)
      (gz_blks g) (fun r k => GzReadRun.rrelW g r k /\ SZ0 (snd r) /\ (0 < gz_size g -> 0 < gz_size (snd r))).

Definition gz_skip_runSZ_stmt : Prop :=
  forall g f, GzReadRun.gz_rhinvE g -> GzReadRun.gz_rdW g -> SZ0 g ->
    GzRunFacts.gz_runL 6 6 ZHooksD.G0
      (fun hk => GzReadM.gz_skip_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk f f g)
      (gz_blks g) (fun r k => GzReadRun.rrelW g r k /\ SZ0 (snd r) /\ (0 < gz_size g -> 0 < gz_size (snd r))).

Definition gz_read_runSZ_stmt : Prop :=
  forall g f len, 0 <= len < 2 ^ 64 -> GzReadRun.gz_rhinvE g -> GzReadRun.gz_rdW g -> SZ0 g ->
    GzRunFacts.gz_runL 8 8 ZHooksD.G0
      (fun hk => GzReadM.gz_read_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk f f f len g)
      (gz_blks g) (fun r k => GzReadRun.rrelW g r k /\ SZ0 (snd r)).

Definition gzread_runSZ_stmt : Prop :=
  forall g f len, 0 <= len < 2 ^ 32 -> GzReadRun.gz_rhinvE g -> GzReadRun.gz_rdW g -> SZ0 g ->
    GzRunFacts.gz_runL 9 9 ZHooksD.G0
      (fun hk => GzReadM.gzread_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk f f f len g)
      (gz_blks g) (fun r k => GzReadRun.rrelW g r k /\ SZ0 (snd r)).

 
Definition pk {A : Type} (P : A -> Prop) (x : SMG A) : Prop :=
  forall gh a gh', x gh = MRet (a, gh') -> P a.

Lemma pk_ret : forall {A} (P : A -> Prop) (a : A), P a -> pk P (ZIface.sret a).
Proof. intros A P a H gh a' gh' E. unfold ZIface.sret in E. injection E as E1 E2. subst a'. exact H. Qed.

Lemma pk_bind : forall {A B} (P1 : A -> Prop) (P2 : B -> Prop) (x : SMG A) (k : A -> SMG B),
  pk P1 x -> (forall a, P1 a -> pk P2 (k a)) -> pk P2 (ZIface.sbind x k).
Proof.
  intros A B P1 P2 x k Hx Hk gh b gh2 E. unfold ZIface.sbind in E.
  destruct (x gh) as [[a gh1]|bs k'|c|k'] eqn:E1; cbn [mbind fst snd] in E; try discriminate.
  exact (Hk a (Hx gh a gh1 E1) gh1 b gh2 E).
Qed.

Lemma pk_bind_any : forall {A B} (P2 : B -> Prop) (x : SMG A) (k : A -> SMG B),
  (forall a, pk P2 (k a)) -> pk P2 (ZIface.sbind x k).
Proof.
  intros A B P2 x k Hk. apply (pk_bind (fun _ => True)); [intros gh a gh' _; exact I | intros a _; exact (Hk a)].
Qed.

Lemma pk_bind_ret : forall {A B} (P2 : B -> Prop) (a : A) (k : A -> SMG B), pk P2 (k a) -> pk P2 (ZIface.sbind (ZIface.sret a) k).
Proof. intros A B P2 a k H. apply (pk_bind (fun a' => a' = a)); [apply pk_ret; reflexivity | intros a' ->; exact H]. Qed.

Lemma pk_mono : forall {A} (P Q : A -> Prop) (x : SMG A), pk P x -> (forall a, P a -> Q a) -> pk Q x.
Proof. intros A P Q x H HQ gh a gh' E. exact (HQ a (H gh a gh' E)). Qed.

 
Definition FRg (g0 g : gzst) : Prop := gz_size g = gz_size g0 /\ gz_want g = gz_want g0.
Definition FR4 (g0 g : gzst) : Prop := FRg g0 g /\ gz_how g = gz_how g0 /\ gz_again g = gz_again g0.
 
Definition szr (g0 g : gzst) : Prop := SZ0 g /\ 0 < gz_want g /\ (0 < gz_size g0 -> 0 < gz_size g).

Lemma rhinv_want : forall g, GzReadM.gz_rhinv g -> 0 < gz_want g.
Proof. intros g H. unfold GzReadM.gz_rhinv in H. decompose [and] H. lia. Qed.

 
Lemma error_m_fr4 : forall g e msg al, FR4 g (gz_error_m g e msg al).
Proof.
  intros g e msg al. unfold FR4, FRg, gz_error_m.
  destruct msg as [s|]; [destruct (e =? Z_MEM_ERROR); [| destruct al]|]; cbn; repeat split.
Qed.

Lemma error_m_mem : forall g s al, gz_err (gz_error_m g Z_MEM_ERROR (Some s) al) = Z_MEM_ERROR.
Proof. intros g s al. unfold gz_error_m. rewrite Z.eqb_refl. reflexivity. Qed.

Lemma er_fr4 : forall garb g e msg, pk (FR4 g) (GzErrorS.gz_error_h (ZHooksS.hooksS garb) g e msg).
Proof.
  intros garb g e msg. unfold GzErrorS.gz_error_h. apply pk_bind_any. intros _.
  destruct msg as [s|]; [destruct (e =? Z_MEM_ERROR); [| apply pk_bind_any; intros ?] |]; apply pk_ret; apply error_m_fr4.
Qed.

Lemma er_mem : forall garb g s,
  pk (fun g' => FR4 g g' /\ gz_err g' = Z_MEM_ERROR) (GzErrorS.gz_error_h (ZHooksS.hooksS garb) g Z_MEM_ERROR (Some s)).
Proof.
  intros garb g s. unfold GzErrorS.gz_error_h. apply pk_bind_any. intros _. cbv beta iota. rewrite Z.eqb_refl.
  apply pk_ret. split; [apply error_m_fr4 | apply error_m_mem].
Qed.

Lemma rb_er : forall {B} garb g e msg (P2 : B -> Prop) (k : gzst -> SMG B),
  (forall g', FR4 g g' -> pk P2 (k g')) -> pk P2 (ZIface.sbind (GzErrorS.gz_error_h (ZHooksS.hooksS garb) g e msg) k).
Proof. intros B garb g e msg P2 k Hk. exact (pk_bind _ _ _ _ (er_fr4 garb g e msg) Hk). Qed.

 
Ltac dsc x := first [is_var x; destruct x | destruct x eqn:?].

Ltac bnorm :=
  repeat match goal with
  | H : (_ =? _) = true |- _ => apply Z.eqb_eq in H
  | H : (_ =? _) = false |- _ => apply Z.eqb_neq in H
  | H : (_ <? _) = true |- _ => apply Z.ltb_lt in H
  | H : (_ <? _) = false |- _ => apply Z.ltb_ge in H
  | H : negb _ = true |- _ => apply negb_true_iff in H
  | H : negb _ = false |- _ => apply negb_false_iff in H
  | H : (_ || _) = false |- _ => apply orb_false_iff in H; destruct H
  | H : (_ && _) = true |- _ => apply andb_true_iff in H; destruct H
  end.

Ltac fire :=
  repeat match goal with
  | H : _ /\ _ |- _ => destruct H
  | H : ?a = 0 -> _ |- _ => let Hp := fresh in assert (Hp : a = 0) by lia; specialize (H Hp); clear Hp
  | H : 0 < ?a -> _ |- _ => let Hp := fresh in assert (Hp : 0 < a) by lia; specialize (H Hp); clear Hp
  end.

Ltac prune :=
  repeat match goal with
  | H : context [Z.min] |- _ => clear H
  | H : context [Z.of_nat] |- _ => clear H
  | H : context [Z.to_nat] |- _ => clear H
  | H : context [SysState.s64] |- _ => clear H
  end.

Ltac leaf :=
  repeat match goal with H : _ /\ _ |- _ => destruct H end;
  first [assumption | congruence | lia | (fire; first [assumption | congruence | lia | exfalso; lia])].

Ltac fin_goal :=
  match goal with
  | |- _ /\ _ => split; fin_goal
  | |- _ = 0 -> _ => intro; fin_goal
  | |- 0 < _ -> _ => intro; fin_goal
  | |- _ <> _ => intro; fin_goal
  | |- _ => leaf
  end.

 
Ltac rcl :=
  repeat match goal with H : context [@pk] |- _ => clear H end;
  unfold szr, FR4 in *; unfold SZ0, FRg in *; cbn [fst snd] in *;
  repeat match goal with
         | H : context [match ?x with _ => _ end] |- _ => destruct x
         | |- context [match ?x with _ => _ end] => destruct x
         end;
  cbn in *; bnorm; prune; unfold LOOK, COPY, GZIP in *; fin_goal.

Ltac cF := rcl.

 
Lemma load_fr : forall garb g len, pk (fun r => FRg g (snd r)) (GzReadM.gz_load_m strerr gzerr (ZHooksS.hooksS garb) g len).
Proof.
  intros garb g len. unfold GzReadM.gz_load_m.
  repeat (cbv beta iota zeta;
    match goal with
    | |- pk _ (ZIface.sret _) => apply pk_ret
    | |- pk _ (ZIface.sbind (GzErrorS.gz_error_h _ _ _ _) _) => apply rb_er; intros ? ?
    | |- pk _ (ZIface.sbind _ _) => apply pk_bind_any; intros ?
    | |- pk _ (match ?x with _ => _ end) => dsc x
    end).
  all: cF.
Qed.

Lemma rb_load : forall {B} garb g len (P2 : B -> Prop) k,
  (forall r, FRg g (snd r) -> pk P2 (k r)) -> pk P2 (ZIface.sbind (GzReadM.gz_load_m strerr gzerr (ZHooksS.hooksS garb) g len) k).
Proof. intros B garb g len P2 k Hk. exact (pk_bind _ _ _ _ (load_fr garb g len) Hk). Qed.

Lemma avail_fr : forall garb g, pk (fun r => FRg g (snd r)) (GzReadM.gz_avail_m strerr gzerr (ZHooksS.hooksS garb) g).
Proof.
  intros garb g. unfold GzReadM.gz_avail_m.
  repeat (cbv beta iota zeta;
    match goal with
    | |- pk _ (ZIface.sret _) => apply pk_ret
    | |- pk _ (ZIface.sbind (GzReadM.gz_load_m _ _ _ _ _) _) => apply rb_load; intros ? ?
    | |- pk _ (match ?x with _ => _ end) => dsc x
    end).
  all: cF.
Qed.

Lemma rb_avail : forall {B} garb g (P2 : B -> Prop) k,
  (forall r, FRg g (snd r) -> pk P2 (k r)) -> pk P2 (ZIface.sbind (GzReadM.gz_avail_m strerr gzerr (ZHooksS.hooksS garb) g) k).
Proof. intros B garb g P2 k Hk. exact (pk_bind _ _ _ _ (avail_fr garb g) Hk). Qed.

Lemma ireset_fr : forall garb g, pk (FRg g) (GzReadM.gz_inf_reset (ZHooksS.hooksS garb) g).
Proof.
  intros garb g. unfold GzReadM.gz_inf_reset.
  repeat (cbv beta iota zeta;
    match goal with
    | |- pk _ (ZIface.sret _) => apply pk_ret
    | |- pk _ (ZIface.sbind _ _) => apply pk_bind_any; intros ?
    | |- pk _ (match ?x with _ => _ end) => dsc x
    end).
  all: cF.
Qed.

Lemma rb_ireset : forall {B} garb g (P2 : B -> Prop) k,
  (forall g', FRg g g' -> pk P2 (k g')) -> pk P2 (ZIface.sbind (GzReadM.gz_inf_reset (ZHooksS.hooksS garb) g) k).
Proof. intros B garb g P2 k Hk. exact (pk_bind _ _ _ _ (ireset_fr garb g) Hk). Qed.

Ltac pgoF :=
  repeat (cbv beta iota zeta;
    match goal with
    | |- pk _ (ZIface.sret _) => apply pk_ret
    | |- pk _ (ZIface.sbind (ZIface.sret _) _) => apply pk_bind_ret
    | |- pk _ (ZIface.sbind (match ?x with _ => _ end) _) => dsc x
    | |- pk _ (ZIface.sbind (GzErrorS.gz_error_h _ _ _ _) _) => apply rb_er; intros ? ?
    | |- pk _ (ZIface.sbind (GzReadM.gz_load_m _ _ _ _ _) _) => apply rb_load; intros ? ?
    | |- pk _ (ZIface.sbind (GzReadM.gz_avail_m _ _ _ _) _) => apply rb_avail; intros ? ?
    | |- pk _ (ZIface.sbind (GzReadM.gz_inf_reset _ _) _) => apply rb_ireset; intros ? ?
    | |- pk _ (ZIface.sbind _ _) => apply pk_bind_any; intros ?
    | |- pk _ (match ?x with _ => _ end) => dsc x
    end).

Lemma decomp_loop_fr : forall garb fuel had ret acc g,
  pk (fun r => FRg g (snd r)) (GzReadM.gz_decomp_loop strerr gzerr (ZHooksS.hooksS garb) fuel had ret acc g).
Proof.
  intros garb fuel. induction fuel as [|f IH]; intros had ret acc g; cbn [GzReadM.gz_decomp_loop]; [apply pk_ret; cF|].
  pgoF.
  all: first [(eapply pk_mono; [apply IH | intros ? ?; cF]) | cF].
Qed.

Lemma decomp_fr: forall garb f g tgt n,
  pk (fun r => FRg g (snd r)) (GzReadFuel.rd_decomp strerr f (ZHooksS.hooksS garb) g tgt n).
Proof.
  intros garb f g tgt n. unfold GzReadFuel.rd_decomp, GzReadM.gz_decomp_m. cbv beta.
  eapply pk_bind; [apply decomp_loop_fr | intros [[ret bytes] g1] F1]. cbn [snd] in F1.
  pgoF. all: cF.
Qed.

 
Definition FRs (g0 g : gzst) : Prop := gz_size g <> 0 /\ gz_want g = gz_want g0 /\ (0 < gz_size g0 -> 0 < gz_size g).

Lemma alloc_sz : forall garb g, SZ0 g -> 0 < gz_want g ->
  pk (fun r => (fst r = true -> FRs g (snd r))
               /\ (fst r = false -> szr g (snd r) /\ gz_size (snd r) = 0 /\ GzReadM.gz_serious (snd r) = true))
     (GzReadM.gz_look_alloc gzerr (ZHooksS.hooksS garb) g).
Proof.
  intros garb g Z0 W. unfold GzReadM.gz_look_alloc.
  destruct (negb (gz_size g =? 0)) eqn:Hs.
  - apply pk_ret. cbn [fst snd]. split; [intros _ | intros E; discriminate].
    apply negb_true_iff, Z.eqb_neq in Hs. unfold FRs. split; [exact Hs | split; [reflexivity | intros P; exact P]].
  - apply negb_false_iff, Z.eqb_eq in Hs. cbv zeta.
    apply pk_bind_any; intros ri. apply pk_bind_any; intros ro.
    destruct ri as [[bi fi]|]; destruct ro as [[bo fo]|]; cbv beta iota.
    + apply pk_bind_any; intros [ost zr]. cbv beta iota. destruct ost as [st|].
      * apply pk_ret. cbn [fst snd]. split; [intros _ | intros E; discriminate].
        unfold FRs. cbn. split; [lia | split; [reflexivity | lia]].
      * apply pk_bind_any; intros _. apply pk_bind_any; intros _.
        eapply pk_bind; [apply er_mem | intros g2 (F4 & Em)]. apply pk_ret. cbn [fst snd].
        split; [intros E; discriminate | intros _].
        unfold GzReadM.gz_serious. rewrite Em.
        unfold FR4, FRg in F4. cbn in F4. destruct F4 as ((S2 & W2) & H2 & A2).
        unfold szr, SZ0 in *. destruct (Z0 Hs) as (HL & HA).
        split; [split; [intros _; split; congruence | split; [lia | intros P; lia]] | split; [exact S2 | reflexivity]].
    + apply pk_bind_any; intros _. apply pk_bind_any; intros _.
      eapply pk_bind; [apply er_mem | intros g2 (F4 & Em)]. apply pk_ret. cbn [fst snd].
      split; [intros E; discriminate | intros _].
      unfold GzReadM.gz_serious. rewrite Em.
      unfold FR4, FRg in F4. cbn in F4. destruct F4 as ((S2 & W2) & H2 & A2).
      unfold szr, SZ0 in *. destruct (Z0 Hs) as (HL & HA).
      split; [split; [intros _; split; congruence | split; [lia | intros P; lia]] | split; [lia | reflexivity]].
    + apply pk_bind_any; intros _. apply pk_bind_any; intros _.
      eapply pk_bind; [apply er_mem | intros g2 (F4 & Em)]. apply pk_ret. cbn [fst snd].
      split; [intros E; discriminate | intros _].
      unfold GzReadM.gz_serious. rewrite Em.
      unfold FR4, FRg in F4. cbn in F4. destruct F4 as ((S2 & W2) & H2 & A2).
      unfold szr, SZ0 in *. destruct (Z0 Hs) as (HL & HA).
      split; [split; [intros _; split; congruence | split; [lia | intros P; lia]] | split; [lia | reflexivity]].
    + apply pk_bind_any; intros _. apply pk_bind_any; intros _.
      eapply pk_bind; [apply er_mem | intros g2 (F4 & Em)]. apply pk_ret. cbn [fst snd].
      split; [intros E; discriminate | intros _].
      unfold GzReadM.gz_serious. rewrite Em.
      unfold FR4, FRg in F4. cbn in F4. destruct F4 as ((S2 & W2) & H2 & A2).
      unfold szr, SZ0 in *. destruct (Z0 Hs) as (HL & HA).
      split; [split; [intros _; split; congruence | split; [lia | intros P; lia]] | split; [lia | reflexivity]].
Qed.

Lemma look_sz : forall garb g, SZ0 g -> 0 < gz_want g ->
  pk (fun r => szr g (snd r) /\ (gz_size (snd r) = 0 -> GzReadM.gz_serious (snd r) = true))
     (GzReadFuel.rd_look strerr (ZHooksS.hooksS garb) g).
Proof.
  intros garb g Z0 W. unfold GzReadFuel.rd_look, GzReadM.gz_look_m. cbv beta.
  eapply pk_bind; [apply alloc_sz; assumption | intros [ok g1] (Ht & Hf)]. cbn [fst snd] in Ht, Hf. cbv beta iota.
  destruct ok; cbn [negb].
  - specialize (Ht eq_refl). destruct Ht as (S1 & W1 & P1).
    eapply pk_mono with (P := fun r => FRg g1 (snd r)).
    + pgoF. all: cF.
    + intros r (Sr & Wr). unfold szr, SZ0.
      split; [split; [intros Z; exfalso; lia | split; [lia | intros P; lia]] | intros Z; exfalso; lia].
  - apply pk_ret. cbn [snd]. destruct (Hf eq_refl) as (R & S & E). split; [exact R | intros _; exact E].
Qed.

 
Lemma szr_of_fr : forall g g', gz_size g <> 0 -> 0 < gz_want g -> FRg g g' -> szr g g'.
Proof.
  unfold szr, SZ0, FRg. intros g g' S W (E1 & E2).
  split; [intros Z; exfalso; lia | split; [lia | intros P; lia]].
Qed.

Lemma rbR_load : forall {B} garb g len (P2 : B -> Prop) k, gz_size g <> 0 -> 0 < gz_want g ->
  (forall r, szr g (snd r) -> pk P2 (k r)) -> pk P2 (ZIface.sbind (GzReadM.gz_load_m strerr gzerr (ZHooksS.hooksS garb) g len) k).
Proof. intros B garb g len P2 k S W Hk. apply rb_load. intros r F. apply Hk. apply szr_of_fr; assumption. Qed.

Lemma rbR_decomp : forall {B} garb f g tgt n (P2 : B -> Prop) k, gz_size g <> 0 -> 0 < gz_want g ->
  (forall r, szr g (snd r) -> pk P2 (k r)) ->
  pk P2 (ZIface.sbind (GzReadFuel.rd_decomp strerr f (ZHooksS.hooksS garb) g tgt n) k).
Proof.
  intros B garb f g tgt n P2 k S W Hk. eapply pk_bind; [apply decomp_fr | intros r F]. apply Hk. apply szr_of_fr; assumption.
Qed.

Lemma rbR_look : forall {B} garb g (P2 : B -> Prop) k, SZ0 g -> 0 < gz_want g ->
  (forall r, szr g (snd r) -> pk P2 (k r)) -> pk P2 (ZIface.sbind (GzReadFuel.rd_look strerr (ZHooksS.hooksS garb) g) k).
Proof. intros B garb g P2 k Z0 W Hk. eapply pk_bind; [exact (look_sz garb g Z0 W) | intros r (R & _); exact (Hk r R)]. Qed.

 
Ltac stepR :=
  cbv beta iota zeta;
  match goal with
  | |- pk _ (ZIface.sret _) => apply pk_ret
  | |- pk _ (ZIface.sbind (ZIface.sret _) _) => apply pk_bind_ret
  | |- pk _ (ZIface.sbind (match ?x with _ => _ end) _) => dsc x
  | |- pk _ (ZIface.sbind (GzErrorS.gz_error_h _ _ _ _) _) => apply rb_er; intros ? ?
  | |- pk _ (ZIface.sbind (GzReadFuel.rd_look _ _ _) _) => apply rbR_look; [rcl | rcl | intros ? ?]
  | |- pk _ (ZIface.sbind (GzReadM.gz_load_m _ _ _ _ _) _) => apply rbR_load; [rcl | rcl | intros ? ?]
  | |- pk _ (ZIface.sbind (GzReadFuel.rd_decomp _ _ _ _ _ _) _) => apply rbR_decomp; [rcl | rcl | intros ? ?]
  | |- pk _ (ZIface.sbind _ _) => apply pk_bind_any; intros ?
  | |- pk _ (match ?x with _ => _ end) => dsc x
  end.
Ltac pgoR := repeat stepR.

Lemma fetch_loop_sz : forall garb f fuel g, SZ0 g -> 0 < gz_want g ->
  pk (fun r => szr g (snd r))
     (GzReadM.gz_fetch_loop strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) (ZHooksS.hooksS garb) fuel g).
Proof.
  intros garb f fuel. induction fuel as [|fu IH]; intros g Z0 W; cbn [GzReadM.gz_fetch_loop]; [apply pk_ret; rcl|].
  pgoR.
  all: first [(eapply pk_mono; [apply IH; rcl | intros ? ?; rcl]) | rcl].
Qed.

Lemma fetch_sz : forall garb f fuel g, SZ0 g -> 0 < gz_want g ->
  pk (fun r => szr g (snd r))
     (GzReadM.gz_fetch_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) (ZHooksS.hooksS garb) fuel g).
Proof.
  intros garb f fuel g Z0 W. unfold GzReadM.gz_fetch_m.
  destruct (GzReadM.gz_serious g && (gz_again g =? 0)); [apply pk_ret; rcl | apply fetch_loop_sz; assumption].
Qed.

Lemma rbR_fetch : forall {B} garb f fuel g (P2 : B -> Prop) k, SZ0 g -> 0 < gz_want g ->
  (forall r, szr g (snd r) -> pk P2 (k r)) ->
  pk P2 (ZIface.sbind (GzReadM.gz_fetch_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f)
                         (ZHooksS.hooksS garb) fuel g) k).
Proof. intros B garb f fuel g P2 k Z0 W Hk. exact (pk_bind _ _ _ _ (fetch_sz garb f fuel g Z0 W) Hk). Qed.

Ltac stepRf :=
  cbv beta iota zeta;
  match goal with
  | |- pk _ (ZIface.sbind (GzReadM.gz_fetch_m _ _ _ _ _ _ _) _) => apply rbR_fetch; [rcl | rcl | intros ? ?]
  | |- _ => stepR
  end.

Lemma skip_loop_sz : forall garb f fuel ffuel g, SZ0 g -> 0 < gz_want g ->
  pk (fun r => szr g (snd r))
     (GzReadM.gz_skip_loop strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) (ZHooksS.hooksS garb)
        fuel ffuel g).
Proof.
  intros garb f fuel ffuel. induction fuel as [|fu IH]; intros g Z0 W; cbn [GzReadM.gz_skip_loop]; [apply pk_ret; rcl|].
  repeat stepRf.
  all: first [(eapply pk_mono; [apply IH; rcl | intros ? ?; rcl]) | rcl].
Qed.

Lemma skip_sz : forall garb f fuel ffuel g, SZ0 g -> 0 < gz_want g ->
  pk (fun r => szr g (snd r))
     (GzReadM.gz_skip_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) (ZHooksS.hooksS garb)
        fuel ffuel g).
Proof. intros garb f fuel ffuel g Z0 W. unfold GzReadM.gz_skip_m. apply skip_loop_sz; assumption. Qed.

Lemma rbR_skip : forall {B} garb f fuel ffuel g (P2 : B -> Prop) k, SZ0 g -> 0 < gz_want g ->
  (forall r, szr g (snd r) -> pk P2 (k r)) ->
  pk P2 (ZIface.sbind (GzReadM.gz_skip_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f)
                         (ZHooksS.hooksS garb) fuel ffuel g) k).
Proof. intros B garb f fuel ffuel g P2 k Z0 W Hk. exact (pk_bind _ _ _ _ (skip_sz garb f fuel ffuel g Z0 W) Hk). Qed.

Lemma read_loop_sz : forall garb f fuel ffuel len acc g, SZ0 g -> 0 < gz_want g ->
  pk (fun r => szr g (snd r))
     (GzReadM.gz_read_loop strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) (ZHooksS.hooksS garb)
        fuel ffuel len acc g).
Proof.
  intros garb f fuel ffuel. induction fuel as [|fu IH]; intros len acc g Z0 W; cbn [GzReadM.gz_read_loop];
    [apply pk_ret; rcl|].
  repeat stepRf.
  all: first [(eapply pk_mono; [apply IH; rcl | intros ? ?; rcl]) | rcl].
Qed.

Lemma rbR_rloop : forall {B} garb f fuel ffuel len acc g (P2 : B -> Prop) k, SZ0 g -> 0 < gz_want g ->
  (forall r, szr g (snd r) -> pk P2 (k r)) ->
  pk P2 (ZIface.sbind (GzReadM.gz_read_loop strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f)
                         (ZHooksS.hooksS garb) fuel ffuel len acc g) k).
Proof.
  intros B garb f fuel ffuel len acc g P2 k Z0 W Hk. exact (pk_bind _ _ _ _ (read_loop_sz garb f fuel ffuel len acc g Z0 W) Hk).
Qed.

Ltac stepRs :=
  cbv beta iota zeta;
  match goal with
  | |- pk _ (ZIface.sbind (GzReadM.gz_skip_m _ _ _ _ _ _ _ _) _) => apply rbR_skip; [rcl | rcl | intros ? ?]
  | |- pk _ (ZIface.sbind (GzReadM.gz_read_loop _ _ _ _ _ _ _ _ _ _) _) => apply rbR_rloop; [rcl | rcl | intros ? ?]
  | |- _ => stepRf
  end.

Lemma read_sz : forall garb f fuel sfuel ffuel len g, SZ0 g -> 0 < gz_want g ->
  pk (fun r => szr g (snd r))
     (GzReadM.gz_read_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) (ZHooksS.hooksS garb)
        fuel sfuel ffuel len g).
Proof. intros garb f fuel sfuel ffuel len g Z0 W. unfold GzReadM.gz_read_m. repeat stepRs. all: rcl. Qed.

Lemma rbR_read : forall {B} garb f fuel sfuel ffuel len g (P2 : B -> Prop) k, SZ0 g -> 0 < gz_want g ->
  (forall r, szr g (snd r) -> pk P2 (k r)) ->
  pk P2 (ZIface.sbind (GzReadM.gz_read_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f)
                         (ZHooksS.hooksS garb) fuel sfuel ffuel len g) k).
Proof.
  intros B garb f fuel sfuel ffuel len g P2 k Z0 W Hk. exact (pk_bind _ _ _ _ (read_sz garb f fuel sfuel ffuel len g Z0 W) Hk).
Qed.

Ltac stepRr :=
  cbv beta iota zeta;
  match goal with
  | |- pk _ (ZIface.sbind (GzReadM.gz_read_m _ _ _ _ _ _ _ _ _ _) _) => apply rbR_read; [rcl | rcl | intros ? ?]
  | |- _ => stepRs
  end.

Lemma gzread_sz : forall garb f fuel sfuel ffuel len g, SZ0 g -> 0 < gz_want g ->
  pk (fun r => szr g (snd r))
     (GzReadM.gzread_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) (ZHooksS.hooksS garb)
        fuel sfuel ffuel len g).
Proof. intros garb f fuel sfuel ffuel len g Z0 W. unfold GzReadM.gzread_m. repeat stepRr. all: rcl. Qed.

 
Lemma runL_and : forall {A} n j garb (m : ZHooksS.gzhooks ZHooksS.zgS -> SMG A) own (R : A -> list N -> Prop) (P : A -> Prop),
  GzRunFacts.gz_runL n j garb m own R -> pk P (m (ZHooksS.hooksS garb)) ->
  GzRunFacts.gz_runL n j garb m own (fun a k => R a k /\ P a).
Proof.
  intros A n j garb m own R P H HP gh Wf.
  destruct (H gh Wf) as (a & gh' & es & E & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10).
  exists a, gh', es. cbv beta. do 10 (split; [assumption|]). split; [exact H10 | exact (HP gh a gh' E)].
Qed.

Lemma gz_look_runSZ : gz_look_runSZ_stmt.
Proof.
  intros g I Wd Z0. pose proof (rhinv_want g (proj1 (proj1 I))) as W.
  apply (runL_and _ _ _ _ _ (GzReadRun.rrelW g)
           (fun r => SZ0 (snd r) /\ (0 < gz_size g -> 0 < gz_size (snd r))
                     /\ (gz_size (snd r) = 0 -> GzReadM.gz_serious (snd r) = true))).
  - exact (GzReadRunPd.gz_look_runW g I Wd).
  - eapply pk_mono; [exact (look_sz ZHooksD.G0 g Z0 W) |].
    intros r ((S & _ & P) & E). split; [exact S | split; [exact P | exact E]].
Qed.

Lemma gz_fetch_runSZ : gz_fetch_runSZ_stmt.
Proof.
  intros g f I Wd Z0. pose proof (rhinv_want g (proj1 (proj1 I))) as W.
  apply (runL_and _ _ _ _ _ (GzReadRun.rrelW g) (fun r => SZ0 (snd r) /\ (0 < gz_size g -> 0 < gz_size (snd r)))).
  - exact (GzReadRunPd.gz_fetch_runW g f I Wd).
  - eapply pk_mono; [exact (fetch_sz ZHooksD.G0 f f g Z0 W) |].
    intros r (S & _ & P). split; [exact S | exact P].
Qed.

Lemma gz_skip_runSZ_of : GzReadRun.gz_skip_runW_stmt -> gz_skip_runSZ_stmt.
Proof.
  intros SW g f I Wd Z0. pose proof (rhinv_want g (proj1 I)) as W.
  apply (runL_and _ _ _ _ _ (GzReadRun.rrelW g) (fun r => SZ0 (snd r) /\ (0 < gz_size g -> 0 < gz_size (snd r)))).
  - exact (SW g f I Wd).
  - eapply pk_mono; [exact (skip_sz ZHooksD.G0 f f f g Z0 W) |].
    intros r (S & _ & P). split; [exact S | exact P].
Qed.

Lemma gz_read_runSZ_of : GzReadRun.gz_read_runW_stmt -> gz_read_runSZ_stmt.
Proof.
  intros RW g f len L I Wd Z0. pose proof (rhinv_want g (proj1 I)) as W.
  apply (runL_and _ _ _ _ _ (GzReadRun.rrelW g) (fun r => SZ0 (snd r))).
  - exact (RW g f len L I Wd).
  - eapply pk_mono; [exact (read_sz ZHooksD.G0 f f f f len g Z0 W) |].
    intros r (S & _). exact S.
Qed.

Lemma gzread_runSZ_of : GzReadRun.gzread_runW_stmt -> gzread_runSZ_stmt.
Proof.
  intros XW g f len L I Wd Z0. pose proof (rhinv_want g (proj1 I)) as W.
  apply (runL_and _ _ _ _ _ (GzReadRun.rrelW g) (fun r => SZ0 (snd r))).
  - exact (XW g f len L I Wd).
  - eapply pk_mono; [exact (gzread_sz ZHooksD.G0 f f f f len g Z0 W) |].
    intros r (S & _). exact S.
Qed.
