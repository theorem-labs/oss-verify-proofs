(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad RSim MPaths.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslPrimD ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzCloseRunS GzCloseOI.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen ZArmsD OIdef RSimD.
Import ListNotations.
Import ITree.Exc.

 
Definition Pk (p : option zobj) : Prop :=
  match p with Some (ZO_gz g) => GzCloseRunS.gzclose_ok g | _ => True end.
Definition TBLk (hs : list (handle zobj)) : Prop := Forall (fun e => Pk (h_p e)) hs.

Lemma TBLk_of_OKH : forall hs, RSimD.OKH hs -> TBLk hs.
Proof.
  intros hs H. unfold RSimD.OKH, TBLk in *. eapply Forall_impl; [| exact H].
  intros e. unfold Pk. destruct (h_p e) as [o|]; [| intros _; exact I].
  destruct o; intros He; try exact I. exact (GzCloseOI.gzclose_ok_of_OI_D g He).
Qed.

Lemma TBLk_nth : forall hs (slot : N), TBLk hs -> Pk (h_p (nthN slot hs h_empty)).
Proof.
  induction hs as [|e hs IH]; intros slot H; cbn [nthN]; [exact I|].
  inversion H as [|e' hs' He Hs]; subst.
  destruct (slot =? 0)%N; [exact He| apply IH; exact Hs].
Qed.

Lemma TBLk_set : forall hs (slot : N) e, TBLk hs -> Pk (h_p e) -> TBLk (set_nthN slot hs e).
Proof.
  induction hs as [|x hs IH]; intros slot e H He; cbn [set_nthN]; [constructor|].
  inversion H as [|x' hs' Hx Hs]; subst.
  destruct (slot =? 0)%N; constructor;
    first [exact He| exact Hs| exact Hx| exact (IH (N.pred slot) e Hs He)].
Qed.

Lemma Pk_empty : Pk (h_p (@h_empty zobj)).
Proof. exact I. Qed.

Lemma Pk_nongz : forall o, (forall g, o <> ZO_gz g) -> Pk (Some o).
Proof. intros o H. destruct o; try exact I. exfalso. exact (H g eq_refl). Qed.

 
Section HKeep.
Context {S1 S2 P1 P2 : Type}.
Variables (step1 step2 : node -> Model -> resp -> Model -> list event -> Prop).
Variables (Phi1 Phi2 : node -> Model -> Prop).
Variable RX : list (P1 * P2 * Z) -> rel S1 S2.
Context {CAP : Z -> list (P1 * P2 * Z) -> list (N * (P1 * P2 * Z)) -> list (P1 * P2 * Z) -> Prop}.
#[local] Abbreviation RSDatK := (RSimD.RSDat (CAP:=CAP) (T:=zt) (H:=zobj) step1 step2 Phi1 Phi2 RX).

Definition HKEEP1 {A} (m : MD S1 P1 zt zobj A) : Prop :=
  forall d s mo, RSimD.PATHS1 step1 Phi1 m d s mo (fun _ d' _ _ => d_h d' = d_h d).

Lemma RSDat_hkeep {A1 A2} E (w : dstate (P1 * P2) zt zobj) (m1 : MD S1 P1 zt zobj A1) (m2 : MD S2 P2 zt zobj A2) QA :
  HKEEP1 m1 -> RSDatK E w m1 m2 QA -> RSDatK E w m1 m2 (fun w' a1 a2 => QA w' a1 a2 /\ d_h w' = d_h w).
Proof.
  intros HK Hm.
  eapply RSimD.RSDat_post.
  - eapply RSimD.RSDat_conj1 with (I := fun (_ : A1) (d' : dstate P1 zt zobj) => d_h d' = d_h (RSimD.dmap fst w));
      [exact Hm|].
    intros s1 mo1 s2 mo2 _. exact (HK (RSimD.dmap fst w) s1 mo1).
  - intros w' a1 a2 [HQ HI]. split; [exact HQ|]. cbv beta in HI. rewrite !RSimD.d_h_dmap in HI. exact HI.
Qed.

Lemma HKEEP1_ret {A} (a : A) : HKEEP1 (retD a).
Proof.
  unfold HKEEP1, RSimD.PATHS1. intros d s mo _ tr a' d' s' mo' Hp. unfold retD in Hp.
  apply (tpath_mret (st:=step1)) in Hp. destruct Hp as (E & _ & _). inversion E; subst. reflexivity.
Qed.

Lemma HKEEP1_get : HKEEP1 (getD (St:=S1) (ptr:=P1) (T:=zt) (H:=zobj)).
Proof.
  unfold HKEEP1, RSimD.PATHS1. intros d s mo _ tr a' d' s' mo' Hp. unfold getD in Hp.
  apply (tpath_mret (st:=step1)) in Hp. destruct Hp as (E & _ & _). inversion E; subst. reflexivity.
Qed.

Lemma HKEEP1_modify (f : dstate P1 zt zobj -> dstate P1 zt zobj) :
  (forall d, d_h (f d) = d_h d) -> HKEEP1 (modifyD (St:=S1) f).
Proof.
  intros Hf. unfold HKEEP1, RSimD.PATHS1. intros d s mo _ tr a' d' s' mo' Hp. unfold modifyD in Hp.
  apply (tpath_mret (st:=step1)) in Hp. destruct Hp as (E & _ & _). inversion E; subst. apply Hf.
Qed.

Lemma HKEEP1_unr {A} : HKEEP1 (unrD (A:=A) (St:=S1) (ptr:=P1) (T:=zt) (H:=zobj)).
Proof.
  unfold HKEEP1, RSimD.PATHS1. intros d s mo _ tr a' d' s' mo' Hp. unfold unrD in Hp.
  apply (tpath_munr (st:=step1)) in Hp. destruct Hp as (E & _ & _). discriminate E.
Qed.

Lemma HKEEP1_liftP {A} (m : Monad.M S1 A) : HKEEP1 (liftP (ptr:=P1) (T:=zt) (H:=zobj) m).
Proof.
  unfold HKEEP1, RSimD.PATHS1. intros d s mo _ tr a' d' s' mo' Hp. unfold liftP in Hp.
  apply (tpath_mbind_ok (st:=step1)) in Hp. destruct Hp as (tr1 & a & s1 & mo1 & tr2 & _ & H2 & _).
  apply (tpath_mret (st:=step1)) in H2. destruct H2 as (E & _ & _). inversion E; subst. reflexivity.
Qed.

Lemma HKEEP1_pure {A} (f : dstate P1 zt zobj -> A * dstate P1 zt zobj) :
  (forall d, d_h (snd (f d)) = d_h d) -> HKEEP1 (pureD (St:=S1) f).
Proof.
  intros Hf. unfold HKEEP1, RSimD.PATHS1. intros d s mo _ tr a' d' s' mo' Hp. unfold pureD in Hp.
  apply (tpath_mret (st:=step1)) in Hp. destruct Hp as (E & _ & _). specialize (Hf d). revert E Hf.
  destruct (f d) as [a0 d0]. intros E Hf. inversion E; subst. exact Hf.
Qed.

Lemma HKEEP1_bind {A B} (m : MD S1 P1 zt zobj A) (k : A -> MD S1 P1 zt zobj B) :
  HKEEP1 m -> (forall a, HKEEP1 (k a)) -> HKEEP1 (bindD m k).
Proof.
  unfold HKEEP1, RSimD.PATHS1. intros Hm Hk d s mo HG tr b d' s' mo' Hp. unfold bindD in Hp, HG.
  apply (tpath_mbind_ok (st:=step1)) in Hp. destruct Hp as (tr1 & [a d1] & s1 & mo1 & tr2 & H1 & H2 & ->).
  unfold mbind in HG.
  pose proof (tglob_ebind_l step1 Phi1 _ _ _ HG) as HG1.
  pose proof (tglob_ebind_r step1 Phi1 _ _ _ _ _ _ HG H1) as HG2.
  pose proof (Hm d s mo HG1 tr1 a d1 s1 mo1 H1) as E1.
  pose proof (Hk a d1 s1 mo1 HG2 tr2 b d' s' mo' H2) as E2.
  rewrite E2. exact E1.
Qed.

 
Ltac hk_base :=
  repeat match goal with
  | |- HKEEP1 (DslPrimD.bind _ _) => unfold DslPrimD.bind
  | |- HKEEP1 (DslPrimD.ret _) => unfold DslPrimD.ret
  | |- HKEEP1 (DslPrimD.modify _) => unfold DslPrimD.modify
  | |- HKEEP1 (bindD _ _) => apply HKEEP1_bind; [| intros ?; cbv beta]
  | |- HKEEP1 (retD _) => apply HKEEP1_ret
  | |- HKEEP1 getD => apply HKEEP1_get
  | |- HKEEP1 (liftP _) => apply HKEEP1_liftP
  | |- HKEEP1 unrD => apply HKEEP1_unr
  | |- HKEEP1 (modifyD _) => apply HKEEP1_modify; intros ?; reflexivity
  | |- HKEEP1 (pureD _) =>
      apply HKEEP1_pure; intros ?; cbv beta;
      repeat (lazymatch goal with |- context [match ?x with _ => _ end] => destruct x end); reflexivity
  | |- HKEEP1 (match ?x with _ => _ end) => destruct x
  | |- HKEEP1 (if ?b then _ else _) => destruct b
  end.

Lemma HKEEP1_choice (n : N) : HKEEP1 (DslPrimD.dsl_choice (St:=S1) (ptr:=P1) (T:=zt) (H:=zobj) n).
Proof. unfold DslPrimD.dsl_choice, DslPrimD.dsl_u8. hk_base. Qed.

Lemma HKEEP1_replayD (dmalloc : Z -> Monad.M S1 (option P1)) (dfree : P1 -> Monad.M S1 unit) log :
  HKEEP1 (ZHooksD.replayD dmalloc dfree (T:=zt) (H:=zobj) log).
Proof. induction log as [|e log IH]; cbn [ZHooksD.replayD]; [hk_base|]. destruct e; hk_base; exact IH. Qed.

Lemma HKEEP1_zliftD (dmalloc : Z -> Monad.M S1 (option P1)) (dfree : P1 -> Monad.M S1 unit) {A} req garb m :
  HKEEP1 (ZHooksD.zliftD dmalloc dfree (T:=zt) (H:=zobj) (A:=A) req garb m).
Proof. unfold ZHooksD.zliftD. hk_base; apply HKEEP1_replayD. Qed.

Lemma HKEEP1_zliftS (dmalloc : Z -> Monad.M S1 (option P1)) (dfree : P1 -> Monad.M S1 unit) {A} garb m :
  HKEEP1 (ZHooksS.zliftS dmalloc dfree (A:=A) garb m).
Proof. unfold ZHooksS.zliftS. hk_base; apply HKEEP1_replayD. Qed.

 
Lemma HKEEP1_zkill_def (malloc1 : Z -> Monad.M S1 (option P1)) (free1 : P1 -> Monad.M S1 unit) z ds :
  HKEEP1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_def malloc1 free1 z ds).
Proof. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_def. hk_base; apply HKEEP1_zliftD. Qed.
Lemma HKEEP1_zkill_inf (malloc1 : Z -> Monad.M S1 (option P1)) (free1 : P1 -> Monad.M S1 unit) z st :
  HKEEP1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_inf malloc1 free1 z st).
Proof. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_inf. hk_base; apply HKEEP1_zliftD. Qed.
Lemma HKEEP1_zkill_gz (malloc1 : Z -> Monad.M S1 (option P1)) (free1 : P1 -> Monad.M S1 unit) g :
  HKEEP1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_gz malloc1 free1 g).
Proof. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_gz. hk_base; apply HKEEP1_zliftS. Qed.

 
Section Kill.
Variables (kill1 : Z -> option zobj -> Z -> MD S1 P1 zt zobj unit) (kill2 : Z -> option zobj -> Z -> MD S2 P2 zt zobj unit).
Hypothesis HK : forall kind p n, Pk p ->
  RSimD.RSD (CAP:=CAP) (T:=zt) (H:=zobj) step1 step2 Phi1 Phi2 RX (kill1 kind p n) (kill2 kind p n).
Hypothesis HKK : forall kind p n, HKEEP1 (kill1 kind p n).

Lemma dsl_hclear_Rk slot : forall E w, TBLk (d_h w) ->
  RSDatK E w (DslPrimD.dsl_hclear kill1 slot) (DslPrimD.dsl_hclear kill2 slot) (fun w' a1 a2 => a1 = a2 /\ TBLk (d_h w')).
Proof.
  intros E w HT. unfold DslPrimD.dsl_hclear, DslPrimD.bind, DslPrimD.ret, DslPrimD.modify.
  eapply RSimD.RSDat_bind with (QA := fun w' (e1 e2 : handle zobj) => w' = w /\ e1 = nthN slot (d_h w) h_empty /\ e2 = e1).
  - unfold RSimD.RSDat, DslPrimD.handle_at, pureD. apply rsim_ret. intros s1 mo1 s2 mo2 HR.
    unfold RSimD.QW. exists w. cbn [fst snd].
    split; [split; [reflexivity| split; reflexivity]|]. split; [reflexivity|]. split; [reflexivity| exact HR].
  - intros w' e1 e2 (-> & -> & ->). cbv beta.
    destruct (h_kind (nthN slot (d_h w) h_empty) =? 0).
    + apply RSimD.RSDat_retg. split; [reflexivity| exact HT].
    + eapply RSimD.RSDat_bind with (QA := fun w' (u1 u2 : unit) => w' = sd_h w (set_nthN slot (d_h w) h_empty)).
      * unfold RSimD.RSDat, modifyD. apply rsim_ret. intros s1 mo1 s2 mo2 HR.
        unfold RSimD.QW. exists (sd_h w (set_nthN slot (d_h w) h_empty)). cbn [fst snd].
        split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
        exact (RSimD.RW_fields RX E w _ _ _ _ _ eq_refl HR).
      * intros w2 u1 u2 ->. cbv beta.
        eapply RSimD.RSDat_post.
        -- apply RSDat_hkeep; [apply HKK|]. apply (HK _ _ _ (TBLk_nth (d_h w) slot HT)).
        -- intros w3 a1 a2 [Ha Hh]. split; [exact Ha|]. rewrite Hh.
           change (TBLk (set_nthN slot (d_h w) h_empty)). apply TBLk_set; [exact HT| exact I].
Qed.

Lemma dsl_hput_Rk L kind p n : Pk p -> forall E w, TBLk (d_h w) ->
  RSDatK E w (DslPrimD.dsl_hput L kill1 kind p n) (DslPrimD.dsl_hput L kill2 kind p n)
    (fun w' a1 a2 => a1 = a2 /\ TBLk (d_h w')).
Proof.
  intros Hp E w HT. unfold DslPrimD.dsl_hput, DslPrimD.bind, DslPrimD.ret, DslPrimD.modify.
  eapply RSimD.RSDat_bind; [apply RSDat_hkeep; [apply HKEEP1_choice| apply RSimD.dsl_choice_R]|].
  intros w1 s1 s2 [Ha Hh1]. destruct Ha. cbv beta.
  eapply RSimD.RSDat_bind; [apply dsl_hclear_Rk; rewrite Hh1; exact HT|].
  intros w2 u1 u2 [_ HT2]. cbv beta.
  eapply RSimD.RSDat_bind with (QA := fun w' (u1 u2 : unit) =>
    w' = sd_h w2 (set_nthN s1 (d_h w2) {| h_kind := kind; h_p := p; h_n := n |})).
  - unfold RSimD.RSDat, modifyD. apply rsim_ret. intros r1 mo1 r2 mo2 HR.
    unfold RSimD.QW. exists (sd_h w2 (set_nthN s1 (d_h w2) {| h_kind := kind; h_p := p; h_n := n |})). cbn [fst snd].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    exact (RSimD.RW_fields RX E w2 _ _ _ _ _ eq_refl HR).
  - intros w3 v1 v2 ->. cbv beta. apply RSimD.RSDat_retg. split; [reflexivity|].
    change (TBLk (set_nthN s1 (d_h w2) {| h_kind := kind; h_p := p; h_n := n |})). apply TBLk_set; [exact HT2| exact Hp].
Qed.

Lemma dsl_hdrop_Rk L kind : forall E w, TBLk (d_h w) ->
  RSDatK E w (DslPrimD.dsl_hdrop L kill1 kind) (DslPrimD.dsl_hdrop L kill2 kind) (fun w' a1 a2 => a1 = a2 /\ TBLk (d_h w')).
Proof.
  intros E w HT. unfold DslPrimD.dsl_hdrop, DslPrimD.bind, DslPrimD.ret.
  eapply RSimD.RSDat_bind; [apply RSDat_hkeep; [apply HKEEP1_choice| apply RSimD.dsl_choice_R]|].
  intros w1 s1 s2 [Ha Hh1]. destruct Ha. cbv beta. apply RSimD.RSDat_getD_bind. cbv beta. rewrite !RSimD.d_h_dmap.
  lazymatch goal with |- context [match ?x with Some _ => _ | None => _ end] => destruct x as [slot|] end.
  - eapply RSimD.RSDat_bind; [apply dsl_hclear_Rk; rewrite Hh1; exact HT|].
    intros w2 u1 u2 [_ HT2]. cbv beta. apply RSimD.RSDat_retg. split; [reflexivity| exact HT2].
  - apply RSimD.RSDat_retg. split; [reflexivity|]. rewrite Hh1. exact HT.
Qed.
End Kill.

Lemma hstore_Rk slot kind o n : Pk (Some o) -> forall E w, TBLk (d_h w) ->
  RSDatK E w (ZArmsGen.hstore slot kind o n) (ZArmsGen.hstore slot kind o n) (fun w' a1 a2 => a1 = a2 /\ TBLk (d_h w')).
Proof.
  intros Ho E w HT. unfold ZArmsGen.hstore, DslPrimD.modify, RSimD.RSDat, modifyD. apply rsim_ret.
  intros s1 mo1 s2 mo2 HR. unfold RSimD.QW.
  exists (sd_h w (set_nthN slot (d_h w) {| h_kind := kind; h_p := Some o; h_n := n |})). cbn [fst snd].
  split; [split; [reflexivity|]|].
  - change (TBLk (set_nthN slot (d_h w) {| h_kind := kind; h_p := Some o; h_n := n |})). apply TBLk_set; [exact HT| exact Ho].
  - split; [reflexivity|]. split; [reflexivity|]. exact (RSimD.RW_fields RX E w _ _ _ _ _ eq_refl HR).
Qed.
End HKeep.

 
Ltac khead t := lazymatch t with ?f _ => khead f | _ => t end.
Ltac hk_gen :=
  repeat first
    [ lazymatch goal with
      | |- HKEEP1 _ _ (DslPrimD.bind _ _) => unfold DslPrimD.bind
      | |- HKEEP1 _ _ (DslPrimD.ret _) => unfold DslPrimD.ret
      | |- HKEEP1 _ _ (DslPrimD.modify _) => unfold DslPrimD.modify
      | |- HKEEP1 _ _ (bindD _ _) => apply HKEEP1_bind; [| intros ?; cbv beta]
      | |- HKEEP1 _ _ (retD _) => apply HKEEP1_ret
      | |- HKEEP1 _ _ getD => apply HKEEP1_get
      | |- HKEEP1 _ _ (liftP _) => apply HKEEP1_liftP
      | |- HKEEP1 _ _ unrD => apply HKEEP1_unr
      | |- HKEEP1 _ _ (modifyD _) => apply HKEEP1_modify; intros ?; reflexivity
      | |- HKEEP1 _ _ (pureD _) =>
          apply HKEEP1_pure; intros ?; cbv beta;
          repeat (lazymatch goal with |- context [match ?x with _ => _ end] => destruct x end); reflexivity
      | |- HKEEP1 _ _ (ZHooksD.zliftD _ _ _ _ _) => apply HKEEP1_zliftD
      | |- HKEEP1 _ _ (ZHooksS.zliftS _ _ _ _) => apply HKEEP1_zliftS
      | |- HKEEP1 _ _ (ZHooksD.replayD _ _ _) => apply HKEEP1_replayD
      | |- HKEEP1 _ _ (match ?x with _ => _ end) => destruct x
      | |- HKEEP1 _ _ (if ?b then _ else _) => destruct b
      end
    | lazymatch goal with |- HKEEP1 _ _ ?m => let h := khead m in progress unfold h end ].

 
Section RoomTbl.
Context {S1 S2 P1 P2 : Type}.
Variables (step1 step2 : node -> Model -> resp -> Model -> list event -> Prop).
Variables (Phi1 Phi2 : node -> Model -> Prop).
Variable RX : list (P1 * P2 * Z) -> rel S1 S2.
Context {CAP : Z -> list (P1 * P2 * Z) -> list (N * (P1 * P2 * Z)) -> list (P1 * P2 * Z) -> Prop}.
Context {LROOM : nat -> Z -> Prop}.
#[local] Abbreviation W := (dstate (P1 * P2) zt zobj).
#[local] Abbreviation MD1 := (MD S1 P1 zt zobj).
#[local] Abbreviation MD2 := (MD S2 P2 zt zobj).
#[local] Abbreviation RSDatK := (RSimD.RSDat (CAP:=CAP) (T:=zt) (H:=zobj) step1 step2 Phi1 Phi2 RX).
#[local] Abbreviation RSDatKr k := (RSimD.RSDat (CAP:=RSimD.CAPr (CAP:=CAP) (LROOM:=LROOM) k) (T:=zt) (H:=zobj)
                                     step1 step2 Phi1 Phi2 RX).

 
Lemma RSDat_frame_tkw {A} k E (w : W) (m1 : MD1 A) (m2 : MD2 A) :
  RSDatKr k E w m1 m2 (fun w' a1 a2 => a1 = a2 /\ TBLk (d_h w')) -> LROOM (length (d_blocks w)) k ->
  RSDatK E w m1 m2 (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) k /\ TBLk (d_h w')).
Proof.
  intros Hm HR. unfold RSimD.RSDat in *. eapply rsim_pre.
  - eapply rsim_post; [exact Hm|].
    intros [a1 d1] [a2 d2] s1 mo1 s2 mo2 (w' & [HQa HQt] & H1 & H2 & HX & HC & HR'). exists w'. cbn [fst snd] in *.
    split; [split; [exact HQa| split; [exact HR'| exact HQt]]|]. split; [exact H1|]. split; [exact H2|].
    split; [exact HX| exact HC].
  - intros s1 mo1 s2 mo2 [HX HC]. split; [exact HX| split; [exact HC| exact HR]].
Qed.

 
Lemma RSDat_frame_tk {A} k E (w : W) (m1 : MD1 A) (m2 : MD2 A) :
  RSDatKr k E w m1 m2 RSimD.eqA -> HKEEP1 step1 Phi1 m1 -> LROOM (length (d_blocks w)) k -> TBLk (d_h w) ->
  RSDatK E w m1 m2 (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) k /\ TBLk (d_h w')).
Proof.
  intros Hm HK HR HT. apply RSDat_frame_tkw; [| exact HR].
  eapply RSimD.RSDat_post; [apply (RSDat_hkeep step1 step2 Phi1 Phi2 RX); [exact HK| exact Hm]|].
  intros w' a1 a2 [Ha Hh]. split; [exact Ha|]. rewrite Hh. exact HT.
Qed.

Lemma RSDat_bind_roomT {A B1 B2} k E (w : W) (m1 : MD1 A) (m2 : MD2 A) (f1 : A -> MD1 B1) (f2 : A -> MD2 B2) QB :
  RSDatK E w m1 m2 (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) k /\ TBLk (d_h w')) ->
  (forall w' a, LROOM (length (d_blocks w')) k -> TBLk (d_h w') -> RSDatK E w' (f1 a) (f2 a) QB) ->
  RSDatK E w (bindD m1 f1) (bindD m2 f2) QB.
Proof. intros Hm Hk. eapply RSimD.RSDat_bind; [exact Hm|]. intros w' a1 a2 (<- & HR & HT). exact (Hk w' a1 HR HT). Qed.

Lemma RSDat_post_roomT {A} k E (w : W) (m1 : MD1 A) (m2 : MD2 A) (QB : W -> A -> A -> Prop) :
  RSDatK E w m1 m2 (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) k /\ TBLk (d_h w')) ->
  (forall w' a, LROOM (length (d_blocks w')) k -> TBLk (d_h w') -> QB w' a a) -> RSDatK E w m1 m2 QB.
Proof. intros Hm Hk. eapply RSimD.RSDat_post; [exact Hm|]. intros w' a1 a2 (<- & HR & HT). exact (Hk w' a1 HR HT). Qed.
End RoomTbl.
