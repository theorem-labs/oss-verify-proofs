(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState Deflate InflateState Inflate InflateHead.
Import -(notations) ZIface DeflateState Deflate InflateState Inflate InflateHead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad Stdio AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2 NodesA TsafeQA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokLogicSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZLogFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZLiftFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZLogCompress. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZLogUncompress.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokPrimSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokCapsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM GzCloseRunS GzCloseRunNoWfPf ZHooksS GzRunS DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require RSimD ArmSpecSA ZArmsD.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DinvLiftA OIdef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState GzStateS.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslPrimDFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWriteRun.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section Tick.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).

  Local Notation DS := (dstate aptr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).
  Local Notation MD := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.MD PStateA aptr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).
  Local Notation ZSTEP := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all (amallocD RESV) afreeD psa_so set_so_psa).
  Local Notation KILLD := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.KILLD_SA RESV).
   
  Local Notation OKHd := (fun d : DS => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.OKH (d_h d)).

   
  Definition TK {X} (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.Tick.MD X) (n : Z) : Prop :=
    forall (d : DS) s, 0 <= d_alloc_n d -> d_alloc_n d + n < 2 ^ 32 ->
      Keeps.tall (fun p => d_alloc_n d <= d_alloc_n (snd (fst p)) <= d_alloc_n d + n) (m d s).

   
   
   
  Lemma tall_true : forall {R} (t : itree node (exc R)), Keeps.tall (fun _ => True) t.
  Proof. intros R t. induction t as [[|r]|n k IH]; cbn; [exact I| exact I| exact IH]. Qed.

  Lemma TK_mono {X} (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.Tick.MD X) n n' : TK m n -> n <= n' -> TK m n'.
  Proof.
    intros Hm Hn d s H0 H1. eapply Keeps.tall_mono; [exact (Hm d s H0 ltac:(lia))|].
    intros p Hp. cbv beta in Hp |- *. lia.
  Qed.

  Lemma TK_ret {X} (a : X) : TK (retD a) 0.
  Proof. intros d s H0 H1. unfold retD, mret. cbn. lia. Qed.

  Lemma TK_ret' {X} (a : X) : TK (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret a) 0.
  Proof. apply TK_ret. Qed.

  Lemma TK_bind {X Y} (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.Tick.MD X) (f : X -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.Tick.MD Y) n1 n2 n :
    TK m n1 -> (forall x, TK (f x) n2) -> 0 <= n2 -> n1 + n2 <= n -> TK (bindD m f) n.
  Proof.
    intros Hm Hf Hn2 Hn d s H0 H1. unfold bindD, mbind. cbv beta.
    eapply Keeps.tall_ebind; [exact (Hm d s H0 ltac:(lia))|]. intros p Hp. cbv beta in Hp.
    eapply Keeps.tall_mono; [exact (Hf (fst (fst p)) (snd (fst p)) (snd p) ltac:(lia) ltac:(lia))|].
    intros q Hq. cbv beta in Hq |- *. lia.
  Qed.

  Lemma TK_bind0 {X Y} (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.Tick.MD X) (f : X -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.Tick.MD Y) : TK m 0 -> (forall x, TK (f x) 0) -> TK (bindD m f) 0.
  Proof. intros Hm Hf. exact (TK_bind m f 0 0 0 Hm Hf ltac:(lia) ltac:(lia)). Qed.

   
  Lemma TK_bind_l {X Y} (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.Tick.MD X) (f : X -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.Tick.MD Y) n : TK m 0 -> (forall x, TK (f x) n) -> 0 <= n -> TK (bindD m f) n.
  Proof. intros Hm Hf Hn. exact (TK_bind m f 0 n n Hm Hf Hn ltac:(lia)). Qed.

  Lemma TK_bind_r {X Y} (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.Tick.MD X) (f : X -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.Tick.MD Y) n : TK m n -> (forall x, TK (f x) 0) -> TK (bindD m f) n.
  Proof. intros Hm Hf. exact (TK_bind m f n 0 n Hm Hf ltac:(lia) ltac:(lia)). Qed.

  Lemma TK_get : TK getD 0.
  Proof. intros d s H0 H1. unfold getD, mret. cbn. lia. Qed.

   
  Lemma TK_getk {X} (f : DS -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.Tick.MD X) n :
    (forall d s, 0 <= d_alloc_n d -> d_alloc_n d + n < 2 ^ 32 ->
       Keeps.tall (fun p => d_alloc_n d <= d_alloc_n (snd (fst p)) <= d_alloc_n d + n) (f d d s)) ->
    TK (bindD getD f) n.
  Proof. intros Hf d s H0 H1. unfold bindD, getD, mbind, mret. cbn. exact (Hf d s H0 H1). Qed.

  Lemma TK_modify (f : DS -> DS) : (forall d, d_alloc_n (f d) = d_alloc_n d) -> TK (modifyD f) 0.
  Proof. intros Hf d s H0 H1. unfold modifyD, mret. cbn. rewrite Hf. lia. Qed.

  Lemma TK_modify' (f : DS -> DS) : (forall d, d_alloc_n (f d) = d_alloc_n d) -> TK (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.modify f) 0.
  Proof. apply TK_modify. Qed.

  Lemma TK_pure {X} (f : DS -> X * DS) : (forall d, d_alloc_n (snd (f d)) = d_alloc_n d) -> TK (pureD f) 0.
  Proof. intros Hf d s H0 H1. unfold pureD, mret. cbn. rewrite Hf. lia. Qed.

  Lemma TK_liftP {X} (m : Monad.M PStateA X) : TK (liftP m) 0.
  Proof.
    intros d s H0 H1. unfold liftP, mbind, mret. cbv beta.
    eapply Keeps.tall_ebind; [apply tall_true|]. intros p _. cbn. lia.
  Qed.

  Lemma TK_unr {X} : TK (unrD (A:=X)) 0.
  Proof. intros d s H0 H1. exact I. Qed.

  Ltac tk_if := cbv beta zeta; match goal with |- TK (if ?b then _ else _) _ => destruct b end.

   
  

   
  Definition TKP (PRE : DS -> Prop) {X} (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.Tick.MD X) (n : Z) : Prop :=
    forall (d : DS) s, 0 <= d_alloc_n d -> d_alloc_n d + n < 2 ^ 32 -> PRE d ->
      Keeps.tall (fun p => d_alloc_n d <= d_alloc_n (snd (fst p)) <= d_alloc_n d + n) (m d s).

  Definition KEEPS (PRE : DS -> Prop) {X} (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.Tick.MD X) : Prop :=
    forall (d : DS) s, PRE d -> Keeps.tall (fun p => PRE (snd (fst p))) (m d s).

  Lemma tall_conj : forall {R} (P Q : R -> Prop) (t : itree node (exc R)),
    Keeps.tall P t -> Keeps.tall Q t -> Keeps.tall (fun r => P r /\ Q r) t.
  Proof.
    intros R P Q t. induction t as [[|r]|n k IH]; cbn; intros HP HQ;
      [exact I| exact (conj HP HQ)| intros rsp; exact (IH rsp (HP rsp) (HQ rsp))].
  Qed.

  Lemma TKP_of_TK : forall PRE {X} (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.Tick.MD X) n, TK m n -> TKP PRE m n.
  Proof. intros PRE X m n Hm d s H0 H1 _. exact (Hm d s H0 H1). Qed.

  Lemma TKP_mono : forall (P Q : DS -> Prop) {X} (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.Tick.MD X) n n',
    (forall d, P d -> Q d) -> TKP Q m n -> n <= n' -> TKP P m n'.
  Proof.
    intros P Q X m n n' HPQ Hm Hn d s H0 H1 HP. eapply Keeps.tall_mono; [exact (Hm d s H0 ltac:(lia) (HPQ d HP))|].
    intros p Hp. cbv beta in Hp |- *. lia.
  Qed.

  Lemma KEEPS_true : forall {X} (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.Tick.MD X), KEEPS (fun _ => True) m.
  Proof. intros X m d s _. apply tall_true. Qed.

   
  Lemma TKP_bind_r : forall PRE {X Y} (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.Tick.MD X)
      (f : X -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.Tick.MD Y) n1 n2 n,
    TKP PRE m n1 -> (forall x, TK (f x) n2) -> 0 <= n2 -> n1 + n2 <= n -> TKP PRE (bindD m f) n.
  Proof.
    intros PRE X Y m f n1 n2 n Hm Hf Hn2 Hn d s H0 H1 HP. unfold bindD, mbind. cbv beta.
    eapply Keeps.tall_ebind; [exact (Hm d s H0 ltac:(lia) HP)|]. intros p Hp. cbv beta in Hp.
    eapply Keeps.tall_mono; [exact (Hf (fst (fst p)) (snd (fst p)) (snd p) ltac:(lia) ltac:(lia))|].
    intros q Hq. cbv beta in Hq |- *. lia.
  Qed.

   
  Lemma TKP_bind_l : forall PRE {X Y} (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.Tick.MD X)
      (f : X -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.Tick.MD Y) n1 n2 n,
    KEEPS PRE m -> TK m n1 -> (forall x, TKP PRE (f x) n2) -> 0 <= n2 -> n1 + n2 <= n -> TKP PRE (bindD m f) n.
  Proof.
    intros PRE X Y m f n1 n2 n Hk Hm Hf Hn2 Hn d s H0 H1 HP. unfold bindD, mbind. cbv beta.
    eapply Keeps.tall_ebind; [exact (tall_conj _ _ _ (Hk d s HP) (Hm d s H0 ltac:(lia)))|]. intros p [Hp1 Hp2]. cbv beta in Hp1, Hp2.
    eapply Keeps.tall_mono; [exact (Hf (fst (fst p)) (snd (fst p)) (snd p) ltac:(lia) ltac:(lia) Hp1)|].
    intros q Hq. cbv beta in Hq |- *. lia.
  Qed.

   
  Lemma TKP_pure_k : forall PRE {X Y} (f : DS -> X * DS) (g : X -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.Tick.MD Y) n,
    (forall d, snd (f d) = d) -> (forall d, PRE d -> TK (g (fst (f d))) n) -> TKP PRE (bindD (pureD f) g) n.
  Proof.
    intros PRE X Y f g n Hs Hg d s H0 H1 HP. pose proof (Hs d) as E. pose proof (Hg d HP) as G.
    unfold bindD, pureD, mbind, mret. cbn.
    destruct (f d) as [x d'] eqn:Ef. cbn [fst snd] in E, G |- *. subst d'. exact (G d s H0 H1).
  Qed.

  Lemma KEEPS_ret : forall PRE {X} (a : X), KEEPS PRE (retD a).
  Proof. intros PRE X a d s HP. unfold retD, mret. cbn. exact HP. Qed.

  Lemma KEEPS_ret' : forall PRE {X} (a : X), KEEPS PRE (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret a).
  Proof. intros PRE X a. apply KEEPS_ret. Qed.

  Lemma KEEPS_bind : forall PRE {X Y} (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.Tick.MD X)
      (f : X -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.Tick.MD Y),
    KEEPS PRE m -> (forall x, KEEPS PRE (f x)) -> KEEPS PRE (bindD m f).
  Proof.
    intros PRE X Y m f Hm Hf d s HP. unfold bindD, mbind. cbv beta.
    eapply Keeps.tall_ebind; [exact (Hm d s HP)|]. intros p Hp. cbv beta in Hp.
    exact (Hf (fst (fst p)) (snd (fst p)) (snd p) Hp).
  Qed.

  Lemma KEEPS_get : forall PRE, KEEPS PRE getD.
  Proof. intros PRE d s HP. unfold getD, mret. cbn. exact HP. Qed.

  Lemma KEEPS_modify : forall PRE (f : DS -> DS), (forall d, PRE d -> PRE (f d)) -> KEEPS PRE (modifyD f).
  Proof. intros PRE f Hf d s HP. unfold modifyD, mret. cbn. exact (Hf d HP). Qed.

  Lemma KEEPS_modify' : forall PRE (f : DS -> DS), (forall d, PRE d -> PRE (f d)) ->
    KEEPS PRE (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.modify f).
  Proof. intros PRE f Hf. apply KEEPS_modify. exact Hf. Qed.

  Lemma KEEPS_pure : forall PRE {X} (f : DS -> X * DS), (forall d, PRE d -> PRE (snd (f d))) -> KEEPS PRE (pureD f).
  Proof. intros PRE X f Hf d s HP. unfold pureD, mret. cbn. exact (Hf d HP). Qed.

  Lemma KEEPS_liftP : forall PRE {X} (m : Monad.M PStateA X), KEEPS PRE (liftP m).
  Proof.
    intros PRE X m d s HP. unfold liftP, mbind, mret. cbv beta.
    eapply Keeps.tall_ebind; [apply tall_true|]. intros p _. cbn. exact HP.
  Qed.

  Lemma KEEPS_unr : forall PRE {X}, KEEPS PRE (unrD (A:=X)).
  Proof. intros PRE X d s HP. exact I. Qed.

   
   
   
  Definition KEEPS2 (F1 F2 : DS -> Prop) {X} (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.Tick.MD X) : Prop :=
    forall (d : DS) s, F1 d -> Keeps.tall (fun p => F2 (snd (fst p))) (m d s).

  Lemma KEEPS_KEEPS2 : forall F {X} (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.Tick.MD X), KEEPS F m <-> KEEPS2 F F m.
  Proof. intros F X m. split; intros H; exact H. Qed.

  Lemma KEEPS2_conseq : forall (F1 F1' F2 F2' : DS -> Prop) {X} (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.Tick.MD X),
    (forall d, F1' d -> F1 d) -> (forall d, F2 d -> F2' d) -> KEEPS2 F1 F2 m -> KEEPS2 F1' F2' m.
  Proof.
    intros F1 F1' F2 F2' X m H1 H2 Hm d s Hd. eapply Keeps.tall_mono; [exact (Hm d s (H1 d Hd))|].
    intros p Hp. exact (H2 _ Hp).
  Qed.

  Lemma KEEPS2_weaken : forall (F1 F2 F2' : DS -> Prop) {X} (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.Tick.MD X),
    (forall d, F2 d -> F2' d) -> KEEPS2 F1 F2 m -> KEEPS2 F1 F2' m.
  Proof. intros F1 F2 F2' X m H2 Hm. exact (KEEPS2_conseq F1 F1 F2 F2' m (fun d Hd => Hd) H2 Hm). Qed.

  Lemma KEEPS2_bind : forall (F1 F2 F3 : DS -> Prop) {X Y} (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.Tick.MD X)
      (f : X -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.Tick.MD Y),
    KEEPS2 F1 F2 m -> (forall x, KEEPS2 F2 F3 (f x)) -> KEEPS2 F1 F3 (bindD m f).
  Proof.
    intros F1 F2 F3 X Y m f Hm Hf d s Hd. unfold bindD, mbind. cbv beta.
    eapply Keeps.tall_ebind; [exact (Hm d s Hd)|]. intros p Hp. cbv beta in Hp.
    exact (Hf (fst (fst p)) (snd (fst p)) (snd p) Hp).
  Qed.

  Lemma KEEPS2_ret : forall (F1 F2 : DS -> Prop) {X} (a : X), (forall d, F1 d -> F2 d) -> KEEPS2 F1 F2 (retD a).
  Proof. intros F1 F2 X a H d s Hd. unfold retD, mret. cbn. exact (H d Hd). Qed.

  Lemma KEEPS2_ret' : forall (F1 F2 : DS -> Prop) {X} (a : X), (forall d, F1 d -> F2 d) ->
    KEEPS2 F1 F2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret a).
  Proof. intros F1 F2 X a H. exact (KEEPS2_ret F1 F2 a H). Qed.

  Lemma KEEPS2_modify : forall (F1 F2 : DS -> Prop) (f : DS -> DS), (forall d, F1 d -> F2 (f d)) -> KEEPS2 F1 F2 (modifyD f).
  Proof. intros F1 F2 f Hf d s Hd. unfold modifyD, mret. cbn. exact (Hf d Hd). Qed.

  Lemma KEEPS2_modify' : forall (F1 F2 : DS -> Prop) (f : DS -> DS), (forall d, F1 d -> F2 (f d)) ->
    KEEPS2 F1 F2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.modify f).
  Proof. intros F1 F2 f Hf. exact (KEEPS2_modify F1 F2 f Hf). Qed.

  Lemma KEEPS2_liftP : forall F {X} (m : Monad.M PStateA X), KEEPS2 F F (liftP m).
  Proof. intros F X m. apply KEEPS_KEEPS2. apply KEEPS_liftP. Qed.

  Lemma KEEPS2_unr : forall (F1 F2 : DS -> Prop) {X}, KEEPS2 F1 F2 (unrD (A:=X)).
  Proof. intros F1 F2 X d s Hd. exact I. Qed.

   
  Lemma KEEPS2_getk : forall (F1 F2 : DS -> Prop) {X} (f : DS -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.Tick.MD X),
    (forall d0, F1 d0 -> KEEPS2 (fun d => d = d0) F2 (f d0)) -> KEEPS2 F1 F2 (bindD getD f).
  Proof. intros F1 F2 X f Hf d s Hd. unfold bindD, getD, mbind, mret. cbn. exact (Hf d Hd d s eq_refl). Qed.

   
  

   
  Lemma sd_blocks_same : forall (d : DS), sd_blocks d (d_blocks d) = d.
  Proof. intros d. destruct d; reflexivity. Qed.

  Lemma sd_blocks_twice : forall (d : DS) x y, sd_blocks (sd_blocks d x) y = sd_blocks d y.
  Proof. intros d x y. destruct d; reflexivity. Qed.

  Lemma d_blocks_sd : forall (d : DS) x, d_blocks (sd_blocks d x) = x.
  Proof. intros d x. destruct d; reflexivity. Qed.

  Lemma blk_remove_none : forall b (bs : list (N * (aptr * Z))), ZHooksD.blk_lookup b bs = None -> ZHooksD.blk_remove b bs = bs.
  Proof.
    intros b bs. induction bs as [|[b' pq] bs IH]; cbn; [reflexivity|].
    destruct (b' =? b)%N; [discriminate| intros H; rewrite (IH H); reflexivity].
  Qed.

  Definition RSHAPE (l : list ZHooksD.zev) (d0 d : DS) : Prop :=
    exists ps, length ps = MokLogicSA.nZA l /\ d = sd_blocks d0 (MokLogicSA.log_apply l ps (d_blocks d0)).

  Lemma replayD_shape2 : forall (l : list ZHooksD.zev) (d0 : DS),
    KEEPS2 (fun d => d = d0) (RSHAPE l d0)
           (ZHooksD.replayD (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj)
                            (amallocD RESV) afreeD l).
  Proof.
    induction l as [|e l IH]; intros d0.
    - cbn [ZHooksD.replayD]. apply KEEPS2_ret'. intros d Hd. cbv beta in Hd. subst d.
      unfold RSHAPE. exists []. split; [reflexivity|].
      cbn [MokLogicSA.log_apply]. symmetry. apply sd_blocks_same.
    - destruct e as [b req|x|b]; cbn [ZHooksD.replayD].
      +  
        apply (KEEPS2_bind (fun d => d = d0) (fun d => d = d0)); [apply KEEPS2_liftP|]. intros r.
        destruct r as [p|]; cbv beta iota zeta; [|apply KEEPS2_unr].
        apply (KEEPS2_bind (fun d => d = d0) (fun d => d = sd_blocks d0 ((b, (p, req)) :: d_blocks d0))).
        * apply KEEPS2_modify'. intros d Hd. cbv beta in Hd |- *. subst d. reflexivity.
        * intros _. apply (KEEPS2_weaken _ (RSHAPE l (sd_blocks d0 ((b, (p, req)) :: d_blocks d0))));
            [|exact (IH (sd_blocks d0 ((b, (p, req)) :: d_blocks d0)))].
          intros d Hd. unfold RSHAPE in Hd |- *. destruct Hd as (ps & Hlen & Hd). subst d.
          exists (p :: ps). split; [cbn [length MokLogicSA.nZA]; rewrite Hlen; reflexivity|].
          cbn [MokLogicSA.log_apply]. rewrite d_blocks_sd, sd_blocks_twice. reflexivity.
      +  
        apply (KEEPS2_weaken _ (RSHAPE l d0)); [|exact (IH d0)].
        intros d Hd. unfold RSHAPE in Hd |- *. destruct Hd as (ps & Hlen & Hd). subst d.
        exists ps. split; [cbn [MokLogicSA.nZA]; exact Hlen| cbn [MokLogicSA.log_apply]; reflexivity].
      +  
        apply KEEPS2_getk. intros d1 Hd1. cbv beta in Hd1. subst d0.
        destruct (ZHooksD.blk_lookup b (d_blocks d1)) as [[p q]|] eqn:Eb; cbv beta iota zeta.
        * apply (KEEPS2_bind (fun d => d = d1) (fun d => d = d1)); [apply KEEPS2_liftP|]. intros _.
          apply (KEEPS2_bind (fun d => d = d1) (fun d => d = sd_blocks d1 (ZHooksD.blk_remove b (d_blocks d1)))).
          -- apply KEEPS2_modify'. intros d Hd. cbv beta in Hd |- *. subst d. reflexivity.
          -- intros _. apply (KEEPS2_weaken _ (RSHAPE l (sd_blocks d1 (ZHooksD.blk_remove b (d_blocks d1)))));
               [|exact (IH (sd_blocks d1 (ZHooksD.blk_remove b (d_blocks d1))))].
             intros d Hd. unfold RSHAPE in Hd |- *. destruct Hd as (ps & Hlen & Hd). subst d.
             exists ps. split; [cbn [MokLogicSA.nZA]; exact Hlen|].
             cbn [MokLogicSA.log_apply]. rewrite d_blocks_sd, sd_blocks_twice. reflexivity.
        * apply (KEEPS2_weaken _ (RSHAPE l d1)); [|exact (IH d1)].
          intros d Hd. unfold RSHAPE in Hd |- *. destruct Hd as (ps & Hlen & Hd). subst d.
          exists ps. split; [cbn [MokLogicSA.nZA]; exact Hlen|].
          cbn [MokLogicSA.log_apply]. rewrite (blk_remove_none b (d_blocks d1) Eb). reflexivity.
  Qed.

   
  Lemma replayD_shape : forall (l : list ZHooksD.zev) (d : DS) s,
    Keeps.tall (fun p => exists ps, length ps = MokLogicSA.nZA l
                             /\ snd (fst p) = sd_blocks d (MokLogicSA.log_apply l ps (d_blocks d)))
               (ZHooksD.replayD (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj)
                                (amallocD RESV) afreeD l d s).
  Proof. intros l d s. exact (replayD_shape2 l d d s eq_refl). Qed.

   
  Lemma KEEPS2_zlift : forall A0 req garb m (F F' : DS -> Prop),
    (forall d0 a g, F d0 -> m (ZHooksD.hooksD req garb) (ZHooksD.mkG (d_alloc_n d0) (d_sched32 d0) (d_cfg d0) []) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (a, g) ->
       forall ps, length ps = MokLogicSA.nZA (rev (ZHooksD.zg_log g)) ->
         F' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.rplay d0 (rev (ZHooksD.zg_log g)) ps (ZHooksD.zg_tick g))) ->
    KEEPS2 F F' (ZHooksD.zliftD (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj)
                                (amallocD RESV) afreeD (A:=A0) req garb m).
  Proof.
    intros A0 req garb m F F' HL. unfold ZHooksD.zliftD. apply KEEPS2_getk. intros d0 Hd0.
    destruct (m (ZHooksD.hooksD req garb) (ZHooksD.mkG (d_alloc_n d0) (d_sched32 d0) (d_cfg d0) [])) as [[a g]|bs k0|code|k0] eqn:E;
      cbv beta iota zeta; [|apply KEEPS2_unr ..].
    apply (KEEPS2_bind _ (RSHAPE (rev (ZHooksD.zg_log g)) d0)); [exact (replayD_shape2 (rev (ZHooksD.zg_log g)) d0)|].
    intros _. apply (KEEPS2_bind _ F'); [|intros _; apply KEEPS2_ret'; intros d Hd; exact Hd].
    apply KEEPS2_modify'. intros d Hd. unfold RSHAPE in Hd. destruct Hd as (ps & Hlen & Hd). subst d.
    exact (HL d0 a g Hd0 E ps Hlen).
  Qed.

  Lemma KEEPS2_zliftS : forall A0 m (F F' : DS -> Prop),
    (forall d0 a gh, F d0 -> m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.hooksS ZHooksD.G0)
                                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs0 d0) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (a, gh) ->
       forall ps, length ps = MokLogicSA.nZA (rev (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs_log gh)) ->
         F' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.zliftS_post d0 (rev (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs_log gh)) ps gh)) ->
    KEEPS2 F F' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.zliftS (amallocD RESV) afreeD (A:=A0) ZHooksD.G0 m).
  Proof.
    intros A0 m F F' HL. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.zliftS. apply KEEPS2_getk. intros d0 Hd0.
    destruct (m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.hooksS ZHooksD.G0)
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs0 d0)) as [[a gh]|bs k0|code|k0] eqn:E;
      cbv beta iota zeta; [|apply KEEPS2_unr ..].
    apply (KEEPS2_bind _ (RSHAPE (rev (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs_log gh)) d0));
      [exact (replayD_shape2 (rev (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs_log gh)) d0)|].
    intros _. apply (KEEPS2_bind _ F'); [|intros _; apply KEEPS2_ret'; intros d Hd; exact Hd].
    apply KEEPS2_modify'. intros d Hd. unfold RSHAPE in Hd. destruct Hd as (ps & Hlen & Hd). subst d.
    exact (HL d0 a gh Hd0 E ps Hlen).
  Qed.

   
   
   
  Lemma TK_u8 : TK (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u8 (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj)) 0.
  Proof. apply TK_pure. intros d. cbv beta. destruct (d_fe d <=? d_pc d); reflexivity. Qed.

  Lemma TK_u16 : TK (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u16 (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj)) 0.
  Proof. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u16. apply TK_bind0; [apply TK_u8| intros a; apply TK_bind0; [apply TK_u8| intros b; apply TK_ret']]. Qed.

  Lemma TK_u32 : TK (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u32 (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj)) 0.
  Proof. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u32. apply TK_bind0; [apply TK_u16| intros a; apply TK_bind0; [apply TK_u16| intros b; apply TK_ret']]. Qed.

  Lemma TK_flag : TK (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_flag (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj)) 0.
  Proof.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_flag. apply TK_bind0; [apply TK_get|]. intros d0. apply TK_bind0.
    - tk_if; [|apply TK_ret'].
      apply TK_bind0; [apply TK_u8| intros b; apply TK_modify'; intros d; reflexivity].
    - intros _. apply TK_pure. intros d. reflexivity.
  Qed.

  Lemma TK_choice : forall n, TK (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_choice (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) n) 0.
  Proof. intros n. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_choice. apply TK_bind0; [apply TK_u8| intros b; apply TK_ret']. Qed.

  Lemma TK_bounded : forall L cap, TK (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_bounded (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) L cap) 0.
  Proof. intros L cap. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_bounded. apply TK_bind0; [apply TK_u16| intros x; apply TK_ret']. Qed.

  Lemma TK_take : forall L cap, TK (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_take (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) L cap) 0.
  Proof.
    intros L cap. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_take.
    apply TK_bind0; [apply TK_bounded| intros w; apply TK_pure; intros d; reflexivity].
  Qed.

  Lemma TK_fill : forall n, TK (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_fill (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) n) 0.
  Proof.
    intros n. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_fill. apply TK_pure. intros d. cbv beta.
    destruct (fill_bytes (N.to_nat n) (d_rng d) []) as [bs x]. reflexivity.
  Qed.

  Lemma TK_hget : forall L kind, TK (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hget (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) L kind) 0.
  Proof.
    intros L kind. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hget. apply TK_bind0; [apply TK_choice|]. intros start. apply TK_pure. intros d.
    cbv beta. destruct (hscan L (N.to_nat (DSL_HANDLES L)) 0 start kind (d_h d)); reflexivity.
  Qed.

  Lemma TK_tget : TK (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.tget (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj)) 0.
  Proof. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.tget. apply TK_pure. intros d. reflexivity. Qed.

  Lemma TK_tput : forall t, TK (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.tput (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) t) 0.
  Proof. intros t. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.tput. apply TK_modify'. intros d. reflexivity. Qed.

  Lemma TK_emit : forall bs, TK (emitD (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) psa_so set_so_psa bs) 0.
  Proof. intros bs. unfold emitD. apply TK_liftP. Qed.

  Lemma TK_vnote : forall L fold line,
    TK (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_vnote_v (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) psa_so set_so_psa L fold line) 0.
  Proof.
    intros L fold line. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_vnote_v. cbv zeta. apply TK_bind0; [apply TK_get|]. intros d0.
    apply TK_bind0; [apply TK_modify'; intros d; reflexivity|]. intros _.
    tk_if; [apply TK_ret'|]. tk_if; [apply TK_ret'|].
    apply TK_bind0; [apply TK_modify'; intros d; reflexivity| intros _; apply TK_emit].
  Qed.

  Lemma TK_note : forall L line, TK (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_note (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) psa_so set_so_psa L line) 0.
  Proof. intros L line. apply TK_vnote. Qed.

  Lemma TK_report : forall L what rc0 p,
    TK (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_report (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) psa_so set_so_psa L what rc0 p) 0.
  Proof. intros L what rc0 p. apply TK_vnote. Qed.

  Lemma TK_stage : forall cap kind, TK (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.stageD (St:=PStateA) (ptr:=aptr) cap kind) 0.
  Proof.
    intros cap kind. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.stageD. cbv zeta. apply TK_bind0; [apply TK_choice|]. intros pick.
    apply TK_bind0.
    - tk_if; [|apply TK_ret'].
      apply TK_bind0; [apply TK_hget|]. intros g.
      destruct g as [[slot e]|]; [destruct (h_p e)|]; apply TK_ret'.
    - intros r. destruct r as [bs|]; [apply TK_ret'|].
      tk_if; [apply TK_take|].
      apply TK_bind0; [apply TK_bounded|]. intros n. tk_if; [apply TK_ret'| apply TK_fill].
  Qed.

   
   
   
  Lemma TK_zalloc : forall n, TK (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_zalloc (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) (amallocD RESV) Lz n) 0.
  Proof.
    intros n. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_zalloc. apply TK_bind0; [apply TK_get|]. intros d0.
    tk_if; [apply TK_ret'|]. tk_if; [apply TK_ret'|].
    apply TK_bind0; [apply TK_liftP|]. intros r. destruct r as [p|]; [|apply TK_unr].
    apply TK_bind0; [apply TK_modify'; intros d; reflexivity| intros _; apply TK_ret'].
  Qed.

  Lemma TK_dup : forall p extra, TK (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_dup (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) (amallocD RESV) Lz p extra) 0.
  Proof.
    intros p extra. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_dup. tk_if; [apply TK_ret'|].
    apply TK_bind0; [apply TK_zalloc| intros ok; apply TK_ret'].
  Qed.

   
  Lemma tall_set {X Y} (R : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.Tick.MD X) (t : Z) (y : Y) (d : DS) s (P : Z -> Prop) : P t ->
    Keeps.tall (fun p => P (d_alloc_n (snd (fst p))))
      (bindD R (fun _ => bindD (modifyD (fun d => sd_alloc_n d t)) (fun _ => retD y)) d s).
  Proof.
    intros HP. unfold bindD, mbind. cbv beta.
    eapply Keeps.tall_ebind; [apply tall_true|]. intros p _. unfold modifyD, retD, mret. cbn. exact HP.
  Qed.

   
  Lemma TK_zlift : forall A0 req garb m n, 0 <= n ->
    (forall t sc cf a g, m (ZHooksD.hooksD req garb) (ZHooksD.mkG t sc cf []) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (a, g) ->
       exists k, ZHooksD.zg_tick g = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.ticks k t /\ Z.of_nat k <= n) ->
    TK (ZHooksD.zliftD (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) (amallocD RESV) afreeD (A:=A0) req garb m) n.
  Proof.
    intros A0 req garb m n Hn Hrun. unfold ZHooksD.zliftD. apply TK_getk. intros d s H0 H1. cbv beta.
    destruct (m (ZHooksD.hooksD req garb) (ZHooksD.mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []))
      as [[a g]|bs k0|code|k0] eqn:E; [|exact I ..].
    destruct (Hrun _ _ _ a g E) as (k & Htk & Hk).
    assert (Et : ZHooksD.zg_tick g = d_alloc_n d + Z.of_nat k) by (rewrite Htk; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.ticks_eq; lia).
    cbv beta iota.
    apply (tall_set _ (ZHooksD.zg_tick g) a d s (fun v => d_alloc_n d <= v <= d_alloc_n d + n)).
    cbv beta. rewrite Et. lia.
  Qed.

   
  Lemma TK_kill_def : forall z ds, TK (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_def (amallocD RESV) afreeD z ds) 0.
  Proof.
    intros z ds. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_def. apply TK_bind0; [|intros _; apply TK_ret'].
    apply TK_zlift; [lia|]. intros t sc cf a g E. cbv beta in E.
    destruct (ZLogFacts.deflateEnd_log ZHooksD.req_fa ZHooksD.G0 ds (mkZCall [] 0 z) (ZHooksD.mkG t sc cf []))
      as [r Hr].
    rewrite Hr in E. injection E as Ea Eg. subst g. exists 0%nat. split; [| lia].
    destruct (deflateStateCheck ds); reflexivity.
  Qed.

  Lemma TK_kill_inf : forall z st, TK (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_inf (amallocD RESV) afreeD z st) 0.
  Proof.
    intros z st. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_inf. apply TK_bind0; [|intros _; apply TK_ret'].
    apply TK_zlift; [lia|]. intros t sc cf a g E. cbv beta in E.
    destruct (ZLogFacts.inflateEnd_log ZHooksD.req_fa ZHooksD.G0 st (mkZCall [] 0 z) (ZHooksD.mkG t sc cf []))
      as [r Hr].
    rewrite Hr in E. injection E as Ea Eg. subst g. exists 0%nat. split; [| lia].
    destruct (inflateStateCheck st); reflexivity.
  Qed.

   
  Lemma tall_set_f {X Y} (R : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.Tick.MD X) (f : DS -> DS) (t : Z) (y : Y) (d : DS) s
      (P : Z -> Prop) : (forall d', d_alloc_n (f d') = t) -> P t ->
    Keeps.tall (fun p => P (d_alloc_n (snd (fst p))))
      (bindD R (fun _ => bindD (modifyD f) (fun _ => retD y)) d s).
  Proof.
    intros Hf HP. unfold bindD, mbind. cbv beta.
    eapply Keeps.tall_ebind; [apply tall_true|]. intros p _. unfold modifyD, retD, mret. cbn. rewrite Hf. exact HP.
  Qed.

   
  Lemma TK_kill_gz : forall g, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunS.gzclose_ok g ->
    TK (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_gz (amallocD RESV) afreeD g)
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.KGZ_TK.
  Proof.
    intros g OK. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_gz.
    apply TK_bind_r; [|intros _; apply TK_ret'].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.zliftS. apply TK_getk. intros d s H0 H1. cbv beta.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWfPf.gzclose_run_nowf_pf g OK
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs0 d) eq_refl)
      as (a & gh & E & _ & _ & _ & T & N & _).
    rewrite E. cbv beta iota.
    apply (tall_set_f _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs_tick gh) a d s
             (fun v => d_alloc_n d <= v <= d_alloc_n d + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.KGZ_TK));
      [intros d'; reflexivity|].
    cbv beta. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S in *.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseM.GZCLOSE_TICKS_S in N.
    assert (Et : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs_tick gh
                 = d_alloc_n d + Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunS.gz_ntick
                                              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs_log gh))).
    { rewrite T. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.ticks_eq;
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs_tick OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.gs0]; lia. }
    rewrite Et. lia.
  Qed.

   
  Lemma TK_killD : forall kind p n0,
    (forall g, p = Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_gz g) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunS.gzclose_ok g) ->
    TK (KILLD kind p n0) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.KGZ_TK.
  Proof.
    intros kind p n0 Hg. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.KILLD_SA.
    destruct p as [[bs|bs|z ds|z st|g|fd]|]; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.z_killS];
      try (apply (TK_mono _ 0); [first [apply TK_ret'| apply TK_kill_def| apply TK_kill_inf]
                                | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S; lia]).
    apply TK_kill_gz. exact (Hg g eq_refl).
  Qed.

   
  Lemma KEEPS_u8 : KEEPS OKHd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u8 (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj)).
  Proof. apply KEEPS_pure. intros d HP. cbv beta. destruct (d_fe d <=? d_pc d); exact HP. Qed.

  Lemma KEEPS_choice : forall n, KEEPS OKHd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_choice (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) n).
  Proof. intros n. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_choice. apply KEEPS_bind; [apply KEEPS_u8| intros b; apply KEEPS_ret']. Qed.

  Lemma KEEPS_zalloc : forall n, KEEPS OKHd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_zalloc (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) (amallocD RESV) Lz n).
  Proof.
    intros n. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_zalloc. apply KEEPS_bind; [apply KEEPS_get|]. intros d0.
    cbv beta zeta. match goal with |- KEEPS _ (if ?b then _ else _) => destruct b end; [apply KEEPS_ret'|].
    match goal with |- KEEPS _ (if ?b then _ else _) => destruct b end; [apply KEEPS_ret'|].
    apply KEEPS_bind; [apply KEEPS_liftP|]. intros r. destruct r as [p|]; [|apply KEEPS_unr].
    apply KEEPS_bind; [apply KEEPS_modify'; intros d HP; exact HP| intros _; apply KEEPS_ret'].
  Qed.

  Lemma KEEPS_dup : forall p extra, KEEPS OKHd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_dup (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) (amallocD RESV) Lz p extra).
  Proof.
    intros p extra. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_dup. cbv beta zeta.
    match goal with |- KEEPS _ (if ?b then _ else _) => destruct b end; [apply KEEPS_ret'|].
    apply KEEPS_bind; [apply KEEPS_zalloc| intros ok; apply KEEPS_ret'].
  Qed.

   
  Lemma TK_hclear : forall slot, TKP OKHd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hclear KILLD slot)
                                      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.KGZ_TK.
  Proof.
    intros slot. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hclear, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.handle_at.
    apply TKP_pure_k; [intros d; reflexivity|]. intros d HP. cbn [fst].
    tk_if; [apply (TK_mono _ 0); [apply TK_ret'| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S; lia]|].
    apply TK_bind_l; [apply TK_modify'; intros d'; reflexivity| | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S; lia].
    intros _. apply TK_killD. intros g Eg.
    exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.okh_gzclose_ok _ slot g HP Eg).
  Qed.

  Lemma TK_hput : forall L kind p n, TKP OKHd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hput L KILLD kind p n)
                                              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.KGZ_TK.
  Proof.
    intros L kind p n. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hput.
    apply (TKP_bind_l _ _ _ 0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.KGZ_TK OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.KGZ_TK);
      [apply KEEPS_choice| apply TK_choice| | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S; lia| lia].
    intros slot.
    apply (TKP_bind_r _ _ _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.KGZ_TK 0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.KGZ_TK);
      [apply TK_hclear| | lia| lia].
    intros _. apply TK_bind0; [apply TK_modify'; intros d; reflexivity| intros _; apply TK_ret'].
  Qed.

  Lemma TK_hdrop : forall L kind, TKP OKHd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hdrop L KILLD kind)
                                          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.KGZ_TK.
  Proof.
    intros L kind. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hdrop.
    apply (TKP_bind_l _ _ _ 0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.KGZ_TK OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.KGZ_TK);
      [apply KEEPS_choice| apply TK_choice| | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S; lia| lia].
    intros start.
    apply (TKP_bind_l _ _ _ 0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.KGZ_TK OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.KGZ_TK);
      [apply KEEPS_get| apply TK_get| | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S; lia| lia].
    intros d0. cbv beta.
    destruct (hscan L (N.to_nat (DSL_HANDLES L)) 0 start kind (d_h d0)) as [slot|];
      [|apply TKP_of_TK; apply (TK_mono _ 0); [apply TK_ret'| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S; lia]].
    apply (TKP_bind_r _ _ _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.KGZ_TK 0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.KGZ_TK);
      [apply TK_hclear| intros _; apply TK_ret'| lia| lia].
  Qed.

  Lemma TK_hstore : forall slot kind o n, TK (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hstore (St:=PStateA) (ptr:=aptr) slot kind o n) 0.
  Proof. intros slot kind o n. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hstore. apply TK_modify'. intros d. reflexivity. Qed.

  Lemma TK_keep : forall kind p, TKP OKHd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.keepD (amallocD RESV) afreeD kind p) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.KGZ_TK.
  Proof.
    intros kind p. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.keepD.
    destruct p as [|b0 p0];
      [apply TKP_of_TK; apply (TK_mono _ 0); [apply TK_ret'| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S; lia]|].
    cbv beta iota zeta.
    apply (TKP_bind_l _ _ _ 0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.KGZ_TK OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.KGZ_TK);
      [apply KEEPS_dup| apply TK_dup| | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S; lia| lia].
    intros q. cbv beta.
    destruct q as [bs|];
      [|apply TKP_of_TK; apply (TK_mono _ 0); [apply TK_ret'| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S; lia]].
    apply (TKP_bind_r _ _ _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.KGZ_TK 0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.KGZ_TK);
      [apply TK_hput| intros _; apply TK_ret'| lia| lia].
  Qed.

   
   
   
  Lemma TICK_T_of_TK : forall PRE (zstep : N -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.Tick.MD Z) k n,
    TKP PRE (zstep k) n -> 0 <= n <= 64 -> MokLogicSA.TICK_T PRE zstep k.
  Proof.
    intros PRE zstep k n Hk Hn d s H0 H1 HP.
     
    assert (Hr : d_alloc_n d + n < 2 ^ 32).
    { eapply Z.le_lt_trans; [apply Z.add_le_mono_l; exact (proj2 Hn)|].
      eapply Z.lt_trans; [exact H1| vm_compute; reflexivity]. }
    eapply Keeps.tall_mono; [exact (Hk d s H0 Hr HP)|]. intros p [Hp1 Hp2]. split; [exact Hp1|].
    eapply Z.le_trans; [exact Hp2| apply Z.add_le_mono_l; exact (proj2 Hn)].
  Qed.

   
   
   
  Definition VMPt {X} (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.Tick.MD X) : Prop :=
    forall F, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.vstable F -> KEEPS F m.

  Lemma VMPt_ret {X} (a : X) : VMPt (retD a).
  Proof. intros F _. apply KEEPS_ret. Qed.

  Lemma VMPt_ret' {X} (a : X) : VMPt (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret a).
  Proof. intros F _. apply KEEPS_ret'. Qed.

  Lemma VMPt_bind {X Y} (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.Tick.MD X)
      (f : X -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.Tick.MD Y) :
    VMPt m -> (forall x, VMPt (f x)) -> VMPt (bindD m f).
  Proof. intros Hm Hf F HF. apply KEEPS_bind; [exact (Hm F HF)| intros x; exact (Hf x F HF)]. Qed.

  Lemma VMPt_get : VMPt getD.
  Proof. intros F _. apply KEEPS_get. Qed.

  Lemma VMPt_modify (f : DS -> DS) : (forall d, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.vmeq d (f d)) -> VMPt (modifyD f).
  Proof. intros Hv F HF. apply KEEPS_modify. intros d HP. exact (HF d (f d) HP (Hv d)). Qed.

  Lemma VMPt_modify' (f : DS -> DS) : (forall d, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.vmeq d (f d)) ->
    VMPt (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.modify f).
  Proof. intros Hv F HF. apply KEEPS_modify'. intros d HP. exact (HF d (f d) HP (Hv d)). Qed.

  Lemma VMPt_pure {X} (f : DS -> X * DS) : (forall d, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.vmeq d (snd (f d))) ->
    VMPt (pureD f).
  Proof. intros Hv F HF. apply KEEPS_pure. intros d HP. exact (HF d (snd (f d)) HP (Hv d)). Qed.

  Lemma VMPt_liftP {X} (m : Monad.M PStateA X) : VMPt (liftP m).
  Proof. intros F _. apply KEEPS_liftP. Qed.

  Lemma VMPt_unr {X} : VMPt (unrD (A:=X)).
  Proof. intros F _. apply KEEPS_unr. Qed.

   
  Ltac vmeqt_tac := unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.vmeq; repeat split; reflexivity.
  Ltac vmpt_if := match goal with |- VMPt (if ?b then _ else _) => destruct b end.

  Lemma VMPt_u8 : VMPt (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u8 (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj)).
  Proof. apply VMPt_pure. intros d. cbv beta. destruct (d_fe d <=? d_pc d); cbn [snd]; vmeqt_tac. Qed.

  Lemma VMPt_u16 : VMPt (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u16 (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj)).
  Proof. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u16. apply VMPt_bind; [apply VMPt_u8| intros a; apply VMPt_bind; [apply VMPt_u8| intros b; apply VMPt_ret']]. Qed.

  Lemma VMPt_u32 : VMPt (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u32 (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj)).
  Proof. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u32. apply VMPt_bind; [apply VMPt_u16| intros a; apply VMPt_bind; [apply VMPt_u16| intros b; apply VMPt_ret']]. Qed.

  Lemma VMPt_flag : VMPt (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_flag (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj)).
  Proof.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_flag. apply VMPt_bind; [apply VMPt_get|]. intros d0. apply VMPt_bind.
    - vmpt_if; [|apply VMPt_ret'].
      apply VMPt_bind; [apply VMPt_u8| intros b; apply VMPt_modify'; intros d; vmeqt_tac].
    - intros _. apply VMPt_pure. intros d. cbn [snd]. vmeqt_tac.
  Qed.

  Lemma VMPt_choice : forall n, VMPt (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_choice (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) n).
  Proof. intros n. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_choice. apply VMPt_bind; [apply VMPt_u8| intros b; apply VMPt_ret']. Qed.

  Lemma VMPt_bounded : forall L cap, VMPt (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_bounded (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) L cap).
  Proof. intros L cap. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_bounded. apply VMPt_bind; [apply VMPt_u16| intros x; apply VMPt_ret']. Qed.

  Lemma VMPt_take : forall L cap, VMPt (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_take (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) L cap).
  Proof.
    intros L cap. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_take.
    apply VMPt_bind; [apply VMPt_bounded| intros w; apply VMPt_pure; intros d; cbn [snd]; vmeqt_tac].
  Qed.

  Lemma VMPt_fill : forall n, VMPt (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_fill (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) n).
  Proof.
    intros n. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_fill. apply VMPt_pure. intros d. cbv beta.
    destruct (fill_bytes (N.to_nat n) (d_rng d) []) as [bs x]. cbn [snd]. vmeqt_tac.
  Qed.

  Lemma VMPt_hget : forall L kind, VMPt (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hget (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) L kind).
  Proof.
    intros L kind. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hget. apply VMPt_bind; [apply VMPt_choice|]. intros start.
    apply VMPt_pure. intros d. cbv beta.
    destruct (hscan L (N.to_nat (DSL_HANDLES L)) 0 start kind (d_h d)); cbn [snd]; vmeqt_tac.
  Qed.

  Lemma VMPt_tget : VMPt (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.tget (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj)).
  Proof. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.tget. apply VMPt_pure. intros d. cbn [snd]. vmeqt_tac. Qed.

  Lemma VMPt_tput : forall t, VMPt (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.tput (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) t).
  Proof. intros t. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.tput. apply VMPt_modify'. intros d. vmeqt_tac. Qed.

  Lemma VMPt_emit : forall bs, VMPt (emitD (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) psa_so set_so_psa bs).
  Proof. intros bs. unfold emitD. apply VMPt_liftP. Qed.

  Lemma VMPt_vnote : forall L fold line,
    VMPt (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_vnote_v (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) psa_so set_so_psa L fold line).
  Proof.
    intros L fold line. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_vnote_v. cbv zeta. apply VMPt_bind; [apply VMPt_get|]. intros d0.
    apply VMPt_bind; [apply VMPt_modify'; intros d; vmeqt_tac|]. intros _.
    cbv zeta. vmpt_if; [apply VMPt_ret'|]. vmpt_if; [apply VMPt_ret'|].
    apply VMPt_bind; [apply VMPt_modify'; intros d; vmeqt_tac| intros _; apply VMPt_emit].
  Qed.

  Lemma VMPt_note : forall L line, VMPt (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_note (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) psa_so set_so_psa L line).
  Proof. intros L line. apply VMPt_vnote. Qed.

  Lemma VMPt_report : forall L what rc0 p,
    VMPt (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_report (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) psa_so set_so_psa L what rc0 p).
  Proof. intros L what rc0 p. apply VMPt_vnote. Qed.

  Lemma VMPt_stage : forall cap kind, VMPt (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.stageD (St:=PStateA) (ptr:=aptr) cap kind).
  Proof.
    intros cap kind. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.stageD. cbv zeta. apply VMPt_bind; [apply VMPt_choice|]. intros pick.
    apply VMPt_bind.
    - vmpt_if; [|apply VMPt_ret'].
      apply VMPt_bind; [apply VMPt_hget|]. intros g.
      destruct g as [[slot e]|]; [destruct (h_p e)|]; apply VMPt_ret'.
    - intros r. destruct r as [bs|]; [apply VMPt_ret'|].
      vmpt_if; [apply VMPt_take|].
      apply VMPt_bind; [apply VMPt_bounded|]. intros n. vmpt_if; [apply VMPt_ret'| apply VMPt_fill].
  Qed.

   
  Lemma CAPS_vstable : forall Xdrv, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.vstable (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokCapsSA.CAPS Xdrv).
  Proof.
    intros Xdrv d d' HC (Ha & Hl & Hb & Hh & Hn & Hp).
    exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokCapsSA.CAPS_VM_ok Xdrv [] d d' HC Hh Hb Ha Hl ltac:(lia) Hp).
  Qed.

   
  

   
  Definition KEEPSR (F1 : DS -> Prop) {X} (Q : X -> DS -> Prop) (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.Tick.MD X) : Prop :=
    forall (d : DS) s, F1 d -> Keeps.tall (fun p => Q (fst (fst p)) (snd (fst p))) (m d s).

  Lemma KEEPSR_conseq : forall (F1 F1' : DS -> Prop) {X} (Q Q' : X -> DS -> Prop) (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.Tick.MD X),
    (forall d, F1' d -> F1 d) -> (forall x d, Q x d -> Q' x d) -> KEEPSR F1 Q m -> KEEPSR F1' Q' m.
  Proof.
    intros F1 F1' X Q Q' m H1 H2 Hm d s Hd. eapply Keeps.tall_mono; [exact (Hm d s (H1 d Hd))|].
    intros p Hp. exact (H2 _ _ Hp).
  Qed.

  Lemma KEEPSR_ret : forall (F1 : DS -> Prop) {X} (Q : X -> DS -> Prop) (a : X), (forall d, F1 d -> Q a d) -> KEEPSR F1 Q (retD a).
  Proof. intros F1 X Q a Hq d s Hd. unfold retD, mret. cbn. exact (Hq d Hd). Qed.

  Lemma KEEPSR_ret' : forall (F1 : DS -> Prop) {X} (Q : X -> DS -> Prop) (a : X), (forall d, F1 d -> Q a d) ->
    KEEPSR F1 Q (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret a).
  Proof. intros F1 X Q a Hq. exact (KEEPSR_ret F1 Q a Hq). Qed.

   
  Lemma KEEPSR_bind2 : forall (F1 F2 : DS -> Prop) {X Y} (Q : Y -> DS -> Prop) (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.Tick.MD X)
      (f : X -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.Tick.MD Y),
    KEEPS2 F1 F2 m -> (forall x, KEEPSR F2 Q (f x)) -> KEEPSR F1 Q (bindD m f).
  Proof.
    intros F1 F2 X Y Q m f Hm Hf d s Hd. unfold bindD, mbind. cbv beta.
    eapply Keeps.tall_ebind; [exact (Hm d s Hd)|]. intros p Hp. cbv beta in Hp.
    exact (Hf (fst (fst p)) (snd (fst p)) (snd p) Hp).
  Qed.

   
  Lemma KEEPSR_bind : forall (F1 F3 : DS -> Prop) {X Y} (Q : X -> DS -> Prop) (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.Tick.MD X)
      (f : X -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.Tick.MD Y),
    KEEPSR F1 Q m -> (forall x, KEEPS2 (Q x) F3 (f x)) -> KEEPS2 F1 F3 (bindD m f).
  Proof.
    intros F1 F3 X Y Q m f Hm Hf d s Hd. unfold bindD, mbind. cbv beta.
    eapply Keeps.tall_ebind; [exact (Hm d s Hd)|]. intros p Hp. cbv beta in Hp.
    exact (Hf (fst (fst p)) (snd (fst p)) (snd p) Hp).
  Qed.

   
  Lemma KEEPS2_purek : forall (F1 F2 : DS -> Prop) {X Y} (f : DS -> X * DS) (g : X -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.Tick.MD Y),
    (forall d, snd (f d) = d) -> (forall d0, F1 d0 -> KEEPS2 (fun d => d = d0) F2 (g (fst (f d0)))) -> KEEPS2 F1 F2 (bindD (pureD f) g).
  Proof.
    intros F1 F2 X Y f g Hs Hg d s Hd. pose proof (Hs d) as E. pose proof (Hg d Hd) as G.
    unfold bindD, pureD, mbind, mret. cbn.
    destruct (f d) as [x d'] eqn:Ef. cbn [fst snd] in E, G |- *. subst d'. exact (G d s eq_refl).
  Qed.

   
  Lemma KEEPS2_zalloc_fl : forall (REQOK : list (aptr * Z) -> Z -> Prop) (LOGOK : list (aptr * Z) -> DS -> list ZHooksD.zev -> Prop)
      Xdrv (F : DS -> Prop) (P : Z -> Prop) n,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.flaws REQOK LOGOK Xdrv F ->
    KEEPS2 (fun d => F d /\ P (d_alloc_n d)) (fun d => F d /\ P (d_alloc_n d))
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_zalloc (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) (amallocD RESV) Lz n).
  Proof.
    intros REQOK LOGOK Xdrv F P n HF. destruct HF as [_ Har _ _ _ _ _ _].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_zalloc. apply KEEPS2_getk. intros d0 [Hf Hp]. cbv beta zeta.
    match goal with |- KEEPS2 _ _ (if ?b then _ else _) => destruct b eqn:E1 end;
      [apply KEEPS2_ret'; intros d Hd; cbv beta in Hd; subst d; exact (conj Hf Hp)|].
    match goal with |- KEEPS2 _ _ (if ?b then _ else _) => destruct b eqn:E2 end;
      [apply KEEPS2_ret'; intros d Hd; cbv beta in Hd; subst d; exact (conj Hf Hp)|].
    apply N.ltb_ge in E1. apply N.ltb_ge in E2.
    apply (KEEPS2_bind _ (fun d => d = d0)); [apply KEEPS2_liftP|]. intros r. destruct r as [p|]; [|apply KEEPS2_unr].
    apply (KEEPS2_bind _ (fun d => F d /\ P (d_alloc_n d))).
    - apply KEEPS2_modify'. intros d Hd. cbv beta in Hd. subst d.
      destruct (Har n p d0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dblocks Xdrv d0) Hf (Permutation.Permutation_refl _) E1 E2)
        as [_ Hf'].
      cbv beta. split; [exact Hf'| exact Hp].
    - intros _. apply KEEPS2_ret'. intros d Hd. exact Hd.
  Qed.

   
  Lemma KEEPSR_dup_fl : forall (REQOK : list (aptr * Z) -> Z -> Prop) (LOGOK : list (aptr * Z) -> DS -> list ZHooksD.zev -> Prop)
      Xdrv (F : DS -> Prop) (P : Z -> Prop) p extra,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.flaws REQOK LOGOK Xdrv F ->
    KEEPSR (fun d => F d /\ P (d_alloc_n d))
      (fun q d => (F d /\ P (d_alloc_n d)) /\
         forall bs, q = Some bs -> bs = map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.byte_of p
                                        ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.repeatN extra 0)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_dup (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) (amallocD RESV) Lz p extra).
  Proof.
    intros REQOK LOGOK Xdrv F P p extra HF. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_dup. cbv zeta.
    match goal with |- KEEPSR _ _ (if ?b then _ else _) => destruct b end.
    - apply KEEPSR_ret'. intros d Hd. cbv beta. split; [exact Hd| intros bs E; discriminate].
    - apply (KEEPSR_bind2 _ (fun d => F d /\ P (d_alloc_n d))); [exact (KEEPS2_zalloc_fl REQOK LOGOK Xdrv F P _ HF)|].
      intros ok. apply KEEPSR_ret'. intros d Hd. cbv beta. split; [exact Hd|].
      intros bs E. destruct ok; cbv beta iota in E; [injection E as E; symmetry; exact E| discriminate].
  Qed.

  

  Lemma KEEPS2_hclear_fl : forall (REQOK : list (aptr * Z) -> Z -> Prop) (LOGOK : list (aptr * Z) -> DS -> list ZHooksD.zev -> Prop)
      Xdrv (F : DS -> Prop) slot,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.flaws REQOK LOGOK Xdrv F ->
    KEEPS2 (fun d => F d /\ 0 <= d_alloc_n d /\ d_alloc_n d + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.KGZ_TK < 2 ^ 31)
           (fun d => F d /\ h_kind (nthN slot (d_h d) h_empty) = 0)
           (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hclear KILLD slot).
  Proof.
    intros REQOK LOGOK Xdrv F slot HF. destruct HF as [_ _ Hclr _ Hkd Hki _ Hkgz].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hclear, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.handle_at.
    apply KEEPS2_purek; [intros d; reflexivity|]. intros d0 (Hf & R0 & R1). cbn [fst]. cbv beta zeta.
    match goal with |- KEEPS2 _ _ (if ?b then _ else _) => destruct b eqn:Ek end.
    { apply KEEPS2_ret'. intros d Hd. cbv beta in Hd |- *. subst d. split; [exact Hf| apply Z.eqb_eq; exact Ek]. }
    destruct (h_p (nthN slot (d_h d0) h_empty)) as [o|] eqn:Ep; [destruct o as [bs|bs|z ds|z st|g|fd]|].
    3: {  
      apply (KEEPS2_bind _ (fun d => d = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.hclr slot d0)).
      - apply KEEPS2_modify'. intros d Hd. cbv beta in Hd |- *. subst d. reflexivity.
      - intros _. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.KILLD_SA.
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.z_killS].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_def.
        apply (KEEPS2_bind _ (fun d => F d /\ h_kind (nthN slot (d_h d) h_empty) = 0));
          [|intros _; apply KEEPS2_ret'; intros d Hd; exact Hd].
        apply KEEPS2_zlift. intros d1 a g Hd1 E ps Hlen. cbv beta in Hd1, E. subst d1.
        destruct (Hkd d0 slot z ds a g Hf Ep E) as [_ HLF].
        cbv beta. split; [exact (HLF ps Hlen)| exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.hclr_kind slot d0)]. }
    3: {  
      apply (KEEPS2_bind _ (fun d => d = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.hclr slot d0)).
      - apply KEEPS2_modify'. intros d Hd. cbv beta in Hd |- *. subst d. reflexivity.
      - intros _. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.KILLD_SA.
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.z_killS].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_inf.
        apply (KEEPS2_bind _ (fun d => F d /\ h_kind (nthN slot (d_h d) h_empty) = 0));
          [|intros _; apply KEEPS2_ret'; intros d Hd; exact Hd].
        apply KEEPS2_zlift. intros d1 a g Hd1 E ps Hlen. cbv beta in Hd1, E. subst d1.
        destruct (Hki d0 slot z st a g Hf Ep E) as [_ HLF].
        cbv beta. split; [exact (HLF ps Hlen)| exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.hclr_kind slot d0)]. }
    3: {  
      apply (KEEPS2_bind _ (fun d => d = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.hclr slot d0)).
      - apply KEEPS2_modify'. intros d Hd. cbv beta in Hd |- *. subst d. reflexivity.
      - intros _. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.KILLD_SA.
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.z_killS].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_gz.
        apply (KEEPS2_bind _ (fun d => F d /\ h_kind (nthN slot (d_h d) h_empty) = 0));
          [|intros _; apply KEEPS2_ret'; intros d Hd; exact Hd].
        apply KEEPS2_zliftS. intros d1 a gh Hd1 E ps Hlen. cbv beta in Hd1, E. subst d1.
        destruct (Hkgz d0 slot g a gh Hf R0 R1 Ep E) as [_ HLF].
        cbv beta. split; [exact (HLF ps Hlen)| exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.hclr_kind slot d0)]. }
    all:  
      apply (KEEPS2_bind _ (fun d => F d /\ h_kind (nthN slot (d_h d) h_empty) = 0));
      [ apply KEEPS2_modify'; intros d Hd; cbv beta in Hd |- *; subst d;
        split; [exact (Hclr d0 slot Hf ltac:(rewrite Ep; reflexivity))
               | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.hclr_kind slot d0)]
      | intros _; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.KILLD_SA;
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.z_killS];
        apply KEEPS2_ret'; intros d Hd; exact Hd ].
  Qed.

  

  Lemma KEEPS2_hput_fl : forall (REQOK : list (aptr * Z) -> Z -> Prop) (LOGOK : list (aptr * Z) -> DS -> list ZHooksD.zev -> Prop)
      Xdrv (F : DS -> Prop) L kind p n,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.flaws REQOK LOGOK Xdrv F ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.libp p = false -> kind <> 0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.hbytes_ok {| h_kind := kind; h_p := p; h_n := n |} ->
    KEEPS2 (fun d => F d /\ 0 <= d_alloc_n d /\ d_alloc_n d + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.KGZ_TK < 2 ^ 31) F
           (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hput L KILLD kind p n).
  Proof.
    intros REQOK LOGOK Xdrv F L kind p n HF Hl Hk Hb. pose proof HF as HF0. destruct HF0 as [Hvm _ _ Hput _ _ _ _].
    assert (HG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.vstable
                   (fun d => F d /\ 0 <= d_alloc_n d /\ d_alloc_n d + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.KGZ_TK < 2 ^ 31)).
    { intros d d' (Hf & R0 & R1) Hv. split; [exact (Hvm d d' Hf Hv)|].
      destruct Hv as (_ & _ & _ & _ & Ha & _). rewrite Ha. split; assumption. }
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hput.
    apply (KEEPS2_bind _ (fun d => F d /\ 0 <= d_alloc_n d /\ d_alloc_n d + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.KGZ_TK < 2 ^ 31));
      [exact (VMPt_choice _ _ HG)|].
    intros slot.
    apply (KEEPS2_bind _ (fun d => F d /\ h_kind (nthN slot (d_h d) h_empty) = 0));
      [exact (KEEPS2_hclear_fl REQOK LOGOK Xdrv F slot HF)|].
    intros _. apply (KEEPS2_bind _ F); [|intros _; apply KEEPS2_ret'; intros d Hd; exact Hd].
    apply KEEPS2_modify'. intros d (Hf & Hk0).
    exact (Hput d slot {| h_kind := kind; h_p := p; h_n := n |} Hf Hk0 Hl Hk Hb).
  Qed.
End Tick.



Lemma DPREA_of_capsSA : forall Xdrv (d : dstate aptr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokCapsSA.CAPS Xdrv d ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.sys_wf (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_sys (d_t d)) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d.
Proof.
  intros Xdrv d HC HS.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokCapsSA.CAPS in HC.
  destruct HC as [Hsl Hokh _ _ _ _ _ _ _].
  rewrite app_nil_r in Hsl.
  assert (RD : forall i g, h_p (nthN i (d_h d) h_empty) = Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_gz g) ->
                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_mode g = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.GZ_READ ->
                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.WQ g
                 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.GzUI g
                 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.GzWB g).
  { intros i g E HM.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.okh_slot_OI (d_h d) i _ Hokh E) as HO.
    pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D_gz g) HO) as HO2.
    destruct HO2 as (_ & [(_ & _ & W & U & B) | (HW & _)] & _).
    - split; [exact W|]. split; [exact U|]. first [exact B | exact (proj1 B)].
    - exfalso. rewrite HM in HW.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.GZ_READ, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.GZ_WRITE in HW.
      discriminate HW. }
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA_intro.
  - exact Hsl.
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.OKGA. intros i g E.
    exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.okh_gzclose_ok (d_h d) i g Hokh E).
  - exact HS.
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.WQGA. intros i g E HM. exact (proj1 (RD i g E HM)).
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.UIGA. intros i g E HM. exact (proj1 (proj2 (RD i g E HM))).
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.WBGA. intros i g E HM. exact (proj2 (proj2 (RD i g E HM))).
Qed.



Lemma wokw_of_capsSA : forall Xdrv (d : dstate aptr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) i g,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokCapsSA.CAPS Xdrv d ->
  h_p (nthN i (d_h d) h_empty) = Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_gz g) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_mode g = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.GZ_WRITE ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWriteRun.gz_wokw g.
Proof.
  intros Xdrv d i g HC E HM.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokCapsSA.CAPS in HC.
  destruct HC as [_ Hokh _ _ _ _ _ _ _].
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.okh_slot_OI (d_h d) i _ Hokh E) as HO.
  pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D_gz g) HO) as HO2.
  destruct HO2 as (_ & [(HR & _) | (_ & W)] & _).
  - exfalso. rewrite HM in HR.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.GZ_READ, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.GZ_WRITE in HR.
    discriminate HR.
  - first [exact W | exact (proj1 W)].
Qed.

 


 
Section OutB.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Local Notation DSo := (dstate aptr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).
  Local Notation MDo := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.MD PStateA aptr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).
  Local Notation KILLDo := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.KILLD_SA RESV).

  Definition OB {X} (m : MDo X) (n : Z) : Prop :=
    forall (d : DSo) s, Keeps.tall (fun p => d_out_bytes d <= d_out_bytes (snd (fst p)) <= d_out_bytes d + 239 * n) (m d s).

   
  Lemma OB_mono {X} (m : MDo X) n n' : OB m n -> n <= n' -> OB m n'.
  Proof. intros Hm Hn d s. eapply Keeps.tall_mono; [exact (Hm d s)|]. intros p Hp. cbv beta in Hp |- *. lia. Qed.

  Lemma OB_ret {X} (a : X) : OB (retD a) 0.
  Proof. intros d s. unfold retD, mret. cbn. lia. Qed.

  Lemma OB_ret' {X} (a : X) : OB (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret a) 0.
  Proof. apply OB_ret. Qed.

  Lemma OB_bind {X Y} (m : MDo X) (f : X -> MDo Y) n1 n2 n :
    OB m n1 -> (forall x, OB (f x) n2) -> n1 + n2 <= n -> OB (bindD m f) n.
  Proof.
    intros Hm Hf Hn d s. unfold bindD, mbind. cbv beta.
    eapply Keeps.tall_ebind; [exact (Hm d s)|]. intros p Hp. cbv beta in Hp.
    eapply Keeps.tall_mono; [exact (Hf (fst (fst p)) (snd (fst p)) (snd p))|].
    intros q Hq. cbv beta in Hq |- *. lia.
  Qed.

  Lemma OB_bind0 {X Y} (m : MDo X) (f : X -> MDo Y) : OB m 0 -> (forall x, OB (f x) 0) -> OB (bindD m f) 0.
  Proof. intros Hm Hf. exact (OB_bind m f 0 0 0 Hm Hf ltac:(lia)). Qed.

  Lemma OB_bind_l {X Y} (m : MDo X) (f : X -> MDo Y) n : OB m 0 -> (forall x, OB (f x) n) -> OB (bindD m f) n.
  Proof. intros Hm Hf. exact (OB_bind m f 0 n n Hm Hf ltac:(lia)). Qed.

  Lemma OB_bind_r {X Y} (m : MDo X) (f : X -> MDo Y) n : OB m n -> (forall x, OB (f x) 0) -> OB (bindD m f) n.
  Proof. intros Hm Hf. exact (OB_bind m f n 0 n Hm Hf ltac:(lia)). Qed.

  Lemma OB_get : OB getD 0.
  Proof. intros d s. unfold getD, mret. cbn. lia. Qed.

  Lemma OB_getk {X} (f : DSo -> MDo X) n :
    (forall d s, Keeps.tall (fun p => d_out_bytes d <= d_out_bytes (snd (fst p)) <= d_out_bytes d + 239 * n) (f d d s)) ->
    OB (bindD getD f) n.
  Proof. intros Hf d s. unfold bindD, getD, mbind, mret. cbn. exact (Hf d s). Qed.

  Lemma OB_modify (f : DSo -> DSo) : (forall d, d_out_bytes (f d) = d_out_bytes d) -> OB (modifyD f) 0.
  Proof. intros Hf d s. unfold modifyD, mret. cbn. rewrite Hf. lia. Qed.

  Lemma OB_modify' (f : DSo -> DSo) : (forall d, d_out_bytes (f d) = d_out_bytes d) -> OB (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.modify f) 0.
  Proof. apply OB_modify. Qed.

  Lemma OB_modify_le (f : DSo -> DSo) n : (forall d, d_out_bytes d <= d_out_bytes (f d) <= d_out_bytes d + 239 * n) -> OB (modifyD f) n.
  Proof. intros Hf d s. unfold modifyD, mret. cbn. exact (Hf d). Qed.

  Lemma OB_modify_le' (f : DSo -> DSo) n : (forall d, d_out_bytes d <= d_out_bytes (f d) <= d_out_bytes d + 239 * n) ->
    OB (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.modify f) n.
  Proof. apply OB_modify_le. Qed.

  Lemma OB_pure {X} (f : DSo -> X * DSo) : (forall d, d_out_bytes (snd (f d)) = d_out_bytes d) -> OB (pureD f) 0.
  Proof. intros Hf d s. unfold pureD, mret. cbn. rewrite Hf. lia. Qed.

  Lemma OB_liftP {X} (m : Monad.M PStateA X) : OB (liftP m) 0.
  Proof.
    intros d s. unfold liftP, mbind, mret. cbv beta.
    eapply Keeps.tall_ebind; [apply tall_true|]. intros p _. cbn. lia.
  Qed.

  Lemma OB_unr {X} : OB (unrD (A:=X)) 0.
  Proof. intros d s. exact I. Qed.

  Ltac ob_if := cbv beta zeta; match goal with |- OB (if ?b then _ else _) _ => destruct b end.

   
  Lemma OB_u8 : OB (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u8 (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj)) 0.
  Proof. apply OB_pure. intros d. cbv beta. destruct (d_fe d <=? d_pc d); reflexivity. Qed.

  Lemma OB_u16 : OB (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u16 (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj)) 0.
  Proof. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u16. apply OB_bind0; [apply OB_u8| intros a; apply OB_bind0; [apply OB_u8| intros b; apply OB_ret']]. Qed.

  Lemma OB_u32 : OB (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u32 (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj)) 0.
  Proof. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u32. apply OB_bind0; [apply OB_u16| intros a; apply OB_bind0; [apply OB_u16| intros b; apply OB_ret']]. Qed.

  Lemma OB_flag : OB (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_flag (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj)) 0.
  Proof.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_flag. apply OB_bind0; [apply OB_get|]. intros d0. apply OB_bind0.
    - ob_if; [|apply OB_ret'].
      apply OB_bind0; [apply OB_u8| intros b; apply OB_modify'; intros d; reflexivity].
    - intros _. apply OB_pure. intros d. reflexivity.
  Qed.

  Lemma OB_choice : forall n, OB (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_choice (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) n) 0.
  Proof. intros n. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_choice. apply OB_bind0; [apply OB_u8| intros b; apply OB_ret']. Qed.

  Lemma OB_bounded : forall L cap, OB (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_bounded (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) L cap) 0.
  Proof. intros L cap. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_bounded. apply OB_bind0; [apply OB_u16| intros x; apply OB_ret']. Qed.

  Lemma OB_take : forall L cap, OB (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_take (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) L cap) 0.
  Proof.
    intros L cap. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_take.
    apply OB_bind0; [apply OB_bounded| intros w; apply OB_pure; intros d; reflexivity].
  Qed.

  Lemma OB_fill : forall n, OB (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_fill (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) n) 0.
  Proof.
    intros n. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_fill. apply OB_pure. intros d. cbv beta.
    destruct (fill_bytes (N.to_nat n) (d_rng d) []) as [bs x]. reflexivity.
  Qed.

  Lemma OB_hget : forall L kind, OB (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hget (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) L kind) 0.
  Proof.
    intros L kind. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hget. apply OB_bind0; [apply OB_choice|]. intros start. apply OB_pure. intros d.
    cbv beta. destruct (hscan L (N.to_nat (DSL_HANDLES L)) 0 start kind (d_h d)); reflexivity.
  Qed.

  Lemma OB_tget : OB (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.tget (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj)) 0.
  Proof. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.tget. apply OB_pure. intros d. reflexivity. Qed.

  Lemma OB_tput : forall t, OB (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.tput (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) t) 0.
  Proof. intros t. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.tput. apply OB_modify'. intros d. reflexivity. Qed.

  Lemma OB_emit : forall bs, OB (emitD (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) psa_so set_so_psa bs) 0.
  Proof. intros bs. unfold emitD. apply OB_liftP. Qed.

   
  Lemma OB_line_239 : Z.of_N (N.pred (DSL_LINE_MAX Lz)) <= 239.
  Proof. first [ (vm_compute; intros Hc; discriminate Hc) | (unfold Lz; cbn; lia) ]. Qed.

   
  Lemma ob_vnote_upd : forall (d : DSo) x y, d_out_bytes (sd_digest (sd_out_bytes d x) y) = x.
  Proof. intros d x y. reflexivity. Qed.

  Lemma OB_vnote : forall fold line,
    OB (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_vnote_v (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) psa_so set_so_psa Lz fold line) 1.
  Proof.
    intros fold line.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimDFacts.zlength_note_clip Lz line) as Hc.
    pose proof OB_line_239 as H239.
    assert (Hn0 : 0 <= zlength (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.note_clip Lz line)) by (unfold zlength; lia).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_vnote_v. cbv zeta.
    apply (OB_bind _ _ 0 1 1); [apply OB_get| |lia]. intros d0.
    apply (OB_bind _ _ 1 0 1); [| |lia].
    - apply OB_modify_le'. intros d. cbv beta. rewrite ob_vnote_upd.
       
      assert (Hc' : zlength (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.note_clip Lz line) <= 239)
        by (eapply Z.le_trans; [exact Hc| exact H239]).
      match goal with |- _ <= _ + ?X <= _ => change X with (zlength (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.note_clip Lz line)) end.
      lia.
    - intros _. ob_if; [apply OB_ret'|]. ob_if; [apply OB_ret'|].
      apply OB_bind0; [apply OB_modify'; intros d; reflexivity| intros _; apply OB_emit].
  Qed.

  Lemma OB_note : forall line, OB (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_note (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) psa_so set_so_psa Lz line) 1.
  Proof. intros line. apply OB_vnote. Qed.

  Lemma OB_report : forall what rc0 p,
    OB (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_report (St:=PStateA) (ptr:=aptr) (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) psa_so set_so_psa Lz what rc0 p) 1.
  Proof. intros what rc0 p. apply OB_vnote. Qed.

  Lemma OB_stage : forall cap kind, OB (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.stageD (St:=PStateA) (ptr:=aptr) cap kind) 0.
  Proof.
    intros cap kind. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.stageD. cbv zeta. apply OB_bind0; [apply OB_choice|]. intros pick.
    apply OB_bind0.
    - ob_if; [|apply OB_ret'].
      apply OB_bind0; [apply OB_hget|]. intros g.
      destruct g as [[slot e]|]; [destruct (h_p e)|]; apply OB_ret'.
    - intros r. destruct r as [bs|]; [apply OB_ret'|].
      ob_if; [apply OB_take|].
      apply OB_bind0; [apply OB_bounded|]. intros n. ob_if; [apply OB_ret'| apply OB_fill].
  Qed.

   
  Lemma OB_zalloc : forall n, OB (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_zalloc (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) (amallocD RESV) Lz n) 0.
  Proof.
    intros n. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_zalloc. apply OB_bind0; [apply OB_get|]. intros d0.
    ob_if; [apply OB_ret'|]. ob_if; [apply OB_ret'|].
    apply OB_bind0; [apply OB_liftP|]. intros r. destruct r as [p|]; [|apply OB_unr].
    apply OB_bind0; [apply OB_modify'; intros d; reflexivity| intros _; apply OB_ret'].
  Qed.

  Lemma OB_dup : forall p extra, OB (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_dup (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) (amallocD RESV) Lz p extra) 0.
  Proof.
    intros p extra. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_dup. ob_if; [apply OB_ret'|].
    apply OB_bind0; [apply OB_zalloc| intros ok; apply OB_ret'].
  Qed.

   
  Lemma OB_replay : forall log, OB (ZHooksD.replayD (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) (amallocD RESV) afreeD log) 0.
  Proof.
    intros log. induction log as [|e l IH].
    - cbn [ZHooksD.replayD]. first [apply OB_ret' | apply OB_ret].
    - destruct e; cbn [ZHooksD.replayD];
        first
          [ exact IH
          | (apply OB_bind0; [apply OB_liftP|]; intros r; destruct r as [p|];
               [ apply OB_bind0; [first [apply OB_modify' | apply OB_modify]; intros d; reflexivity| intros _; exact IH]
               | apply OB_unr ])
          | (apply OB_bind0; [apply OB_get|]; intros d; cbv beta;
               match goal with |- OB (match ?x with _ => _ end) _ => destruct x as [[p q]|] end;
               [ apply OB_bind0; [apply OB_liftP|]; intros _;
                 apply OB_bind0; [first [apply OB_modify' | apply OB_modify]; intros d'; reflexivity| intros _; exact IH]
               | exact IH ]) ].
  Qed.

   
  Lemma OB_zlift : forall A0 req garb m, OB (ZHooksD.zliftD (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) (amallocD RESV) afreeD (A:=A0) req garb m) 0.
  Proof.
    intros A0 req garb m. unfold ZHooksD.zliftD. apply OB_bind0; [apply OB_get|]. intros d. cbv beta.
    match goal with |- OB (match ?x with _ => _ end) _ => destruct x as [[a g]|bs k0|code|k0] end; [|apply OB_unr ..].
    apply OB_bind0; [apply OB_replay|]. intros _.
    apply OB_bind0; [first [apply OB_modify' | apply OB_modify]; intros d'; reflexivity|]. intros _.
    first [apply OB_ret' | apply OB_ret].
  Qed.

   
  Lemma OB_zliftS : forall A0 garb m, OB (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.zliftS (amallocD RESV) afreeD (A:=A0) garb m) 0.
  Proof.
    intros A0 garb m. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.zliftS. apply OB_bind0; [apply OB_get|]. intros d. cbv beta.
    match goal with |- OB (match ?x with _ => _ end) _ => destruct x as [[a g]|bs k0|code|k0] end; [|apply OB_unr ..].
    apply OB_bind0; [apply OB_replay|]. intros _.
    apply OB_bind0; [first [apply OB_modify' | apply OB_modify]; intros d'; reflexivity|]. intros _.
    first [apply OB_ret' | apply OB_ret].
  Qed.

  Lemma OB_kill_def : forall z ds, OB (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_def (amallocD RESV) afreeD z ds) 0.
  Proof. intros z ds. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_def. apply OB_bind0; [apply OB_zlift| intros _; apply OB_ret']. Qed.

  Lemma OB_kill_inf : forall z st, OB (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_inf (amallocD RESV) afreeD z st) 0.
  Proof. intros z st. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_inf. apply OB_bind0; [apply OB_zlift| intros _; apply OB_ret']. Qed.

  Lemma OB_kill_gz : forall g, OB (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_gz (amallocD RESV) afreeD g) 0.
  Proof.
    intros g. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_gz.
    apply OB_bind0; [apply OB_zliftS| intros _; apply OB_ret'].
  Qed.

  Lemma OB_killD : forall kind p n0, OB (KILLDo kind p n0) 0.
  Proof.
    intros kind p n0. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.KILLD_SA.
    destruct p as [[bs|bs|z ds|z st|g|fd]|]; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.z_killS];
      first [apply OB_ret' | apply OB_kill_def | apply OB_kill_inf | apply OB_kill_gz].
  Qed.

  Lemma OB_hclear : forall slot, OB (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hclear KILLDo slot) 0.
  Proof.
    intros slot. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hclear, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.handle_at.
    apply OB_bind0; [apply OB_pure; intros d; reflexivity|]. intros e.
    ob_if; [apply OB_ret'|].
    apply OB_bind0; [apply OB_modify'; intros d; reflexivity| intros _; apply OB_killD].
  Qed.

  Lemma OB_hput : forall L kind p n, OB (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hput L KILLDo kind p n) 0.
  Proof.
    intros L kind p n. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hput.
    apply OB_bind0; [apply OB_choice|]. intros slot.
    apply OB_bind0; [apply OB_hclear|]. intros _.
    apply OB_bind0; [apply OB_modify'; intros d; reflexivity| intros _; apply OB_ret'].
  Qed.

  Lemma OB_hdrop : forall L kind, OB (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hdrop L KILLDo kind) 0.
  Proof.
    intros L kind. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hdrop.
    apply OB_bind0; [apply OB_choice|]. intros start.
    apply OB_bind0; [apply OB_get|]. intros d0. cbv beta.
    destruct (hscan L (N.to_nat (DSL_HANDLES L)) 0 start kind (d_h d0)) as [slot|];
      [apply OB_bind0; [apply OB_hclear| intros _; apply OB_ret'] | apply OB_ret'].
  Qed.

  Lemma OB_hstore : forall slot kind o n, OB (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hstore (St:=PStateA) (ptr:=aptr) slot kind o n) 0.
  Proof. intros slot kind o n. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hstore. apply OB_modify'. intros d. reflexivity. Qed.

  Lemma OB_keep : forall kind p, OB (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.keepD (amallocD RESV) afreeD kind p) 0.
  Proof.
    intros kind p. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.keepD.
    destruct p as [|b0 p0]; [apply OB_ret'|].
    cbv beta iota zeta.
    apply OB_bind0; [apply OB_dup|]. intros q. cbv beta.
    destruct q as [bs|]; [|apply OB_ret'].
    apply OB_bind0; [apply OB_hput| intros _; apply OB_ret'].
  Qed.

   
  Lemma OB_cstr : forall cap, OB (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_cstr (T:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj) (amallocD RESV) Lz cap) 0.
  Proof.
    intros cap. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_cstr.
    apply OB_bind0; [apply OB_take| intros p; apply OB_dup].
  Qed.

   
  Lemma OB_zliftZC : forall A0 req garb m, OB (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.zliftZC (amallocD RESV) afreeD (A:=A0) req garb m) 0.
  Proof.
    intros A0 req garb m. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.zliftZC. apply OB_bind0; [apply OB_get|]. intros d. cbv beta.
    match goal with |- OB (match ?x with _ => _ end) _ => destruct x as [[a g]|bs k0|code|k0] end; [|apply OB_unr ..].
    apply OB_bind0; [apply OB_replay|]. intros _.
    apply OB_bind0; [first [apply OB_modify' | apply OB_modify]; intros d'; reflexivity|]. intros _.
    apply OB_bind0.
    - ob_if; [first [apply OB_modify' | apply OB_modify]; intros d'; reflexivity| first [apply OB_ret' | apply OB_ret]].
    - intros _. first [apply OB_ret' | apply OB_ret].
  Qed.

   
  Lemma OB_znote : forall l, OB (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.znote (ptr:=aptr) psa_so set_so_psa l) 1.
  Proof. intros l. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.znote. apply OB_note. Qed.

  Lemma OB_zreport : forall what rc0 p, OB (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.zreport (ptr:=aptr) psa_so set_so_psa what rc0 p) 1.
  Proof. intros what rc0 p. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.zreport. apply OB_report. Qed.

   
  Lemma OB_gz_extrasD : forall k, OB (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.gz_extrasD (St:=PStateA) (ptr:=aptr) k) 0.
  Proof.
    induction k as [|k IH]; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.gz_extrasD].
    - first [apply OB_ret' | apply OB_ret].
    - apply OB_bind0; [apply OB_choice|]. intros c.
      apply OB_bind0; [exact IH|]. intros t. first [apply OB_ret' | apply OB_ret].
  Qed.

  Lemma OB_gz_modeD : OB (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.gz_modeD (St:=PStateA) (ptr:=aptr)) 0.
  Proof.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.gz_modeD.
    apply OB_bind0; [apply OB_choice|]. intros b.
    apply OB_bind0; [apply OB_choice|]. intros nx.
    apply OB_bind0; [apply OB_gz_extrasD|]. intros xs. cbv zeta.
    first [apply OB_ret' | apply OB_ret].
  Qed.
End OutB.

 


 
Definition OUTB_T (PRE : dstate aptr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj -> Prop)
    (zstep : N -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.MD PStateA aptr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj Z)
    (k : N) : Prop :=
  forall d s, PRE d ->
    Keeps.tall (fun p => d_out_bytes d <= d_out_bytes (snd (fst p)) <= d_out_bytes d + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_OUT_MAX)
               (zstep k d s).

Lemma OUTB_T_of_OB : forall PRE zstep k n, OB (zstep k) n -> 0 <= n <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_NOTES_MAX ->
  OUTB_T PRE zstep k.
Proof.
  intros PRE zstep k n Hk Hn d s _.
  eapply Keeps.tall_mono; [exact (Hk d s)|]. intros p Hp. cbv beta in Hp |- *.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_OUT_MAX.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_NOTES_MAX in *. lia.
Qed.



From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA ZSerDI ZSerS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.



Definition STEP_MAX_AT (scale : Z) : Z :=
  Z.shiftl (Z.of_N (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.DSL_STEPS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.Lz)) (2 * scale).
Definition FRAME_NOTES_MAX : Z :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_NOTES_MAX
  + (1 + Z.of_N (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.DSL_HANDLES OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.Lz)).
Definition NOTE_CLIP : Z :=
  Z.of_N (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.DSL_LINE_MAX OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.Lz) - 1.

 
Lemma scale_range : forall c0, 0 <= (c0 / 8) mod 4 <= 3.
Proof. intros c0. pose proof (Z.mod_pos_bound (c0 / 8) 4 ltac:(lia)). lia. Qed.

 
Lemma outb_total_fits : forall scale, 0 <= scale <= 3 ->
  STEP_MAX_AT scale * FRAME_NOTES_MAX * NOTE_CLIP + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_OUT_MAX < 2 ^ 62.
Proof.
  intros scale Hs.
  assert (E : scale = 0 \/ scale = 1 \/ scale = 2 \/ scale = 3) by lia.
  destruct E as [-> | [-> | [-> | ->]]]; vm_compute; reflexivity.
Qed.

 
Lemma outb_total_fits_c0 : forall c0,
  STEP_MAX_AT ((c0 / 8) mod 4) * FRAME_NOTES_MAX * NOTE_CLIP + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_OUT_MAX < 2 ^ 62.
Proof. intros c0. apply outb_total_fits. apply scale_range. Qed.

 
Lemma note_clip_239 : NOTE_CLIP = 239.
Proof. vm_compute. reflexivity. Qed.
Lemma arm_out_max_eq : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_OUT_MAX
  = NOTE_CLIP * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_NOTES_MAX.
Proof. vm_compute. reflexivity. Qed.

 
Section Tgt.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable RESV : list (Z * Z).
  Lemma tgt_limits_Lz :
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslRunD.dtD_limits
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA RESV
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZSTEPSA RESV OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.d_sc_io)
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKDA RESV)
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKIA RESV)
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKGA RESV)
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZSerDI.zser_defS
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZSerDI.zser_infS
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZSerS.ser_gzS
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZSerS.ser_fdS)
    = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.Lz.
  Proof. reflexivity. Qed.
End Tgt.

Section VmFrameOB.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  #[local] Notation ZT := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt.
  #[local] Notation ZOBJ := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj.
  #[local] Notation ZSTEP := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZSTEPSA RESV
                                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.d_sc_io).
  #[local] Notation TGT := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA RESV ZSTEP
                              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKDA RESV)
                              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKIA RESV)
                              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKGA RESV)
                              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZSerDI.zser_defS
                              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZSerDI.zser_infS
                              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZSerS.ser_gzS
                              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZSerS.ser_fdS).

   
  Local Ltac hd t := lazymatch t with ?f _ => hd f | _ => t end.
  Local Ltac ob_atom_h h :=
    first
      [ constr_eq h @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret; apply OB_ret'
      | constr_eq h @retD; apply OB_ret
      | constr_eq h @getD; apply OB_get
      | constr_eq h @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_choice; apply OB_choice
      | constr_eq h @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u8; apply OB_u8
      | constr_eq h @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u16; apply OB_u16
      | constr_eq h @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u32; apply OB_u32
      | constr_eq h @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.tget; apply OB_tget
      | constr_eq h @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.modify;
          apply OB_modify'; intros ?; reflexivity
      | constr_eq h @modifyD; apply OB_modify; intros ?; reflexivity ].
  Local Ltac ob_zero3 :=
    cbv beta iota zeta;
    lazymatch goal with
    | |- OB (match ?x with _ => _ end) _ => destruct x; ob_zero3
    | |- OB ?m _ =>
        let h := hd m in
        tryif constr_eq h @bindD
        then (apply OB_bind0; [ob_zero3 | intros ?; ob_zero3])
        else ob_atom_h h
    end.

   
  Lemma OB_fr_avail : OB
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.fr_avail (St:=PStateA) (ptr:=aptr) (T:=ZT) (H:=ZOBJ)) 0.
  Proof.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.fr_avail.
    apply OB_pure. intros d. reflexivity.
  Qed.

  Lemma OB_handle_at : forall slot, OB
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.handle_at (St:=PStateA) (ptr:=aptr) (T:=ZT) (H:=ZOBJ) slot) 0.
  Proof.
    intros slot. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.handle_at.
    apply OB_pure. intros d. reflexivity.
  Qed.

  Lemma OB_u64 : OB
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u64 (St:=PStateA) (ptr:=aptr) (T:=ZT) (H:=ZOBJ)) 0.
  Proof. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u64. ob_zero3. Qed.

  Lemma OB_vnote_T : forall line, OB
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_vnote (St:=PStateA) (ptr:=aptr) (T:=ZT) (H:=ZOBJ)
       psa_so set_so_psa (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslRunD.dtD_limits TGT) line) 1.
  Proof. intros line. exact (OB_vnote false line). Qed.

  Lemma OB_ser_T : forall k p n, OB
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslRunD.dtD_serialize TGT k p n) 0.
  Proof.
    intros k p n.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.zlib_targetS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.zlib_targetS_e.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslRunD.dtD_serialize].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.z_serS.
    ob_zero3.
  Qed.

  Lemma OB_mrep_aux1 : forall {A} (f : N -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.MD PStateA aptr ZT ZOBJ A),
    (forall j, OB (f j) 1) ->
    forall k i acc, OB
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.mrep_aux k i f acc) (Z.of_nat k).
  Proof.
    intros A f Hf k. induction k as [|k IH]; intros i acc;
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.mrep_aux].
    - apply (OB_mono _ 0); [first [apply OB_ret' | apply OB_ret] | lia].
    - apply (OB_bind _ _ 1 (Z.of_nat k)); [apply Hf | intros y; apply IH | lia].
  Qed.

   
  Local Ltac ob_atomv_h h :=
    first
      [ ob_atom_h h
      | constr_eq h @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.fr_avail; apply OB_fr_avail
      | constr_eq h @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.handle_at; apply OB_handle_at
      | constr_eq h @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u64; apply OB_u64 ].
  Local Ltac ob_zerov3 :=
    cbv beta iota zeta;
    lazymatch goal with
    | |- OB (match ?x with _ => _ end) _ => destruct x; ob_zerov3
    | |- OB (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslRunD.dtD_serialize _ _ _ _) _ => apply OB_ser_T
    | |- OB ?m _ =>
        let h := hd m in
        tryif constr_eq h @bindD
        then (apply OB_bind0; [ob_zerov3 | intros ?; ob_zerov3])
        else ob_atomv_h h
    end.
  Local Ltac ob_walkv3 :=
    cbv beta iota zeta;
    lazymatch goal with
    | |- OB (match ?x with _ => _ end) _ => destruct x; ob_walkv3
    | |- OB ?m ?n =>
        let h := hd m in
        first
          [ apply (OB_mono _ 0); [ob_zerov3 | lia]
          | apply (OB_mono _ 1);
              [constr_eq h @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_vnote; apply OB_vnote_T | lia]
          | constr_eq h @bindD;
            first [ apply OB_bind_l; [ob_zerov3 | intros ?; ob_walkv3]
                  | apply (OB_bind _ _ 1 (n - 1) n); [ob_walkv3 | intros ?; ob_walkv3 | lia] ] ]
    end.

  Lemma OB_snap_slot : forall i, OB
    (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslRunD.snap_slotD PStateA aptr ZT ZOBJ psa_so set_so_psa TGT i) 1.
  Proof. intros i. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslRunD.snap_slotD. ob_walkv3. Qed.

  Lemma OB_snap : OB
    (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslRunD.dsl_snapD PStateA aptr ZT ZOBJ psa_so set_so_psa TGT)
    (1 + Z.of_N (DSL_HANDLES (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslRunD.dtD_limits TGT))).
  Proof.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslRunD.dsl_snapD. cbv beta.
    apply OB_bind_l; [apply OB_get | intros d].
    apply (OB_bind _ _ 1 (Z.of_N (DSL_HANDLES (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslRunD.dtD_limits TGT))));
      [apply OB_vnote_T | intros _ | lia].
    apply OB_bind_r; [| intros _; first [apply OB_ret' | apply OB_ret]].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.mrep.
    rewrite <- (N_nat_Z (DSL_HANDLES (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslRunD.dtD_limits TGT))).
    apply OB_mrep_aux1. intros j. apply OB_snap_slot.
  Qed.

  Lemma OB_vop_check : forall sub, OB
    (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslRunD.vop_checkD PStateA aptr ZT ZOBJ psa_so set_so_psa TGT sub) 1.
  Proof. intros sub. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslRunD.vop_checkD. ob_walkv3. Qed.

  Lemma OB_vopD : OB
    (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslRunD.dsl_vopD PStateA aptr ZT ZOBJ psa_so set_so_psa TGT)
    (1 + Z.of_N (DSL_HANDLES (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslRunD.dtD_limits TGT))).
  Proof.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslRunD.dsl_vopD. cbv beta.
    assert (HH : 0 <= Z.of_N (DSL_HANDLES (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslRunD.dtD_limits TGT))) by lia.
    apply OB_bind_l; [apply OB_fr_avail | intros avail].
    match goal with |- OB (if ?b then _ else _) _ => destruct b end.
    - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslRunD.chk_enter, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslRunD.chk_fail.
      apply OB_bind_l; [apply OB_modify'; intros ?; reflexivity | intros _].
      apply OB_bind_l; [apply OB_modify'; intros ?; reflexivity | intros _].
      apply (OB_mono _ 1); [apply OB_vnote_T | lia].
    - apply OB_bind_l; [apply OB_u8 | intros sub].
      match goal with |- OB (if ?b then _ else _) _ => destruct b end; [exact OB_snap|].
      match goal with |- OB (if ?b then _ else _) _ => destruct b end.
      + apply OB_bind_l; [apply OB_get | intros d].
        apply (OB_mono _ 1); [apply OB_vnote_T | lia].
      + unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslRunD.chk_enter, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslRunD.chk_fail.
        apply OB_bind_l; [apply OB_modify'; intros ?; reflexivity | intros _].
        apply (OB_bind _ _ 1 0); [apply OB_vop_check | intros ok | lia].
        destruct ok; [first [apply OB_ret' | apply OB_ret]
                     | apply OB_modify'; intros ?; reflexivity].
  Qed.

   
  Lemma OB_vopD_Lz : OB
    (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslRunD.dsl_vopD PStateA aptr ZT ZOBJ psa_so set_so_psa TGT)
    (1 + Z.of_N (DSL_HANDLES OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.Lz)).
  Proof. exact OB_vopD. Qed.
End VmFrameOB.
