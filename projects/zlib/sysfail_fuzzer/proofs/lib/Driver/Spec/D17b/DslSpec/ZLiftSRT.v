(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState ITree Nodes Decode Image InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe MSafeP MPaths STree Malloc Stdio Driver
  PState Prog StepB KLink KEv KEvP ModelInv EquivShared EquivProg RSim RSimProg PTotal.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import TopLevel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ProgD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZTopDsl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ModelOKD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import RSimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import OldShims.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import NodesEvs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require OpenSafeR DecodeR2.
Import DecodeR2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import EquivD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzRunS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require MallocPairN.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

 
 
 
 
Definition req0 (e : zev) : Prop := match e with ZA _ r => 0 <= r | _ => True end.

 
Definition gz_reqs0S {A} (garb : Z -> Z -> Z) (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) : Prop :=
  forall gh a gh', ZHooksS.gs_log gh = [] -> m (ZHooksS.hooksS garb) gh = Prog.MRet (a, gh') ->
    Forall req0 (ZHooksS.gs_log gh').

 
Definition gz_reqsS {A} (garb : Z -> Z -> Z) (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) : Prop :=
  forall gh a gh', ZHooksS.gs_log gh = [] -> m (ZHooksS.hooksS garb) gh = Prog.MRet (a, gh') ->
    Forall OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.req_okT (ZHooksS.gs_log gh').

Lemma req0_of_okT : forall e, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.req_okT e -> req0 e.
Proof. intros [b r| t| b]; cbn; [lia| auto| auto]. Qed.

Lemma gz_reqs0S_of_reqsS {A} (garb : Z -> Z -> Z) (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) :
  gz_reqsS garb m -> gz_reqs0S garb m.
Proof. intros H gh a gh' L E. exact (Forall_impl _ req0_of_okT (H gh a gh' L E)). Qed.

Lemma gz_reqs0S_of_totalS {A} (garb : Z -> Z -> Z) (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) :
  GzRunS.gz_totalS garb m -> gz_reqs0S garb m.
Proof.
  intros H gh a gh' L E. destruct (H gh L) as (a2 & gh2 & E2 & Q). rewrite E in E2. injection E2 as <- <-.
  exact (Forall_impl _ req0_of_okT Q).
Qed.

 
 
 
Section LiftRT.
Context {S1 S2 P1 P2 : Type}.
Variables (step1 step2 : node -> Model -> resp -> Model -> list event -> Prop).
Variables (Phi1 Phi2 : node -> Model -> Prop).
Variables (malloc1 : Z -> Monad.M S1 (option P1)) (malloc2 : Z -> Monad.M S2 (option P2)).
Variables (free1 : P1 -> Monad.M S1 unit) (free2 : P2 -> Monad.M S2 unit).
Variable RX : list (P1 * P2 * Z) -> rel S1 S2.
Hypothesis HXperm : forall X Y s1 mo1 s2 mo2, Permutation X Y -> RX X s1 mo1 s2 mo2 -> RX Y s1 mo1 s2 mo2.
Context {CAP : Z -> list (P1 * P2 * Z) -> list (N * (P1 * P2 * Z)) -> list (P1 * P2 * Z) -> Prop}.
Context {LROOM : nat -> Z -> Prop}.
Hypothesis CAP_T : forall live A B E, CAP live A B E.
Hypothesis LROOM_T : forall (n : nat) (k : Z), LROOM n k.

 
Definition QM0 (X : list (P1 * P2 * Z)) (n : Z) (r1 : option P1) (r2 : option P2) : rel S1 S2 :=
  match r1, r2 with
  | Some p, Some q => RX ((p, q, n) :: X)
  | None, None => fun _ _ _ _ => True
  | _, _ => fun _ _ _ _ => False
  end.
Hypothesis HM0 : forall X n, 0 <= n -> rsim step1 step2 nexit nexit Phi1 Phi2 (RX X) (malloc1 n) (malloc2 n) (QM0 X n).
Hypothesis HF : forall X p q n,
  rsim step1 step2 nexit nexit Phi1 Phi2 (RX ((p, q, n) :: X)) (free1 p) (free2 q) (fun _ _ => RX X).

#[local] Abbreviation T := zt.
#[local] Abbreviation H := zobj.
#[local] Abbreviation W := (dstate (P1 * P2) zt zobj).
#[local] Abbreviation RSDat := (RSimD.RSDat (CAP:=CAP) step1 step2 Phi1 Phi2 RX).
#[local] Abbreviation RW := (RSimD.RW (CAP:=CAP) RX).
#[local] Abbreviation rsim := (RSim.rsim step1 step2 nexit nexit Phi1 Phi2).
Implicit Types (w : W) (E : list (P1 * P2 * Z)).

 
Lemma blk_lookup_mapT {A B} (f : A -> B) b (l : list (N * (A * Z))) :
  blk_lookup b (map (fun tb => (fst tb, (f (fst (snd tb)), snd (snd tb)))) l)
  = match blk_lookup b l with Some pq => Some (f (fst pq), snd pq) | None => None end.
Proof. induction l as [|[b' [a n]] l IH]; cbn; [reflexivity|]. destruct (b' =? b)%N; [reflexivity| exact IH]. Qed.
Lemma blk_remove_mapT {A B} (f : A -> B) b (l : list (N * (A * Z))) :
  blk_remove b (map (fun tb => (fst tb, (f (fst (snd tb)), snd (snd tb)))) l)
  = map (fun tb => (fst tb, (f (fst (snd tb)), snd (snd tb)))) (blk_remove b l).
Proof. induction l as [|[b' [a n]] l IH]; cbn; [reflexivity|]. destruct (b' =? b)%N; cbn; [reflexivity| rewrite IH; reflexivity]. Qed.
Lemma blk_lookup_permT b (l : list (N * (P1 * P2 * Z))) pq :
  blk_lookup b l = Some pq -> Permutation (map snd l) (pq :: map snd (blk_remove b l)).
Proof.
  induction l as [|[b' pq'] l IH]; cbn; intros Hl; [discriminate|].
  destruct (b' =? b)%N; [injection Hl as ->; apply Permutation_refl|]. cbn. etransitivity; [apply perm_skip; apply IH; exact Hl| apply perm_swap].
Qed.
Lemma sd_blocks_dmapT {A B} (f : A -> B) (d : dstate A T H) l :
  sd_blocks (dmap f d) (map (fun tb => (fst tb, (f (fst (snd tb)), snd (snd tb)))) l) = dmap f (sd_blocks d l).
Proof. reflexivity. Qed.

Definition wpushbT (b : N) (p : P1) (q : P2) (n : Z) w : W := sd_blocks w ((b, (p, q, n)) :: d_blocks w).
Definition wrembT (b : N) w : W := sd_blocks w (blk_remove b (d_blocks w)).

 
Lemma free_pair_RT b p q n E w : blk_lookup b (d_blocks w) = Some (p, q, n) ->
  rsim (RW E w) (free1 p) (free2 q) (fun _ _ => RW E (wrembT b w)).
Proof using HXperm CAP_T HF.
  intros HL. eapply rsim_post.
  - eapply rsim_pre; [apply (HF (d_arena w ++ map snd (blk_remove b (d_blocks w)) ++ E) p q n)|].
    intros s1 mo1 s2 mo2 [HR _]. eapply HXperm; [| exact HR]. unfold wblocks. rewrite <- !app_assoc.
    etransitivity; [apply Permutation_app_head; apply Permutation_app; [apply (blk_lookup_permT b _ _ HL)| apply Permutation_refl]|].
    cbn. apply Permutation_sym. apply Permutation_middle.
  - intros [] [] s1 mo1 s2 mo2 HR. cbv beta. unfold RSimD.RW, wblocks, wrembT. cbn [d_live d_arena d_blocks sd_blocks].
    split; [rewrite <- app_assoc; exact HR| apply CAP_T].
Qed.

 
Lemma replayD_R0 : forall (l : list zev), Forall req0 l -> forall E w,
  RSDat E w (replayD malloc1 free1 (T:=T) (H:=H) l) (replayD malloc2 free2 l) (fun _ a1 a2 => a1 = a2).
Proof using HXperm CAP_T HM0 HF.
  induction l as [|e l IH]; intros Hok E w; cbn [replayD].
  - apply RSDat_retg. reflexivity.
  - apply Forall_cons_iff in Hok as [He Hl]. destruct e as [b req| tick| b]; cbn [req0] in He.
    +  
      unfold RSimD.RSDat. unfold bindD at 1. unfold bindD at 2. unfold liftP.
      eapply rsim_bind with (Q1 := fun r1 r2 s1 mo1 s2 mo2 =>
          snd r1 = dmap fst w /\ snd r2 = dmap snd w /\
          match fst r1, fst r2 with
          | Some p, Some q => RW E (wpushbT b p q req w) s1 mo1 s2 mo2
          | None, None => True
          | _, _ => False
          end).
      * eapply rsim_pre; [| intros s1 mo1 s2 mo2 [HX _]; exact HX].
        eapply rsim_bind; [apply (HM0 (wblocks w ++ E) req He)|].
        intros r1 r2. apply rsim_ret. intros s1 mo1 s2 mo2 HQ. cbn [Datatypes.fst Datatypes.snd].
        split; [reflexivity|]. split; [reflexivity|].
        destruct r1 as [p|], r2 as [q|]; cbn [QM0] in HQ; [| destruct HQ| destruct HQ| exact I].
        cbv beta iota. unfold RSimD.RW. split.
        -- unfold wblocks, wpushbT. cbn [d_arena d_blocks sd_blocks map Datatypes.snd].
           eapply HXperm; [| exact HQ]. rewrite <- !app_assoc. cbn. apply Permutation_middle.
        -- apply CAP_T.
      * intros [r1 d1] [r2 d2]. cbn [Datatypes.fst Datatypes.snd]. apply rsim_pure. intros ->. apply rsim_pure. intros ->.
        destruct r1 as [p|], r2 as [q|]; [| apply rsim_false| apply rsim_false| apply rsim_munr].
        apply (rsim_extm _ _ _ _ _ _ (replayD malloc1 free1 l (dmap fst (wpushbT b p q req w))) _
                 (replayD malloc2 free2 l (dmap snd (wpushbT b p q req w))));
          [intros s; reflexivity| intros s; reflexivity|].
        eapply rsim_pre; [apply (IH Hl E (wpushbT b p q req w))| intros s1 mo1 s2 mo2 HR; exact HR].
    +  
      exact (IH Hl E w).
    +  
      apply RSDat_getD_bind. rewrite !d_blocks_dmap, !blk_lookup_mapT.
      destruct (blk_lookup b (d_blocks w)) as [[[p q] n]|] eqn:HL; cbn [Datatypes.fst Datatypes.snd]; [| exact (IH Hl E w)].
      unfold RSimD.RSDat. unfold bindD at 1. unfold bindD at 2. unfold liftP.
      eapply rsim_bind with (Q1 := fun r1 r2 s1 mo1 s2 mo2 =>
          snd r1 = dmap fst w /\ snd r2 = dmap snd w /\ RW E (wrembT b w) s1 mo1 s2 mo2).
      * eapply rsim_bind; [exact (free_pair_RT b p q n E w HL)|].
        intros [] []. apply rsim_ret. intros s1 mo1 s2 mo2 HR. cbn [Datatypes.fst Datatypes.snd]. auto.
      * intros [[] d1] [[] d2]. cbn [Datatypes.fst Datatypes.snd]. apply rsim_pure. intros ->. apply rsim_pure. intros ->.
        apply (rsim_extm _ _ _ _ _ _ (replayD malloc1 free1 l (dmap fst (wrembT b w))) _ (replayD malloc2 free2 l (dmap snd (wrembT b w)))).
        -- intros s. unfold bindD, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.modify, modifyD. rewrite Monad.mbind_mret.
           cbn [Datatypes.fst Datatypes.snd]. unfold wrembT. rewrite d_blocks_dmap, blk_remove_mapT, sd_blocks_dmapT. reflexivity.
        -- intros s. unfold bindD, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.modify, modifyD. rewrite Monad.mbind_mret.
           cbn [Datatypes.fst Datatypes.snd]. unfold wrembT. rewrite d_blocks_dmap, blk_remove_mapT, sd_blocks_dmapT. reflexivity.
        -- eapply rsim_pre; [apply (IH Hl E (wrembT b w))| intros s1 mo1 s2 mo2 HR; exact HR].
Qed.



Theorem zliftS_RbT {A} (garb : Z -> Z -> Z) (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) :
  gz_reqs0S garb m ->
  forall E w c, 0 <= c -> LROOM (length (d_blocks w)) c ->
  RSDat E w (@ZHooksS.zliftS S1 P1 malloc1 free1 A garb m) (@ZHooksS.zliftS S2 P2 malloc2 free2 A garb m)
        (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) c).
Proof using HXperm CAP_T LROOM_T HM0 HF.
  intros Hreq E w c _ _. unfold ZHooksS.zliftS. apply RSDat_getD_bind. unfold ZHooksS.gs0. autorewrite with rdmap.
  destruct (m (ZHooksS.hooksS garb) (ZHooksS.mkGS (d_alloc_n w) (d_sched32 w) (d_cfg w) (zt_sys (d_t w)) (zt_errno (d_t w)) []))
    as [[a g]| | |] eqn:Hm; try apply RSDat_unr.
  pose proof (Hreq (ZHooksS.mkGS (d_alloc_n w) (d_sched32 w) (d_cfg w) (zt_sys (d_t w)) (zt_errno (d_t w)) []) a g eq_refl Hm)
    as Hok.
  eapply RSDat_bind.
  { apply (replayD_R0 (rev (ZHooksS.gs_log g)) ltac:(apply Forall_rev; exact Hok) E w). }
  intros w' a1 a2 _.
  unfold RSimD.RSDat.
  set (f := fun d : W => sd_alloc_n (sd_t d (zt_set_errno (zt_set_sys (d_t d) (ZHooksS.gs_sys g)) (ZHooksS.gs_errno g)))
                                    (ZHooksS.gs_tick g)).
  apply (rsim_extm _ _ _ _ _ _ (mret (a, dmap fst (f w'))) _ (mret (a, dmap snd (f w'))));
    [intros s; reflexivity| intros s; reflexivity|].
  apply rsim_ret. intros s1 mo1 s2 mo2 HR. exists (f w'). cbn [Datatypes.fst Datatypes.snd].
  splits; [reflexivity| apply LROOM_T| reflexivity| reflexivity| exact HR].
Qed.
End LiftRT.

 
 
 


Lemma malloc_pair0P : forall X n, 0 <= n ->
  RSim.rsim nstep nstep nexit nexit PhiP PhiP (RXP X) (raw_malloc n) (raw_malloc n) (QM0 RXP X n).
Proof.
  intros X n Hn. destruct (size_overflows n) eqn:Hov.
  - eapply rsim_post; [exact (MallocPairN.malloc_pairO X n Hov)|]. intros r1 r2 s1 mo1 s2 mo2 [-> ->]. exact I.
  - eapply rsim_post; [exact (MallocPairN.malloc_pairN X n Hn Hov)|].
    intros [p|] [q|] s1 mo1 s2 mo2 HQ; cbn [QM QM0] in *; first [exact HQ| destruct HQ].
Qed.

 
Theorem zliftS_RPT {A} (garb : Z -> Z -> Z) (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) :
  gz_reqs0S garb m ->
  RSDP (@ZHooksS.zliftS PState bptr raw_malloc raw_free A garb m) (@ZHooksS.zliftS PState bptr raw_malloc raw_free A garb m).
Proof.
  intros Hq E w. eapply RSDat_post.
  - exact (zliftS_RbT (CAP:=CAPP) (LROOM:=LROOMP) nstep nstep PhiP PhiP raw_malloc raw_malloc raw_free raw_free RXP RXP_perm
             (fun _ _ _ _ => I) (fun _ _ => I) malloc_pair0P free_pair garb m Hq E w 0 (Z.le_refl 0) I).
  - intros w' a1 a2 [Ha _]. exact Ha.
Qed.
