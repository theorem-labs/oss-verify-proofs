(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState Deflate InflateState Inflate.
Import -(notations) ZIface DeflateState Deflate InflateState Inflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio StepB RSim RSimProg PState PTotal.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import RSimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import EquivD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZLogFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZArmsFacts12.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export ZArmsD.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section R.
Context {S1 S2 P1 P2 : Type}.
Variables (step1 step2 : node -> Model -> resp -> Model -> list event -> Prop).
Variables (Phi1 Phi2 : node -> Model -> Prop).
Hypothesis sub1 : forall n mo r mo' e, ~ nf_node n -> step1 n mo r mo' e -> nstep n mo r mo' e.
Hypothesis same1 : forall n mo r e, ~ nf_node n -> nstep n mo r mo e -> step1 n mo r mo e.
Hypothesis io1 : forall n mo r mo' e, io_node n -> nstep n mo r mo' e -> step1 n mo r mo' e.
Hypothesis sub2 : forall n mo r mo' e, ~ nf_node n -> step2 n mo r mo' e -> nstep n mo r mo' e.
Hypothesis same2 : forall n mo r e, ~ nf_node n -> nstep n mo r mo e -> step2 n mo r mo e.
Hypothesis io2 : forall n mo r mo' e, io_node n -> nstep n mo r mo' e -> step2 n mo r mo' e.
Variables (get1 : S1 -> stdout_st) (set1 : stdout_st -> S1 -> S1).
Variables (get2 : S2 -> stdout_st) (set2 : stdout_st -> S2 -> S2).
Variables (malloc1 : Z -> Monad.M S1 (option P1)) (malloc2 : Z -> Monad.M S2 (option P2)).
Variables (free1 : P1 -> Monad.M S1 unit) (free2 : P2 -> Monad.M S2 unit).
Variable RX : list (P1 * P2 * Z) -> rel S1 S2.
Hypothesis HXget : forall X s1 mo1 s2 mo2, RX X s1 mo1 s2 mo2 -> get1 s1 = get2 s2.
Hypothesis HXset : forall X s1 mo1 s2 mo2 v, RX X s1 mo1 s2 mo2 -> RX X (set1 v s1) mo1 (set2 v s2) mo2.
Hypothesis HXperm : forall X Y s1 mo1 s2 mo2, Permutation X Y -> RX X s1 mo1 s2 mo2 -> RX Y s1 mo1 s2 mo2.
Hypothesis HM : forall X n, 0 <= n <= REQMAXD -> rsim step1 step2 nexit nexit Phi1 Phi2 (RX X) (malloc1 n) (malloc2 n) (QM RX X n).
Hypothesis HF : forall X p q n, rsim step1 step2 nexit nexit Phi1 Phi2 (RX ((p, q, n) :: X)) (free1 p) (free2 q) (fun _ _ => RX X).
 
Context {CAP : Z -> list (P1 * P2 * Z) -> list (N * (P1 * P2 * Z)) -> list (P1 * P2 * Z) -> Prop}.

#[local] Abbreviation RSD := (RSimD.RSD (CAP:=CAP) step1 step2 Phi1 Phi2 RX).

 
Lemma stageD_R cap kind : RSD (stageD (St:=S1) (ptr:=P1) cap kind) (stageD (St:=S2) (ptr:=P2) cap kind).
Proof. unfold stageD. grsolve_with gratom_prim. Qed.

 
Theorem checksum_R : RSD (opD_checksum (ptr:=P1) get1 set1) (opD_checksum (ptr:=P2) get2 set2).
Proof.
  unfold opD_checksum.
  grsolve_with ltac:(idtac; lazymatch goal with
                     | |- RSDat _ _ _ _ _ _ _ (stageD _ _) (stageD _ _) _ => apply stageD_R
                     | |- _ => gratom_prim end).
Qed.
End R.

 
Theorem checksum_RP : RSDP (opD_checksum (ptr:=bptr) ps_so set_so_ps) (opD_checksum (ptr:=bptr) ps_so set_so_ps).
Proof.
  exact (checksum_R nstep nstep PhiP PhiP sub1 same1 io1 sub1 same1 io1 ps_so set_so_ps ps_so set_so_ps RXP RXP_get RXP_set).
Qed.



#[local] Abbreviation log_reqsN := ZArmsFacts12.log_reqsN.
 
Definition log_reqsNS (K : Z) {A} (garb : Z -> Z -> Z) (m : ZHooksS.gzhooks ZHooksS.zgS -> SM ZHooksS.zgS A) : Prop :=
  forall t sc cf sy er a g', m (ZHooksS.hooksS garb) (ZHooksS.mkGS t sc cf sy er []) = Prog.MRet (a, g') ->
    Forall req_okT (ZHooksS.gs_log g') /\ Z.of_nat (nZA (ZHooksS.gs_log g')) <= K.

 


 
Section LiftR.
Context {S1 S2 P1 P2 : Type}.
Variables (step1 step2 : node -> Model -> resp -> Model -> list event -> Prop).
Variables (Phi1 Phi2 : node -> Model -> Prop).
Variables (malloc1 : Z -> Monad.M S1 (option P1)) (malloc2 : Z -> Monad.M S2 (option P2)).
Variables (free1 : P1 -> Monad.M S1 unit) (free2 : P2 -> Monad.M S2 unit).
Variable RX : list (P1 * P2 * Z) -> rel S1 S2.
Hypothesis HXperm : forall X Y s1 mo1 s2 mo2, Permutation X Y -> RX X s1 mo1 s2 mo2 -> RX Y s1 mo1 s2 mo2.


Context {RXcap : list (P1 * P2 * Z) -> Z -> Prop}.
Context {CAP : Z -> list (P1 * P2 * Z) -> list (N * (P1 * P2 * Z)) -> list (P1 * P2 * Z) -> Prop}.
Context {LROOM : nat -> Z -> Prop}.
Hypothesis HM : forall X n, 0 <= n <= REQMAXD -> RXcap X n -> rsim step1 step2 nexit nexit Phi1 Phi2 (RX X) (malloc1 n) (malloc2 n) (QM RX X n).
Variable CL : CapLaws RXcap CAP LROOM.
Hypothesis HF : forall X p q n, rsim step1 step2 nexit nexit Phi1 Phi2 (RX ((p, q, n) :: X)) (free1 p) (free2 q) (fun _ _ => RX X).
#[local] Abbreviation T := zt.
#[local] Abbreviation H := zobj.
#[local] Abbreviation W := (dstate (P1 * P2) zt zobj).
#[local] Abbreviation RSD := (RSimD.RSD (CAP:=CAP) step1 step2 Phi1 Phi2 RX).
#[local] Abbreviation RSDat := (RSimD.RSDat (CAP:=CAP) step1 step2 Phi1 Phi2 RX).
#[local] Abbreviation RW := (RSimD.RW (CAP:=CAP) RX).
#[local] Abbreviation rsim := (RSim.rsim step1 step2 nexit nexit Phi1 Phi2).
Implicit Types (w : W) (E : list (P1 * P2 * Z)).

 
Definition req_ok (e : zev) : Prop := match e with ZA _ r => 0 <= r <= REQMAXD | _ => True end.

 
Lemma blk_lookup_map {A B} (f : A -> B) b (l : list (N * (A * Z))) :
  blk_lookup b (map (fun tb => (fst tb, (f (fst (snd tb)), snd (snd tb)))) l)
  = match blk_lookup b l with Some pq => Some (f (fst pq), snd pq) | None => None end.
Proof. induction l as [|[b' [a n]] l IH]; cbn; [reflexivity|]. destruct (b' =? b)%N; [reflexivity| exact IH]. Qed.
Lemma blk_remove_map {A B} (f : A -> B) b (l : list (N * (A * Z))) :
  blk_remove b (map (fun tb => (fst tb, (f (fst (snd tb)), snd (snd tb)))) l)
  = map (fun tb => (fst tb, (f (fst (snd tb)), snd (snd tb)))) (blk_remove b l).
Proof. induction l as [|[b' [a n]] l IH]; cbn; [reflexivity|]. destruct (b' =? b)%N; cbn; [reflexivity| rewrite IH; reflexivity]. Qed.
Lemma blk_lookup_perm b (l : list (N * (P1 * P2 * Z))) pq :
  blk_lookup b l = Some pq -> Permutation (map snd l) (pq :: map snd (blk_remove b l)).
Proof.
  induction l as [|[b' pq'] l IH]; cbn; intros Hl; [discriminate|].
  destruct (b' =? b)%N; [injection Hl as ->; apply Permutation_refl|]. cbn. etransitivity; [apply perm_skip; apply IH; exact Hl| apply perm_swap].
Qed.

Lemma sd_blocks_dmap' {A B} (f : A -> B) (d : dstate A T H) l :
  sd_blocks (dmap f d) (map (fun tb => (fst tb, (f (fst (snd tb)), snd (snd tb)))) l) = dmap f (sd_blocks d l).
Proof. reflexivity. Qed.

Definition wpushb (b : N) (p : P1) (q : P2) (n : Z) w : W := sd_blocks w ((b, (p, q, n)) :: d_blocks w).
Definition wremb (b : N) w : W := sd_blocks w (blk_remove b (d_blocks w)).

 
Lemma LIBREQ_le_D : LIBREQ_MAX <= REQMAXD.  Proof. unfold LIBREQ_MAX, REQMAXD. lia. Qed.
Lemma LIBREQ_D_eq : LIBREQ_D = LIBREQ_MAX.  Proof. reflexivity. Qed.
Lemma blk_remove_length {A} b (l : list (N * (A * Z))) : (length (blk_remove b l) <= length l)%nat.
Proof. induction l as [|[b' pq] l IH]; cbn; [lia|]. destruct (b' =? b)%N; cbn; lia. Qed.
Lemma blk_remove_incl {A} b (l : list (N * (A * Z))) : incl (map snd (blk_remove b l)) (map snd l).
Proof.
  induction l as [|[b' pq] l IH]; cbn; [apply incl_refl|].
  destruct (b' =? b)%N; cbn; [apply incl_tl, incl_refl| apply incl_cons; [left; reflexivity| apply incl_tl, IH]].
Qed.
 
Lemma CAP_lrem live A B E b : CAP live A B E -> CAP live A (blk_remove b B) E.
Proof. intros HC. exact (CL.(cl_CAP_sub) _ _ _ _ _ (blk_remove_incl b B) (blk_remove_length b B) HC). Qed.

 
Lemma free_pair_R b p q n E w : blk_lookup b (d_blocks w) = Some (p, q, n) ->
  rsim (RW E w) (free1 p) (free2 q) (fun _ _ => RW E (wremb b w)).
Proof.
  intros HL.
  eapply rsim_pre; [| intros s1 mo1 s2 mo2 [HX HC]; exact (conj HC HX)].
  apply rsim_pure. intros HC.
  eapply rsim_post.
  - eapply rsim_pre; [apply (HF (d_arena w ++ map snd (blk_remove b (d_blocks w)) ++ E) p q n)|].
    intros s1 mo1 s2 mo2 HR. eapply HXperm; [| exact HR]. unfold wblocks. rewrite <- !app_assoc.
    etransitivity; [apply Permutation_app_head; apply Permutation_app; [apply (blk_lookup_perm b _ _ HL)| apply Permutation_refl]|].
    cbn. apply Permutation_sym. apply Permutation_middle.
  - intros [] [] s1 mo1 s2 mo2 HR. cbv beta. unfold RSimD.RW, wblocks, wremb. cbn [d_live d_arena d_blocks sd_blocks].
    split; [rewrite <- app_assoc; exact HR| exact (CAP_lrem _ _ _ _ b HC)].
Qed.



Lemma replayD_Rb : forall (l : list zev), Forall req_okT l -> forall E w c, 0 <= c ->
  LROOM (length (d_blocks w)) (Z.of_nat (nZA l) + c) ->
  RSDat E w (replayD malloc1 free1 (T:=T) (H:=H) l) (replayD malloc2 free2 l)
        (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) c).
Proof.
  induction l as [|e l IH]; intros Hok E w c Hc HR0; cbn [replayD].
  - apply RSDat_retg. cbv beta. split; [reflexivity|]. cbn [nZA] in HR0. eapply CL.(cl_LROOM_mono); [| exact HR0]. lia.
  - apply Forall_cons_iff in Hok as [He Hl]. destruct e as [b req| tick| b]; cbn [nZA req_okT] in HR0, He.
    +  
      assert (HR1 : LROOM (length (d_blocks w)) 1) by (eapply CL.(cl_LROOM_mono); [| exact HR0]; lia).
      unfold RSimD.RSDat. unfold bindD at 1. unfold bindD at 2. unfold liftP.
      eapply rsim_bind with (Q1 := fun r1 r2 s1 mo1 s2 mo2 =>
          snd r1 = dmap fst w /\ snd r2 = dmap snd w /\
          match fst r1, fst r2 with
          | Some p, Some q => RW E (wpushb b p q req w) s1 mo1 s2 mo2
          | _, _ => False
          end).
      * eapply rsim_pre; [| intros s1 mo1 s2 mo2 [HX HC]; exact (conj HC HX)].
        apply rsim_pure. intros HC.
        eapply rsim_bind.
        { apply (HM (wblocks w ++ E) req); [pose proof LIBREQ_le_D; lia|].
          unfold wblocks. rewrite <- app_assoc. exact (CL.(cl_DH_lib) _ _ _ _ _ HC HR1 He). }
        intros r1 r2. apply rsim_ret. intros s1 mo1 s2 mo2 HQ. cbn [Datatypes.fst Datatypes.snd]. split; [reflexivity|]. split; [reflexivity|].
        destruct r1 as [p|], r2 as [q|]; cbn [QM] in HQ; [| destruct HQ| destruct HQ| destruct HQ].
        cbv beta iota. unfold RSimD.RW. split.
        -- unfold wblocks, wpushb. cbn [d_arena d_blocks sd_blocks map Datatypes.snd].
           eapply HXperm; [| exact HQ]. rewrite <- !app_assoc. cbn. apply Permutation_middle.
        -- unfold wpushb. cbn [d_live d_arena d_blocks sd_blocks]. exact (CL.(cl_CAP_lpush) _ _ _ _ b (p, q) req HC HR1 He).
      * intros [r1 d1] [r2 d2]. cbn [Datatypes.fst Datatypes.snd]. apply rsim_pure. intros ->. apply rsim_pure. intros ->.
        destruct r1 as [p|], r2 as [q|]; [| apply rsim_false| apply rsim_false| apply rsim_false].
        assert (HRp : LROOM (length (d_blocks (wpushb b p q req w))) (Z.of_nat (nZA l) + c)).
        { unfold wpushb. cbn [d_blocks sd_blocks length]. apply CL.(cl_LROOM_push); [lia|]. eapply CL.(cl_LROOM_mono); [| exact HR0]. lia. }
        apply (rsim_extm _ _ _ _ _ _ (replayD malloc1 free1 l (dmap fst (wpushb b p q req w))) _ (replayD malloc2 free2 l (dmap snd (wpushb b p q req w))));
          [intros s; reflexivity| intros s; reflexivity|].
        eapply rsim_pre; [apply (IH Hl E (wpushb b p q req w) c Hc HRp)| intros s1 mo1 s2 mo2 HR; exact HR].
    +  
      exact (IH Hl E w c Hc HR0).
    +  
      apply RSDat_getD_bind. rewrite !d_blocks_dmap, !blk_lookup_map.
      destruct (blk_lookup b (d_blocks w)) as [[[p q] n]|] eqn:HL; cbn [Datatypes.fst Datatypes.snd]; [| exact (IH Hl E w c Hc HR0)].
      unfold RSimD.RSDat. unfold bindD at 1. unfold bindD at 2. unfold liftP.
      eapply rsim_bind with (Q1 := fun r1 r2 s1 mo1 s2 mo2 =>
          snd r1 = dmap fst w /\ snd r2 = dmap snd w /\ RW E (wremb b w) s1 mo1 s2 mo2).
      * eapply rsim_bind; [exact (free_pair_R b p q n E w HL)|].
        intros [] []. apply rsim_ret. intros s1 mo1 s2 mo2 HR. cbn [Datatypes.fst Datatypes.snd]. auto.
      * intros [[] d1] [[] d2]. cbn [Datatypes.fst Datatypes.snd]. apply rsim_pure. intros ->. apply rsim_pure. intros ->.
        assert (HRr : LROOM (length (d_blocks (wremb b w))) (Z.of_nat (nZA l) + c))
          by exact (CL.(cl_LROOM_rem) _ _ _ (blk_remove_length b (d_blocks w)) HR0).
        apply (rsim_extm _ _ _ _ _ _ (replayD malloc1 free1 l (dmap fst (wremb b w))) _ (replayD malloc2 free2 l (dmap snd (wremb b w)))).
        -- intros s. unfold bindD, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.modify, modifyD. rewrite Monad.mbind_mret. cbn [Datatypes.fst Datatypes.snd].
           unfold wremb. rewrite d_blocks_dmap, blk_remove_map, sd_blocks_dmap'. reflexivity.
        -- intros s. unfold bindD, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.modify, modifyD. rewrite Monad.mbind_mret. cbn [Datatypes.fst Datatypes.snd].
           unfold wremb. rewrite d_blocks_dmap, blk_remove_map, sd_blocks_dmap'. reflexivity.
        -- eapply rsim_pre; [apply (IH Hl E (wremb b w) c Hc HRr)| intros s1 mo1 s2 mo2 HR; exact HR].
Qed.



Theorem zliftD_Rb {A} (K : Z) (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A) :
  log_reqsN K req garb m ->
  forall E w c, 0 <= c -> LROOM (length (d_blocks w)) (K + c) ->
  RSDat E w (zliftD malloc1 free1 (T:=T) (H:=H) req garb m) (zliftD malloc2 free2 req garb m)
        (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) c).
Proof.
  intros Hreq E w c Hc HR0. unfold zliftD. apply RSDat_getD_bind. autorewrite with rdmap.
  destruct (m (hooksD req garb) (mkG (d_alloc_n w) (d_sched32 w) (d_cfg w) [])) as [[a g]| | |] eqn:Hm; try apply RSDat_unr.
  destruct (Hreq _ _ _ _ _ Hm) as [Hok Hk].
  eapply RSDat_bind.
  { apply (replayD_Rb (rev (zg_log g)) ltac:(apply Forall_rev; exact Hok) E w c Hc).
    rewrite nZA_rev. eapply CL.(cl_LROOM_mono); [| exact HR0]. lia. }
  intros w' a1 a2 [_ HR1].
  unfold RSimD.RSDat.
  apply (rsim_extm _ _ _ _ _ _ (mret (a, dmap fst (sd_alloc_n w' (zg_tick g)))) _ (mret (a, dmap snd (sd_alloc_n w' (zg_tick g)))));
    [intros s; reflexivity| intros s; reflexivity|].
  apply rsim_ret. intros s1 mo1 s2 mo2 HR. exists (sd_alloc_n w' (zg_tick g)). cbn [Datatypes.fst Datatypes.snd].
  splits; [reflexivity| exact HR1| reflexivity| reflexivity| exact HR].
Qed.
 
Theorem zliftD_Rk {A} (K : Z) (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A) :
  log_reqsN K req garb m -> forall E w k, 0 <= K <= k -> LROOM (length (d_blocks w)) k ->
  RSDat E w (zliftD malloc1 free1 (T:=T) (H:=H) req garb m) (zliftD malloc2 free2 req garb m)
        (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) (k - K)).
Proof.
  intros Hq E w k Hk HR. apply (zliftD_Rb K req garb m Hq E w (k - K)); [lia|].
  eapply CL.(cl_LROOM_mono); [| exact HR]. lia.
Qed.



Theorem zliftS_Rb {A} (K : Z) (garb : Z -> Z -> Z) (m : ZHooksS.gzhooks ZHooksS.zgS -> SM ZHooksS.zgS A) :
  log_reqsNS K garb m ->
  forall E w c, 0 <= c -> LROOM (length (d_blocks w)) (K + c) ->
  RSDat E w (@ZHooksS.zliftS S1 P1 malloc1 free1 A garb m) (@ZHooksS.zliftS S2 P2 malloc2 free2 A garb m)
        (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) c).
Proof.
  intros Hreq E w c Hc HR0. unfold ZHooksS.zliftS. apply RSDat_getD_bind. unfold ZHooksS.gs0. autorewrite with rdmap.
  destruct (m (ZHooksS.hooksS garb) (ZHooksS.mkGS (d_alloc_n w) (d_sched32 w) (d_cfg w) (zt_sys (d_t w)) (zt_errno (d_t w)) []))
    as [[a g]| | |] eqn:Hm; try apply RSDat_unr.
  destruct (Hreq _ _ _ _ _ _ _ Hm) as [Hok Hk].
  eapply RSDat_bind.
  { apply (replayD_Rb (rev (ZHooksS.gs_log g)) ltac:(apply Forall_rev; exact Hok) E w c Hc).
    rewrite nZA_rev. eapply CL.(cl_LROOM_mono); [| exact HR0]. lia. }
  intros w' a1 a2 [_ HR1].
  unfold RSimD.RSDat.
  set (f := fun d : W => sd_alloc_n (sd_t d (zt_set_errno (zt_set_sys (d_t d) (ZHooksS.gs_sys g)) (ZHooksS.gs_errno g)))
                                    (ZHooksS.gs_tick g)).
  apply (rsim_extm _ _ _ _ _ _ (mret (a, dmap fst (f w'))) _ (mret (a, dmap snd (f w'))));
    [intros s; reflexivity| intros s; reflexivity|].
  apply rsim_ret. intros s1 mo1 s2 mo2 HR. exists (f w'). cbn [Datatypes.fst Datatypes.snd].
  splits; [reflexivity| exact HR1| reflexivity| reflexivity| exact HR].
Qed.

 
Theorem zliftD_RkR {A} (K : Z) (R : A -> Prop) (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A) :
  log_reqsN K req garb m -> (forall t sc cf a g', m (hooksD req garb) (mkG t sc cf []) = Prog.MRet (a, g') -> R a) ->
  forall E w k, 0 <= K <= k -> LROOM (length (d_blocks w)) k ->
  RSDat E w (zliftD malloc1 free1 (T:=T) (H:=H) req garb m) (zliftD malloc2 free2 req garb m)
        (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) (k - K) /\ R a1).
Proof.
  intros Hreq HRr E w k Hk HR0. unfold zliftD. apply RSDat_getD_bind. autorewrite with rdmap.
  destruct (m (hooksD req garb) (mkG (d_alloc_n w) (d_sched32 w) (d_cfg w) [])) as [[a g]| | |] eqn:Hm; try apply RSDat_unr.
  destruct (Hreq _ _ _ _ _ Hm) as [Hok Hn]. pose proof (HRr _ _ _ _ _ Hm) as HRa.
  eapply RSDat_bind.
  { apply (replayD_Rb (rev (zg_log g)) ltac:(apply Forall_rev; exact Hok) E w (k - K) ltac:(lia)).
    rewrite nZA_rev. eapply CL.(cl_LROOM_mono); [| exact HR0]. lia. }
  intros w' a1 a2 [_ HR1].
  unfold RSimD.RSDat.
  apply (rsim_extm _ _ _ _ _ _ (mret (a, dmap fst (sd_alloc_n w' (zg_tick g)))) _ (mret (a, dmap snd (sd_alloc_n w' (zg_tick g)))));
    [intros s; reflexivity| intros s; reflexivity|].
  apply rsim_ret. intros s1 mo1 s2 mo2 HR. exists (sd_alloc_n w' (zg_tick g)). cbn [Datatypes.fst Datatypes.snd].
  splits; [reflexivity| exact HR1| exact HRa| reflexivity| reflexivity| exact HR].
Qed.

 
Lemma replayD_RF : forall (l : list zev), nZA l = O ->
  RSD (replayD malloc1 free1 (T:=T) (H:=H) l) (replayD malloc2 free2 l).
Proof.
  induction l as [|e l IH]; intros H0 E w; cbn [replayD].
  - apply RSDat_ret.
  - destruct e as [b req| tick| b]; cbn [nZA] in H0; [discriminate| exact (IH H0 E w)|].
    apply RSDat_getD_bind. rewrite !d_blocks_dmap, !blk_lookup_map.
    destruct (blk_lookup b (d_blocks w)) as [[[p q] n]|] eqn:HL; cbn [Datatypes.fst Datatypes.snd]; [| exact (IH H0 E w)].
    unfold RSimD.RSDat. unfold bindD at 1. unfold bindD at 2. unfold liftP.
    eapply rsim_bind with (Q1 := fun r1 r2 s1 mo1 s2 mo2 =>
        snd r1 = dmap fst w /\ snd r2 = dmap snd w /\ RW E (wremb b w) s1 mo1 s2 mo2).
    + eapply rsim_bind; [exact (free_pair_R b p q n E w HL)|].
      intros [] []. apply rsim_ret. intros s1 mo1 s2 mo2 HR. cbn [Datatypes.fst Datatypes.snd]. auto.
    + intros [[] d1] [[] d2]. cbn [Datatypes.fst Datatypes.snd]. apply rsim_pure. intros ->. apply rsim_pure. intros ->.
      apply (rsim_extm _ _ _ _ _ _ (replayD malloc1 free1 l (dmap fst (wremb b w))) _ (replayD malloc2 free2 l (dmap snd (wremb b w)))).
      * intros s. unfold bindD, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.modify, modifyD. rewrite Monad.mbind_mret. cbn [Datatypes.fst Datatypes.snd].
        unfold wremb. rewrite d_blocks_dmap, blk_remove_map, sd_blocks_dmap'. reflexivity.
      * intros s. unfold bindD, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.modify, modifyD. rewrite Monad.mbind_mret. cbn [Datatypes.fst Datatypes.snd].
        unfold wremb. rewrite d_blocks_dmap, blk_remove_map, sd_blocks_dmap'. reflexivity.
      * eapply rsim_pre; [apply (IH H0 E (wremb b w))| intros s1 mo1 s2 mo2 HR; exact HR].
Qed.

 
Theorem zliftD_RF {A} (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A) :
  (forall t sc cf a g', m (hooksD req garb) (mkG t sc cf []) = Prog.MRet (a, g') -> nZA (zg_log g') = O) ->
  RSD (zliftD malloc1 free1 (T:=T) (H:=H) req garb m) (zliftD malloc2 free2 req garb m).
Proof.
  intros Hz E w. unfold zliftD. apply RSDat_getD_bind. autorewrite with rdmap.
  destruct (m (hooksD req garb) (mkG (d_alloc_n w) (d_sched32 w) (d_cfg w) [])) as [[a g]| | |] eqn:Hm; try apply RSDat_unr.
  eapply RSDat_bind_eq; [apply replayD_RF; rewrite nZA_rev; exact (Hz _ _ _ _ _ Hm)|]. intros w' [].
  eapply RSDat_bind_eq; [gropen| intros; apply RSDat_ret].
Qed.

 
Lemma frees_req_ok l : frees_only l -> Forall req_ok l.
Proof. intros HF0. eapply Forall_impl; [| exact HF0]. intros [b r| t| b]; cbn; tauto. Qed.
Lemma frees_only_nZA l : frees_only l -> nZA l = O.
Proof.
  intros HF0. induction HF0 as [|e l He _ IH]; [reflexivity|].
  destruct e as [b r| t| b]; cbn in He |- *; [destruct He| destruct He| exact IH].
Qed.

Lemma zkillD_def_R z ds : RSD (zkillD_def malloc1 free1 z ds) (zkillD_def malloc2 free2 z ds).
Proof.
  assert (HQ : forall t sc cf a g', (fun hk => deflateEnd_m hk ds (mkZCall [] 0 z)) (hooksD req_fa G0) (mkG t sc cf []) = Prog.MRet (a, g') -> nZA (zg_log g') = O).
  { intros t sc cf a g' Hm. cbv beta in Hm. destruct (deflateEnd_log req_fa G0 ds (mkZCall [] 0 z) (mkG t sc cf [])) as [r Hr]. rewrite Hr in Hm. injection Hm as <- <-.
    destruct (deflateStateCheck ds); [reflexivity|]. cbn [zg_log zg_tick zg_sched32 zg_cfg]. rewrite app_nil_r. apply frees_only_nZA. apply dend_frees_only. }
  unfold zkillD_def. intros E w. eapply RSDat_bind_eq; [exact (zliftD_RF req_fa G0 _ HQ E w)| intros; apply RSDat_ret].
Qed.
Lemma zkillD_inf_R z st : RSD (zkillD_inf malloc1 free1 z st) (zkillD_inf malloc2 free2 z st).
Proof.
  assert (HQ : forall t sc cf a g', (fun hk => inflateEnd_m hk st (mkZCall [] 0 z)) (hooksD req_fa G0) (mkG t sc cf []) = Prog.MRet (a, g') -> nZA (zg_log g') = O).
  { intros t sc cf a g' Hm. cbv beta in Hm. destruct (inflateEnd_log req_fa G0 st (mkZCall [] 0 z) (mkG t sc cf [])) as [r Hr]. rewrite Hr in Hm. injection Hm as <- <-.
    destruct (inflateStateCheck st); [reflexivity|]. cbn [zg_log zg_tick zg_sched32 zg_cfg]. rewrite app_nil_r. apply frees_only_nZA. apply iend_frees_only. }
  unfold zkillD_inf. intros E w. eapply RSDat_bind_eq; [exact (zliftD_RF req_fa G0 _ HQ E w)| intros; apply RSDat_ret].
Qed.


Hypothesis HKgz : forall g, RSD (zkillD_gz malloc1 free1 g) (zkillD_gz malloc2 free2 g).


Lemma killD_RG kind p n :
  RSD (z_killS (zkillD_def malloc1 free1) (zkillD_inf malloc1 free1) (zkillD_gz malloc1 free1) kind p n)
      (z_killS (zkillD_def malloc2 free2) (zkillD_inf malloc2 free2) (zkillD_gz malloc2 free2) kind p n).
Proof. unfold z_killS. destruct p as [o|]; [destruct o|]; first [apply zkillD_def_R| apply zkillD_inf_R| apply HKgz| apply RSD_ret']. Qed.
End LiftR.



Theorem zliftD_RP {A} (K : Z) (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A) :
  log_reqsN K req garb m ->
  RSDP (zliftD (T:=zt) (H:=zobj) raw_malloc raw_free req garb m) (zliftD raw_malloc raw_free req garb m).
Proof.
  intros Hq E w. eapply RSDat_post.
  - exact (zliftD_Rb nstep nstep PhiP PhiP raw_malloc raw_malloc raw_free raw_free RXP RXP_perm malloc_pairC CL_P free_pair
             K req garb m Hq E w 0 (Z.le_refl 0) I).
  - intros w' a1 a2 [Ha _]. exact Ha.
Qed.

 
Theorem zkillD_def_RP z ds : RSDP (zkillD_defP z ds) (zkillD_defP z ds).
Proof. exact (zkillD_def_R nstep nstep PhiP PhiP raw_malloc raw_malloc raw_free raw_free RXP RXP_perm CL_P free_pair z ds). Qed.
Theorem zkillD_inf_RP z st : RSDP (zkillD_infP z st) (zkillD_infP z st).
Proof. exact (zkillD_inf_R nstep nstep PhiP PhiP raw_malloc raw_malloc raw_free raw_free RXP RXP_perm CL_P free_pair z st). Qed.
