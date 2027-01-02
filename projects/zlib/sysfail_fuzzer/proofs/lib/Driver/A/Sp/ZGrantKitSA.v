(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad VmCells VmRepA DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpecSA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation MDS := (MD PStateA aptrA DslZlibS.zt DslZlibS.zobj).

 
 
 


Definition zgrantSA (d : DS) (p : aptrA) (t : Z) : DS :=
  sd_arena_calls (sd_live (sd_arena d ((p, t) :: d_arena d)) (d_live d + t)) (N.succ (d_arena_calls d)).

Section ModelKit.
  Context {rc : runConstT}.

  Lemma implMDA_getDSA : forall {A} RNG (f : DS -> MDS A) (d : DS) s Q ms,
    implMDA RNG (f d d) s Q ms -> implMDA RNG (bindD getD f d) s Q ms.
  Proof.
    intros A RNG f d s Q ms H. unfold bindD, getD.
    eapply (implMDA_bind RNG _ _ s (fun a s' RNG' ms' => a = (d, d) /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
    - apply implMDA_ret. apply evtF_done. auto.
    - intros a s' RNG' ms' (-> & -> & -> & ->). cbn [fst snd]. exact H.
  Qed.

  Lemma implMDA_retDSA : forall {A} RNG (a : A) (d : DS) s Q ms,
    evtF psegsAS RNG (Q (a, d) s RNG) ms -> implMDA RNG (DslPrimD.ret a d) s Q ms.
  Proof. intros A RNG a d s Q ms H. unfold DslPrimD.ret, retD. apply implMDA_ret. exact H. Qed.

  Lemma implMDA_modify_retSA : forall {B} RNG (f : DS -> DS) (b : B) (d : DS) s Q ms,
    evtF psegsAS RNG (Q (b, f d) s RNG) ms ->
    implMDA RNG (bindD (DslPrimD.modify f) (fun _ => DslPrimD.ret b) d) s Q ms.
  Proof.
    intros B RNG f b d s Q ms H. unfold bindD, DslPrimD.modify, modifyD, DslPrimD.ret, retD.
    eapply (implMDA_bind RNG _ _ s (fun p s' RNG' ms' => p = (tt, f d) /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
    - apply implMDA_ret. apply evtF_done. auto.
    - intros a s' RNG' ms' (-> & -> & -> & ->). cbn [fst snd]. apply implMDA_ret. exact H.
  Qed.

  Lemma implMDA_liftP_bindSA : forall {A B} RNG (ma : Monad.M PStateA A) (f : A -> MDS B)
      (d : DS) s (Q1 : A -> PStateA -> footprint -> machine_state -> Prop) Q ms,
    implMDA RNG ma s Q1 ms ->
    (forall a s' RNG' ms', Q1 a s' RNG' ms' -> implMDA RNG' (f a d) s' Q ms') ->
    implMDA RNG (bindD (liftP ma) f d) s Q ms.
  Proof.
    intros A B RNG ma f d s Q1 Q ms H K. unfold bindD, liftP.
    eapply (implMDA_bind RNG _ _ s (fun p s' RNG' ms' => snd p = d /\ Q1 (fst p) s' RNG' ms')).
    - eapply implMDA_bind; [exact H|]. intros a s' RNG' ms' HQ. apply implMDA_ret. apply evtF_done.
      split; [reflexivity| exact HQ].
    - intros [a d'] s' RNG' ms' [E HQ]. cbn [fst snd] in E, HQ |- *. subst d'. apply K. exact HQ.
  Qed.
End ModelKit.

 
 
 
Ltac dvcbnSA :=
  cbn [d_prog d_pc d_op_off d_fe d_cfg d_repeats d_terse d_step_max d_budget d_steps d_n_ok d_n_liberr d_n_skip d_saw_liberr d_last_rc
       d_n_chk d_n_fail d_failed d_alloc_base d_out_bytes d_out_written d_digest d_out d_rng d_arena d_live d_arena_calls d_h d_blocks d_bits
       d_nbits d_sched32 d_alloc_n d_t
       sd_prog sd_pc sd_op_off sd_fe sd_cfg sd_repeats sd_terse sd_step_max sd_budget sd_steps sd_n_ok sd_n_liberr sd_n_skip sd_saw_liberr
       sd_last_rc sd_n_chk sd_n_fail sd_failed sd_alloc_base sd_out_bytes sd_out_written sd_digest sd_out sd_rng sd_arena sd_live sd_arena_calls
       sd_h sd_blocks sd_bits sd_nbits sd_sched32 sd_alloc_n sd_t].
Ltac dvcbnSA_in H :=
  cbn [d_prog d_pc d_op_off d_fe d_cfg d_repeats d_terse d_step_max d_budget d_steps d_n_ok d_n_liberr d_n_skip d_saw_liberr d_last_rc
       d_n_chk d_n_fail d_failed d_alloc_base d_out_bytes d_out_written d_digest d_out d_rng d_arena d_live d_arena_calls d_h d_blocks d_bits
       d_nbits d_sched32 d_alloc_n d_t
       sd_prog sd_pc sd_op_off sd_fe sd_cfg sd_repeats sd_terse sd_step_max sd_budget sd_steps sd_n_ok sd_n_liberr sd_n_skip sd_saw_liberr
       sd_last_rc sd_n_chk sd_n_fail sd_failed sd_alloc_base sd_out_bytes sd_out_written sd_digest sd_out sd_rng sd_arena sd_live sd_arena_calls
       sd_h sd_blocks sd_bits sd_nbits sd_sched32 sd_alloc_n sd_t] in H.

 
Definition zgrowSA_c (c : vmc) (A t : Z) : vmc := set_arena c A (mv_live c + t).

Lemma zgrowSA_rel : forall (hp : option DslZlibS.zobj -> Z -> Prop) PAY CFG (d : DS) c p A t,
  vm_rel hp PAY CFG d c -> vm_rel hp PAY CFG (zgrantSA d p t) (zgrowSA_c c A t).
Proof.
  intros hp PAY CFG d c p A t REL. pose proof REL as RR. unfold vm_rel in RR |- *.
  unfold zgrantSA, zgrowSA_c. dvcbnSA_in RR. dvcbnSA. vmcbn_in RR. vmcbn.
  repeat match type of RR with _ /\ _ => destruct RR as [? RR] end. repeat split; try assumption. lia.
Qed.

Lemma zgrowSA_wf : forall (d : DS) p t, vm_wf d -> 0 <= t -> d_live d + t <= 4194304 -> vm_wf (zgrantSA d p t).
Proof. intros d p t WF T0 TL. destruct WF; constructor; unfold zgrantSA; dvcbnSA; try assumption. lia. Qed.

Lemma zgrantSA_fields : forall (d : DS) p t,
  d_arena (zgrantSA d p t) = (p, t) :: d_arena d /\ d_h (zgrantSA d p t) = d_h d /\ d_t (zgrantSA d p t) = d_t d
  /\ d_blocks (zgrantSA d p t) = d_blocks d /\ d_prog (zgrantSA d p t) = d_prog d /\ d_cfg (zgrantSA d p t) = d_cfg d
  /\ d_live (zgrantSA d p t) = d_live d + t.
Proof. intros d p t. unfold zgrantSA. dvcbnSA. repeat split; reflexivity. Qed.

Lemma zgrantSA_dinv : forall (d : DS) p t, ArmSpecSA.dinv d -> 16 <= t <= 16 + 65536 -> d_live d + t <= 4194304 ->
  ArmSpecSA.dinv (zgrantSA d p t).
Proof.
  intros d p t [W L A H0 HB HI] T TL. pose proof (vw_live _ W) as RL.
  constructor; unfold zgrantSA; dvcbnSA; try assumption.
  - apply zgrowSA_wf; [exact W| lia| exact TL].
  - rewrite L. change (arena_total ((p, t) :: d_arena d)) with (snd (p, t) + arena_total (d_arena d)). cbn [snd]. lia.
  - constructor; [cbn; lia| exact A].
Qed.

Lemma set_arena_wfSA : forall v a l, vmc_wf v -> zu64 a -> zu64 l -> vmc_wf (set_arena v a l).
Proof. intros v a l WF ZA ZL. destruct WF; split; cbn; assumption. Qed.
