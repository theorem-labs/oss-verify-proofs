(** * MgLB.LBBaseW — minigzip's file actions at the live budget (       , 2026-11-03; H_NOMEM P2; gzio's GzLB/LBBase
      for the W wrappers of GzInst/GzStW, which minigzip's record [gr_opsMg] uses)

    GzStW's [g_sys_writeW] / [g_sys_readW] / [g_sys_lseekW] / [g_sys_openW] / [g_unlinkatW] keep [QIp X] for every
    [X], as LBBase's do for GzSt's: each node is a file node ([fnodeb]: no errno the live budget counts, the vm maps
    kept, [sys_frame_LS]) and each state update changes only the ghost ([gs_p] kept).  No Axiom, no Admitted. NEW. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState ITree Nodes Decode RelSpecF Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad MSafe Malloc Driver Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgLB Require Import LB_Logic LB_Raw LB_PDriver.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzProg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgLB Require Import LBLogicS LBDrv LBPrim LBInst LBBase.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Lemma write_ghost_gs_p : forall fd bs s, gs_p (write_ghost fd bs s) = gs_p s.
Proof.
  intros fd bs s. unfold write_ghost. cbv zeta.
  destruct (fd_lookup _ _) as [[]|]; try reflexivity; destruct (fs_lookup _ _); reflexivity.
Qed.

Lemma write_resW_gs_p : forall s fd bs r s', write_resW s fd bs = Some (r, s') -> gs_p s' = gs_p s.
Proof.
  intros s fd bs r s' H. unfold write_resW in H.
  (*          e6 (#2049): an fd holds an inode (no file lookup); the write-only position refusal is None (p8e1) *)
  destruct (gfd s fd) as [[]|]; try discriminate H;
    repeat match type of H with context [if ?b then _ else _] => destruct b end;
    try discriminate H;
    injection H as <- <-; first [reflexivity | apply write_ghost_gs_p].
Qed.

Lemma read_resW_gs_p : forall s fd n r bs s', read_resW s fd n = Some (r, bs, s') -> gs_p s' = gs_p s.
Proof.
  intros s fd n r bs s' H. unfold read_resW in H. cbv zeta in H.
  destruct (fd_lookup (gs_fds s) _) as [[]|]; try discriminate H;
    try (injection H as <- <- <-; reflexivity);
    repeat match type of H with context [if ?b then _ else _] => destruct b end;
    try (injection H as <- <- <-; reflexivity);
    try discriminate H; injection H as <- <- <-; reflexivity.
Qed.

Section WithCeiling.
Context {CE__ : Ceiling}.

(** 1.4: a write lps refuses from the fd entry ([NWriteR]) moves no model: [sys_frame_LS] for that node. *)
Lemma sys_wref_LS : forall {A} X fd n (dec : resp -> option A) (R : GSt -> Prop),
  mspecLS LBUDGET (fun s mo => R s /\ QIp X s mo) (msys (NWriteR fd n) dec) (fun _ s mo => R s /\ QIp X s mo).
Proof.
  intros A X fd n dec R. apply mspecLS_sys.
  - intros s mo _ _. exact I.
  - intros s mo [HR H] Hs rsp mo' evs Hst.
    assert (Hvm : m_vmmaps mo' = m_vmmaps mo).
    { pose proof Hst as Hst'. cbn [nstep] in Hst'. destruct Hst' as (_ & E & _). rewrite E. reflexivity. }
    destruct (I_after_node LBUDGET (QIp X) (QIp_minv X) (QIp_fds X) (QIp_live X) s mo (NWriteR fd n) rsp mo' evs
                H Hst Hs Hvm) as [H' L].
    split; [exact L|]. intros a _. split; [exact HR| exact H'].
Qed.

Lemma g_sys_writeW_LS : forall X fd bs, mspecLS LBUDGET (QIp X) (g_sys_writeW fd bs) (fun _ => QIp X).
Proof.
  intros X fd bs. unfold g_sys_writeW. apply get_frame_LS. intros s0.
  destruct (fd_rangeb fd && (1 <=? zlen bs)); [| apply mspecLS_munr].
  destruct (wref_ghostW s0 fd (zlen bs)) as [e|].
  { (* 1.4: the refused write *) eapply mspecLS_post; [apply sys_wref_LS|]. intros a s mo [_ H]. exact H. }
  destruct (write_resW s0 fd (bytes_of bs)) as [[r s']|] eqn:EW; [| apply mspecLS_munr].
  eapply mspecLS_bind with (Q1 := fun _ s mo => s = s0 /\ QIp X s mo).
  { apply sys_frame_LS. reflexivity. }
  intros v. eapply mspecLS_seq with (R := QIp X).
  - apply mspecLS_put. intros s mo [-> H]. eapply QIp_gs_p; [| exact H]. exact (write_resW_gs_p _ _ _ _ _ EW).
  - intros _. apply mspecLS_ret. auto.
Qed.

Lemma g_sys_readW_LS : forall X fd n, mspecLS LBUDGET (QIp X) (g_sys_readW fd n) (fun _ => QIp X).
Proof.
  intros X fd n. unfold g_sys_readW. apply get_frame_LS. intros s0.
  destruct (fd_rangeb fd && (0 <? n) && (n <=? 0x7ffff000)); [| apply mspecLS_munr].
  destruct (read_resW s0 fd n) as [[[r bs] s']|] eqn:ER; [| apply mspecLS_munr].
  eapply mspecLS_bind with (Q1 := fun _ s mo => s = s0 /\ QIp X s mo).
  { unfold pick_z. eapply mspecLS_bind; [apply mspecLS_pick|]. intros bs0. apply mspecLS_ret.
    intros s mo [[-> H] _]. split; [reflexivity| exact H]. }
  intros B. eapply mspecLS_bind with (Q1 := fun _ s mo => s = s0 /\ QIp X s mo).
  { apply sys_frame_LS. reflexivity. }
  intros u. eapply mspecLS_seq with (R := QIp X).
  - apply mspecLS_put. intros s mo [-> H]. eapply QIp_gs_p; [| exact H]. exact (read_resW_gs_p _ _ _ _ _ _ ER).
  - intros _. apply mspecLS_ret. auto.
Qed.

Lemma g_sys_lseekW_LS : forall X fd off whence, mspecLS LBUDGET (QIp X) (g_sys_lseekW fd off whence) (fun _ => QIp X).
Proof.
  intros X fd off whence. unfold g_sys_lseekW. apply get_frame_LS. intros s0.
  destruct (negb (fd_rangeb fd)); [apply mspecLS_munr|].
  destruct (seek_ghost s0 fd off whence) as [r e'|e|]; [| | apply mspecLS_munr].
  - eapply mspecLS_bind with (Q1 := fun _ s mo => s = s0 /\ QIp X s mo).
    { apply sys_frame_LS. reflexivity. }
    intros v. eapply mspecLS_seq with (R := QIp X).
    + apply mspecLS_put. intros s mo [-> H]. eapply QIp_gs_p; [| exact H]. reflexivity.
    + intros _. apply mspecLS_ret. auto.
  - eapply mspecLS_post; [apply sys_frame_LS; reflexivity|]. intros a s mo [_ H]. exact H.
Qed.

Lemma g_sys_openW_LS : forall X path fl mode, mspecLS LBUDGET (QIp X) (g_sys_openW path fl mode) (fun _ => QIp X).
Proof.
  intros X path fl mode. unfold g_sys_openW. apply get_frame_LS. intros s0. cbv zeta.
  destruct (open_guardW s0 _ _); [apply mspecLS_munr|]. apply drop_eq_LS.
  eapply mspecLS_bind with (Q1 := fun _ s mo => True /\ QIp X s mo).
  { eapply mspecLS_pre; [apply (sys_frame_LS X _ _ (fun _ => True)); apply open_node_f|].
    intros s mo H. split; [exact I| exact H]. }
  intros v. destruct (0 <=? v).
  - eapply mspecLS_seq with (R := QIp X).
    + apply mspecLS_upd'. intros s mo [_ H]. eapply QIp_gs_p; [| exact H]. reflexivity.
    + intros _. apply mspecLS_ret. auto.
  - apply mspecLS_ret. intros s mo [_ H]. exact H.
Qed.

Lemma g_unlinkatW_LS : forall X path flags, mspecLS LBUDGET (QIp X) (g_unlinkatW path flags) (fun _ => QIp X).
Proof.
  intros X path flags. unfold g_unlinkatW. apply get_frame_LS. intros s0. cbv zeta.
  destruct (unlink_guardW s0 _ _); [apply mspecLS_munr|]. apply drop_eq_LS.
  eapply mspecLS_bind with (Q1 := fun _ s mo => True /\ QIp X s mo).
  { eapply mspecLS_pre; [apply (sys_frame_LS X _ _ (fun _ => True)); reflexivity|].
    intros s mo H. split; [exact I| exact H]. }
  intros v. destruct (v =? 0).
  - eapply mspecLS_seq with (R := QIp X).
    + apply mspecLS_upd'. intros s mo [_ H]. eapply QIp_gs_p; [| exact H]. reflexivity.
    + intros _. apply mspecLS_ret. auto.
  - apply mspecLS_ret. intros s mo [_ H]. exact H.
Qed.

End WithCeiling.
