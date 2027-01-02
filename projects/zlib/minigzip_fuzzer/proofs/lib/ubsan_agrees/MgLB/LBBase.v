(** * GzLB.LBBase — the shared base of the gz layer's live-budget proofs (NOENOMEM_TREE_A step 3, item 3; port-small,
    2026-10-21)

    - The file nodes ([fnodeb]: open, read, close, write, lseek, fcntl, unlinkat, close(-1)) raise no errno the
      live-budget logic counts and leave the vm maps alone, so [QIp X] holds across each ([sys_frame_LS]).
    - GzSt's file actions, stack cells and picks keep [QIp X] for every [X] ([g_sys_write_LS] ..): they change only
      the ghost, never [gs_p]. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState ITree Nodes Decode RelSpecF Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad MSafe Malloc Driver Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgLB Require Import LB_Logic LB_Raw LB_PDriver.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioDecode GzioNodes GzioHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzProg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgLB Require Import LBLogicS LBDrv LBPrim LBInst.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

(** ** The file nodes *)

Definition fnodeb (n : node) : bool :=
  match n with
  | NOpen _ | NRead _ _ _ | NClose _ | NOpenF _ _ | NWriteF _ _ | NLseek _ _ _ | NFcntl _ | NUnlinkat _ _
  | NCloseNeg => true
  | _ => false
  end.

Lemma fnode_noerr : forall n mo, fnodeb n = true -> node_noerr n mo.
Proof. intros [] mo H; cbn in H; try discriminate H; exact I. Qed.

Ltac vm_go H :=
  repeat match type of H with
  | _ /\ _ => let A := fresh "A" in destruct H as [A H]; try (subst; reflexivity)
  | _ \/ _ => destruct H as [H|H]
  | ex _ => let x := fresh "x" in destruct H as [x H]
  | _ = _ => first [discriminate H | injection H as ? ? ?]
  | False => destruct H
  | context [match ?x with _ => _ end] => destruct x
  | _ => progress (cbv zeta in H)
  end; try (subst; reflexivity).

Lemma fnode_vm : forall n mo rsp mo' evs, fnodeb n = true -> nstep n mo rsp mo' evs -> m_vmmaps mo' = m_vmmaps mo.
Proof.
  intros [] mo rsp mo' evs Hn H; cbn in Hn; try discriminate Hn; cbn [nstep] in H.
  (*          e4 (#2049): NOpen is [OpenShort.orel0x], NOpenF [RelSpecF.orel] at its word, NUnlinkat
     [RelSpecF.urel]; every arm leaves the model or changes only its fds, file system, unpinned fds *)
  - (* NOpen *)
    unfold OpenShort.orel0x, OpenShort.oshort, orel, oarm_rel, RelSpec.resolved_rel, create_arm_rel, RelSpec.open_ok_rel,
      wr_ok_rel, txt_rel in H.
    cbv zeta in H. vm_go H.
  - (* NRead *) vm_go H.
  - (* NClose *) vm_go H.
  - (* NOpenF *)
    unfold wcreate_res, orel, oarm_rel, RelSpec.resolved_rel, create_arm_rel, RelSpec.open_ok_rel, wr_ok_rel,
      txt_rel in H.
    cbv zeta in H. vm_go H.
  - (* NWriteF *) unfold write_res in H. cbv zeta in H. vm_go H.
  - (* NLseek *) unfold lseek_res in H. cbv zeta in H. vm_go H.
  - (* NFcntl *) vm_go H.
  - (* NUnlinkat *) unfold unlink_res, urel, unlink_arm_rel in H. cbv zeta in H. vm_go H.
  - (* NCloseNeg *) vm_go H.
Qed.

Section WithCeiling.
Context {CE__ : Ceiling}.

Lemma QIp_minv : forall X s mo, QIp X s mo -> minv mo /\ m_halted mo = None.
Proof. intros X s mo H. exact (QIg_minv _ _ _ H). Qed.

Lemma QIp_fds : forall X s mo mo', QIp X s mo -> m_vmmaps mo' = m_vmmaps mo -> minv mo' -> m_halted mo' = None ->
  m_kernel mo' = m_kernel mo -> QIp X s mo'. (* mgz-w r14: + kernel (APPENDED; c0dd, package 48 rc30's LB chain) *)
Proof. intros X s mo mo' H. exact (QIg_fds _ _ _ _ H). Qed.

Lemma QIp_gs_p : forall X s s' mo, gs_p s' = gs_p s -> QIp X s mo -> QIp X s' mo.
Proof. intros X s s' mo E H. unfold QIp, QIg in *. rewrite E. exact H. Qed.

(** A file node, with a fact [R] of the model state carried across. *)
Lemma sys_frame_LS : forall {A} X n (dec : resp -> option A) (R : GSt -> Prop), fnodeb n = true ->
  mspecLS LBUDGET (fun s mo => R s /\ QIp X s mo) (msys n dec) (fun _ s mo => R s /\ QIp X s mo).
Proof.
  intros A X n dec R Hn. apply mspecLS_sys.
  - intros s mo _ _. exact (fnode_noerr n mo Hn).
  - intros s mo [HR H] Hs rsp mo' evs Hst.
    pose proof (fnode_vm n mo rsp mo' evs Hn Hst) as Hvm.
    destruct (I_after_node LBUDGET (QIp X) (QIp_minv X) (QIp_fds X) (QIp_live X) s mo n rsp mo' evs H Hst Hs Hvm)
      as [H' L].
    split; [exact L|]. intros a _. split; [exact HR| exact H'].
Qed.

Lemma mspecLS_put : forall {St} B (P : assn St) s' (Q : unit -> assn St),
  (forall s mo, P s mo -> Q tt s' mo) -> mspecLS B P (mput s') Q.
Proof. intros St B P s' Q H s mo HP. cbn. exact (H s mo HP). Qed.

(** [mget], with the state it read kept as a fact. *)
Lemma get_frame_LS : forall {A} X (k : GSt -> Monad.M GSt A) (Q : A -> assn GSt),
  (forall s0, mspecLS LBUDGET (fun s mo => s = s0 /\ QIp X s mo) (k s0) Q) ->
  mspecLS LBUDGET (QIp X) (mbind mget k) Q.
Proof.
  intros A X k Q H. eapply mspecLS_bind; [apply mspecLS_get|]. intros s0.
  eapply mspecLS_pre; [apply (H s0)|]. intros s mo [E HP]. split; [symmetry; exact E| exact HP].
Qed.

Lemma drop_eq_LS : forall {A} X s0 (m : Monad.M GSt A) (Q : A -> assn GSt),
  mspecLS LBUDGET (QIp X) m Q -> mspecLS LBUDGET (fun s mo => s = s0 /\ QIp X s mo) m Q.
Proof. intros A X s0 m Q H. eapply mspecLS_pre; [exact H|]. intros s mo [_ HP]. exact HP. Qed.

(** ** GzSt's actions keep [QIp X] *)

Lemma pick_z_LS : forall X, mspecLS LBUDGET (QIp X) pick_z (fun _ => QIp X).
Proof.
  intros X. unfold pick_z. eapply mspecLS_bind; [apply mspecLS_pick|]. intros bs. apply mspecLS_ret.
  intros s mo [H _]. exact H.
Qed.

Lemma g_sys_write_LS : forall X fd bs, mspecLS LBUDGET (QIp X) (g_sys_write fd bs) (fun _ => QIp X).
Proof.
  intros X fd bs. unfold g_sys_write. apply get_frame_LS. intros s0.
  (*          e4: GzSt's write guard asks [wr_soleb] too (p8e3) *)
  destruct (fd_rangeb fd && (1 <=? zlen bs) && wr_roomb s0 fd (zlen bs) && wr_soleb s0 fd); [| apply mspecLS_munr].
  apply drop_eq_LS.
  eapply mspecLS_bind with (Q1 := fun _ s mo => True /\ QIp X s mo).
  { eapply mspecLS_pre; [apply (sys_frame_LS X _ _ (fun _ => True)); reflexivity|]. intros s mo H. split; [exact I| exact H]. }
  intros r. eapply mspecLS_seq with (R := QIp X).
  - apply mspecLS_upd'. intros s mo [_ H]. eapply QIp_gs_p; [| exact H].
    unfold write_ghost. cbv zeta. destruct (fd_lookup _ _) as [[]|]; try reflexivity; destruct (fs_lookup _ _); reflexivity.
  - intros _. apply mspecLS_ret. auto.
Qed.

Lemma g_sys_read_LS : forall X fd n, mspecLS LBUDGET (QIp X) (g_sys_read fd n) (fun _ => QIp X).
Proof.
  intros X fd n. unfold g_sys_read. apply get_frame_LS. intros s0.
  destruct (fd_rangeb fd && (0 <? n) && (n <=? 0x7ffff000) && rd_emptyb s0 fd); [| apply mspecLS_munr].
  apply drop_eq_LS. eapply mspecLS_seq; [apply pick_z_LS|]. intros B.
  eapply mspecLS_bind with (Q1 := fun _ s mo => True /\ QIp X s mo).
  { eapply mspecLS_pre; [apply (sys_frame_LS X _ _ (fun _ => True)); reflexivity|]. intros s mo H. split; [exact I| exact H]. }
  intros r. eapply mspecLS_seq with (R := QIp X).
  - apply mspecLS_upd'. intros s mo [_ H]. eapply QIp_gs_p; [| exact H].
    unfold read_ghost. cbv zeta. destruct (fd_lookup _ _) as [[]|]; reflexivity.
  - intros _. apply mspecLS_ret. auto.
Qed.

Lemma g_sys_lseek_LS : forall X fd off whence, mspecLS LBUDGET (QIp X) (g_sys_lseek fd off whence) (fun _ => QIp X).
Proof.
  intros X fd off whence. unfold g_sys_lseek. apply get_frame_LS. intros s0.
  destruct (negb (fd_rangeb fd)); [apply mspecLS_munr|].
  destruct (seek_ghost s0 fd off whence) as [r e'|e|]; [| | apply mspecLS_munr].
  - cbv zeta. destruct (negb (is_wfd s0 fd) || _); [| apply mspecLS_munr].
    eapply mspecLS_bind with (Q1 := fun _ s mo => s = s0 /\ QIp X s mo).
    { apply sys_frame_LS. reflexivity. }
    intros v. eapply mspecLS_seq with (R := QIp X).
    + apply mspecLS_put. intros s mo [-> H]. eapply QIp_gs_p; [| exact H]. reflexivity.
    + intros _. apply mspecLS_ret. auto.
  - eapply mspecLS_post; [apply sys_frame_LS; reflexivity|]. intros a s mo [_ H]. exact H.
Qed.

Lemma g_sys_close_LS : forall X fd, mspecLS LBUDGET (QIp X) (g_sys_close fd) (fun _ => QIp X).
Proof.
  intros X fd. unfold g_sys_close. cbv zeta. destruct ((fd =? -1) || fd_rangeb fd); [| apply mspecLS_munr].
  eapply mspecLS_bind with (Q1 := fun _ s mo => True /\ QIp X s mo).
  { eapply mspecLS_pre; [apply (sys_frame_LS X _ _ (fun _ => True)); destruct (fd =? -1); reflexivity|].
    intros s mo H. split; [exact I| exact H]. }
  intros v. destruct (v =? 0).
  - eapply mspecLS_seq with (R := QIp X).
    + apply mspecLS_upd'. intros s mo [_ H]. eapply QIp_gs_p; [| exact H]. reflexivity.
    + intros _. apply mspecLS_ret. auto.
  - apply mspecLS_ret. intros s mo [_ H]. exact H.
Qed.

Lemma g_sys_fcntl_LS : forall X fd cmd arg, mspecLS LBUDGET (QIp X) (g_sys_fcntl fd cmd arg) (fun _ => QIp X).
Proof.
  intros X fd cmd arg. unfold g_sys_fcntl. destruct ((cmd =? F_SETFD) && fd_rangeb fd); [| apply mspecLS_munr].
  eapply mspecLS_conseq; [apply (sys_frame_LS X _ _ (fun _ => True)); reflexivity| |].
  - intros s mo H. split; [exact I| exact H].
  - intros a s mo [_ H]. exact H.
Qed.

Lemma open_node_f : forall p fl, fnodeb (open_node p fl) = true.
Proof. intros p fl. unfold open_node. destruct (_ =? 0); reflexivity. Qed.

Lemma g_sys_open_LS : forall X path fl mode, mspecLS LBUDGET (QIp X) (g_sys_open path fl mode) (fun _ => QIp X).
Proof.
  intros X path fl mode. unfold g_sys_open. apply get_frame_LS. intros s0. cbv zeta.
  destruct (open_guard s0 _ _); [apply mspecLS_munr|]. apply drop_eq_LS.
  eapply mspecLS_bind with (Q1 := fun _ s mo => True /\ QIp X s mo).
  { eapply mspecLS_pre; [apply (sys_frame_LS X _ _ (fun _ => True)); apply open_node_f|].
    intros s mo H. split; [exact I| exact H]. }
  intros v. destruct (0 <=? v).
  - eapply mspecLS_seq with (R := QIp X).
    + apply mspecLS_upd'. intros s mo [_ H]. eapply QIp_gs_p; [| exact H]. reflexivity.
    + intros _. apply mspecLS_ret. auto.
  - apply mspecLS_ret. intros s mo [_ H]. exact H.
Qed.

Lemma g_unlinkat_LS : forall X path flags, mspecLS LBUDGET (QIp X) (g_unlinkat path flags) (fun _ => QIp X).
Proof.
  intros X path flags. unfold g_unlinkat. apply get_frame_LS. intros s0. cbv zeta.
  destruct (unlink_guard s0 _ _); [apply mspecLS_munr|]. apply drop_eq_LS.
  eapply mspecLS_bind with (Q1 := fun _ s mo => True /\ QIp X s mo).
  { eapply mspecLS_pre; [apply (sys_frame_LS X _ _ (fun _ => True)); reflexivity|].
    intros s mo H. split; [exact I| exact H]. }
  intros v. destruct (v =? 0).
  - eapply mspecLS_seq with (R := QIp X).
    + apply mspecLS_upd'. intros s mo [_ H]. eapply QIp_gs_p; [| exact H]. reflexivity.
    + intros _. apply mspecLS_ret. auto.
  - apply mspecLS_ret. intros s mo [_ H]. exact H.
Qed.

Lemma g_vla_open_LS : forall X i, mspecLS LBUDGET (QIp X) (g_vla_open i) (fun _ => QIp X).
Proof.
  intros X [v|v|sz]; unfold g_vla_open.
  - eapply mspecLS_bind; [apply mspecLS_pick|]. intros J. apply mspecLS_ret. intros s mo [H _]. exact H.
  - apply mspecLS_ret. auto.
  - eapply mspecLS_bind; [apply mspecLS_pick|]. intros J. apply mspecLS_ret. intros s mo [H _]. exact H.
Qed.

Lemma g_vla_close_LS : forall X, mspecLS LBUDGET (QIp X) g_vla_close (fun _ => QIp X).
Proof. intros X. unfold g_vla_close. apply mspecLS_ret. auto. Qed.

End WithCeiling.
