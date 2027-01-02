(** * MgLB.LBStdio — minigzip's stdio FILE calls at the live budget (       , 2026-11-03; H_NOMEM P3)

    GzInst/GzStdioMg's FILE layer, which gzio's harness did not have:
    - minigzip's three stdio nodes ([NIoctlF], [NReadvF], [NWritevF]) raise no errno the budget counts and leave the
      vm maps alone ([fnodeb2], [sys_frame_LS2], as LBBase's [sys_frame_LS] for the file nodes);
    - the ioctl / readv / writev wrappers, [mg_wvF], stderr's writes and [mg_perror] keep every [QIp X];
    - [mg_fopen_LS]: an open FILE adds its block [(mf_ptr f, FILE_BLOCK)] at the head of the live list (fdopen's
      malloc), a failed fopen adds nothing; [mg_fclose_LS] takes it off;
    - fread (with its loop) and fwrite keep every [QIp X].  No Axiom, no Admitted. NEW. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState ITree Nodes Decode RelSpecF Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad MSafe Malloc Stdio Driver Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgLB Require Import LB_Logic LB_Raw LB_PDriver.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzStdioMg GzProg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgLB Require Import LBLogicS LBDrv LBPrim LBInst LBBase LBBaseW.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

(** ** minigzip's stdio nodes *)

Definition fnodeb2 (n : node) : bool :=
  match n with NIoctlF _ | NReadvF _ _ _ _ _ | NWritevF _ _ => true | _ => false end.

Lemma fnode2_noerr : forall n mo, fnodeb2 n = true -> node_noerr n mo.
Proof. intros [] mo H; cbn in H; try discriminate H; exact I. Qed.

Lemma fnode2_vm : forall n mo rsp mo' evs, fnodeb2 n = true -> nstep n mo rsp mo' evs -> m_vmmaps mo' = m_vmmaps mo.
Proof.
  intros [] mo rsp mo' evs Hn H; cbn in Hn; try discriminate Hn; cbn [nstep] in H.
  - (* NIoctlF *) vm_go H.
  - (* NReadvF *) cbv zeta in H. vm_go H.
  - (* NWritevF *) unfold writev_res in H. cbv zeta in H. vm_go H.
Qed.

Section WithCeiling.
Context {CE__ : Ceiling}.

Lemma sys_frame_LS2 : forall {A} X n (dec : resp -> option A) (R : GSt -> Prop), fnodeb2 n = true ->
  mspecLS LBUDGET (fun s mo => R s /\ QIp X s mo) (msys n dec) (fun _ s mo => R s /\ QIp X s mo).
Proof.
  intros A X n dec R Hn. apply mspecLS_sys.
  - intros s mo _ _. exact (fnode2_noerr n mo Hn).
  - intros s mo [HR H] Hs rsp mo' evs Hst.
    pose proof (fnode2_vm n mo rsp mo' evs Hn Hst) as Hvm.
    destruct (I_after_node LBUDGET (QIp X) (QIp_minv X) (QIp_fds X) (QIp_live X) s mo n rsp mo' evs H Hst Hs Hvm)
      as [H' L].
    split; [exact L|]. intros a _. split; [exact HR| exact H'].
Qed.

(** ** The wrappers *)

Lemma g_sys_ioctlFW_LS : forall X fd, mspecLS LBUDGET (QIp X) (g_sys_ioctlFW fd) (fun _ => QIp X).
Proof.
  intros X fd. unfold g_sys_ioctlFW. apply get_frame_LS. intros s0.
  destruct (fd_rangeb fd); [| apply mspecLS_munr]. apply drop_eq_LS.
  eapply mspecLS_conseq; [apply (sys_frame_LS2 X _ _ (fun _ => True)); reflexivity| |].
  - intros s mo H. split; [exact I| exact H].
  - intros a s mo [_ H]. exact H.
Qed.

Lemma g_sys_readv2W_LS : forall X fd n0 n1, mspecLS LBUDGET (QIp X) (g_sys_readv2W fd n0 n1) (fun _ => QIp X).
Proof.
  intros X fd n0 n1. unfold g_sys_readv2W. apply get_frame_LS. intros s0.
  destruct (fd_rangeb fd && (0 <? n0) && (0 <? n1) && (n0 + n1 <=? 0x7ffff000)); [| apply mspecLS_munr].
  destruct (read_resW s0 fd (n0 + n1)) as [[[r bs] s']|] eqn:ER; [| apply mspecLS_munr].
  assert (Hpick : forall (k : Z -> Monad.M GSt (Z * list Z)) (Q : Z * list Z -> assn GSt),
            (forall B, mspecLS LBUDGET (fun s mo => s = s0 /\ QIp X s mo) (k B) Q) ->
            mspecLS LBUDGET (fun s mo => s = s0 /\ QIp X s mo) (mbind pick_z k) Q).
  { intros k Q Hk. unfold pick_z. eapply mspecLS_bind with (Q1 := fun _ s mo => s = s0 /\ QIp X s mo).
    - eapply mspecLS_bind; [apply mspecLS_pick|]. intros bs0. apply mspecLS_ret.
      intros s mo [[-> H] _]. split; [reflexivity| exact H].
    - intros B. apply Hk. }
  apply Hpick. intros B0. apply Hpick. intros B1.
  eapply mspecLS_bind with (Q1 := fun _ s mo => s = s0 /\ QIp X s mo).
  { apply sys_frame_LS2. reflexivity. }
  intros u. eapply mspecLS_seq with (R := QIp X).
  - apply mspecLS_put. intros s mo [-> H]. eapply QIp_gs_p; [| exact H]. exact (read_resW_gs_p _ _ _ _ _ _ ER).
  - intros _. apply mspecLS_ret. auto.
Qed.

Lemma g_sys_writevFW_LS : forall X fd bufs, mspecLS LBUDGET (QIp X) (g_sys_writevFW fd bufs) (fun _ => QIp X).
Proof.
  intros X fd bufs. unfold g_sys_writevFW. apply get_frame_LS. intros s0.
  destruct (_ && _ && _ && _ && _); [| apply mspecLS_munr].
  destruct (writev_resW s0 fd _) as [[r s']|] eqn:EW; [| apply mspecLS_munr].
  eapply mspecLS_bind with (Q1 := fun _ s mo => s = s0 /\ QIp X s mo).
  { apply sys_frame_LS2. reflexivity. }
  intros v. eapply mspecLS_seq with (R := QIp X).
  - apply mspecLS_put. intros s mo [-> H]. eapply QIp_gs_p; [| exact H]. exact (writev_resW_p _ _ _ _ _ EW).
  - intros _. apply mspecLS_ret. auto.
Qed.

Lemma mg_wvF_LS : forall X fd b s, mspecLS LBUDGET (QIp X) (mg_wvF fd b s) (fun _ => QIp X).
Proof.
  intros X fd b s. unfold mg_wvF. eapply mspecLS_seq; [apply g_sys_writevFW_LS|]. intros r.
  destruct (_ =? _); [apply mspecLS_ret; auto| apply mspecLS_munr].
Qed.

(** stderr's writes: LB_PDriver's [stderr_fwrite_L] at [QIp X] (LBDrv's [writev_g_L]). *)
Lemma stderr_fwrite_LS : forall X s, mspecLS LBUDGET (QIp X) (stderr_fwrite (St:=GSt) s) (fun _ => QIp X).
Proof. intros X s. apply mspecL_LS. exact (stderr_fwrite_L LBUDGET (QIp X) (writev_g_L (map gpz X)) s). Qed.

Lemma mg_perror_LS : forall X se msg e, mspecLS LBUDGET (QIp X) (mg_perror se msg e) (fun _ => QIp X).
Proof.
  intros X se msg e. unfold mg_perror.
  eapply mspecLS_seq with (R := QIp X).
  { destruct (_ =? 0); [apply mspecLS_ret; auto|].
    eapply mspecLS_seq; [apply stderr_fwrite_LS|]. intros _.
    eapply mspecLS_seq; [apply stderr_fwrite_LS|]. intros _. apply stderr_fwrite_LS. }
  intros _. eapply mspecLS_seq; [apply stderr_fwrite_LS|]. intros _. apply stderr_fwrite_LS.
Qed.

(** ** FILE *)

Definition fbl (f : mfile) : list (gptr * Z) := [(mf_ptr f, FILE_BLOCK)].

Lemma mg_fdopen_LS : forall X fd wr,
  mspecLS LBUDGET (fun s mo => QIp X s mo /\ mal_okP X FILE_BLOCK) (mg_fdopen fd wr) (fun o => QIp (optz o FILE_BLOCK ++ X)).
Proof.
  intros X fd wr. unfold mg_fdopen.
  eapply mspecLS_bind; [apply g_malloc_LS; unfold FILE_BLOCK; lia|]. intros [p|]; cbn [optz app].
  - eapply mspecLS_seq with (R := QIp ((p, FILE_BLOCK) :: X)).
    + destruct wr; [| apply mspecLS_ret; auto].
      eapply mspecLS_bind; [apply g_sys_ioctlFW_LS|]. intros r.
      destruct (r =? 0); [apply mspecLS_munr| apply mspecLS_ret; auto].
    + intros _. apply mspecLS_ret. auto.
  - apply mspecLS_ret. auto.
Qed.

Lemma mg_fopen_LS : forall X path wr,
  mspecLS LBUDGET (fun s mo => QIp X s mo /\ mal_okP X FILE_BLOCK) (mg_fopen path wr)
    (fun r => QIp (match r with inl f => fbl f | inr _ => [] end ++ X)).
Proof.
  intros X path wr. unfold mg_fopen. apply mspecLS_pure. intros Hok.
  eapply mspecLS_bind; [apply g_sys_openW_LS|]. intros fd.
  destruct (fd <? 0); [apply mspecLS_ret; auto|].
  eapply mspecLS_bind; [eapply mspecLS_pre; [apply (mg_fdopen_LS X fd wr)| intros s mo H; split; [exact H| exact Hok]]|].
  intros [p|]; cbn [optz app].
  - apply mspecLS_ret. intros s mo H. exact H.
  - eapply mspecLS_seq; [apply g_sys_close_LS|]. intros _.
    eapply mspecLS_seq; [apply pick_z_LS|]. intros e. apply mspecLS_ret. auto.
Qed.

Lemma mg_stdio_read_LS : forall X f len, mspecLS LBUDGET (QIp X) (mg_stdio_read f len) (fun _ => QIp X).
Proof.
  intros X f len. unfold mg_stdio_read.
  eapply mspecLS_bind; [destruct (len =? 1); [apply g_sys_readW_LS| apply g_sys_readv2W_LS]|].
  intros [r bs]. cbv beta iota.
  repeat match goal with |- mspecLS _ _ (if ?b then _ else _) _ => destruct b end;
    first [apply mspecLS_munr | apply mspecLS_ret; auto].
Qed.

Lemma mg_fread_loop_LS : forall n X f len, mspecLS LBUDGET (QIp X) (mg_fread_loop n f len) (fun _ => QIp X).
Proof.
  induction n as [|n IH]; intros X f len; cbn [mg_fread_loop]; [apply mspecLS_munr|].
  destruct (len <=? 0); [apply mspecLS_ret; auto|]. destruct (mf_eof f); [apply mspecLS_ret; auto|].
  eapply mspecLS_bind; [apply mg_stdio_read_LS|]. intros [bs f']. cbv beta iota.
  destruct (zlen bs =? 0); [apply mspecLS_ret; auto|].
  eapply mspecLS_bind; [apply IH|]. intros [rest f'']. apply mspecLS_ret. auto.
Qed.

Lemma mg_fread_LS : forall X f n, mspecLS LBUDGET (QIp X) (mg_fread f n) (fun _ => QIp X).
Proof.
  intros X f n. unfold mg_fread. cbv zeta.
  eapply mspecLS_bind; [apply mg_fread_loop_LS|]. intros [rest f']. apply mspecLS_ret. auto.
Qed.

Lemma mg_fwrite_LS : forall X f s, mspecLS LBUDGET (QIp X) (mg_fwrite f s) (fun _ => QIp X).
Proof.
  intros X f s. unfold mg_fwrite. destruct (_ <? _).
  - eapply mspecLS_seq; [apply mg_wvF_LS|]. intros _. apply mspecLS_ret. auto.
  - apply mspecLS_ret. auto.
Qed.

(** stderr's fprintf (mg_error's line). *)
Lemma stderr_fprintf_LS : forall X ps, mspecLS LBUDGET (QIp X) (stderr_fprintf (St:=GSt) ps) (fun _ => QIp X).
Proof. intros X ps. apply mspecL_LS. exact (stderr_fprintf_L LBUDGET (QIp X) (writev_g_L (map gpz X)) ps). Qed.

(** The FILE a read or a write returns is the same block. *)
Lemma mg_stdio_read_LSp : forall X f len,
  mspecLS LBUDGET (QIp X) (mg_stdio_read f len) (fun r s mo => QIp X s mo /\ mf_ptr (snd r) = mf_ptr f).
Proof.
  intros X f len. unfold mg_stdio_read.
  eapply mspecLS_bind; [destruct (len =? 1); [apply g_sys_readW_LS| apply g_sys_readv2W_LS]|].
  intros [r bs]. cbv beta iota.
  repeat match goal with |- mspecLS _ _ (if ?b then _ else _) _ => destruct b end;
    first [apply mspecLS_munr | apply mspecLS_ret; intros s mo H; split; [exact H| reflexivity]].
Qed.

Lemma mg_fread_loop_LSp : forall n X f len,
  mspecLS LBUDGET (QIp X) (mg_fread_loop n f len) (fun r s mo => QIp X s mo /\ mf_ptr (snd r) = mf_ptr f).
Proof.
  induction n as [|n IH]; intros X f len; cbn [mg_fread_loop]; [apply mspecLS_munr|].
  destruct (len <=? 0); [apply mspecLS_ret; intros s mo H; split; [exact H| reflexivity]|].
  destruct (mf_eof f); [apply mspecLS_ret; intros s mo H; split; [exact H| reflexivity]|].
  eapply mspecLS_bind; [apply mg_stdio_read_LSp|]. intros [bs f']. cbv beta iota. cbn [snd].
  apply mspecLS_pure. intros Ef'.
  destruct (zlen bs =? 0); [apply mspecLS_ret; intros s mo H; split; [exact H| exact Ef']|].
  eapply mspecLS_bind; [apply IH|]. intros [rest f'']. cbn [snd].
  apply mspecLS_pure. intros Ef''. apply mspecLS_ret. intros s mo H. split; [exact H|]. cbn [snd]. congruence.
Qed.

Lemma mg_fread_LSp : forall X f n,
  mspecLS LBUDGET (QIp X) (mg_fread f n) (fun r s mo => QIp X s mo /\ mf_ptr (snd r) = mf_ptr f).
Proof.
  intros X f n. unfold mg_fread. cbv zeta.
  eapply mspecLS_bind; [apply mg_fread_loop_LSp|]. intros [rest f']. cbn [snd].
  apply mspecLS_pure. intros E. apply mspecLS_ret. intros s mo H. split; [exact H| exact E].
Qed.

Lemma mg_fwrite_LSp : forall X f s,
  mspecLS LBUDGET (QIp X) (mg_fwrite f s) (fun r s' mo => QIp X s' mo /\ mf_ptr (snd r) = mf_ptr f).
Proof.
  intros X f s. unfold mg_fwrite. destruct (_ <? _).
  - eapply mspecLS_seq; [apply mg_wvF_LS|]. intros _. apply mspecLS_ret. intros s' mo H. split; [exact H| reflexivity].
  - apply mspecLS_ret. intros s' mo H. split; [exact H| reflexivity].
Qed.

Lemma mg_fclose_LS : forall X f, mspecLS LBUDGET (QIp (fbl f ++ X)) (mg_fclose f) (fun _ => QIp X).
Proof.
  intros X f. unfold mg_fclose, fbl. cbn [app].
  eapply mspecLS_seq with (R := QIp ((mf_ptr f, FILE_BLOCK) :: X)).
  { destruct (zlen (mf_buf f) =? 0); [apply mspecLS_ret; auto|].
    destruct (mf_wr f); [apply mg_wvF_LS| apply mspecLS_munr]. }
  intros _. eapply mspecLS_bind; [apply g_sys_close_LS|]. intros r.
  eapply mspecLS_seq; [apply g_free_LS|]. intros _. apply mspecLS_ret. auto.
Qed.

End WithCeiling.
