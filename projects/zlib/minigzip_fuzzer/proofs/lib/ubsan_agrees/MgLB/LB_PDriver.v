(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool Permutation String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad MSafe Stdio Driver Prog KStep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgLB Require Import LB_Logic.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Ltac splits := repeat (lazymatch goal with |- _ /\ _ => split | |- _ => fail end).

(* mgz-w round 14 (zlib 1.4 + #1390, the c0dd model): package 48 rc30's Lib/Nodes nstep_kernel (               TRIAL
   sem727, finding 1: no node step changes the kernel build), ported to minigzip's node kinds with the case split of
   this tree's Lib/Nodes minv_preserved_gen. It lives here, not in Lib/Nodes, so no BUILT text over Lib/Nodes needs
   a rebuild; the module scopes Lib/Nodes' own imports to these four lemmas. *)
Module NKernel.
(* mgz-w round 15: the lps Monad is not imported here (its bind notation clashes with Spec/Monad's); its outcome
   constructor is named by its full path in the three helper statements below. *)
Import LinuxProcessSemantics.LinuxProcessSem.Fs LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run.
Import OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib.RelSpec OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib.RelSpecF
  OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib.RelSpecV OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib.Nodes.

Lemma create_res_kernel : forall mo fs' ent rsp mo' evs,
  create_res mo fs' ent (LinuxProcessSemantics.LinuxProcessSem.Monad.Ok rsp mo' evs) -> m_kernel mo' = m_kernel mo.
Proof.
  intros mo fs' ent rsp mo' evs [(e & _ & H) | (_ & H)]; apply Ok_inj in H as (_ & -> & _); reflexivity.
Qed.

(* #2049 (         k1): the open, create and unlink answers are RelSpecF's [orel] / [urel]; every node answer sets
   the model to itself, or to itself with new fds, a new file system, a new tid or an unpinned fd. [kern_split]
   splits an answer to its leaves; [kern_leaf] closes a leaf by the kernel field's reduction. *)
Ltac kern_split :=
  repeat first
    [ progress (cbv beta iota zeta in * )
    | match goal with
      | H : False |- _ => destruct H
      | H : _ /\ _ |- _ => destruct H
      | H : _ \/ _ |- _ => destruct H
      | H : exists _, _ |- _ => destruct H
      | H : context [match ?x with _ => _ end] |- _ => destruct x eqn:?
      end ].
Ltac kern_leaf :=
  match goal with
  | H : ?m' = _ |- m_kernel ?m' = _ => rewrite H; reflexivity
  end.

Lemma orel_kernel : forall fl p mo rsp mo', orel fl p mo rsp mo' -> m_kernel mo' = m_kernel mo.
Proof.
  intros fl p mo rsp mo' H.
  unfold orel, oarm_rel, resolved_rel, create_arm_rel, wr_ok_rel, txt_rel, open_ok_rel in H.
  kern_split; kern_leaf.
Qed.

Lemma urel_kernel : forall p mo rsp mo', urel p mo rsp mo' -> m_kernel mo' = m_kernel mo.
Proof.
  intros p mo rsp mo' H. unfold urel, unlink_arm_rel in H.
  kern_split; kern_leaf.
Qed.

(*          h1: the hub's read-word open relation on any name ([OpenShort.orel0x]) *)
Lemma orel0x_kernel : forall p mo rsp mo', orel0x p mo rsp mo' -> m_kernel mo' = m_kernel mo.
Proof.
  intros p mo rsp mo' H. destruct (orel0x_cases p) as [(Hne & Hl) | Hs].
  - apply orel0x_plain in H; [|exact Hne|exact Hl]. exact (orel_kernel _ _ _ _ _ H).
  - destruct (orel0x_short p mo rsp mo' Hs H) as [-> _]. reflexivity.
Qed.

Lemma wcreate_res_kernel : forall fl p mo rsp mo' evs,
  wcreate_res fl p mo (LinuxProcessSemantics.LinuxProcessSem.Monad.Ok rsp mo' evs) -> m_kernel mo' = m_kernel mo.
Proof. intros fl p mo rsp mo' evs [_ H]. exact (orel_kernel _ _ _ _ _ H). Qed.

Lemma unlink_res_kernel : forall rmdir p mo rsp mo' evs,
  unlink_res rmdir p mo (LinuxProcessSemantics.LinuxProcessSem.Monad.Ok rsp mo' evs) -> m_kernel mo' = m_kernel mo.
Proof.
  intros rmdir p mo rsp mo' evs H. unfold unlink_res in H. destruct rmdir; [destruct H|].
  destruct H as [_ H]. exact (urel_kernel _ _ _ _ H).
Qed.

Lemma nstep_kernel : forall n mo eff mo' evs,
  nsafe n mo -> nstep n mo eff mo' evs -> m_kernel mo' = m_kernel mo.
Proof.
  intros n mo eff mo' evs Hsafe H. pose proof (nsafe_no_noreserve n mo Hsafe) as Hnr.
  assert (Hmm : forall n', match n' with NBrk _ | NMunmap _ _ | NMprotect _ _ _ => True
                          | NMmap _ _ _ flags => mmap_noreserve_b (Z_to_bv 64 flags) = false | _ => False end ->
                nstep n' mo eff mo' evs -> m_kernel mo' = m_kernel mo).
  { intros n' Hn' H'. destruct (nstep_mm_vm_only n' mo eff mo' evs Hn' H') as [Hv _].
    exact (proj1 (vm_only_vdso _ _ Hv)). }
  destruct n;
    try (exact (Hmm (NBrk _) Logic.I H));
    try (exact (Hmm (NMunmap _ _) Logic.I H));
    try (exact (Hmm (NMprotect _ _ _) Logic.I H));
    try (exact (Hmm (NMmap _ _ _ _) Hnr H));
    try (exact (wcreate_res_kernel _ _ _ _ _ _ H));
    try (exact (unlink_res_kernel _ _ _ _ _ _ H));
    clear Hmm Hnr Hsafe; cbn [nstep] in H;
    try (destruct H as [_ H]; exact (orel_kernel _ _ _ _ _ H));
    try (destruct H as [_ H]; exact (orel0x_kernel _ _ _ _ H));
    unfold write_res, lseek_res, writev_res in H; kern_split; kern_leaf.
Qed.
End NKernel.

Section DriverL.
Context {St ptr : Type}.
Variable B : Z.
Variable io : IOStyle St.
Variable drv_malloc : Z -> Monad.M St (option ptr).
Variable drv_free : ptr -> Monad.M St unit.
Variable rstage : Z.
Variable alloc_init : Z -> Monad.M St unit.
Variable run : Z -> list Z -> Monad.M St Z.
Variable alloc_count : Monad.M St Z.

Variable own : list (ptr * Z) -> assn St.

Variable mal_ok : list (ptr * Z) -> Z -> Prop.

Hypothesis Hdm : forall X n, 0 <= n ->
  mspecL B (fun s mo => own X s mo /\ mal_ok X n) (drv_malloc n)
         (fun r s mo => match r with Some p => own ((p, n) :: X) s mo /\ n < 2^63 | None => own X s mo end).
Hypothesis Hdf : forall X p n, mspecL B (own ((p, n) :: X)) (drv_free p) (fun _ => own X).
Hypothesis Hperm : forall X Y s mo, Permutation X Y -> own X s mo -> own Y s mo.
Hypothesis Hdiag : forall X d, mspecL B (own X) (io_diag io d) (fun _ => own X).
Hypothesis Hexit : forall X, mspecL B (own X) (io_exit io) (fun _ => own X).
Hypothesis Hinit : forall X bm, mspecL B (own X) (alloc_init bm) (fun _ => own X).
Hypothesis Hcount : forall X, mspecL B (own X) alloc_count (fun _ => own X).

Hypothesis Hrun : forall b cap cfg payload, 65536 <= cap <= MAX_INPUT -> zlength payload <= MAX_INPUT ->
  mspecL B (own [(b, cap)]) (run cfg payload) (fun _ s mo => exists Y, own (Y ++ [(b, cap)]) s mo).
Hypothesis Hown_minv : forall X s mo, own X s mo -> minv mo /\ m_halted mo = None.
Hypothesis Hown_fds : forall X s mo mo', own X s mo ->
  m_vmmaps mo' = m_vmmaps mo -> minv mo' -> m_halted mo' = None -> m_kernel mo' = m_kernel mo -> own X s mo'. (*                TRIAL sem727: + kernel (APPENDED); package 48 rc30 Spec/LB_PDriver l.43 *)
Hypothesis Hown_live : forall X s mo, own X s mo -> live mo <= B.

Hypothesis OK_first : mal_ok [] 65536.
Hypothesis OK_grow : forall b k, (k <= 9)%nat -> mal_ok [(b, 65536 * 2 ^ Z.of_nat k)] (65536 * 2 ^ Z.of_nat k * 2).

Lemma own_after_nodeL : forall X s mo n rsp mo' evs,
  own X s mo -> nstep n mo rsp mo' evs -> nsafe n mo -> m_vmmaps mo' = m_vmmaps mo -> own X s mo' /\ live mo' <= B.
Proof.
  intros X s mo n rsp mo' evs Ho Hst Hsafe Hvm. destruct (Hown_minv _ _ _ Ho) as [Hmi Hh].
  destruct (minv_preserved n mo rsp mo' evs Hmi Hh Hsafe Hst) as [Hh' Hmi'].
  pose proof (NKernel.nstep_kernel n mo rsp mo' evs Hsafe Hst) as Hk.
  assert (Ho' : own X s mo') by (eapply Hown_fds; eauto). split; [exact Ho'| exact (Hown_live _ _ _ Ho')].
Qed.

Definition rd_invL (st : rd_st) : assn St := fun s mo =>
  own [(rd_buf st, rd_cap st)] s mo
  /\ zlength (rd_content st) <= rd_cap st
  /\ (exists k, (k <= 10)%nat /\ rd_cap st = 65536 * 2 ^ (Z.of_nat k)).

Lemma zlength_app {A} (l1 l2 : list A) : zlength (l1 ++ l2) = zlength l1 + zlength l2.
Proof. unfold zlength. rewrite length_app. lia. Qed.
Lemma zlength_u8s : forall bs, zlength (u8s_of_bytes bs) = zlength bs.
Proof. intros. unfold u8s_of_bytes, zlength. rewrite length_map. reflexivity. Qed.
Lemma pow2_le_1024 : forall k, (k <= 10)%nat -> 2 ^ Z.of_nat k <= 1024.
Proof. intros k Hk. change 1024 with (2 ^ 10). apply Z.pow_le_mono_r; lia. Qed.




Lemma exit_model_L : forall code,
  mspecL B (fun s mo => exists X, own X s mo) (exit_model io code) (fun _ _ _ => False).
Proof.
  intros code. unfold exit_model. eapply mspecL_seq with (R := fun s mo => exists X, own X s mo).
  - apply mspecL_exI. intros X. eapply mspecL_post; [apply Hexit|]. intros a s mo Ho. exists X. exact Ho.
  - intros _. apply mspecL_sys; [intros; exact Logic.I|]. intros s mo _. intros rsp mo' evs Hst. destruct (nstep_exit_none _ _ _ _ _ Hst).
Qed.
End DriverL.

Section NodeL.
Context {St : Type}.
Variable B : Z.
Variable I : assn St.
Hypothesis I_minv : forall s mo, I s mo -> minv mo /\ m_halted mo = None.
Hypothesis I_fds : forall s mo mo', I s mo -> m_vmmaps mo' = m_vmmaps mo -> minv mo' -> m_halted mo' = None -> m_kernel mo' = m_kernel mo -> I s mo'. (*                TRIAL sem727: + kernel *)
Hypothesis I_live : forall s mo, I s mo -> live mo <= B.

Lemma I_after_node : forall s mo n rsp mo' evs,
  I s mo -> nstep n mo rsp mo' evs -> nsafe n mo -> m_vmmaps mo' = m_vmmaps mo -> I s mo' /\ live mo' <= B.
Proof.
  intros s mo n rsp mo' evs Ho Hst Hsafe Hvm. destruct (I_minv _ _ Ho) as [Hmi Hh].
  destruct (minv_preserved n mo rsp mo' evs Hmi Hh Hsafe Hst) as [Hh' Hmi'].
  pose proof (NKernel.nstep_kernel n mo rsp mo' evs Hsafe Hst) as Hk.
  assert (Ho' : I s mo') by (eapply I_fds; eauto). split; [exact Ho'| exact (I_live _ _ Ho')].
Qed.

Lemma writev_L : forall fd bufs (dec : resp -> option Z), mspecL B I (msys (NWritev fd bufs) dec) (fun _ => I).
Proof.
  intros fd bufs dec. apply mspecL_sys; [intros; exact Logic.I|]. intros s mo Ho rsp mo' evs Hst.
  pose proof Hst as [-> _]. split; [exact (I_live _ _ Ho)|]. intros; exact Ho.
Qed.

Lemma ioctl_L : forall fd req, mspecL B I (msys (NIoctl fd req) dec_ioctl) (fun _ => I).
Proof.
  intros fd req. apply mspecL_sys; [intros; exact Logic.I|]. intros s mo Ho rsp mo' evs Hst.
  destruct Hst as (-> & -> & ->). split; [exact (I_live _ _ Ho)|]. intros; exact Ho.
Qed.
End NodeL.

Section StdioL.
Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
Variable B : Z.
Variable I : assn St.
Hypothesis I_so : forall s mo v, I s mo -> I (set_so v s) mo.
Hypothesis Hwv : forall fd bufs (dec : resp -> option Z), mspecL B I (msys (NWritev fd bufs) dec) (fun _ => I).
Hypothesis Hio : forall fd req, mspecL B I (msys (NIoctl fd req) dec_ioctl) (fun _ => I).

Lemma upd_so_L : forall f, mspecL B I (upd_so get_so set_so f) (fun _ => I).
Proof. intros f. unfold upd_so. apply mspecL_upd'. intros s mo Ho. apply I_so. exact Ho. Qed.

Lemma rd_so_L : mspecL B I (rd_so get_so) (fun _ => I).
Proof. unfold rd_so. eapply mspecL_bind; [apply mspecL_get|]. intros s'. apply mspecL_ret. intros s mo [_ H]. exact H. Qed.

Lemma stdio_writev_L : forall fd buf s, mspecL B I (stdio_writev fd buf s) (fun _ => I).
Proof.
  intros fd buf s. unfold stdio_writev.
  apply (mspecL_loop B (wv_body fd) (fun _ => I) (fun _ => I)). intros x. unfold wv_body.
  eapply mspecL_seq; [apply Hwv|]. intros k. apply mspecL_if; intros _; apply mspecL_ret; auto.
Qed.

Lemma stdout_stdio_write_L : forall s, mspecL B I (stdout_stdio_write get_so set_so s) (fun _ => I).
Proof.
  intros s. unfold stdout_stdio_write. eapply mspecL_seq; [apply rd_so_L|]. intros so.
  eapply mspecL_seq; [apply stdio_writev_L|]. intros u. apply upd_so_L.
Qed.

Lemma stdout_writefn_L : forall s, mspecL B I (stdout_writefn get_so set_so s) (fun _ => I).
Proof.
  intros s. unfold stdout_writefn. eapply mspecL_seq; [apply rd_so_L|]. intros so.
  eapply mspecL_seq; [| intros u; apply stdout_stdio_write_L].
  apply mspecL_if; intros _; [| apply mspecL_ret; auto].
  eapply mspecL_seq; [apply upd_so_L|]. intros u.
  eapply mspecL_bind; [apply Hio|]. intros [e|v]; [apply upd_so_L| apply mspecL_munr].
Qed.

Lemma stdout_towrite_L : mspecL B I (stdout_towrite get_so set_so) (fun _ => I).
Proof. unfold stdout_towrite. apply upd_so_L. Qed.

Lemma stdout_fwritex_L : forall s, mspecL B I (stdout_fwritex get_so set_so s) (fun _ => I).
Proof.
  intros s. unfold stdout_fwritex. eapply mspecL_seq; [apply stdout_towrite_L|]. intros u.
  eapply mspecL_seq; [apply rd_so_L|]. intros so.
  apply mspecL_if; intros _; [apply stdout_writefn_L|].
  apply mspecL_if; intros _; [| apply upd_so_L].
  eapply mspecL_seq; [| intros u'; apply upd_so_L].
  apply mspecL_if; intros _; [apply stdout_writefn_L| apply mspecL_ret; auto].
Qed.

Lemma out_pieces_L : forall ps, mspecL B I (out_pieces get_so set_so ps) (fun _ => I).
Proof.
  induction ps as [|p ps IH]; cbn [out_pieces]; [apply mspecL_ret; auto|].
  eapply mspecL_seq; [apply stdout_fwritex_L| intros u; exact IH].
Qed.

Lemma stdout_vprintf_L : forall ps, mspecL B I (stdout_vprintf get_so set_so ps) (fun _ => I).
Proof. intros ps. unfold stdout_vprintf. eapply mspecL_seq; [apply stdout_towrite_L| intros u; apply out_pieces_L]. Qed.

Lemma stdout_exit_flush_L : mspecL B I (stdout_exit_flush get_so set_so) (fun _ => I).
Proof.
  unfold stdout_exit_flush. eapply mspecL_seq; [apply rd_so_L|]. intros so.
  apply mspecL_if; intros _; [apply stdout_writefn_L| apply mspecL_ret; auto].
Qed.

Lemma stderr_pieces_L : forall ps buf, mspecL B I (stderr_pieces (St:=St) buf ps) (fun _ => I).
Proof.
  induction ps as [|p ps IH]; intros buf; cbn [stderr_pieces]; [apply mspecL_ret; auto|].
  apply mspecL_if; intros _; [| apply IH].
  eapply mspecL_seq; [apply stdio_writev_L| intros u; apply IH].
Qed.

Lemma stderr_fprintf_L : forall ps, mspecL B I (stderr_fprintf (St:=St) ps) (fun _ => I).
Proof. intros ps. unfold stderr_fprintf. eapply mspecL_seq; [apply stderr_pieces_L|]. intros buf. apply stdio_writev_L. Qed.

Lemma stderr_fwrite_L : forall s, mspecL B I (stderr_fwrite (St:=St) s) (fun _ => I).
Proof. intros s. unfold stderr_fwrite. apply mspecL_if; intros _; [apply stdio_writev_L| apply mspecL_ret; auto]. Qed.

Lemma s_diag_L : forall d, mspecL B I (s_diag d) (fun _ => I).
Proof. intros d. destruct d; cbn [s_diag]; first [apply stderr_fprintf_L | apply stderr_fwrite_L]. Qed.
End StdioL.

Section StartupL.
Variable B : Z.
Variable I : assn PState.
Hypothesis I_minv : forall s mo, I s mo -> minv mo /\ m_halted mo = None.
Hypothesis I_fds : forall s mo mo', I s mo -> m_vmmaps mo' = m_vmmaps mo -> minv mo' -> m_halted mo' = None -> m_kernel mo' = m_kernel mo -> I s mo'. (*                TRIAL sem727: + kernel *)
Hypothesis I_live : forall s mo, I s mo -> live mo <= B.


End StartupL.
