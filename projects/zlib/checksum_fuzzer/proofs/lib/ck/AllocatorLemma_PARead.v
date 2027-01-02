(* SPDX-License-Identifier: MIT *)
(* 4 modules, each named after the file that it was; other files name them AllocatorLemma_PARead.<module>. What they
   hold:
   - definitions, statements and proofs about the program over any allocator that meets the allocator laws: PARead,
     PALoop, PAStdio, PAModel. *)
From Stdlib Require ZArith.ZArith Lists.List micromega.Lia Bool.Bool Sorting.Permutation Strings.String Strings.Ascii.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.Fs LinuxProcessSem.State LinuxProcessSem.Run LinuxProcessSem.Sys.Fs.Namei.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require ITree Nodes Decode
  MachineSteps_MStateAndPropExec.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Prelim Monad Stdio
  ProgramModel Driver ProgA.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require PATot OTraces OModel AllocatorLemma_PASemAndPALaws
  AllocatorLemma_PAMainAndPAPieces.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require ZArithSel.

Module PARead.
(** * PARead: [Driver.read_all] from the read loop

    [read_open_ok : read_open_stmt]: from the read loop's statement
    ([read_loop_stmt], module PALoop), the whole of [read_all], over any
    allocator with [AllocLaws]:
    - the open: refused with an errno (always possible), or a fresh
      descriptor from 3 up, for the directory "." or for a file of the
      file system ([open_sound], [open_err], [open_ok_step]);
    - the first 64 KiB block: the laws serve it;
    - for ".": the first read fails with EISDIR, and the driver writes the
      read-error diagnostic ([dir_loop]);
    - for a file: the read loop, then the close ([file_reach]).

    No axiom, no parameter, no unfinished proof. *)
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.Fs
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run.
Import ITree OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode.
Import Prelim OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad Stdio
  ProgramModel.Harness ProgramModel.Adapter Driver ProgA.
Import PATot OTraces OModel AllocatorLemma_PASemAndPALaws.PASem AllocatorLemma_PASemAndPALaws.PALaws
  AllocatorLemma_PAMainAndPAPieces.PAPieces AllocatorLemma_PAMainAndPAPieces.PAMain.
Import ListNotations.
Import ITree.Exc.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Open Scope Z_scope.

(** ** Rules for one outcome *)

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(LiaTuning.lia_tuned).
Section Gen.
Context {St : Type}.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable Phi : node -> Model -> Prop.

Lemma mx_seq : forall {R1 R2} (m : Monad.M St R1) (k : R1 -> Monad.M St R2) s mo a s1 mo1 tr1 b s2 mo2 tr2 tr,
  mexact step Phi m s mo a s1 mo1 tr1 -> mexact step Phi (k a) s1 mo1 b s2 mo2 tr2 -> tr = tr1 ++ tr2 ->
  mexact step Phi (mbind m k) s mo b s2 mo2 tr.
Proof using St step Phi. ltac2:(PinC.pin_clear [@St; @step; @Phi]). intros R1 R2 m k s mo a s1 mo1 tr1 b s2 mo2 tr2 tr
  H1 H2 ->. eapply mexact_bind; eassumption. Qed.

Lemma mx_seq0 : forall {R1 R2} (m : Monad.M St R1) (k : R1 -> Monad.M St R2) s mo a s1 mo1 b s2 mo2 tr,
  mexact step Phi m s mo a s1 mo1 [] -> mexact step Phi (k a) s1 mo1 b s2 mo2 tr ->
  mexact step Phi (mbind m k) s mo b s2 mo2 tr.
Proof using St step Phi. ltac2:(PinC.pin_clear [@St; @step; @Phi]). intros R1 R2 m k s mo a s1 mo1 b s2 mo2 tr H1 H2.
  exact (mx_seq m k s mo a s1 mo1 [] b s2 mo2 tr tr H1 H2 eq_refl). Qed.

Lemma mreach_seq : forall {R1 R2} (m : Monad.M St R1) (k : R1 -> Monad.M St R2) s mo a s1 mo1 tr1 b s2 mo2 tr2 tr,
  mreach step m s mo a s1 mo1 tr1 -> mreach step (k a) s1 mo1 b s2 mo2 tr2 -> tr = tr1 ++ tr2 ->
  mreach step (mbind m k) s mo b s2 mo2 tr.
Proof using St step. ltac2:(PinC.pin_clear [@St; @step]). intros R1 R2 m k s mo a s1 mo1 tr1 b s2 mo2 tr2 tr H1 H2 ->.
  eapply mreach_bind; eassumption. Qed.

(** A node with one answer. *)
Lemma mx_sys : forall {R} n (dec : resp -> option R) (s : St) mo a mo1 tr rsp0,
  (forall code mo', ~ nexit n mo code mo') ->
  (forall rsp mo' evs, step n mo rsp mo' evs -> dec rsp = Some a /\ mo' = mo1 /\ evs = tr) ->
  step n mo rsp0 mo1 tr -> dec rsp0 = Some a ->
  mexact step Phi (msys n dec) s mo a s mo1 tr.
Proof using St step Phi. ltac2:(PinC.pin_clear [@St; @step; @Phi]).
  intros R n dec s mo a mo1 tr rsp0 Hx Hs H0 Hd. split.
  - apply msound_sys.
    + intros rsp mo' evs H. destruct (Hs _ _ _ H) as (E & -> & ->). exists a.
      split; [exact E|]. repeat split.
    + intros code mo' H. destruct (Hx _ _ H).
  - eapply mreach_sys; eassumption.
Qed.

(** A loop whose first turn ends it. *)
Lemma mx_loop_done : forall {Xs R} fuel (body : Xs -> Monad.M St (Xs + R)) x (s : St) mo v s1 mo1 tr1,
  mexact step Phi (body x) s mo (inr v) s1 mo1 tr1 -> mexact step Phi (mloop (S fuel) body x) s mo v s1 mo1 tr1.
Proof using St step Phi. ltac2:(PinC.pin_clear [@St; @step; @Phi]).
  intros Xs R fuel body x s mo v s1 mo1 tr1 [H1 H2]. split.
  - apply msound_loop_S. eapply msound_conseq; [exact H1| |intros ? []].
    intros r s' mo' tr (-> & -> & -> & ->). cbv beta iota. repeat split.
  - apply mreach_loop_done. exact H2.
Qed.
End Gen.

(** ** Paths, descriptors, the open *)

Lemma u8_bytes : forall (p : list byte), map (Z_to_bv 8) (map bv_unsigned p) = p.
Proof. intros p. exact (to_bytes_u8 p). Qed.

Lemma lt64 : forall z, z <= 4096 -> z < 2 ^ 64.
Proof. intros z Hz. apply Z.le_lt_trans with 4096; [exact Hz| reflexivity]. Qed.

Lemma lbe_path_eqb : forall p q, list_byte_eqb p q = Fs.path_eqb p q.
Proof. induction p as [|a p IH]; intros [|b q]; cbn; rewrite ?IH; reflexivity. Qed.

Lemma lbe_true : forall p q, list_byte_eqb p q = true -> p = q.
Proof.
  induction p as [|a p IH]; intros [|b q] H; cbn in H; try discriminate H.
  - reflexivity.
  - apply andb_prop in H as [H1 H2]. apply bv_eqb_eq in H1. subst b. f_equal. apply IH. exact H2.
Qed.

Lemma path_file_lookup : forall p fs d, path_file p fs = Some d -> fs_lookup fs p = Some d.
Proof.
  intros p fs d. unfold path_file.
  destruct (4096 <=? length p)%nat; [discriminate|].
  destruct (list_byte_eqb p []); [discriminate|].
  destruct (list_byte_eqb p dot_path); [discriminate| auto].
Qed.

Lemma w_ne : forall (w : word) z, 3 <= bv_unsigned w -> 0 <= z <= 2 -> bv_eqb w (Z_to_bv 64 z) = false.
Proof.
  intros w z Hw Hz. destruct (bv_eqb w (Z_to_bv 64 z)) eqn:E; [|reflexivity].
  apply bv_eqb_eq in E. subst w. rewrite MachineSteps_MStateAndPropExec.MState.unsigned_lit in Hw by (split; [lia| apply
    lt64; lia]). lia.
Qed.

Lemma alloc_fd_range' : forall fds, fds012 fds -> fd_lookup fds (alloc_fd fds) = None ->
  3 <= bv_unsigned (alloc_fd fds) <= 4096.
Proof.
  intros fds H012 Hfree. pose proof (Open.alloc_fd_le fds) as Hle.
  assert (H : forall z, 0 <= z <= 2 -> bv_unsigned (alloc_fd fds) <> z).
  { intros z Hz E. apply (H012 z Hz). rewrite <- E, Z_to_bv_bv_unsigned. exact Hfree. }
  destruct (bv_unsigned_in_range 64 (alloc_fd fds)) as [H0 _].
  pose proof (H 0 ltac:(lia)). pose proof (H 1 ltac:(lia)). pose proof (H 2 ltac:(lia)). lia.
Qed.

Lemma dec_open_fd : forall w : word, 3 <= bv_unsigned w <= 4096 -> dec_open (eff0 w) = Some (SVal (bv_unsigned w)).
Proof.
  intros w Hw. unfold dec_open, eff0. rewrite <- (Z_to_bv_bv_unsigned _ w) at 1.
  apply (dec_plain_val _ []).
  - split; [lia| apply Z.le_trans with 4096; [lia| apply Z.leb_le; reflexivity]].
  - apply andb_true_intro; split; apply Z.leb_le; lia.
Qed.

Lemma ins_facts : forall mo (w : word) ent, 3 <= bv_unsigned w -> fds012 (m_fds mo) ->
  m_fs (with_fds (fd_insert (m_fds mo) w ent) mo) = m_fs mo
  /\ fds012 (m_fds (with_fds (fd_insert (m_fds mo) w ent) mo))
  /\ fd_lookup (m_fds (with_fds (fd_insert (m_fds mo) w ent) mo)) w = Some ent.
Proof.
  intros mo w ent Hw H012. split; [reflexivity|]. split.
  - intros z Hz. change (m_fds (with_fds (fd_insert (m_fds mo) w ent) mo)) with (fd_insert (m_fds mo) w ent). rewrite fd_lookup_insert, (w_ne w z Hw Hz). apply H012; exact Hz.
  - change (m_fds (with_fds (fd_insert (m_fds mo) w ent) mo)) with (fd_insert (m_fds mo) w ent). rewrite fd_lookup_insert. replace (bv_eqb w w) with true by (symmetry; apply bv_eqb_eq; reflexivity). reflexivity.
Qed.

Lemma rem_facts : forall mo (w : word), 3 <= bv_unsigned w -> fds012 (m_fds mo) ->
  m_fs (with_fds (fd_remove (m_fds mo) w) mo) = m_fs mo
  /\ fds012 (m_fds (with_fds (fd_remove (m_fds mo) w) mo)).
Proof.
  intros mo w Hw H012. split; [reflexivity|].
  intros z Hz. change (m_fds (with_fds (fd_remove (m_fds mo) w) mo)) with (fd_remove (m_fds mo) w). rewrite fd_lookup_remove, (w_ne w z Hw Hz). apply H012; exact Hz.
Qed.

(** What an open does, on a path that is not "..". *)
Definition open_post (path : list byte) (mo : Model) (a : sret) (mo' : Model) : Prop :=
  match a with
  | SErr _ => mo' = mo
  | SVal fd => 3 <= fd <= 4096 /\
      exists ent, mo' = with_fds (fd_insert (m_fds mo) (Z_to_bv 64 fd) ent) mo /\
        ((list_byte_eqb path dot_path = true /\ ent = FdDir)
         \/ (exists data, path_file path (m_fs mo) = Some data /\ ent = FdFile path (Z_to_bv 64 0)))
  end.

Lemma open_sound : forall path mo rsp mo' evs,
  fds012 (m_fds mo) -> Fs.path_eqb path Namei.dotdot_path = false ->
  nstep (NOpen path) mo rsp mo' evs ->
  evs = [] /\ exists a, dec_open rsp = Some a /\ open_post path mo a mo'.
Proof.
  intros path mo rsp mo' evs H012 Hdd [-> H]. split; [reflexivity|].
  assert (Herr : forall e, 1 <= e <= 4095 -> rsp = efferr e -> mo' = mo ->
            exists a, dec_open rsp = Some a /\ open_post path mo a mo').
  { intros e He -> ->. exists (SErr e). split; [apply (dec_plain_err _ []); exact He| reflexivity]. }
  assert (Hres : forall ent, open_result mo ent rsp mo' ->
            ((list_byte_eqb path dot_path = true /\ ent = FdDir)
             \/ (exists data, path_file path (m_fs mo) = Some data /\ ent = FdFile path (Z_to_bv 64 0))) ->
            exists a, dec_open rsp = Some a /\ open_post path mo a mo').
  { intros ent [(e & HIn & -> & ->) | (Hlk & -> & ->)] Hent.
    - apply (Herr e); [apply openat_errnos_range; exact HIn| reflexivity| reflexivity].
    - pose proof (alloc_fd_range' (m_fds mo) H012 Hlk) as Hr.
      exists (SVal (bv_unsigned (alloc_fd (m_fds mo)))). split; [apply dec_open_fd; exact Hr|].
      cbn [open_post]. split; [exact Hr|]. exists ent. rewrite Z_to_bv_bv_unsigned. split; [reflexivity| exact Hent]. }
  destruct (path_max <=? length path)%nat eqn:Emax.
  { destruct H as [-> ->]. apply (Herr ENAMETOOLONG); try reflexivity. unfold ENAMETOOLONG; lia. }
  destruct path as [|c p'].
  { destruct H as [-> ->]. apply (Herr ENOENT); try reflexivity. unfold ENOENT; lia. }
  destruct (Open.path_is_dirref (c :: p')) eqn:Edir.
  - apply (Hres FdDir H). left. split; [|reflexivity].
    unfold Open.path_is_dirref in Edir. rewrite Hdd, orb_false_r in Edir.
    rewrite lbe_path_eqb. exact Edir.
  - destruct (fs_lookup (m_fs mo) (c :: p')) as [data|] eqn:Efs.
    + apply (Hres _ H). right. exists data. split; [|reflexivity].
      unfold path_file.
      replace ((4096 <=? length (c :: p'))%nat) with false by (symmetry; exact Emax).
      change (list_byte_eqb (c :: p') []) with false.
      replace (list_byte_eqb (c :: p') dot_path) with false; [exact Efs|].
      symmetry. unfold Open.path_is_dirref in Edir. rewrite Hdd, orb_false_r in Edir.
      rewrite lbe_path_eqb. exact Edir.
    + destruct H as [-> ->]. apply (Herr ENOENT); try reflexivity. unfold ENOENT; lia.
Qed.

(** Every open may be refused. *)
Lemma open_err : forall path mo, exists e, 1 <= e <= 4095 /\ nstep (NOpen path) mo (efferr e) mo [].
Proof.
  intros path mo.
  assert (Hne : exists e, In e Open.openat_errnos).
  { destruct Open.openat_errnos as [|e0 l] eqn:E; [vm_compute in E; discriminate E| exists e0; left; reflexivity]. }
  destruct Hne as (e0 & Hin). pose proof (openat_errnos_range e0 Hin) as Hr0.
  assert (Hor : forall ent, open_result mo ent (efferr e0) mo) by (intros ent; left; exists e0; auto).
  cbn [nstep].
  destruct (path_max <=? length path)%nat.
  { exists ENAMETOOLONG. split; [unfold ENAMETOOLONG; lia| auto]. }
  destruct path as [|c p'].
  { exists ENOENT. split; [unfold ENOENT; lia| auto]. }
  destruct (Open.path_is_dirref (c :: p')).
  { exists e0. split; [exact Hr0| split; [reflexivity| apply Hor]]. }
  destruct (fs_lookup (m_fs mo) (c :: p')).
  { exists e0. split; [exact Hr0| split; [reflexivity| apply Hor]]. }
  exists ENOENT. split; [unfold ENOENT; lia| auto].
Qed.

(** An open that succeeds. *)
Lemma open_ok_step : forall path mo ent,
  (path_max <=? length path)%nat = false -> path <> [] ->
  (if Open.path_is_dirref path then ent = FdDir
   else exists d, fs_lookup (m_fs mo) path = Some d /\ ent = FdFile path (Z_to_bv 64 0)) ->
  fd_lookup (m_fds mo) (alloc_fd (m_fds mo)) = None ->
  nstep (NOpen path) mo (eff0 (alloc_fd (m_fds mo))) (with_fds (fd_insert (m_fds mo) (alloc_fd (m_fds mo)) ent) mo) [].
Proof.
  intros path mo ent Hmax Hne Hent Hf. cbn [nstep]. split; [reflexivity|]. rewrite Hmax.
  destruct path as [|c p']; [congruence|].
  destruct (Open.path_is_dirref (c :: p')).
  - subst ent. cbv beta iota. right. cbv zeta. split; [exact Hf| split; reflexivity].
  - destruct Hent as (d & Hd & ->). rewrite Hd. cbv beta iota. right. cbv zeta. split; [exact Hf| split; reflexivity].
Qed.

(** The close. *)
Lemma close_sound : forall fd mo rsp mo' evs, 3 <= fd <= 4096 -> fds012 (m_fds mo) ->
  nstep (NClose fd) mo rsp mo' evs ->
  evs = [] /\ exists a, dec_close rsp = Some a /\ m_fs mo' = m_fs mo /\ fds012 (m_fds mo').
Proof.
  intros fd mo rsp mo' evs Hfd H012 H. apply nstep_dec_close in H. destruct H as (-> & a & Hd & Ha).
  split; [reflexivity|]. exists a. split; [exact Hd|].
  destruct a as [e|v].
  - destruct Ha as (_ & -> & _). auto.
  - destruct Ha as (_ & _ & ->). apply rem_facts; [|exact H012].
    rewrite MachineSteps_MStateAndPropExec.MState.unsigned_lit by (split; [lia| apply lt64; lia]). lia.
Qed.

Lemma close_step : forall fd mo, 3 <= fd <= 4096 -> fd_lookup (m_fds mo) (Z_to_bv 64 fd) <> None ->
  exists rsp a, nstep (NClose fd) mo rsp (with_fds (fd_remove (m_fds mo) (Z_to_bv 64 fd)) mo) []
                /\ dec_close rsp = Some a.
Proof.
  intros fd mo Hfd Hlk.
  assert (H : nstep (NClose fd) mo (eff0 (Z_to_bv 64 0)) (with_fds (fd_remove (m_fds mo) (Z_to_bv 64 fd)) mo) []).
  { cbn [nstep]. split; [reflexivity|]. split; [split; [lia| apply Z.le_lt_trans with 4096; [lia| reflexivity]]|].
    destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)); [split; reflexivity| congruence]. }
  exists (eff0 (Z_to_bv 64 0)). destruct (nstep_dec_close _ _ _ _ _ H) as (_ & a & Hd & _). exists a. auto.
Qed.

Lemma READ_FUEL_S : READ_FUEL = S (Z.to_nat (OModel.MAX_INPUT + 15)).
Proof.
  unfold READ_FUEL. rewrite <- Z2Nat.inj_succ by (unfold OModel.MAX_INPUT; lia).
  f_equal; unfold OModel.MAX_INPUT, MAX_INPUT; reflexivity.
Qed.

Lemma CKq_0 : forall q, CKq q 0 = 65536 + q.
Proof. intros q. unfold CKq. change (Z.of_nat 0 + 1) with 1. change (2 ^ 1 - 1) with 1. ring. Qed.

(** ** [read_all] *)

Section Read.
Variable SS : stdio_stmt.
Variable RL : read_loop_stmt.
Variable A : AAlloc.
Variable step2 : node -> Model -> resp -> Model -> list event -> Prop.
Variable Phi2 : node -> Model -> Prop.
Variable K : AllocLaws A step2 Phi2.

Local Notation St := (ASt A).

Lemma D : forall d (s : St) mo, diag_small d ->
  mexact step2 Phi2 (io_diag (ioA A) d) s mo tt s mo (W 2 (to_bytes (diag_bytes d))).
Proof using SS A step2 Phi2 K. ltac2:(PinC.pin_clear [@SS; @A; @step2; @Phi2; @K]). exact (S_diag SS A step2 Phi2 K).
  Qed.

Lemma io2 : forall n mo r mo' e, drv_node n -> (step2 n mo r mo' e <-> nstep n mo r mo' e).
Proof using A step2 Phi2 K. ltac2:(PinC.pin_clear [@A; @step2; @Phi2; @K]). exact (@al_io A step2 Phi2 K). Qed.

Lemma AIio : forall Y s n mo r mo' e, drv_node n -> AI K Y s mo -> nstep n mo r mo' e -> AI K Y s mo'.
Proof using A step2 Phi2 K. ltac2:(PinC.pin_clear [@A; @step2; @Phi2; @K]). exact (@al_AI_io A step2 Phi2 K). Qed.

Lemma cost_first : forall s : St, al_cost K s <= 0 -> al_cost K s + 65536 + al_QOV K <= al_CMAX K.
Proof using A step2 Phi2 K. ltac2:(PinC.pin_clear [@A; @step2; @Phi2; @K]).
  intros s Hc. pose proof (@al_room A step2 Phi2 K) as Hr. pose proof (@al_QOV0 A step2 Phi2 K) as Hq.
  rewrite CKq_10 in Hr. unfold OModel.MAX_INPUT in Hr. lia.
Qed.

Lemma req_ok : 0 <= 65536 <= REQMAX.
Proof using . ltac2:(PinC.pin_clear []). unfold REQMAX. split; [lia| apply Z.leb_le; reflexivity]. Qed.

Lemma read_dir_x : forall rs fd count (s : St) mo, count = 65536 -> fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some FdDir ->
  mexact step2 Phi2 (msys (NRead fd rs count) (dec_read rs count)) s mo (RdErr EISDIR) s mo [].
Proof using A step2 Phi2 K. ltac2:(PinC.pin_clear [@A; @step2; @Phi2; @K]).
  intros rs fd count s mo -> Hlk.
  assert (Hs : forall rsp mo' evs, nstep (NRead fd rs 65536) mo rsp mo' evs ->
                 dec_read rs 65536 rsp = Some (RdErr EISDIR) /\ mo' = mo /\ evs = []).
  { intros rsp mo' evs H. apply nstep_dec_read in H; [| split; [lia| reflexivity]].
    destruct H as (-> & a & Hd & Ha). destruct a as [e|bs].
    - destruct Ha as (-> & [[_ E] | [-> _]]); [congruence| auto].
    - destruct Ha as (p & off & data & E & _). congruence. }
  assert (H0 : nstep (NRead fd rs 65536) mo (efferr EISDIR) mo []).
  { cbn [nstep]. split; [reflexivity|]. rewrite Hlk. split; reflexivity. }
  apply (mx_sys step2 Phi2 _ _ s mo (RdErr EISDIR) mo [] (efferr EISDIR)).
  - intros code mo' [].
  - intros rsp mo' evs H. apply io2 in H; [|exact I]. exact (Hs _ _ _ H).
  - apply io2; [exact I| exact H0].
  - exact (proj1 (Hs _ _ _ H0)).
Qed.

(** The directory ".": the first read fails, the diagnostic, [RdExit]. *)
Lemma dir_loop : forall rs fd (P : list Z) (q : aptr A) (s : St) mo,
  fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some FdDir -> diag_small (DReadError P) ->
  mexact step2 Phi2 (mloop READ_FUEL (read_loop_body (ioA A) (amalloc A) (afree A) rs fd P) (mkRd q 65536 [])) s mo
    RdExit s mo (W 2 (to_bytes (diag_bytes (DReadError P)))).
Proof using SS A step2 Phi2 K. ltac2:(PinC.pin_clear [@SS; @A; @step2; @Phi2; @K]).
  intros rs fd P q s mo Hlk Hd. rewrite READ_FUEL_S. apply mx_loop_done.
  unfold read_loop_body. cbv zeta.
  eapply mx_seq0; [apply mexact_ret|].
  cbv beta iota.
  eapply mx_seq0; [apply read_dir_x; [reflexivity| exact Hlk]|].
  cbv beta iota.
  eapply mx_seq with (tr2 := []); [apply D; exact Hd| apply mexact_ret| rewrite app_nil_r; reflexivity].
Qed.

(** A file of the file system: the open, the first block, the read loop
    and (when it ends with the contents) the close. *)
Lemma file_reach : forall rs path s mo data,
  Fs.path_eqb path Namei.dotdot_path = false -> AI K [] s mo -> fds_ok (m_fds mo) -> al_cost K s <= 0 ->
  path_file path (m_fs mo) = Some data ->
  tglob step2 Phi2 (read_all (ioA A) (amalloc A) (afree A) rs (map bv_unsigned path) s) mo ->
  exists r s3 mo3 tr3, mreach step2 (read_all (ioA A) (amalloc A) (afree A) rs (map bv_unsigned path)) s mo r s3 mo3 tr3
    /\ a_so A s3 = a_so A s /\ m_fs mo3 = m_fs mo /\ fds012 (m_fds mo3) /\
    match r with
    | RdExit => OModel.MAX_INPUT <= Z.of_nat (length data) /\ tr3 = W 2 msg_refused
    | RdDone buf content => Z.of_nat (length data) < OModel.MAX_INPUT /\ tr3 = [] /\ content = map bv_unsigned data
        /\ exists cap, AI K [(buf, cap)] s3 mo3 /\ al_cost K s3 <= CKq (al_QOV K) 10
    end.
Proof using SS RL A step2 Phi2 K. ltac2:(PinC.pin_clear [@SS; @RL; @A; @step2; @Phi2; @K]).
  intros rs path s mo data Hdd HA [H012 Hfree] Hc0 Hpf G.
  unfold read_all in G |- *. rewrite u8_bytes in G |- *.
  pose proof (alloc_fd_range' _ H012 Hfree) as Hw0.
  pose proof (path_file_lookup _ _ _ Hpf) as Hfl.
  assert (Hst : nstep (NOpen path) mo (eff0 (alloc_fd (m_fds mo)))
                  (with_fds (fd_insert (m_fds mo) (alloc_fd (m_fds mo)) (FdFile path (Z_to_bv 64 0))) mo) []).
  { unfold path_file in Hpf.
    destruct (4096 <=? length path)%nat eqn:E1; [discriminate|].
    destruct (list_byte_eqb path []) eqn:E2; [discriminate|].
    destruct (list_byte_eqb path dot_path) eqn:E3; [discriminate|].
    apply open_ok_step; [exact E1| intros ->; discriminate E2| |exact Hfree].
    replace (Open.path_is_dirref path) with false.
    - exists data. split; [exact Hfl| reflexivity].
    - unfold Open.path_is_dirref. rewrite Hdd, orb_false_r, <- lbe_path_eqb. symmetry. exact E3. }
  pose proof (AIio [] s (NOpen path) mo _ _ _ I HA Hst) as HA1.
  destruct (ins_facts mo (alloc_fd (m_fds mo)) (FdFile path (Z_to_bv 64 0)) ltac:(lia) H012) as (Hfs1 & H0121 & Hlk1).
  assert (R1 : mreach step2 (msys (NOpen path) dec_open) s mo (SVal (bv_unsigned (alloc_fd (m_fds mo)))) s
                 (with_fds (fd_insert (m_fds mo) (alloc_fd (m_fds mo)) (FdFile path (Z_to_bv 64 0))) mo) []).
  { apply (mreach_sys step2 _ _ s mo (eff0 (alloc_fd (m_fds mo))) _ [] _); [apply io2; [exact I| exact Hst]| apply dec_open_fd; exact Hw0]. }
  pose proof (tglob_bind_reach step2 Phi2 _ _ _ _ _ _ _ _ G R1) as G1. cbv beta iota in G1.
  pose proof (tglob_bind_first step2 Phi2 _ _ _ _ G1) as G2.
  destruct (mreach_malloc A step2 Phi2 K [] 65536 s _ HA1 ltac:(cbn [length]; lia) req_ok (cost_first s Hc0) G2)
    as (q & s2 & mo2 & R2 & HA2 & Hs2 & Hfds2 & Hfs2 & Hc2).
  pose proof (tglob_bind_reach step2 Phi2 _ _ _ _ _ _ _ _ G1 R2) as G3. cbv beta iota in G3.
  pose proof (tglob_bind_first step2 Phi2 _ _ _ _ G3) as G4.
  assert (Hlk2 : fd_lookup (m_fds mo2) (Z_to_bv 64 (bv_unsigned (alloc_fd (m_fds mo)))) = Some (FdFile path (Z_to_bv 64 0)))
    by (rewrite Z_to_bv_bv_unsigned, Hfds2; exact Hlk1).
  assert (Hfs2' : fs_lookup (m_fs mo2) path = Some data) by (rewrite Hfs2, Hfs1; exact Hfl).
  assert (H0122 : fds012 (m_fds mo2)) by (rewrite Hfds2; exact H0121).
  assert (Hc2' : al_cost K s2 <= CKq (al_QOV K) 0) by (rewrite CKq_0; lia).
  destruct (RL SS A step2 Phi2 K rs _ path data q s2 mo2 Hlk2 Hfs2' HA2 H0122 Hc2') as [_ L2].
  destruct (L2 G4) as (r & s3 & mo3 & tr3 & R3 & Hs3 & Hfs3 & H0123 & Hlk3 & Hr).
  destruct r as [|buf' content].
  - destruct Hr as (Hbig & ->).
    exists RdExit, s3, mo3, (W 2 msg_refused). split.
    + eapply mreach_seq; [exact R1| |].
      * cbv beta iota. eapply mreach_seq; [exact R2| |].
        -- cbv beta iota. eapply mreach_seq; [exact R3| apply mreach_ret| reflexivity].
        -- reflexivity.
      * cbn [app]. rewrite app_nil_r. reflexivity.
    + split; [congruence|]. split; [congruence|]. split; [exact H0123|]. split; [exact Hbig| reflexivity].
  - destruct Hr as (Hlt & -> & -> & cap & HA3 & Hc3).
    assert (Hfd : 3 <= bv_unsigned (alloc_fd (m_fds mo)) <= 4096) by exact Hw0.
    destruct (close_step _ mo3 Hfd Hlk3) as (rsp & a & Hcl & Hd).
    pose proof (AIio _ s3 (NClose (bv_unsigned (alloc_fd (m_fds mo)))) mo3 _ _ _ I HA3 Hcl) as HA4.
    destruct (rem_facts mo3 (Z_to_bv 64 (bv_unsigned (alloc_fd (m_fds mo))))
                ltac:(rewrite Z_to_bv_bv_unsigned; lia) H0123) as (Hfs4 & H0124).
    eexists (RdDone buf' (map bv_unsigned data)), s3, _, []. split.
    + eapply mreach_seq; [exact R1| |].
      * cbv beta iota. eapply mreach_seq; [exact R2| |].
        -- cbv beta iota. eapply mreach_seq; [exact R3| |].
           ++ cbv beta iota. eapply mreach_seq;
                [apply (mreach_sys step2 _ _ s3 mo3 rsp _ [] a); [apply io2; [exact I| exact Hcl]| exact Hd]
                | apply mreach_ret| reflexivity].
           ++ reflexivity.
        -- reflexivity.
      * reflexivity.
    + split; [congruence|]. split; [congruence|]. split; [exact H0124|].
      split; [exact Hlt|]. split; [reflexivity|]. split; [reflexivity|].
      exists cap. split; [exact HA4| exact Hc3].
Qed.

Lemma read_all_ok : read_all_facts A step2 Phi2 K.
Proof using SS RL A step2 Phi2 K. ltac2:(PinC.pin_clear [@SS; @RL; @A; @step2; @Phi2; @K]).
  intros rs path s mo Hlen Hdd HA [H012 Hfree] Hc0 c. subst c.
  assert (Hsm1 : diag_small (DCannotOpen (map bv_unsigned path))) by (cbn [diag_small]; rewrite zlength_u8; exact Hlen).
  assert (Hsm2 : diag_small (DReadError (map bv_unsigned path))) by (cbn [diag_small]; rewrite zlength_u8; exact Hlen).
  pose proof (cost_first s Hc0) as Hcost.
  split.
  - (* every path *)
    unfold read_all. rewrite u8_bytes.
    eapply msound_bind with
      (Q1 := fun a s1 mo1 tr1 => s1 = s /\ tr1 = [] /\ open_post path mo a mo1 /\ AI K [] s mo1)
      (X1 := fun _ => False); [| | intros ? []].
    + apply msound_sys; [| intros ? ? []].
      intros rsp mo' evs Hst. apply io2 in Hst; [|exact I].
      pose proof (AIio [] s (NOpen path) mo rsp mo' evs I HA Hst) as HA1.
      destruct (open_sound path mo rsp mo' evs H012 Hdd Hst) as (-> & a & Hd & Hp).
      exists a. split; [exact Hd|]. auto.
    + intros a s1 mo1 tr1 (-> & -> & Hp & HA1) _. destruct a as [e|fd]; cbv beta iota.
      * cbn [open_post] in Hp. subst mo1.
        destruct (D _ s mo Hsm1) as [D1 _].
        eapply msound_bind; [exact D1| | intros ? []].
        intros [] s2 mo2 tr2 (_ & -> & -> & ->) _. apply msound_ret. cbv beta. cbn [app].
        unfold rd_post. split; [reflexivity|]. split; [reflexivity|]. split; [exact H012|].
        exists (msg_cannot_open path). split; [left; reflexivity|].
        rewrite app_nil_r, diag_cannot_open. reflexivity.
      * destruct Hp as (Hfd & ent & -> & Hent).
        assert (Hw : 3 <= bv_unsigned (Z_to_bv 64 fd))
          by (rewrite MachineSteps_MStateAndPropExec.MState.unsigned_lit by (split; [lia| apply lt64; lia]); lia).
        destruct (ins_facts mo (Z_to_bv 64 fd) ent Hw H012) as (Hfs1 & H0121 & Hlk1).
        eapply msound_bind with
          (Q1 := fun b s2 mo2 tr2 => exists q, b = Some q /\ AI K [(q, 65536)] s2 mo2 /\ a_so A s2 = a_so A s
                   /\ m_fds mo2 = m_fds (with_fds (fd_insert (m_fds mo) (Z_to_bv 64 fd) ent) mo)
                   /\ m_fs mo2 = m_fs (with_fds (fd_insert (m_fds mo) (Z_to_bv 64 fd) ent) mo)
                   /\ al_cost K s2 <= CKq (al_QOV K) 0 /\ tr2 = [])
          (X1 := fun _ => False); [| | intros ? []].
        { apply (msound_malloc A step2 Phi2 K [] 65536 s _); [exact HA1| cbn [length]; lia| exact req_ok| exact Hcost|].
          intros q s2 mo2 H1 H2 H3 H4 H5 _. exists q.
          split; [reflexivity|]. split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|].
          split; [rewrite CKq_0; lia| reflexivity]. }
        intros b s2 mo2 tr2 (q & -> & HA2 & Hs2 & Hfds2 & Hfs2 & Hc2 & ->) _. cbv beta iota.
        assert (H0122 : fds012 (m_fds mo2)) by (rewrite Hfds2; exact H0121).
        destruct Hent as [(Hdot & ->) | (data & Hpf & ->)].
        -- assert (Hlk2 : fd_lookup (m_fds mo2) (Z_to_bv 64 fd) = Some FdDir) by (rewrite Hfds2; exact Hlk1).
           destruct (dir_loop rs fd (map bv_unsigned path) q s2 mo2 Hlk2 Hsm2) as [L1 _].
           eapply msound_bind; [exact L1| | intros ? []].
           intros r s3 mo3 tr3 (-> & -> & -> & ->) _. cbv beta iota. apply msound_ret. cbv beta. cbn [app].
           unfold rd_post. split; [exact Hs2|]. split; [congruence|]. split; [exact H0122|].
           exists (msg_read_error path). split; [right; left; split; [exact Hdot| reflexivity]|].
           rewrite app_nil_r, diag_read_error. reflexivity.
        -- assert (Hlk2 : fd_lookup (m_fds mo2) (Z_to_bv 64 fd) = Some (FdFile path (Z_to_bv 64 0)))
             by (rewrite Hfds2; exact Hlk1).
           assert (Hfs2' : fs_lookup (m_fs mo2) path = Some data)
             by (rewrite Hfs2, Hfs1; apply path_file_lookup; exact Hpf).
           destruct (RL SS A step2 Phi2 K rs fd path data q s2 mo2 Hlk2 Hfs2' HA2 H0122 Hc2) as [L1 _].
           eapply msound_bind; [exact L1| | intros ? []].
           intros r s3 mo3 tr3 (Hs3 & Hfs3 & H0123 & Hlk3 & Hr) _. destruct r as [|buf' content]; cbv beta iota.
           ++ destruct Hr as (Hbig & ->). apply msound_ret. cbv beta. cbn [app]. rewrite app_nil_r.
              unfold rd_post. split; [congruence|]. split; [congruence|]. split; [exact H0123|].
              exists msg_refused. split; [right; right; exists data; auto| reflexivity].
           ++ destruct Hr as (Hlt & -> & -> & cap & HA3 & Hc3).
              eapply msound_bind with
                (Q1 := fun _ s4 mo4 tr4 => s4 = s3 /\ tr4 = [] /\ AI K [(buf', cap)] s3 mo4
                         /\ m_fs mo4 = m_fs mo3 /\ fds012 (m_fds mo4))
                (X1 := fun _ => False); [| | intros ? []].
              { apply msound_sys; [| intros ? ? []].
                intros rsp mo4 evs Hst. apply io2 in Hst; [|exact I].
                pose proof (AIio _ s3 (NClose fd) mo3 rsp mo4 evs I HA3 Hst) as HA4.
                destruct (close_sound fd mo3 rsp mo4 evs Hfd H0123 Hst) as (-> & a & Hd & Hfs4 & H0124).
                exists a. split; [exact Hd|]. auto. }
              intros u s4 mo4 tr4 (-> & -> & HA4 & Hfs4 & H0124) _. apply msound_ret. cbv beta. cbn [app].
              unfold rd_post. split; [congruence|]. split; [congruence|]. split; [exact H0124|].
              split; [reflexivity|]. split; [exists data; auto|]. exists cap. auto.
  - (* the outcomes are reached *)
    intros G. split.
    + intros msg [-> | [(Hdot & ->) | (data & Hpf & Hbig & ->)]].
      * (* the open refused *)
        unfold read_all. rewrite u8_bytes.
        destruct (open_err path mo) as (e & He & Hst).
        destruct (D _ s mo Hsm1) as [_ DR].
        exists s, mo. split.
        -- eapply mreach_seq.
           ++ apply (mreach_sys step2 _ _ s mo (efferr e) mo [] (SErr e));
                [apply io2; [exact I| exact Hst]| apply (dec_plain_err _ []); exact He].
           ++ cbv beta iota. eapply mreach_seq; [exact DR| apply mreach_ret| reflexivity].
           ++ cbn [app]. rewrite app_nil_r, diag_cannot_open. reflexivity.
        -- unfold rd_post. split; [reflexivity|]. split; [reflexivity|]. split; [exact H012|].
           exists (msg_cannot_open path). split; [left; reflexivity| reflexivity].
      * (* the directory "." *)
        unfold read_all in G |- *. rewrite u8_bytes in G |- *.
        pose proof (alloc_fd_range' _ H012 Hfree) as Hw0.
        assert (Hst : nstep (NOpen path) mo (eff0 (alloc_fd (m_fds mo)))
                        (with_fds (fd_insert (m_fds mo) (alloc_fd (m_fds mo)) FdDir) mo) []).
        { apply lbe_true in Hdot. subst path.
          apply open_ok_step; [reflexivity| unfold dot_path; discriminate| |exact Hfree].
          replace (Open.path_is_dirref dot_path) with true by (vm_compute; reflexivity). reflexivity. }
        pose proof (AIio [] s (NOpen path) mo _ _ _ I HA Hst) as HA1.
        destruct (ins_facts mo (alloc_fd (m_fds mo)) FdDir ltac:(lia) H012) as (Hfs1 & H0121 & Hlk1).
        assert (R1 : mreach step2 (msys (NOpen path) dec_open) s mo (SVal (bv_unsigned (alloc_fd (m_fds mo)))) s
                       (with_fds (fd_insert (m_fds mo) (alloc_fd (m_fds mo)) FdDir) mo) []).
        { apply (mreach_sys step2 _ _ s mo (eff0 (alloc_fd (m_fds mo))) _ [] _); [apply io2; [exact I| exact Hst]| apply dec_open_fd; exact Hw0]. }
        pose proof (tglob_bind_reach step2 Phi2 _ _ _ _ _ _ _ _ G R1) as G1. cbv beta iota in G1.
        pose proof (tglob_bind_first step2 Phi2 _ _ _ _ G1) as G2.
        destruct (mreach_malloc A step2 Phi2 K [] 65536 s _ HA1 ltac:(cbn [length]; lia) req_ok Hcost G2)
          as (q & s2 & mo2 & R2 & HA2 & Hs2 & Hfds2 & Hfs2 & Hc2).
        assert (Hlk2 : fd_lookup (m_fds mo2) (Z_to_bv 64 (bv_unsigned (alloc_fd (m_fds mo)))) = Some FdDir)
          by (rewrite Z_to_bv_bv_unsigned, Hfds2; exact Hlk1).
        destruct (dir_loop rs _ (map bv_unsigned path) q s2 mo2 Hlk2 Hsm2) as [_ R3].
        exists s2, mo2. split.
        -- eapply mreach_seq; [exact R1| |].
           ++ cbv beta iota. eapply mreach_seq; [exact R2| |].
              ** cbv beta iota. eapply mreach_seq; [exact R3| apply mreach_ret| reflexivity].
              ** reflexivity.
           ++ cbn [app]. rewrite app_nil_r, diag_read_error. reflexivity.
        -- unfold rd_post. split; [exact Hs2|]. split; [congruence|]. split; [rewrite Hfds2; exact H0121|].
           exists (msg_read_error path). split; [right; left; split; [exact Hdot| reflexivity]| reflexivity].
      * (* a file of 64 MiB or more *)
        destruct (file_reach rs path s mo data Hdd HA (conj H012 Hfree) Hc0 Hpf G)
          as (r & s3 & mo3 & tr3 & R & Hs3 & Hfs3 & H0123 & Hr).
        destruct r as [|buf content].
        -- destruct Hr as (_ & ->). exists s3, mo3. split; [exact R|].
           unfold rd_post. split; [exact Hs3|]. split; [exact Hfs3|]. split; [exact H0123|].
           exists msg_refused. split; [right; right; exists data; auto| reflexivity].
        -- destruct Hr as (Hlt & _). lia.
    + intros content (data & Hpf & Hlt & ->).
      destruct (file_reach rs path s mo data Hdd HA (conj H012 Hfree) Hc0 Hpf G)
        as (r & s3 & mo3 & tr3 & R & Hs3 & Hfs3 & H0123 & Hr).
      destruct r as [|buf content'].
      * destruct Hr as (Hbig & _). lia.
      * destruct Hr as (_ & -> & -> & cap & HA3 & Hc3).
        exists buf, s3, mo3. split; [exact R|].
        unfold rd_post. split; [exact Hs3|]. split; [exact Hfs3|]. split; [exact H0123|].
        split; [reflexivity|]. split; [exists data; auto|]. exists cap. auto.
Qed.

End Read.

Theorem read_open_ok : read_open_stmt.
Proof. intros RL SS A step2 Phi2 K. exact (read_all_ok SS RL A step2 Phi2 K). Qed.
End PARead.

Module PALoop.
(** * PALoop: the read loop of [Driver.read_all]

    [read_loop_ok : read_loop_stmt]: on an open regular file, over any
    allocator with [AllocLaws], the loop reads the file in pieces of at
    most 64 KiB into a block that doubles when full, from 64 KiB up to
    64 MiB ([body_spec], one turn; [loop_spec], the loop).  The invariant
    [INV]: the block holds the first [n] bytes of the file, the descriptor
    is at offset [n], the block is [cap_of k] bytes, the cost is at most
    [CKq QOV k].  The loop ends at the end of the file (the contents), or
    when a full 64 MiB block meets more of the file (the refusal).  Each
    turn that does not end reads a byte or more, so the fuel suffices.

    No axiom, no parameter, no unfinished proof. *)
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool Stdlib.Sorting.Permutation.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.Fs
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run.
Import ITree OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode.
Import Prelim OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad Stdio
  ProgramModel.Harness ProgramModel.Adapter Driver ProgA.
Import PATot OTraces OModel AllocatorLemma_PASemAndPALaws.PASem AllocatorLemma_PASemAndPALaws.PALaws
  AllocatorLemma_PAMainAndPAPieces.PAPieces AllocatorLemma_PAMainAndPAPieces.PAMain PARead.
Import ListNotations.
Import ITree.Exc.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Open Scope Z_scope.

(** ** A loop, one turn at a time *)

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(LiaTuning.lia_tuned).
Section Gen.
Context {St : Type}.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable Phi : node -> Model -> Prop.

Lemma mspec_loop_S : forall {Xs R} fuel (body : Xs -> Monad.M St (Xs + R)) x s mo
    (P : Xs + R -> St -> Model -> list event -> Prop) (Q : R -> St -> Model -> list event -> Prop),
  mspec step Phi (body x) s mo P ->
  (forall x' s' mo' tr, P (inl x') s' mo' tr ->
     mspec step Phi (mloop fuel body x') s' mo' (fun v s2 mo2 tr2 => Q v s2 mo2 (tr ++ tr2))) ->
  (forall v s' mo' tr, P (inr v) s' mo' tr -> Q v s' mo' tr) ->
  mspec step Phi (mloop (S fuel) body x) s mo Q.
Proof using St step Phi. ltac2:(PinC.pin_clear [@St; @step; @Phi]).
  intros Xs R fuel body x s mo P Q H Hl Hr. cbn [mloop].
  eapply mspec_bind; [exact H|].
  intros [x'|v] s1 mo1 tr1 HP _; cbv beta iota.
  - exact (Hl _ _ _ _ HP).
  - apply mspec_ret. rewrite app_nil_r. exact (Hr _ _ _ _ HP).
Qed.
End Gen.

(** ** Lists, sizes, costs *)

Lemma firstn_add' : forall {T} n m (l : list T), firstn (n + m) l = firstn n l ++ firstn m (skipn n l).
Proof.
  induction n as [|n IH]; intros m [|a l]; cbn; try reflexivity.
  - rewrite firstn_nil. reflexivity.
  - f_equal. apply IH.
Qed.

Lemma prefix_step : forall {T} n w (l : list T),
  firstn n l ++ firstn w (skipn n l) = firstn (n + length (firstn w (skipn n l))) l.
Proof.
  intros T n w l. rewrite firstn_add'. f_equal.
  rewrite length_firstn.
  destruct (Nat.le_ge_cases w (length (skipn n l))) as [H|H].
  - rewrite Nat.min_l by exact H. reflexivity.
  - rewrite Nat.min_r by exact H.
    assert (E : firstn w (skipn n l) = skipn n l) by (apply firstn_all2; exact H).
    rewrite E. symmetry. apply firstn_all.
Qed.

Lemma eof : forall {T} n w (l : list T), (1 <= w)%nat -> length (firstn w (skipn n l)) = 0%nat -> (length l <= n)%nat.
Proof. intros T n w l Hw H. rewrite length_firstn, length_skipn in H. lia. Qed.

Lemma fread : forall data n w, 0 <= n < 2 ^ 64 -> 0 <= w < 2 ^ 64 ->
  file_read data (Z_to_bv 64 n) (Z_to_bv 64 w) = firstn (Z.to_nat w) (skipn (Z.to_nat n) data).
Proof.
  intros data n w Hn Hw. rewrite file_read_unguarded. unfold word_to_nat.
  rewrite !MachineSteps_MStateAndPropExec.MState.unsigned_lit by assumption. reflexivity.
Qed.

Definition cap_of (k : nat) : Z := 65536 * 2 ^ Z.of_nat k.

Lemma cap_pos : forall k, 0 < cap_of k.
Proof. intros k. unfold cap_of. pose proof (Z.pow_pos_nonneg 2 (Z.of_nat k) ltac:(lia) ltac:(lia)). lia. Qed.

Lemma cap_S : forall k, cap_of (S k) = cap_of k * 2.
Proof. intros k. unfold cap_of. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. ring. Qed.

Lemma cap_10 : cap_of 10 = 67108864.
Proof. reflexivity. Qed.

Lemma cap_le : forall k, (k <= 10)%nat -> cap_of k <= 67108864.
Proof.
  intros k Hk. unfold cap_of. assert (H : 2 ^ Z.of_nat k <= 2 ^ 10) by (apply Z.pow_le_mono_r; lia).
  change (2 ^ 10) with 1024 in H. lia.
Qed.

Lemma CKq_S : forall q k, CKq q (S k) = CKq q k + cap_of (S k) + q.
Proof.
  intros q k. unfold CKq, cap_of. rewrite Nat2Z.inj_succ, <- Z.add_1_r.
  rewrite (Z.pow_add_r 2 (Z.of_nat k + 1) 1) by lia. change (2 ^ 1) with 2. ring.
Qed.

Lemma CKq_mono : forall q k j, 0 <= q -> (k <= j)%nat -> CKq q k <= CKq q j.
Proof.
  intros q k j Hq Hkj. induction Hkj as [|j Hkj IH]; [lia|].
  rewrite CKq_S. pose proof (cap_pos (S j)). lia.
Qed.

Lemma req_le : forall x, 0 <= x <= 67108864 -> 0 <= x <= REQMAX.
Proof. intros x Hx. unfold REQMAX. split; [lia| apply Z.le_trans with 67108864; [lia| apply Z.leb_le; reflexivity]]. Qed.

Lemma READ_FUEL_Z : Z.of_nat READ_FUEL = 67108864 + 16.
Proof. unfold READ_FUEL. rewrite Z2Nat.id; [reflexivity| unfold Driver.MAX_INPUT; lia]. Qed.

(** ** The loop on one file *)

Section Loop.
Variable SS : stdio_stmt.
Variable A : AAlloc.
Variable step2 : node -> Model -> resp -> Model -> list event -> Prop.
Variable Phi2 : node -> Model -> Prop.
Variable K : AllocLaws A step2 Phi2.
Variables (rs fd : Z) (path data : list byte) (s0 : ASt A) (mo0 : Model).
Hypothesis Hfs0 : fs_lookup (m_fs mo0) path = Some data.

Local Notation St := (ASt A).
Local Notation body := (read_loop_body (ioA A) (amalloc A) (afree A) rs fd (map bv_unsigned path)).

Lemma Dl : forall d (s : St) mo, diag_small d ->
  mexact step2 Phi2 (io_diag (ioA A) d) s mo tt s mo (W 2 (to_bytes (diag_bytes d))).
Proof using SS A step2 Phi2 K. ltac2:(PinC.pin_clear [@SS; @A; @step2; @Phi2; @K]). exact (S_diag SS A step2 Phi2 K).
  Qed.

Lemma iol : forall n mo r mo' e, drv_node n -> (step2 n mo r mo' e <-> nstep n mo r mo' e).
Proof using A step2 Phi2 K. ltac2:(PinC.pin_clear [@A; @step2; @Phi2; @K]). exact (@al_io A step2 Phi2 K). Qed.

Lemma AIl : forall Y s n mo r mo' e, drv_node n -> AI K Y s mo -> nstep n mo r mo' e -> AI K Y s mo'.
Proof using A step2 Phi2 K. ltac2:(PinC.pin_clear [@A; @step2; @Phi2; @K]). exact (@al_AI_io A step2 Phi2 K). Qed.

(** The model after a read that leaves the descriptor at offset [m]. *)
Definition rd_mo (mo : Model) (m : nat) : Model :=
  with_fds (fd_insert (m_fds mo) (Z_to_bv 64 fd) (FdFile path (Z_to_bv 64 (Z.of_nat m)))) mo.

Lemma rd_mo_facts : forall mo m, fds012 (m_fds mo) ->
  m_fs (rd_mo mo m) = m_fs mo /\ fds012 (m_fds (rd_mo mo m))
  /\ fd_lookup (m_fds (rd_mo mo m)) (Z_to_bv 64 fd) = Some (FdFile path (Z_to_bv 64 (Z.of_nat m))).
Proof using fd path. ltac2:(PinC.pin_clear [@fd; @path]).
  intros mo m H012. unfold rd_mo. split; [reflexivity|].
  set (e := FdFile path (Z_to_bv 64 (Z.of_nat m))).
  change (m_fds (with_fds (fd_insert (m_fds mo) (Z_to_bv 64 fd) e) mo)) with (fd_insert (m_fds mo) (Z_to_bv 64 fd) e).
  split.
  - intros z Hz. rewrite fd_lookup_insert.
    destruct (bv_eqb (Z_to_bv 64 fd) (Z_to_bv 64 z)); [discriminate| exact (H012 z Hz)].
  - rewrite fd_lookup_insert.
    replace (bv_eqb (Z_to_bv 64 fd) (Z_to_bv 64 fd)) with true by (symmetry; apply bv_eqb_eq; reflexivity).
    reflexivity.
Qed.

(** One read of [W] bytes at offset [n]. *)
Lemma read_step : forall n W mo,
  fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some (FdFile path (Z_to_bv 64 (Z.of_nat n))) ->
  fs_lookup (m_fs mo) path = Some data -> Z.of_nat n <= 67108864 -> 0 <= W <= 65536 ->
  exists rsp, nstep (NRead fd rs W) mo rsp (rd_mo mo (n + length (firstn (Z.to_nat W) (skipn n data)))) []
    /\ (forall rsp' mo' evs, nstep (NRead fd rs W) mo rsp' mo' evs ->
          dec_read rs W rsp' = Some (RdData (firstn (Z.to_nat W) (skipn n data)))
          /\ mo' = rd_mo mo (n + length (firstn (Z.to_nat W) (skipn n data))) /\ evs = []).
Proof using rs fd path data. ltac2:(PinC.pin_clear [@rs; @fd; @path; @data]).
  intros n W mo Hlk Hfs Hn HW.
  set (bs := firstn (Z.to_nat W) (skipn n data)).
  assert (Hfr : file_read data (Z_to_bv 64 (Z.of_nat n)) (Z_to_bv 64 W) = bs).
  { rewrite fread; [rewrite Nat2Z.id; reflexivity
                   | split; [lia| apply Z.le_lt_trans with 67108864; [lia| reflexivity]]
                   | split; [lia| apply Z.le_lt_trans with 65536; [lia| reflexivity]]]. }
  assert (Hoff : (Z_to_bv 64 (Z.of_nat n) + len_word bs)%bv = Z_to_bv 64 (Z.of_nat (n + length bs))).
  { unfold len_word. rewrite MachineSteps_MStateAndPropExec.MState.lit_add_lit, Nat2Z.inj_add. reflexivity. }
  eexists. split.
  - cbn [nstep]. split; [reflexivity|]. rewrite Hlk. cbv beta iota. rewrite Hfs. cbv beta iota zeta.
    rewrite Hfr, Hoff. split; reflexivity.
  - intros rsp' mo' evs H.
    apply nstep_dec_read in H; [| split; [lia| apply Z.le_lt_trans with 65536; [lia| reflexivity]]].
    destruct H as (-> & a & Hd & Ha). destruct a as [e|bs'].
    + destruct Ha as (_ & [[_ E] | [_ E]]); congruence.
    + destruct Ha as (p & off & data' & E & Ef & -> & ->). rewrite Hlk in E. injection E as <- <-.
      rewrite Hfs in Ef. injection Ef as <-. rewrite Hfr in Hd |- *. rewrite Hoff.
      split; [exact Hd| split; reflexivity].
Qed.

Lemma read_x : forall n W (s : St) mo,
  fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some (FdFile path (Z_to_bv 64 (Z.of_nat n))) ->
  fs_lookup (m_fs mo) path = Some data -> Z.of_nat n <= 67108864 -> 0 <= W <= 65536 ->
  mexact step2 Phi2 (msys (NRead fd rs W) (dec_read rs W)) s mo (RdData (firstn (Z.to_nat W) (skipn n data))) s
    (rd_mo mo (n + length (firstn (Z.to_nat W) (skipn n data)))) [].
Proof using A step2 Phi2 K rs fd path data. ltac2:(PinC.pin_clear [@A; @step2; @Phi2; @K; @rs; @fd; @path; @data]).
  intros n W s mo Hlk Hfs Hn HW. destruct (read_step n W mo Hlk Hfs Hn HW) as (rsp0 & H0 & Hs).
  apply (mx_sys step2 Phi2 _ _ s mo _ _ [] rsp0).
  - intros ? ? [].
  - intros rsp mo' evs H. apply iol in H; [|exact I]. exact (Hs _ _ _ H).
  - apply iol; [exact I| exact H0].
  - exact (proj1 (Hs _ _ _ H0)).
Qed.

(** The invariant: the block holds the first [n] bytes. *)
Definition INV (k n : nat) (st : rd_st (ptr:=aptr A)) (s : St) (mo : Model) : Prop :=
  rd_content st = map bv_unsigned (firstn n data) /\ (n <= length data)%nat /\
  rd_cap st = cap_of k /\ (k <= 10)%nat /\ Z.of_nat n <= cap_of k /\
  fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some (FdFile path (Z_to_bv 64 (Z.of_nat n))) /\
  m_fs mo = m_fs mo0 /\ AI K [(rd_buf st, cap_of k)] s mo /\ fds012 (m_fds mo) /\
  al_cost K s <= CKq (al_QOV K) k /\ a_so A s = a_so A s0.

(** One turn: the next state (a byte or more further on), or the end. *)
Lemma body_spec : forall k n st s mo, INV k n st s mo ->
  mspec step2 Phi2 (body st) s mo (fun r s' mo' tr =>
    match r with
    | inl st' => tr = [] /\ exists k' n', INV k' n' st' s' mo' /\ (n < n')%nat
    | inr v => rl_post A step2 Phi2 K fd data s0 mo0 v s' mo' tr
    end).
Proof using SS A step2 Phi2 K rs fd path data s0 mo0 Hfs0. ltac2:(PinC.pin_clear [@SS; @A; @step2; @Phi2; @K; @rs; @fd;
  @path; @data; @s0; @mo0; @Hfs0]).
  intros k n [buf cap content] s mo HI. pose proof HI as HI0.
  destruct HI as (Hct & Hnd & Hcap & Hk & Hncap & Hlk & Hfs & HA & H012 & Hc & Hso).
  cbn [rd_content rd_cap rd_buf] in *. subst cap content.
  assert (Hlen : zlength (map bv_unsigned (firstn n data)) = Z.of_nat n)
    by (unfold zlength; rewrite length_map, length_firstn, Nat.min_l by exact Hnd; reflexivity).
  pose proof (cap_pos k) as Hcp. pose proof (cap_le k Hk) as Hcl.
  pose proof (@al_QOV0 A step2 Phi2 K) as HQ0. pose proof (@al_room A step2 Phi2 K) as Hroom.
  unfold OModel.MAX_INPUT in Hroom.
  unfold read_loop_body. cbv zeta. cbn [rd_content rd_cap rd_buf]. rewrite Hlen.
  eapply mspec_bind with
    (Q1 := fun g s1 mo1 tr1 =>
       match g with
       | None => s1 = s /\ mo1 = mo /\ tr1 = W 2 msg_refused /\ OModel.MAX_INPUT <= Z.of_nat (length data)
       | Some st1 => tr1 = [] /\ exists k', INV k' n st1 s1 mo1 /\ Z.of_nat n < rd_cap st1
       end).
  - destruct (Z.eqb_spec (Z.of_nat n) (cap_of k)) as [Eq|Ne].
    + destruct (Z.leb_spec Driver.MAX_INPUT (cap_of k)) as [Hge|Hlt]; cbv beta iota.
      * (* a full 64 MiB block: the refusal *)
        eapply mspec_bind with (Q1 := fun (u : unit) s1 mo1 tr1 => s1 = s /\ mo1 = mo /\ tr1 = W 2 msg_refused).
        { eapply mspec_exact; [exact (Dl DTooBig s mo I)|]. split; [reflexivity|]. split; [reflexivity|].
          rewrite diag_too_big. reflexivity. }
        intros [] s1 mo1 tr1 (-> & -> & ->) _. apply mspec_ret. cbv beta iota. rewrite app_nil_r.
        split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
        unfold Driver.MAX_INPUT in Hge. unfold OModel.MAX_INPUT. lia.
      * (* a full block below 64 MiB: a block twice as large *)
        assert (Hk9 : (k < 10)%nat).
        { destruct (Nat.eq_dec k 10) as [->|Hne]; [|lia]. rewrite cap_10 in Hlt. unfold Driver.MAX_INPUT in Hlt. lia. }
        pose proof (CKq_S (al_QOV K) k) as HS. pose proof (CKq_mono (al_QOV K) (S k) 10 HQ0 ltac:(lia)) as HM.
        pose proof (cap_le (S k) ltac:(lia)) as HclS. pose proof (cap_S k) as HcS.
        rewrite <- cap_S.
        eapply mspec_bind with
          (Q1 := fun b s1 mo1 tr1 => exists q, b = Some q /\ tr1 = [] /\ AI K [(q, cap_of (S k)); (buf, cap_of k)] s1 mo1
                   /\ a_so A s1 = a_so A s /\ m_fds mo1 = m_fds mo /\ m_fs mo1 = m_fs mo
                   /\ al_cost K s1 <= al_cost K s + cap_of (S k) + al_QOV K).
        { apply (mspec_malloc A step2 Phi2 K [(buf, cap_of k)] (cap_of (S k)) s mo);
            [exact HA| cbn [length]; lia| apply req_le; lia| lia|].
          intros q s1 mo1 H1 H2 H3 H4 H5. exists q. split; [reflexivity|]. split; [reflexivity|]. auto. }
        intros b s1 mo1 tr1 (q & -> & -> & HA1 & Hs1 & Hfds1 & Hfs1 & Hc1) _. cbv beta iota.
        eapply mspec_bind with
          (Q1 := fun (u : unit) s2 mo2 tr2 => tr2 = [] /\ AI K [(q, cap_of (S k))] s2 mo2 /\ a_so A s2 = a_so A s1
                   /\ m_fds mo2 = m_fds mo1 /\ m_fs mo2 = m_fs mo1 /\ al_cost K s2 <= al_cost K s1).
        { apply (mspec_free A step2 Phi2 K [(q, cap_of (S k))] buf (cap_of k) s1 mo1).
          - apply (@al_AI_perm A step2 Phi2 K [(q, cap_of (S k)); (buf, cap_of k)]); [apply perm_swap| exact HA1].
          - lia.
          - intros s2 mo2 H1 H2 H3 H4 H5. split; [reflexivity|]. auto. }
        intros [] s2 mo2 tr2 (-> & HA2 & Hs2 & Hfds2 & Hfs2 & Hc2) _. apply mspec_ret. cbv beta iota.
        split; [reflexivity|]. exists (S k). split.
        -- unfold INV. cbn [rd_content rd_cap rd_buf].
           split; [reflexivity|]. split; [exact Hnd|]. split; [reflexivity|]. split; [lia|]. split; [lia|].
           split; [rewrite Hfds2, Hfds1; exact Hlk|]. split; [congruence|]. split; [exact HA2|].
           split; [rewrite Hfds2, Hfds1; exact H012|]. split; [lia| congruence].
        -- cbn [rd_cap]. lia.
    + (* room in the block *)
      cbv beta iota. apply mspec_ret. cbv beta iota. split; [reflexivity|]. exists k.
      split; [exact HI0| cbn [rd_cap]; lia].
  - intros g s1 mo1 tr1 HQ1 _. destruct g as [st1|]; cbv beta iota.
    + destruct HQ1 as (-> & k' & HI1 & Hlt1).
      destruct st1 as [q cap1 content1].
      destruct HI1 as (Hct1 & Hnd1 & Hcap1 & Hk1 & Hncap1 & Hlk1 & Hfs1 & HA1 & H0121 & Hc1 & Hso1).
      cbn [rd_content rd_cap rd_buf] in *. subst cap1 content1.
      pose proof (cap_le k' Hk1) as Hcl1.
      set (Wd := if 65536 <? cap_of k' - Z.of_nat n then 65536 else cap_of k' - Z.of_nat n).
      assert (HW : 1 <= Wd <= 65536 /\ Wd <= cap_of k' - Z.of_nat n)
        by (unfold Wd; destruct (Z.ltb_spec 65536 (cap_of k' - Z.of_nat n)); lia).
      assert (Hfl1 : fs_lookup (m_fs mo1) path = Some data) by (rewrite Hfs1; exact Hfs0).
      destruct (read_step n Wd mo1 Hlk1 Hfl1 ltac:(lia) ltac:(lia)) as (rsp0 & Hst0 & _).
      pose proof (AIl _ s1 (NRead fd rs Wd) mo1 _ _ _ I HA1 Hst0) as HA1'.
      eapply mspec_bind with
        (Q1 := fun a s2 mo2 tr2 => a = RdData (firstn (Z.to_nat Wd) (skipn n data)) /\ s2 = s1
                 /\ mo2 = rd_mo mo1 (n + length (firstn (Z.to_nat Wd) (skipn n data))) /\ tr2 = []).
      { eapply mspec_exact; [apply (read_x n Wd s1 mo1 Hlk1 Hfl1); lia|]. auto. }
      intros a s2 mo2 tr2 (-> & -> & -> & ->) _. cbv beta iota.
      set (bs := firstn (Z.to_nat Wd) (skipn n data)) in *.
      destruct (rd_mo_facts mo1 (n + length bs) H0121) as (Hfs2 & H0122 & Hlk2).
      assert (Hb : (length bs <= Z.to_nat Wd)%nat /\ (n + length bs <= length data)%nat)
        by (unfold bs; rewrite length_firstn, length_skipn; lia).
      destruct (Nat.eqb_spec (length bs) 0) as [E0|E0]; cbv beta iota.
      * (* the end of the file: the contents *)
        apply mspec_ret. cbv beta iota.
        assert (Hdl : length data = n).
        { pose proof (eof n (Z.to_nat Wd) data ltac:(lia) E0). lia. }
        unfold rl_post. split; [exact Hso1|]. split; [rewrite Hfs2; exact Hfs1|]. split; [exact H0122|].
        split; [rewrite Hlk2; discriminate|].
        split; [unfold OModel.MAX_INPUT; lia|]. split; [reflexivity|].
        split; [rewrite <- Hdl, firstn_all; reflexivity|].
        exists (cap_of k'). split; [exact HA1'|].
        pose proof (CKq_mono (al_QOV K) k' 10 HQ0 Hk1). lia.
      * (* more of the file *)
        apply mspec_ret. cbv beta iota. split; [reflexivity|]. exists k', (n + length bs)%nat.
        split; [|lia].
        unfold INV. cbn [rd_content rd_cap rd_buf].
        split; [unfold u8s_of_bytes; rewrite <- map_app; f_equal; unfold bs; apply prefix_step|].
        split; [lia|]. split; [reflexivity|]. split; [exact Hk1|]. split; [lia|].
        split; [exact Hlk2|]. split; [rewrite Hfs2; exact Hfs1|]. split; [exact HA1'|]. split; [exact H0122|].
        split; [exact Hc1| exact Hso1].
    + destruct HQ1 as (-> & -> & -> & Hbig). apply mspec_ret. cbv beta iota. rewrite app_nil_r.
      unfold rl_post. split; [exact Hso|]. split; [exact Hfs|]. split; [exact H012|].
      split; [rewrite Hlk; discriminate|]. split; [exact Hbig| reflexivity].
Qed.

Lemma loop_spec : forall fuel k n st s mo, INV k n st s mo ->
  67108864 + 1 <= Z.of_nat fuel + Z.of_nat n ->
  mspec step2 Phi2 (mloop fuel body st) s mo (rl_post A step2 Phi2 K fd data s0 mo0).
Proof using SS A step2 Phi2 K rs fd path data s0 mo0 Hfs0. ltac2:(PinC.pin_clear [@SS; @A; @step2; @Phi2; @K; @rs; @fd;
  @path; @data; @s0; @mo0; @Hfs0]).
  induction fuel as [|fuel IH]; intros k n st s mo HI Hf.
  - exfalso. destruct HI as (_ & _ & _ & Hk & Hncap & _). pose proof (cap_le k Hk). lia.
  - eapply mspec_loop_S; [exact (body_spec k n st s mo HI)| |].
    + intros st' s' mo' tr (-> & k' & n' & HI' & Hn).
      eapply mspec_conseq; [apply (IH k' n' st' s' mo' HI'); lia|]. intros a s2 mo2 tr2 H. exact H.
    + intros v s' mo' tr H. exact H.
Qed.

End Loop.

Section Top.
Variable SS : stdio_stmt.
Variable A : AAlloc.
Variable step2 : node -> Model -> resp -> Model -> list event -> Prop.
Variable Phi2 : node -> Model -> Prop.
Variable K : AllocLaws A step2 Phi2.

Lemma read_loop_facts_ok : read_loop_facts A step2 Phi2 K.
Proof using SS A step2 Phi2 K. ltac2:(PinC.pin_clear [@SS; @A; @step2; @Phi2; @K; @rs; @fd; @path; @data]).
  intros rs fd path data buf s mo Hlk Hfs HA H012 Hc c. subst c.
  apply (loop_spec SS A step2 Phi2 K rs fd path data s mo Hfs READ_FUEL 0 0 (mkRd buf 65536 []) s mo).
  - unfold INV. cbn [rd_content rd_cap rd_buf].
    split; [reflexivity|]. split; [lia|]. split; [reflexivity|]. split; [lia|].
    split; [pose proof (cap_pos 0); lia|].
    split; [exact Hlk|]. split; [reflexivity|]. split; [exact HA|]. split; [exact H012|].
    split; [exact Hc| reflexivity].
  - rewrite READ_FUEL_Z. lia.
Qed.
End Top.

Theorem read_loop_ok : read_loop_stmt.
Proof. intros SS A step2 Phi2 K. exact (read_loop_facts_ok SS A step2 Phi2 K). Qed.
End PALoop.

Module PAStdio.
(** * PAStdio: the driver's output functions

    [stdio_ok : stdio_stmt]: over any state with a stdout lens and any step
    that is [Nodes.nstep] on the driver's nodes,
    - a diagnostic writes its bytes to fd 2, in one or more writes, and
      changes no state ([diag_ok]);
    - the first [printf("%d\n", 0)] writes "0\n" to fd 1: the line buffer
      holds "0" until the newline, the first write's TIOCGWINSZ fails and
      line buffering turns off ([emit_first]);
    - a later one appends "0\n" to the buffer ([emit_buf]);
    - the exit flush writes the buffer ([flush_init], [flush_buf]).
    A write may be partial ([write_loop_ok]): the loop writes the rest,
    so every path's trace is the whole text; one path writes it at once.

    No axiom, no parameter, no unfinished proof. *)
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool Stdlib.Strings.String
  Stdlib.Strings.Ascii.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.Fs
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run.
Import ITree OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode.
Import Prelim OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad Stdio
  ProgramModel.Harness ProgramModel.Adapter Driver ProgA.
Import PATot OTraces OModel AllocatorLemma_PASemAndPALaws.PASem AllocatorLemma_PASemAndPALaws.PALaws
  AllocatorLemma_PAMainAndPAPieces.PAPieces AllocatorLemma_PAMainAndPAPieces.PAMain.
Import ListNotations.
Import ITree.Exc.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Open Scope Z_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(LiaTuning.lia_tuned).
Lemma len_cmap : forall (iov : list (list Z)), length (concat (map to_bytes iov)) = length (concat iov).
Proof. intros iov. unfold to_bytes. rewrite <- concat_map. apply length_map. Qed.

Lemma cmap : forall (iov : list (list Z)), concat (map to_bytes iov) = to_bytes (concat iov).
Proof. intros iov. unfold to_bytes. symmetry. apply concat_map. Qed.

Lemma iov_advance_concat : forall iov k, (length iov <= 2)%nat -> 0 <= k ->
  concat (iov_advance iov k) = skipn (Z.to_nat k) (concat iov).
Proof.
  intros [|a [|b [|c r]]] k Hl Hk; cbn [length] in Hl; try lia.
  - cbn. rewrite skipn_nil. reflexivity.
  - cbn [iov_advance concat]. rewrite !app_nil_r. reflexivity.
  - cbn [iov_advance]. unfold zlength. destruct (Z.ltb_spec (Z.of_nat (length a)) k) as [E|E].
    + cbn [concat]. rewrite !app_nil_r, skipn_app, (skipn_all2 a) by lia.
      replace (Z.to_nat (k - Z.of_nat (length a))) with (Z.to_nat k - length a)%nat by lia. reflexivity.
    + cbn [concat]. rewrite !app_nil_r, skipn_app.
      replace (Z.to_nat k - length a)%nat with 0%nat by lia. reflexivity.
Qed.

Lemma iov_advance_len : forall iov k, (length iov <= 2)%nat -> (length (iov_advance iov k) <= 2)%nat.
Proof. intros [|a [|b [|c r]]] k Hl; cbn in *; try lia. destruct (zlength a <? k); cbn; lia. Qed.

Lemma two64 : 2 ^ 64 = 18446744073709551616.
Proof. reflexivity. Qed.

Ltac zconst :=
  repeat match goal with
  | |- context [zlength ?l] =>
      let v := eval vm_compute in (zlength l) in
      lazymatch v with
      | Z0 => change (zlength l) with v
      | Zpos _ => change (zlength l) with v
      end
  end.

Section Stdio.
Context {St : Type}.
Variables (get : St -> stdout_st) (set : stdout_st -> St -> St).
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable Phi : node -> Model -> Prop.
Hypothesis Hgs : forall v s, get (set v s) = v.
Hypothesis Hss : forall v w s, set v (set w s) = set v s.
Hypothesis Hsg : forall s, set (get s) s = s.
Hypothesis Hio : forall n mo r mo' e, drv_node n -> (step n mo r mo' e <-> nstep n mo r mo' e).

(** ** Pure steps *)

Lemma mexact_seq : forall {R1 R2} (m : Monad.M St R1) (k : R1 -> Monad.M St R2) s mo a s1 mo1 tr1 b s2 mo2 tr2 tr,
  mexact step Phi m s mo a s1 mo1 tr1 -> mexact step Phi (k a) s1 mo1 b s2 mo2 tr2 -> tr = tr1 ++ tr2 ->
  mexact step Phi (mbind m k) s mo b s2 mo2 tr.
Proof using St step Phi. ltac2:(PinC.pin_clear [@St; @step; @Phi]). intros R1 R2 m k s mo a s1 mo1 tr1 b s2 mo2 tr2 tr
  H1 H2 ->. eapply mexact_bind; eassumption. Qed.

Lemma mx_upd : forall f (s : St) mo, mexact step Phi (mupd f) s mo tt (f s) mo [].
Proof using St step Phi. ltac2:(PinC.pin_clear [@St; @step; @Phi]). intros f s mo. split; [apply msound_upd; auto| apply
  mreach_upd]. Qed.

Lemma mx_get : forall (s : St) mo, mexact step Phi mget s mo s s mo [].
Proof using St step Phi. ltac2:(PinC.pin_clear [@St; @step; @Phi]). intros s mo. split; [apply msound_get; auto| apply
  mreach_get]. Qed.

Lemma mx_rd : forall v (s0 : St) mo, mexact step Phi (rd_so get) (set v s0) mo v (set v s0) mo [].
Proof using St get set step Phi Hgs. ltac2:(PinC.pin_clear [@St; @get; @set; @step; @Phi; @Hgs]).
  intros v s0 mo. unfold rd_so. eapply mexact_seq; [apply mx_get| |reflexivity].
  rewrite Hgs. apply mexact_ret.
Qed.

Lemma mx_upd_so : forall f v (s0 : St) mo, mexact step Phi (upd_so get set f) (set v s0) mo tt (set (f v) s0) mo [].
Proof using St get set step Phi Hgs Hss. ltac2:(PinC.pin_clear [@St; @get; @set; @step; @Phi; @Hgs; @Hss]).
  intros f v s0 mo. unfold upd_so. eapply mexact_eq; [apply mx_upd| reflexivity| |reflexivity].
  rewrite Hgs, Hss. reflexivity.
Qed.

(** ** Writes *)

Lemma write_loop_ok : forall fuel fd iov (s : St) mo,
  (length iov <= 2)%nat -> Z.of_nat (length (concat iov)) < Z.of_nat fuel -> Z.of_nat (length (concat iov)) < 2 ^ 64 ->
  mexact step Phi (stdio_write_loop fuel fd iov) s mo tt s mo (W fd (to_bytes (concat iov))).
Proof using St step Phi Hio. ltac2:(PinC.pin_clear [@St; @step; @Phi; @Hio; @set]).
  induction fuel as [|fuel IH]; intros fd iov s mo Hl Hf H64; [lia|].
  cbn [stdio_write_loop].
  assert (HT : iov_total iov = Z.of_nat (length (concat iov))) by reflexivity.
  assert (HB : Z.of_nat (length (concat (map to_bytes iov))) = iov_total iov) by (rewrite len_cmap; reflexivity).
  set (T := iov_total iov) in *.
  split.
  - eapply msound_bind with
      (Q1 := fun cnt s1 mo1 tr1 => s1 = s /\ mo1 = mo /\ 0 <= cnt <= T /\ (T <> 0 -> 1 <= cnt)
               /\ tr1 = W fd (firstn (Z.to_nat cnt) (to_bytes (concat iov))))
      (X1 := fun _ => False); [| | intros ? []].
    + apply msound_sys.
      * intros rsp mo' evs Hst. apply Hio in Hst; [|exact I].
        apply nstep_dec_writev in Hst; [| lia].
        destruct Hst as (k & Hd & Hk & -> & ->). exists k. rewrite HB in Hd. split; [exact Hd|].
        rewrite cmap. repeat split; try lia; reflexivity.
      * intros code mo' [].
    + intros cnt s1 mo1 tr1 (-> & -> & Hc & Hc1 & ->) _.
      destruct (Z.eqb_spec cnt T) as [E|E].
      * subst cnt. apply msound_ret. repeat split. rewrite app_nil_r. f_equal. apply firstn_all2.
        unfold to_bytes. rewrite length_map. lia.
      * assert (Hcp : 1 <= cnt < T) by lia.
        destruct (IH fd (iov_advance iov cnt) s mo) as [S1 _].
        { apply iov_advance_len; exact Hl. }
        { rewrite iov_advance_concat by (auto; lia). rewrite length_skipn. lia. }
        { rewrite iov_advance_concat by (auto; lia). rewrite length_skipn. lia. }
        eapply msound_conseq; [exact S1| | intros ? []].
        intros [] s2 mo2 tr2 (_ & -> & -> & ->). repeat split.
        rewrite iov_advance_concat by (auto; lia). rewrite <- W_app. f_equal.
        unfold to_bytes. rewrite <- skipn_map. apply firstn_skipn.
  - destruct (Z.eq_dec T 0) as [E0|E0].
    + assert (Hnil : concat iov = []) by (destruct (concat iov); [reflexivity| cbn in HT; lia]).
      rewrite Hnil. change (W fd (to_bytes [])) with ([] ++ @nil event).
      eapply mreach_bind.
      * apply (mreach_sys step (NWritev fd (map to_bytes iov)) _ s mo (eff0 (Z_to_bv 64 0)) mo [] 0).
        -- apply Hio; [exact I|]. cbn [nstep]. split; [reflexivity|]. rewrite HB, E0. split; reflexivity.
        -- unfold dec_writev. rewrite E0. reflexivity.
      * rewrite E0. apply mreach_ret.
    + rewrite <- (app_nil_r (W fd (to_bytes (concat iov)))).
      eapply mreach_bind.
      * apply (mreach_sys step (NWritev fd (map to_bytes iov)) _ s mo (eff0 (Z_to_bv 64 T)) mo
                 (W fd (to_bytes (concat iov))) T).
        -- apply Hio; [exact I|]. cbn [nstep]. split; [reflexivity|]. rewrite HB.
           replace (T =? 0) with false by (symmetry; apply Z.eqb_neq; exact E0).
           exists T. split; [lia|]. split; [reflexivity|]. rewrite cmap. unfold W. f_equal.
           symmetry. apply firstn_all2. unfold to_bytes. rewrite length_map. lia.
        -- unfold dec_writev. replace (T =? 0) with false by (symmetry; apply Z.eqb_neq; exact E0).
           unfold dec_count, eff0. rewrite MachineSteps_MStateAndPropExec.MState.unsigned_lit by lia.
           replace ((1 <=? T) && (T <=? T)) with true by (symmetry; apply andb_true_iff; split; apply Z.leb_le; lia).
           reflexivity.
      * rewrite Z.eqb_refl. apply mreach_ret.
Qed.

Lemma stdio_write_ok : forall fd buf q (s : St) mo, zlength buf + zlength q <= WRITE_MAX ->
  mexact step Phi (stdio_write fd buf q) s mo tt s mo (W fd (to_bytes (buf ++ q))).
Proof using St step Phi Hio. ltac2:(PinC.pin_clear [@St; @step; @Phi; @Hio]).
  intros fd buf q s mo Hb. unfold stdio_write.
  replace (WRITE_MAX <? zlength buf + zlength q) with false by (symmetry; apply Z.ltb_ge; lia).
  assert (Hc : concat (match buf with [] => [q] | _ => [buf; q] end) = buf ++ q)
    by (destruct buf; cbn; rewrite ?app_nil_r; reflexivity).
  unfold zlength, WRITE_MAX in Hb. pose proof two64.
  eapply mexact_eq; [apply write_loop_ok| reflexivity| reflexivity| rewrite Hc; reflexivity].
  - unfold zlength. destruct buf; cbn; lia.
  - unfold zlength. rewrite Hc, length_app. lia.
  - rewrite Hc, length_app. lia.
Qed.

Lemma stderr_pieces_ok : forall ps buf (s : St) mo, zlength buf + zlength (concat ps) <= WRITE_MAX ->
  exists w buf', w ++ buf' = buf ++ concat ps
    /\ mexact step Phi (stderr_pieces buf ps) s mo buf' s mo (W 2 (to_bytes w)).
Proof using St step Phi Hio. ltac2:(PinC.pin_clear [@St; @step; @Phi; @Hio]).
  induction ps as [|p ps IH]; intros buf s mo Hb.
  - exists [], buf. split; [cbn; rewrite app_nil_r; reflexivity| apply mexact_ret].
  - cbn [stderr_pieces concat] in *. rewrite zlength_app' in Hb.
    assert (Hz : 0 <= zlength buf /\ 0 <= zlength p /\ 0 <= zlength (concat ps)) by (unfold zlength; lia).
    destruct (INTERNAL_BUFSIZ - zlength buf <? zlength p).
    + destruct (IH [] s mo) as (w & b' & Hw & Hx); [change (zlength (@nil Z)) with 0; lia|].
      cbn in Hw. exists (buf ++ p ++ w), b'. split; [rewrite <- Hw, !app_assoc; reflexivity|].
      eapply mexact_seq; [apply stdio_write_ok; lia| exact Hx|].
      rewrite <- W_app, <- to_bytes_app, <- app_assoc. reflexivity.
    + destruct (IH (buf ++ p) s mo) as (w & b' & Hw & Hx); [rewrite zlength_app'; lia|].
      exists w, b'. split; [rewrite Hw, app_assoc; reflexivity| exact Hx].
Qed.

Lemma stderr_fprintf_ok : forall ps (s : St) mo, zlength (concat ps) <= WRITE_MAX ->
  mexact step Phi (stderr_fprintf ps) s mo tt s mo (W 2 (to_bytes (concat ps))).
Proof using St step Phi Hio. ltac2:(PinC.pin_clear [@St; @step; @Phi; @Hio]).
  intros ps s mo Hb. destruct (stderr_pieces_ok ps [] s mo) as (w & b' & Hw & Hx);
    [change (zlength (@nil Z)) with 0; lia|].
  cbn in Hw. unfold stderr_fprintf.
  assert (Hz : zlength b' <= WRITE_MAX) by (rewrite <- Hw, zlength_app' in Hb; unfold zlength in *; lia).
  eapply mexact_seq; [exact Hx| apply stdio_write_ok; change (zlength (@nil Z)) with 0; lia|].
  rewrite <- W_app, <- to_bytes_app, app_nil_r, Hw. reflexivity.
Qed.

Lemma stderr_fwrite_ok : forall q (s : St) mo, zlength q <= WRITE_MAX ->
  mexact step Phi (stderr_fwrite q) s mo tt s mo (W 2 (to_bytes q)).
Proof using St step Phi Hio. ltac2:(PinC.pin_clear [@St; @step; @Phi; @Hio]).
  intros q s mo Hq. unfold stderr_fwrite. destruct (0 <? zlength q) eqn:E.
  - exact (stdio_write_ok 2 [] q s mo ltac:(change (zlength (@nil Z)) with 0; lia)).
  - apply Z.ltb_ge in E. destruct q; [apply mexact_ret| unfold zlength in E; cbn in E; lia].
Qed.

Lemma diag_ok : forall d (s : St) mo, diag_small d ->
  mexact step Phi (s_diag d) s mo tt s mo (W 2 (to_bytes (diag_bytes d))).
Proof using St step Phi Hio. ltac2:(PinC.pin_clear [@St; @step; @Phi; @Hio]).
  intros d s mo Hd.
  destruct d as [a|p|p| | | |]; cbn [s_diag diag_bytes diag_small] in *;
    first [apply stderr_fprintf_ok| apply stderr_fwrite_ok];
    cbn [pieces_usage pieces_cannot_open pieces_read_error concat];
    rewrite ?zlength_app'; zconst; unfold WRITE_MAX; lia.
Qed.

(** ** stdout *)

Lemma towrite_ok : forall v (s0 : St) mo,
  mexact step Phi (stdout_towrite get set) (set v s0) mo tt
    (set (if so_active v then v else mkStdout true [] (so_lbf_nl v) (so_first v)) s0) mo [].
Proof using St get set step Phi Hgs Hss. ltac2:(PinC.pin_clear [@St; @get; @set; @step; @Phi; @Hgs; @Hss]). intros v s0
  mo. apply mx_upd_so. Qed.

Lemma stdio_wr_ok : forall q v (s0 : St) mo, zlength (so_buf v) + zlength q <= WRITE_MAX ->
  mexact step Phi (stdout_stdio_write get set q) (set v s0) mo tt
    (set (mkStdout true [] (so_lbf_nl v) (so_first v)) s0) mo (W 1 (to_bytes (so_buf v ++ q))).
Proof using St get set step Phi Hgs Hss Hio. ltac2:(PinC.pin_clear [@St; @get; @set; @step; @Phi; @Hgs; @Hss; @Hio]).
  intros q v s0 mo Hb. unfold stdout_stdio_write.
  eapply mexact_seq; [apply mx_rd| |reflexivity].
  eapply mexact_seq; [apply stdio_write_ok; exact Hb| |rewrite app_nil_r; reflexivity].
  apply mx_upd_so.
Qed.

Lemma ioctl_ok : forall (s : St) mo,
  mexact step Phi (msys (NIoctl 1 TIOCGWINSZ) dec_ioctl) s mo (SErr ENOTTY) s mo [].
Proof using St step Phi Hio. ltac2:(PinC.pin_clear [@St; @step; @Phi; @Hio]).
  intros s mo. split.
  - apply msound_sys; [|intros ? ? []].
    intros rsp mo' evs H. apply Hio in H; [|exact I]. apply nstep_dec_ioctl in H as (Hd & -> & ->).
    exists (SErr ENOTTY). auto.
  - assert (H : nstep (NIoctl 1 TIOCGWINSZ) mo (efferr ENOTTY) mo []) by (cbn; auto).
    apply (mreach_sys step _ _ s mo (efferr ENOTTY) mo [] (SErr ENOTTY)).
    + apply Hio; [exact I| exact H].
    + exact (proj1 (nstep_dec_ioctl _ _ _ _ _ _ H)).
Qed.

Lemma writefn_first : forall q a b (s0 : St) mo, zlength b + zlength q <= WRITE_MAX ->
  mexact step Phi (stdout_writefn get set q) (set (mkStdout a b true true) s0) mo tt
    (set (mkStdout true [] false false) s0) mo (W 1 (to_bytes (b ++ q))).
Proof using St get set step Phi Hgs Hss Hio. ltac2:(PinC.pin_clear [@St; @get; @set; @step; @Phi; @Hgs; @Hss; @Hio]).
  intros q a b s0 mo Hb. unfold stdout_writefn.
  eapply mexact_seq; [apply mx_rd| |reflexivity]. cbn [so_first].
  eapply mexact_seq with (tr1 := []); [| apply (stdio_wr_ok q (mkStdout a b false false)); exact Hb| reflexivity].
  eapply mexact_seq; [apply mx_upd_so| |reflexivity]. cbn [so_active so_buf so_lbf_nl so_first].
  eapply mexact_seq; [apply ioctl_ok| |reflexivity].
  apply mx_upd_so.
Qed.

Lemma writefn_later : forall q a b l (s0 : St) mo, zlength b + zlength q <= WRITE_MAX ->
  mexact step Phi (stdout_writefn get set q) (set (mkStdout a b l false) s0) mo tt
    (set (mkStdout true [] l false) s0) mo (W 1 (to_bytes (b ++ q))).
Proof using St get set step Phi Hgs Hss Hio. ltac2:(PinC.pin_clear [@St; @get; @set; @step; @Phi; @Hgs; @Hss; @Hio]).
  intros q a b l s0 mo Hb. unfold stdout_writefn.
  eapply mexact_seq; [apply mx_rd| |reflexivity]. cbn [so_first].
  eapply mexact_seq; [apply mexact_ret| |reflexivity].
  apply (stdio_wr_ok q (mkStdout a b l false)). exact Hb.
Qed.

(** One piece into the buffer, line buffering off. *)
Lemma fwritex_buf : forall p q (s0 : St) mo, zlength p + zlength q <= STDOUT_BUFSIZ ->
  mexact step Phi (stdout_fwritex get set q) (set (so_buffered p) s0) mo tt (set (so_buffered (p ++ q)) s0) mo [].
Proof using St get set step Phi Hgs Hss. ltac2:(PinC.pin_clear [@St; @get; @set; @step; @Phi; @Hgs; @Hss]).
  intros p q s0 mo Hb. unfold stdout_fwritex, so_buffered.
  eapply mexact_seq; [apply towrite_ok| |reflexivity]. cbn [so_buffered so_active].
  eapply mexact_seq; [apply mx_rd| |reflexivity]. cbn [so_buf so_lbf_nl].
  replace (STDOUT_BUFSIZ - zlength p <? zlength q) with false by (symmetry; apply Z.ltb_ge; lia).
  apply mx_upd_so.
Qed.

(** One piece with no newline into the buffer, line buffering on. *)
Lemma fwritex_lbf : forall p q (s0 : St) mo, after_last_nl q = 0 -> zlength p + zlength q <= STDOUT_BUFSIZ ->
  mexact step Phi (stdout_fwritex get set q) (set (mkStdout true p true true) s0) mo tt
    (set (mkStdout true (p ++ q) true true) s0) mo [].
Proof using St get set step Phi Hgs Hss. ltac2:(PinC.pin_clear [@St; @get; @set; @step; @Phi; @Hgs; @Hss]).
  intros p q s0 mo Hn Hb. unfold stdout_fwritex.
  eapply mexact_seq; [apply towrite_ok| |reflexivity]. cbn [so_active].
  eapply mexact_seq; [apply mx_rd| |reflexivity]. cbn [so_buf so_lbf_nl].
  replace (STDOUT_BUFSIZ - zlength p <? zlength q) with false by (symmetry; apply Z.ltb_ge; lia).
  rewrite Hn. cbn [Z.ltb Z.compare].
  eapply mexact_seq; [apply mexact_ret| |reflexivity].
  apply mx_upd_so.
Qed.

(** The newline of the first line: "0\n" written, line buffering off. *)
Lemma fwritex_nl1 : forall (s0 : St) mo,
  mexact step Phi (stdout_fwritex get set [10]) (set (mkStdout true [48] true true) s0) mo tt
    (set (so_buffered []) s0) mo (W 1 (to_bytes [48; 10])).
Proof using St get set step Phi Hgs Hss Hio. ltac2:(PinC.pin_clear [@St; @get; @set; @step; @Phi; @Hgs; @Hss; @Hio]).
  intros s0 mo. unfold stdout_fwritex.
  eapply mexact_seq; [apply towrite_ok| |reflexivity]. cbn [so_active].
  eapply mexact_seq; [apply mx_rd| |reflexivity]. cbn [so_buf so_lbf_nl].
  change (STDOUT_BUFSIZ - zlength [48] <? zlength [10]) with false.
  change (after_last_nl [10]) with 1. cbv beta iota zeta.
  change (0 <? 1) with true. cbv iota.
  eapply mexact_seq;
    [apply (writefn_first (firstn (Z.to_nat 1) [10]) true [48]); unfold WRITE_MAX; zconst; lia| |reflexivity].
  apply mx_upd_so.
Qed.

Lemma emit_first : forall (s : St) mo, get s = stdout_init ->
  mexact step Phi (s_emit get set 0) s mo tt (set (so_buffered []) s) mo (W 1 (to_bytes [48; 10])).
Proof using St get set step Phi Hgs Hss Hsg Hio. ltac2:(PinC.pin_clear [@St; @get; @set; @step; @Phi; @Hgs; @Hss; @Hsg;
  @Hio]).
  intros s mo Hs. rewrite <- (Hsg s), Hs, Hss.
  unfold s_emit, stdout_vprintf. cbn [pieces_pct_d Z.eqb].
  eapply mexact_seq; [apply towrite_ok| |reflexivity]. cbn [stdout_init so_active so_lbf_nl so_first].
  cbn [out_pieces].
  eapply mexact_seq; [apply (fwritex_lbf [] []); [reflexivity| zconst; unfold STDOUT_BUFSIZ; lia]| |reflexivity].
  eapply mexact_seq; [apply (fwritex_lbf ([] ++ []) []); [reflexivity| zconst; unfold STDOUT_BUFSIZ; lia]| |reflexivity].
  eapply mexact_seq; [apply (fwritex_lbf (([] ++ []) ++ []) [48]); [reflexivity| zconst; unfold STDOUT_BUFSIZ; lia]| |reflexivity].
  eapply mexact_seq; [apply (fwritex_lbf ((([] ++ []) ++ []) ++ [48]) []); [reflexivity| zconst; unfold STDOUT_BUFSIZ; lia]| |reflexivity].
  eapply mexact_seq with (tr2 := []); [apply fwritex_nl1| |rewrite app_nil_r; reflexivity].
  apply mexact_ret.
Qed.

Lemma emit_buf : forall p (s : St) mo, get s = so_buffered p -> zlength p <= 1022 ->
  mexact step Phi (s_emit get set 0) s mo tt (set (so_buffered (p ++ [48; 10])) s) mo [].
Proof using St get set step Phi Hgs Hss Hsg. ltac2:(PinC.pin_clear [@St; @get; @set; @step; @Phi; @Hgs; @Hss; @Hsg]).
  intros p s mo Hs Hp. rewrite <- (Hsg s), Hs, Hss.
  assert (Hz : 0 <= zlength p) by (unfold zlength; lia).
  unfold s_emit, stdout_vprintf. cbn [pieces_pct_d Z.eqb].
  eapply mexact_seq; [apply towrite_ok| |reflexivity]. cbn [so_buffered so_active]. fold (so_buffered p).
  cbn [out_pieces].
  eapply mexact_seq; [apply (fwritex_buf p []); unfold STDOUT_BUFSIZ; zconst; lia| |reflexivity].
  eapply mexact_seq; [apply (fwritex_buf (p ++ []) []); unfold STDOUT_BUFSIZ; rewrite ?zlength_app'; zconst; lia| |reflexivity].
  eapply mexact_seq; [apply (fwritex_buf ((p ++ []) ++ []) [48]); unfold STDOUT_BUFSIZ; rewrite ?zlength_app'; zconst; lia| |reflexivity].
  eapply mexact_seq; [apply (fwritex_buf (((p ++ []) ++ []) ++ [48]) []); unfold STDOUT_BUFSIZ; rewrite ?zlength_app'; zconst; lia| |reflexivity].
  eapply mexact_seq; [apply (fwritex_buf ((((p ++ []) ++ []) ++ [48]) ++ []) [10]); unfold STDOUT_BUFSIZ; rewrite ?zlength_app'; zconst; lia| |reflexivity].
  eapply mexact_eq; [apply mexact_ret| reflexivity| |reflexivity].
  rewrite !app_nil_r, <- app_assoc. reflexivity.
Qed.

Lemma flush_init : forall (s : St) mo, get s = stdout_init ->
  mexact step Phi (stdout_exit_flush get set) s mo tt s mo [].
Proof using St get set step Phi Hgs Hsg. ltac2:(PinC.pin_clear [@St; @get; @set; @step; @Phi; @Hgs; @Hsg]).
  intros s mo Hs. rewrite <- (Hsg s), Hs. unfold stdout_exit_flush.
  eapply mexact_seq; [apply mx_rd| |reflexivity]. cbn [stdout_init so_buf].
  change (0 <? zlength (@nil Z)) with false. apply mexact_ret.
Qed.

Lemma flush_buf : forall p (s : St) mo, get s = so_buffered p -> zlength p <= 1024 ->
  mexact step Phi (stdout_exit_flush get set) s mo tt (set (so_buffered []) s) mo (W 1 (to_bytes p)).
Proof using St get set step Phi Hgs Hss Hsg Hio. ltac2:(PinC.pin_clear [@St; @get; @set; @step; @Phi; @Hgs; @Hss; @Hsg;
  @Hio]).
  intros p s mo Hs Hp. rewrite <- (Hsg s), Hs, Hss. unfold stdout_exit_flush.
  eapply mexact_seq; [apply mx_rd| |reflexivity]. cbn [so_buffered so_buf].
  destruct (Z.ltb_spec 0 (zlength p)) as [E|E].
  - eapply mexact_eq; [apply (writefn_later [] true p false); unfold WRITE_MAX; change (zlength (@nil Z)) with 0; lia
                      | reflexivity| reflexivity| rewrite app_nil_r; reflexivity].
  - destruct p; [| unfold zlength in E; cbn in E; lia].
    eapply mexact_eq; [apply mexact_ret| reflexivity| reflexivity| reflexivity].
Qed.

Lemma facts : stdio_facts get set step Phi.
Proof using St get set step Phi Hgs Hss Hsg Hio. ltac2:(PinC.pin_clear [@St; @get; @set; @step; @Phi; @Hgs; @Hss; @Hsg;
  @Hio]).
  split; [exact diag_ok|]. split; [exact emit_first|]. split; [exact emit_buf|].
  split; [exact flush_init| exact flush_buf].
Qed.

End Stdio.

Theorem stdio_ok : stdio_stmt.
Proof.
  intros St get set step Phi (H1 & H2 & H3 & H4). eapply facts; eassumption.
Qed.
End PAStdio.

Module PAModel.
(** * PAModel: the ASan-allocator lemma

    [progA_model_ok : progA_model_stmt]: over any allocator that meets
    [PALaws.AllocLaws], from any start state [PALaws.AStart], the traces of
    [ProgA.progA_tree] are those of [OModel.model o_forced].  It is the
    four pieces of [PAPieces]: [PAMain.compose_ok], [PAStdio.stdio_ok],
    [PARead.read_open_ok], [PALoop.read_loop_ok].

    No axiom, no parameter, no unfinished proof. *)
Import AllocatorLemma_PASemAndPALaws.PALaws AllocatorLemma_PAMainAndPAPieces.PAPieces
  AllocatorLemma_PAMainAndPAPieces.PAMain PAStdio PARead PALoop.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(LiaTuning.lia_tuned).
Theorem progA_model_ok : progA_model_stmt.
Proof. exact (progA_model_of_pieces compose_ok stdio_ok read_open_ok read_loop_ok). Qed.

(** No path returns, from the same pieces. *)
Theorem progA_nopath_ok : progA_nopath_stmt.
Proof. exact (nopath_compose stdio_ok (read_open_ok read_loop_ok)). Qed.
End PAModel.
