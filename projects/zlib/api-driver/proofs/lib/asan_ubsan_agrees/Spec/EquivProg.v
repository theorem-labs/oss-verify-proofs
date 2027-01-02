(* [comment removed for export] *)
From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad MSafe Sim MPaths Harness Adapter Driver Stdio TargetSafe StepB EquivShared.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import NodesEvs.                   
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RelSpec RelSpecF OpenShort DecodeR2.                   
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

Local Notation M := Monad.M.
Ltac splits := repeat (lazymatch goal with |- _ /\ _ => split | |- _ => fail end).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Section More.
Context {StG StC : Type} (debtG : StG -> list event) (debtC : StC -> list event).
Variable stepG : node -> Model -> resp -> Model -> list event -> Prop.
Local Notation fsim := (fsim debtG debtC stepG).
Local Notation fsimeq := (fsimeq debtG debtC stepG).

(* [comment removed for export] *)
(* [comment removed for export] *)

End More.

Section More1.
Context {St : Type} (dG dC : St -> list event) (stepG : node -> Model -> resp -> Model -> list event -> Prop).
(* [comment removed for export] *)
(* [comment removed for export] *)
End More1.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Section TargetSim.
Context {St ptr : Type}.
Variables (debtG debtC : St -> list event).
Variable stepG : node -> Model -> resp -> Model -> list event -> Prop.
Variable RX : list ptr -> rel St St.
Variable raw_malloc : Z -> M St (option ptr).
Variable raw_free : ptr -> M St unit.
Variable emit : Z -> M St unit.
Local Notation fsimeq := (fsimeq debtG debtC stepG).
Local Notation fsim := (fsim debtG debtC stepG).

Hypothesis Hm : forall X n, 0 <= n ->
  fsimeq (RX X) (raw_malloc n) (raw_malloc n)
         (fun r => match r with Some p => fun sG moG sC moC => RX (p :: X) sG moG sC moC /\ n < 2^63 | None => RX X end).
Hypothesis Hf : forall X p, fsimeq (RX (p :: X)) (raw_free p) (raw_free p) (fun _ => RX X).
Hypothesis Hemit : forall X v, fsimeq (RX X) (emit v) (emit v) (fun _ => RX X).

Local Ltac ret_same := apply fsimeq_ret; intros ? ? ? ? HH; exact HH.

(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma fuzz_one_sim : forall X data,
  fsimeq (RX X) (fuzz_one data) (fuzz_one data) (fun _ => RX X).
Proof. intros X data. unfold fuzz_one. ret_same. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

End TargetSim.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Section DriverSim.
Context {St ptr : Type}.
Variables (debtG debtC : St -> list event).
Variable stepG : node -> Model -> resp -> Model -> list event -> Prop.
Variables (ioG ioC : IOStyle St).
Variable drv_malloc : Z -> M St (option ptr).
Variable drv_free : ptr -> M St unit.
Variables (rsG rsC : Z).   (* [comment removed for export] *)
Variable alloc_init : Z -> M St unit.
Variables (runG runC : Z -> list Z -> M St Z).
Variable alloc_count : M St Z.
(* [comment removed for export] *)
Variables (R0 R1 : list ptr -> rel St St).
Local Notation fsimeq := (fsimeq debtG debtC stepG).
Local Notation fsim := (fsim debtG debtC stepG).

Hypothesis H01 : forall X sG moG sC moC, R0 X sG moG sC moC -> R1 X sG moG sC moC.
Hypothesis Hdm0 : forall X n, 0 <= n ->
  fsimeq (R0 X) (drv_malloc n) (drv_malloc n)
         (fun r => match r with Some p => fun sG moG sC moC => R0 (p :: X) sG moG sC moC /\ n < 2^63 | None => R0 X end).
Hypothesis Hdf0 : forall X p, fsimeq (R0 (p :: X)) (drv_free p) (drv_free p) (fun _ => R0 X).
Hypothesis Hdf1 : forall X p, fsimeq (R1 (p :: X)) (drv_free p) (drv_free p) (fun _ => R1 X).
Hypothesis Hperm0 : forall X Y sG moG sC moC, Permutation X Y -> R0 X sG moG sC moC -> R0 Y sG moG sC moC.
Hypothesis Hdiag0 : forall X d, diag_short d -> fsimeq (R0 X) (io_diag ioG d) (io_diag ioC d) (fun _ => R0 X).
Hypothesis Hinit : forall X bm, fsimeq (R0 X) (alloc_init bm) (alloc_init bm) (fun _ => R0 X).
Hypothesis Hcount : forall X, fsimeq (R1 X) alloc_count alloc_count (fun _ => R1 X).
Hypothesis Hrun : forall X cfg payload, fsimeq (R1 X) (runG cfg payload) (runC cfg payload) (fun _ => R1 X).
Hypothesis Hopen : forall X path, fsimeq (R0 X) (msys (NOpenR path) dec_open) (msys (NOpenR path) dec_open) (fun _ => R0 X).   (*        or2: NOpenR *)
Hypothesis Hclose : forall X fd, fsimeq (R0 X) (msys (NClose fd) dec_close) (msys (NClose fd) dec_close) (fun _ => R0 X).
Hypothesis Hread : forall X fd bufG bufC cnt, 0 <= cnt < 2^64 ->
  fsimeq (R0 X) (msys (NRead fd bufG cnt) (dec_read bufG cnt)) (msys (NRead fd bufC cnt) (dec_read bufC cnt))
         (fun a => match a with RdData bs => fun sG moG sC moC => R0 X sG moG sC moC /\ zlength bs <= cnt | RdErr _ => R0 X end).

(* [comment removed for export] *)
Definition rd_rel (X : list ptr) (st : @rd_st ptr) : rel St St := fun sG moG sC moC =>
  R0 (rd_buf st :: X) sG moG sC moC /\ zlength (rd_content st) <= rd_cap st /\ 0 < rd_cap st <= 2 * MAX_INPUT.

Lemma zlength_app' {A} (l1 l2 : list A) : zlength (l1 ++ l2) = zlength l1 + zlength l2.
Proof. unfold zlength. rewrite length_app. lia. Qed.
Lemma zlength_u8s' : forall bs, zlength (u8s_of_bytes bs) = zlength bs.
Proof. intros. unfold u8s_of_bytes, zlength. rewrite length_map. reflexivity. Qed.

Local Ltac ret_same := apply fsimeq_ret; intros ? ? ? ? HH; exact HH.

Lemma read_loop_body_sim : forall X fd path st, zlength path <= PIECE_MAX ->
  fsimeq (rd_rel X st) (read_loop_body ioG drv_malloc drv_free rsG fd path st) (read_loop_body ioC drv_malloc drv_free rsC fd path st)
         (fun r => match r with
                   | inl st' => rd_rel X st'
                   | inr RdExit => fun sG moG sC moC => exists X', R0 X' sG moG sC moC
                   | inr (RdDone buf content) => R0 (buf :: X)
                   end).
Proof.
  intros X fd path st Hpath. unfold read_loop_body.
  eapply fsimeq_bind with
    (Q1 := fun g => match g with
                    | None => fun sG moG sC moC => exists X', R0 X' sG moG sC moC
                    | Some st1 => fun sG moG sC moC => rd_rel X st1 sG moG sC moC /\ rd_content st1 = rd_content st /\ zlength (rd_content st) < rd_cap st1
                    end).
  { apply fsimeq_pointwise. intros sG0 moG0 sC0 moC0 (Ho0 & Hlen & Hcap).
    destruct (Z.eqb_spec (zlength (rd_content st)) (rd_cap st)) as [Heq|Hne].
    - destruct (Z.leb_spec MAX_INPUT (rd_cap st)) as [Hbig|Hsmall].
      + eapply fsimeq_seq; [eapply fsimeq_pre; [apply Hdiag0; exact I| intros ? ? ? ? (-> & -> & -> & ->); exact Ho0]|].
        intros _. apply fsimeq_ret. intros sG moG sC moC Ho. exists (rd_buf st :: X). exact Ho.
      + eapply fsimeq_bind. { eapply fsimeq_pre; [apply Hdm0; lia| intros ? ? ? ? (-> & -> & -> & ->); exact Ho0]. }
        intros [nb|]; cbn beta iota.
        * eapply fsimeq_seq.
          { eapply fsimeq_pre; [apply (Hdf0 (nb :: X) (rd_buf st))|]. intros sG moG sC moC [Ho _]. eapply Hperm0; [apply perm_swap| exact Ho]. }
          intros _. apply fsimeq_ret. intros sG moG sC moC Ho. cbn. unfold rd_rel. cbn. unfold MAX_INPUT in *. splits; auto; lia.
        * eapply fsimeq_seq; [apply Hdiag0; exact I|]. intros _. apply fsimeq_ret. intros sG moG sC moC Ho. exists (rd_buf st :: X). exact Ho.
    - apply fsimeq_ret. intros sG moG sC moC (-> & -> & -> & ->). unfold rd_rel. splits; auto; lia. }
  intros [st1|]; cbn beta iota.
  2:{ ret_same. }
  (* [comment removed for export] *)
  apply fsimeq_pointwise. intros sG1 moG1 sC1 moC1 ((Ho & Hlen & Hcap) & Hct & Hlt).
  set (want0 := rd_cap st1 - zlength (rd_content st)).
  set (want := if 65536 <? want0 then 65536 else want0).
  assert (Hwant : 0 <= want <= want0 /\ want < 2^64). { subst want want0. destruct (Z.ltb_spec 65536 (rd_cap st1 - zlength (rd_content st))); unfold MAX_INPUT in *; lia. }
  eapply fsimeq_bind.
  { eapply fsimeq_pre; [apply (Hread (rd_buf st1 :: X) fd _ _ want); lia|].
    intros ? ? ? ? (-> & -> & -> & ->). exact Ho. }
  intros [e|bs]; cbn beta iota.
  - eapply fsimeq_seq; [apply Hdiag0; exact Hpath|]. intros _. apply fsimeq_ret. intros sG moG sC moC Ho'. exists (rd_buf st1 :: X). exact Ho'.
  - destruct (length bs =? 0)%nat eqn:C.
    + apply fsimeq_ret. intros sG moG sC moC [Ho' _]. exact Ho'.
    + apply fsimeq_ret. intros sG moG sC moC [Ho' Hbs]. unfold rd_rel. cbn. rewrite zlength_app', zlength_u8s', Hct. splits; auto; lia.
Qed.

Lemma read_all_sim : forall X path, zlength path <= PIECE_MAX ->
  fsimeq (R0 X) (read_all ioG drv_malloc drv_free rsG path) (read_all ioC drv_malloc drv_free rsC path)
         (fun r => match r with
                   | RdExit => fun sG moG sC moC => exists X', R0 X' sG moG sC moC
                   | RdDone buf content => R0 (buf :: X)
                   end).
Proof.
  intros X path Hpath. unfold read_all.
  eapply fsimeq_bind; [apply Hopen|]. intros [e|fd]; cbn beta iota.
  - eapply fsimeq_seq; [apply Hdiag0; exact Hpath|]. intros _. apply fsimeq_ret. intros sG moG sC moC Ho. exists X. exact Ho.
  - eapply fsimeq_bind; [apply Hdm0; lia|]. intros [buf|]; cbn beta iota.
    2:{ eapply fsimeq_seq; [apply Hdiag0; exact I|]. intros _. apply fsimeq_ret. intros sG moG sC moC Ho. exists X. exact Ho. }
    eapply fsimeq_bind.
    + eapply fsimeq_pre.
      * apply (fsimeq_loop debtG debtC stepG (rd_rel X)
                 (fun r => match r with RdExit => fun sG moG sC moC => exists X', R0 X' sG moG sC moC
                                        | RdDone buf content => R0 (buf :: X) end)).
        intros st0. eapply fsimeq_post; [apply read_loop_body_sim; exact Hpath|]. intros [st'|[|b c]] sG moG sC moC H; exact H.
      * intros sG moG sC moC [Ho _]. unfold rd_rel. cbn. split; [exact Ho|]. unfold zlength, MAX_INPUT; cbn. lia.
    + intros [|buf' content]; cbn beta iota; [ret_same|].
      eapply fsimeq_seq; [apply Hclose|]. intros _. ret_same.
Qed.

(* [comment removed for export] *)
End DriverSim.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma with_fds_self : forall mo, with_fds (m_fds mo) mo = mo.
Proof. intros [[t p] ? ? ? ? ? ?]. reflexivity. Qed.

(*        sp1: the #2049 open ([open_rel]) reads the file system AND the working folder, and a device answer
   unpins its number; so the transfer agrees on the whole file-system subsystem ([m_fsys]) and builds the other
   side's model rather than asking it to be a [with_fds] of the old one. *)
Lemma nstep_open_xfer : forall path moG rsp moG' evs moC,
  nstep (NOpen path) moG rsp moG' evs -> m_fds moG = m_fds moC -> m_fsys moG = m_fsys moC ->
  exists moC', nstep (NOpen path) moC rsp moC' evs /\ m_fds moC' = m_fds moG'
    /\ m_fsys moC' = m_fsys moC /\ m_fsys moG' = m_fsys moG
    /\ m_vmmaps moC' = m_vmmaps moC /\ m_vmmaps moG' = m_vmmaps moG.
Proof.
  intros path moG rsp moG' evs moC [-> H] Ef Ey.
  assert (Eres : open_res_of moG path = open_res_of moC path).
  { unfold open_res_of. rewrite (m_fs_of_fsys _ _ Ey), (m_cwd_of_fsys _ _ Ey). reflexivity. }
  assert (Eerr : open_errs moG path = open_errs moC path).
  { unfold open_errs. rewrite (m_fs_of_fsys _ _ Ey), (m_cwd_of_fsys _ _ Ey). reflexivity. }
  assert (Hok : forall ent unpin, open_ok_rel moG ent unpin rsp moG' ->
            exists moC', open_ok_rel moC ent unpin rsp moC' /\ m_fds moC' = m_fds moG'
              /\ m_fsys moC' = m_fsys moC /\ m_fsys moG' = m_fsys moG
              /\ m_vmmaps moC' = m_vmmaps moC /\ m_vmmaps moG' = m_vmmaps moG).
  { intros ent unpin [(e & HIn & -> & ->) | (Hlk & -> & ->)].
    - exists moC. split; [left; exists e; split; [exact HIn| split; reflexivity]|].
      rewrite Ef. repeat split; reflexivity.
    - exists (with_fds (fd_insert (m_fds moC) (alloc_fd (m_fds moC)) ent)
               (if unpin then with_fd_unpinned (alloc_fd (m_fds moC)) moC else moC)).
      split.
      + right. rewrite <- Ef. split; [exact Hlk| split; reflexivity].
      + rewrite !m_fds_with_fds, Ef. destruct unpin; repeat split; reflexivity. }
  destruct H as [(e & HIn & -> & ->) | H].
  - exists moC. split.
    + split; [reflexivity|]. left. exists e. rewrite <- Eerr. split; [exact HIn| split; reflexivity].
    + rewrite Ef. repeat split; reflexivity.
  - revert H. rewrite Eres. cbn [nstep]. unfold open_rel.   (* cbn refolds open_rel: no redex *)
    destruct (open_res_of moC path) as [k e| | | | | |]; [destruct e as [ino| |d|b]; [| |destruct d|] | | | | | |];
      cbn [resolved_rel]; intros H; try contradiction.
    all: first
      [ destruct (Hok _ _ H) as (moC' & H1 & H2); exists moC'; split; [split; [reflexivity| right; exact H1]| exact H2]
      | destruct H as [-> ->]; exists moC; split; [split; [reflexivity| right; split; reflexivity]|];
        rewrite Ef; repeat split; reflexivity ].
Qed.

(*        or2: the same for the #2049 read-only open (NOpenR), the api driver's open of argv[1] *)
Lemma nstep_openr_xfer : forall path moG rsp moG' evs moC,
  nstep (NOpenR path) moG rsp moG' evs -> m_fds moG = m_fds moC -> m_fsys moG = m_fsys moC ->
  exists moC', nstep (NOpenR path) moC rsp moC' evs /\ m_fds moC' = m_fds moG'
    /\ m_fsys moC' = m_fsys moC /\ m_fsys moG' = m_fsys moG
    /\ m_vmmaps moC' = m_vmmaps moC /\ m_vmmaps moG' = m_vmmaps moG.
Proof.
  intros path moG rsp moG' evs moC [-> H] Ef Ey.
  destruct (orel0x_cases path) as [(Hne & Hl) | Hs].
  2:{ destruct (orel0x_short path moG rsp moG' Hs H) as [-> _]. exists moC. split.
      - split; [reflexivity|]. unfold orel0x in H |- *.
        destruct (path_max <=? length path)%nat eqn:El; [destruct H as [Hr _]; split; [exact Hr| reflexivity]|].
        destruct path as [|b q]; [destruct H as [Hr _]; split; [exact Hr| reflexivity]|].
        exfalso. apply Nat.leb_gt in El. destruct Hs as [Hs|Hs]; [discriminate Hs| lia].
      - rewrite Ef. repeat split; reflexivity. }
  apply orel0x_plain in H; [|exact Hne|exact Hl].
  assert (Eres : ores_of 0 moG path = ores_of 0 moC path).
  { unfold ores_of. rewrite (m_fs_of_fsys _ _ Ey), (m_cwd_of_fsys _ _ Ey). reflexivity. }
  assert (Eerr : oerrs 0 moG path = oerrs 0 moC path).
  { unfold oerrs. rewrite (m_fs_of_fsys _ _ Ey), (m_cwd_of_fsys _ _ Ey). reflexivity. }
  assert (Hok : forall ent unpin, open_ok_rel moG ent unpin rsp moG' ->
            exists moC', open_ok_rel moC ent unpin rsp moC' /\ m_fds moC' = m_fds moG'
              /\ m_fsys moC' = m_fsys moC /\ m_fsys moG' = m_fsys moG
              /\ m_vmmaps moC' = m_vmmaps moC /\ m_vmmaps moG' = m_vmmaps moG).
  { intros ent unpin [(e & HIn & -> & ->) | (Hlk & -> & ->)].
    - exists moC. split; [left; exists e; split; [exact HIn| split; reflexivity]|].
      rewrite Ef. repeat split; reflexivity.
    - exists (with_fds (fd_insert (m_fds moC) (alloc_fd (m_fds moC)) ent)
               (if unpin then with_fd_unpinned (alloc_fd (m_fds moC)) moC else moC)).
      split.
      + right. rewrite <- Ef. split; [exact Hlk| split; reflexivity].
      + rewrite !m_fds_with_fds, Ef. destruct unpin; repeat split; reflexivity. }
  destruct H as [(e & HIn & -> & ->) | H].
  - exists moC. split.
    + split; [reflexivity|]. apply (proj2 (orel0x_plain path moC _ _ Hne Hl)). left. exists e. rewrite <- Eerr.
      split; [exact HIn| split; reflexivity].
    + rewrite Ef. repeat split; reflexivity.
  - change (resolved_rel moG (ores_of 0 moG path) rsp moG') in H. rewrite Eres in H.
    assert (Hfin : forall moC', resolved_rel moC (ores_of 0 moC path) rsp moC' -> nstep (NOpenR path) moC rsp moC' []).
    { intros moC' Hr. split; [reflexivity|]. apply (proj2 (orel0x_plain path moC _ _ Hne Hl)). right. exact Hr. }
    revert H Hfin. destruct (ores_of 0 moC path) as [k e| | | | | |]; [destruct e as [ino| |d|b]; [| |destruct d|] | | | | | |];
      cbn [resolved_rel]; intros H Hfin; try contradiction.
    all: first
      [ destruct (Hok _ _ H) as (moC' & H1 & H2); exists moC'; split; [apply Hfin; exact H1| exact H2]
      | destruct H as [-> ->]; exists moC; split; [apply Hfin; split; reflexivity|];
        rewrite Ef; repeat split; reflexivity ].
Qed.

Lemma nstep_close_xfer : forall fd moG rsp moG' evs moC,
  nstep (NClose fd) moG rsp moG' evs -> m_fds moG = m_fds moC ->
  nstep (NClose fd) moC rsp (with_fds (m_fds moG') moC) evs /\ moG' = with_fds (m_fds moG') moG.
Proof.
  intros fd moG rsp moG' evs moC (-> & Hfd & H) Ef. cbn [nstep]. rewrite <- Ef.
  destruct (fd_lookup (m_fds moG) (Z_to_bv 64 fd)); destruct H as [-> ->]; rewrite ?m_fds_with_fds; [|rewrite (with_fds_self moG), Ef, with_fds_self]; repeat split; auto; lia.
Qed.

(*        sp1: the #2049 read arm (EISDIR on any folder, the EINVAL position test, the inode's bytes). *)
Lemma nstep_read_xfer : forall fd bufG bufC cnt moG rsp moG' evs moC,
  nstep (NRead fd bufG cnt) moG rsp moG' evs -> m_fds moG = m_fds moC -> m_fsys moG = m_fsys moC ->
  exists rspC, nstep (NRead fd bufC cnt) moC rspC (with_fds (m_fds moG') moC) evs /\ moG' = with_fds (m_fds moG') moG
    /\ dec_read bufC cnt rspC = dec_read bufG cnt rsp.
Proof.
  intros fd bufG bufC cnt moG rsp moG' evs moC [-> H] Ef Ey.
  pose proof (m_fs_of_fsys _ _ Ey) as Es.
  cbn [nstep]. rewrite <- Ef, <- Es. revert H.
  destruct (fd_lookup (m_fds moG) (Z_to_bv 64 fd)) as [e|] eqn:Hlk.
  2: { intros [-> ->]. exists (efferr EBADF). rewrite (with_fds_self moG), Ef, with_fds_self. repeat split; reflexivity. }
  destruct e as [ch|p off|p off|p off|p off|k|sk|pi pw|rd wr|rd wr|si sside sst|ectx|fam]; intros H; try contradiction.
  - revert H. cbv beta iota.
    lazymatch goal with |- context [if ?b then _ else _] => destruct b eqn:Hpos end;
      intros H; cbv beta iota zeta in H |- *.
    + destruct H as [-> ->]. exists (efferr EINVAL). rewrite (with_fds_self moG), Ef, with_fds_self. repeat split; reflexivity.
    + destruct H as [-> ->].
      eexists. split; [split; [reflexivity|]; split; [reflexivity| rewrite m_fds_with_fds; reflexivity]|].
      split; [rewrite m_fds_with_fds; reflexivity|].
      set (bs := file_read (fs_ino_data (m_fs moG) p) off (Z_to_bv 64 cnt)). clearbody bs.
      unfold dec_read. cbn. unfold Uaccess.delivered_writes. destruct bs; cbn; [reflexivity|].
      rewrite !bv_eqb_refl. reflexivity.
  - destruct H as [-> ->]. exists (efferr EISDIR). rewrite (with_fds_self moG), Ef, with_fds_self. repeat split; reflexivity.
Qed.

Section FdNodes.
Context {St : Type} (debtG debtC : St -> list event).
Variable stepG : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis stepG_sub : forall n mo r mo' e, ~ nf_node n -> stepG n mo r mo' e -> nstep n mo r mo' e.   (* [comment removed for export] *)
Variable R : rel St St.
Local Notation fsimeq := (fsimeq debtG debtC stepG).
Local Notation fsim := (fsim debtG debtC stepG).
(*        sp1: the file-system agreement is on [m_fsys] (image and working folder), which the #2049 open reads. *)
Hypothesis Rmodels : forall sG moG sC moC, R sG moG sC moC ->
  minv moG /\ minv moC /\ m_halted moG = None /\ m_halted moC = None /\ m_fds moG = m_fds moC /\ m_fsys moG = m_fsys moC.
Hypothesis Rtables : forall sG moG sC moC moG' moC', R sG moG sC moC ->
  m_vmmaps moG' = m_vmmaps moG -> m_vmmaps moC' = m_vmmaps moC ->
  minv moG' -> minv moC' -> m_halted moG' = None -> m_halted moC' = None ->
  m_fds moG' = m_fds moC' -> m_fsys moG' = m_fsys moC' -> R sG moG' sC moC'.

Lemma R_fds : forall sG moG sC moC moG', R sG moG sC moC ->
  moG' = with_fds (m_fds moG') moG -> minv moG' -> minv (with_fds (m_fds moG') moC) ->
  m_halted moG' = None -> m_halted (with_fds (m_fds moG') moC) = None ->
  R sG moG' sC (with_fds (m_fds moG') moC).
Proof.
  intros sG moG sC moC moG' HR E MG MC HG HC. pose proof (Rmodels _ _ _ _ HR) as (_ & _ & _ & _ & Hfds & Hfs).
  eapply Rtables; [exact HR| rewrite E; apply m_vmmaps_with_fds| apply m_vmmaps_with_fds| exact MG| exact MC| exact HG| exact HC| rewrite m_fds_with_fds; reflexivity| rewrite E; exact Hfs].
Qed.

(*        or2: the #2049 read-only open (NOpenR); minv is kept on every step of it (DecodeR2) *)
Lemma open_sim : forall path,
  fsimeq R (msys (NOpenR path) dec_open) (msys (NOpenR path) dec_open) (fun _ => R).
Proof.
  intros path. unfold fsimeq. apply fsim_sys. intros sG moG sC moC HR. pose proof (Rmodels _ _ _ _ HR) as (MiG & MiC & HhG & HhC & Hfds & Hfs). split.
  - intros rspG moG' evs a Hst Hd. apply stepG_sub in Hst; [|cbn; tauto]. split; [left; exact (proj1 Hst)|].
    destruct (nstep_openr_xfer _ _ _ _ _ moC Hst Hfds Hfs) as (moC' & HstC & E1 & E2 & E3 & E4 & E5).
    pose proof (minv_preserved_openr _ _ _ _ _ MiG HhG Hst) as [HhG' HmG].
    pose proof (minv_preserved_openr _ _ _ _ _ MiC HhC HstC) as [HhC' HmC].
    exists rspG, moC', a. split; [exact HstC|]. split; [exact Hd|]. split; [reflexivity|].
    eapply Rtables; [exact HR| exact E5| exact E4| exact HmG| exact HmC| exact HhG'| exact HhC'| symmetry; exact E1| congruence].
  - intros code moG' Hx. cbn in Hx. destruct Hx.
Qed.

Lemma close_sim : forall fd,
  fsimeq R (msys (NClose fd) dec_close) (msys (NClose fd) dec_close) (fun _ => R).
Proof.
  intros fd. unfold fsimeq. apply fsim_sys. intros sG moG sC moC HR. pose proof (Rmodels _ _ _ _ HR) as (MiG & MiC & HhG & HhC & Hfds & Hfs). split.
  - intros rspG moG' evs a Hst Hd. apply stepG_sub in Hst; [|cbn; tauto]. split; [left; exact (proj1 Hst)|].
    destruct (nstep_close_xfer _ _ _ _ _ moC Hst Hfds) as [HstC E].
    pose proof (minv_preserved_plain2 _ _ _ _ _ MiG HhG Hst I) as [HhG' HmG].
    pose proof (minv_preserved_plain2 _ _ _ _ _ MiC HhC HstC I) as [HhC' HmC].
    exists rspG, (with_fds (m_fds moG') moC), a. split; [exact HstC|]. split; [exact Hd|]. split; [reflexivity|]. eapply R_fds; eauto.
  - intros code moG' Hx. cbn in Hx. destruct Hx.
Qed.

Lemma read_sim : forall fd bufG bufC cnt, 0 <= cnt < 2^64 ->
  fsimeq R (msys (NRead fd bufG cnt) (dec_read bufG cnt)) (msys (NRead fd bufC cnt) (dec_read bufC cnt))
         (fun a => match a with RdData bs => fun sG moG sC moC => R sG moG sC moC /\ zlength bs <= cnt | RdErr _ => R end).
Proof.
  intros fd bufG bufC cnt Hcnt. unfold fsimeq. apply fsim_sys. intros sG moG sC moC HR. pose proof (Rmodels _ _ _ _ HR) as (MiG & MiC & HhG & HhC & Hfds & Hfs). split.
  - intros rspG moG' evs a Hst Hd. apply stepG_sub in Hst; [|cbn; tauto]. split; [left; exact (proj1 Hst)|].
    destruct (nstep_read_xfer fd bufG bufC cnt _ _ _ _ moC Hst Hfds Hfs) as (rspC & HstC & E & HdC).
    pose proof (minv_preserved_plain2 _ _ _ _ _ MiG HhG Hst I) as [HhG' HmG].
    pose proof (minv_preserved_plain2 _ _ _ _ _ MiC HhC HstC I) as [HhC' HmC].
    exists rspC, (with_fds (m_fds moG') moC), a. split; [exact HstC|]. split; [rewrite HdC; exact Hd|]. split; [reflexivity|].
    pose proof (R_fds sG moG sC moC moG' HR E HmG HmC HhG' HhC') as HR'.
    destruct a as [e|bs]; [exact HR'|]. split; [exact HR'|].
    pose proof (nstep_dec_read fd bufG cnt _ _ _ _ Hcnt Hst) as (_ & a' & Hd' & Ha'). rewrite Hd in Hd'. injection Hd' as <-.
    destruct Ha' as (p & off & _ & _ & -> & _). unfold zlength.
    pose proof (length_file_read_le_count (fs_ino_data (m_fs moG) p) off cnt Hcnt). lia.
  - intros code moG' Hx. cbn in Hx. destruct Hx.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
End FdNodes.
