(** * MgT.TdRead —         (minigzip S3's TD facts, 2026-11-03): a read FILE's read / readv and fread.

    - [read_step_ghost] / [readv_step_ghost]: on lps's read (readv) step from a model whose fd table and file
      system are the ghost's, the new model's are [GzStW.read_resW]'s ghost;
    - [dec_rv2W_lps]: lps's readv response passes [GzStdioMg.dec_rv2W] with [read_resW]'s answer;
    - [g_sys_readW_spec] / [g_sys_readv2W_spec]: the two read actions follow [read_resW];
    - [mg_stdio_read_spec], [mg_fread_loop_spec]: __stdio_read and fread's loop on a read fd of a held file
      (       's [MgRFile.rfile]) are defined (each round reads at least a byte or ends the loop);
    - [tdW_fread]: S3's TD_fread on        's [rfF] FILE, its fd in range. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState ITree Nodes Decode RelSpecF Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad MSafe Prog KStep Stdio.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzRel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzGhost GzStW GzStdioMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MOwn MFile.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgWFile MgRLoad MgRFile MgStdioR.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgT Require Import TdW TdNodes TdWrite.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).

(** A read keeps the ghost's shape and the program state. *)
Lemma read_resW_gwf : forall s fd n r bs s', gwf s -> read_resW s fd n = Some (r, bs, s') -> gwf s' /\ gs_p s' = gs_p s.
Proof.
  intros s fd n r bs s' [Hn [Hs Hc]] ER. unfold read_resW in ER. cbv zeta in ER.
  destruct (fd_lookup (gs_fds s) (wz fd)) as [e|];
    [| injection ER as _ _ <-; exact (conj (conj Hn (conj Hs Hc)) eq_refl)].
  destruct e; try discriminate ER; try (injection ER as _ _ <-; exact (conj (conj Hn (conj Hs Hc)) eq_refl)).
  destruct (rw_pos_einvalb _ n); [injection ER as _ _ <-; exact (conj (conj Hn (conj Hs Hc)) eq_refl)|].
  injection ER as _ _ <-.
  split; [| reflexivity]. split; [cbn [gs_fds set_ghost]; apply nodup_insert; exact Hn|].
  split; [exact Hs| apply chan_insert; exact Hc].
Qed.

(** lps's read step moves the model as [read_resW] moves the ghost. *)
Lemma read_step_ghost : forall s fd B n r bs s' mo rsp mo' evs,
  m_fds mo = gs_fds s -> m_fs mo = gs_fs s -> read_resW s fd n = Some (r, bs, s') ->
  nstep (NRead fd B n) mo rsp mo' evs ->
  m_fds mo' = gs_fds s' /\ m_fs mo' = gs_fs s' /\ (m_vmmaps mo', m_kernel mo') = (m_vmmaps mo, m_kernel mo).
Proof.
  intros s fd B n r bs s' mo rsp mo' evs EF EFS ER Hst. cbn [nstep] in Hst. destruct Hst as [_ Hst].
  rewrite EF, EFS in Hst. unfold read_resW in ER. cbv zeta in ER.
  destruct (fd_lookup (gs_fds s) (wz fd)) as [e|];
    [| injection ER as _ _ <-; destruct Hst as [_ ->]; split; [exact EF| split; [exact EFS| reflexivity]]].
  destruct e; try discriminate ER; try contradiction;
    try (injection ER as _ _ <-; destruct Hst as [_ ->]; split; [exact EF| split; [exact EFS| reflexivity]]).
  destruct (rw_pos_einvalb _ n);
    [injection ER as _ _ <-; destruct Hst as [_ ->]; split; [exact EF| split; [exact EFS| reflexivity]]|].
  injection ER as _ _ <-. destruct Hst as [_ ->].
  cbn [gs_fds gs_fs set_ghost m_fds m_fs m_vmmaps with_fds]. split; [reflexivity| split; [exact EFS| reflexivity]].
Qed.

Lemma readv_step_ghost : forall s fd B0 n0 B1 n1 r bs s' mo rsp mo' evs,
  m_fds mo = gs_fds s -> m_fs mo = gs_fs s -> read_resW s fd (n0 + n1) = Some (r, bs, s') ->
  nstep (NReadvF fd B0 n0 B1 n1) mo rsp mo' evs ->
  m_fds mo' = gs_fds s' /\ m_fs mo' = gs_fs s' /\ (m_vmmaps mo', m_kernel mo') = (m_vmmaps mo, m_kernel mo).
Proof.
  intros s fd B0 n0 B1 n1 r bs s' mo rsp mo' evs EF EFS ER Hst. cbn [nstep] in Hst. destruct Hst as [_ Hst].
  rewrite EF, EFS in Hst. unfold read_resW in ER. cbv zeta in ER.
  destruct (fd_lookup (gs_fds s) (wz fd)) as [e|];
    [| injection ER as _ _ <-; destruct Hst as [_ ->]; split; [exact EF| split; [exact EFS| reflexivity]]].
  destruct e; try discriminate ER; try contradiction;
    try (injection ER as _ _ <-; destruct Hst as [_ ->]; split; [exact EF| split; [exact EFS| reflexivity]]).
  destruct (rw_pos_einvalb _ (n0 + n1));
    [injection ER as _ _ <-; destruct Hst as [_ ->]; split; [exact EF| split; [exact EFS| reflexivity]]|].
  injection ER as _ _ <-. destruct Hst as [_ ->].
  cbn [gs_fds gs_fs set_ghost m_fds m_fs m_vmmaps with_fds]. split; [reflexivity| split; [exact EFS| reflexivity]].
Qed.

Lemma dec_rv2W_err : forall B0 n0 B1 e, 1 <= e <= 4095 -> dec_rv2W B0 n0 B1 (- e) [] (efferr e) = Some tt.
Proof.
  intros B0 n0 B1 e He. unfold efferr. rewrite errno_ret_wz by exact He. unfold eff0, dec_rv2W.
  replace (- e <? 0) with true by (symmetry; apply Z.ltb_lt; lia).
  rewrite (proj2 (Fs.bv_eqb_eq _ _) eq_refl). reflexivity.
Qed.

Lemma dec_rv2W_data : forall B0 n0 B1 (bs : list byte),
  dec_rv2W B0 n0 B1 (zlen bs) bs (mkEffect (len_word bs) (readv2_writes B0 n0 B1 bs) []) = Some tt.
Proof.
  intros B0 n0 B1 bs. unfold dec_rv2W.
  replace (zlen bs <? 0) with false by (symmetry; apply Z.ltb_ge; unfold zlen; lia).
  rewrite (proj2 (Fs.bv_eqb_eq _ _) eq_refl), wl_eqb_refl. reflexivity.
Qed.

(** lps's readv response passes the decoder. *)
Lemma dec_rv2W_lps : forall s fd B0 n0 B1 n1 r bs s' mo rsp mo' evs, 0 < n0 + n1 <= 0x7ffff000 ->
  m_fds mo = gs_fds s -> m_fs mo = gs_fs s -> read_resW s fd (n0 + n1) = Some (r, bs, s') ->
  nstep (NReadvF fd B0 n0 B1 n1) mo rsp mo' evs -> dec_rv2W B0 n0 B1 r bs rsp = Some tt.
Proof.
  intros s fd B0 n0 B1 n1 r bs s' mo rsp mo' evs Hn EF EFS ER Hst. cbn [nstep] in Hst. destruct Hst as [_ Hst].
  rewrite EF, EFS in Hst. unfold read_resW in ER. cbv zeta in ER.
  destruct (fd_lookup (gs_fds s) (wz fd)) as [e|];
    [| injection ER as <- <- _; destruct Hst as [-> _]; apply dec_rv2W_err; unfold EBADF; lia].
  destruct e; try discriminate ER; try contradiction;
    try (injection ER as <- <- _; destruct Hst as [-> _]; apply dec_rv2W_err; unfold EBADF, EISDIR; lia).
  destruct (rw_pos_einvalb _ (n0 + n1));
    [injection ER as <- <- _; destruct Hst as [-> _]; apply dec_rv2W_err; unfold EINVAL; lia|].
  injection ER as <- <- _. destruct Hst as [-> _].
  apply dec_rv2W_data.
Qed.

Section WithCeiling.
Context {CE__ : Ceiling}.

Lemma read_resW_p : forall s fd n r bs s', read_resW s fd n = Some (r, bs, s') -> gs_p s' = gs_p s.
Proof.
  intros s fd n r bs s' ER. unfold read_resW in ER. cbv zeta in ER.
  destruct (fd_lookup (gs_fds s) (wz fd)) as [e|]; [| injection ER as _ _ <-; reflexivity].
  destruct e; try discriminate ER; try (injection ER as _ _ <-; reflexivity).
  destruct (rw_pos_einvalb _ n); [injection ER as _ _ <-; reflexivity|].
  injection ER as _ _ <-. reflexivity.
Qed.

Lemma pick_z_spec : forall (P : @assn GSt), mspec P pick_z (fun _ => P).
Proof.
  intros P. unfold pick_z. eapply mspec_bind; [apply mspec_pick|]. intros bs. apply mspec_ret.
  intros s mo [H _]. exact H.
Qed.

Lemma g_sys_readW_spec : forall X fd n s0 r bs s',
  fd_rangeb fd = true -> 0 < n <= 0x7ffff000 -> read_resW s0 fd n = Some (r, bs, s') ->
  mspec (fun s mo => s = s0 /\ own_g X s mo) (g_sys_readW fd n)
        (fun rb s mo => own_g X s mo /\ rb = (r, map bv_unsigned bs) /\ s = s').
Proof.
  intros X fd n s0 r bs s' Hr Hn ER. unfold g_sys_readW.
  eapply mspec_bind; [apply mspec_get|]. intros s1.
  apply mspec_pointwise. intros s2 mo2 [-> (-> & Ho)].
  assert (Hc : fd_rangeb fd && (0 <? n) && (n <=? 0x7ffff000) = true).
  { rewrite Hr. replace (0 <? n) with true by (symmetry; apply Z.ltb_lt; lia).
    replace (n <=? 0x7ffff000) with true by (symmetry; apply Z.leb_le; lia). reflexivity. }
  rewrite Hc, ER.
  destruct (own_g_ghost _ _ _ Ho) as [EF EFS].
  eapply mspec_bind with (Q1 := fun _ s mo => s = s0 /\ mo = mo2); [eapply mspec_conseq; [apply pick_z_spec| |]|].
  { intros s mo H. exact H. } { intros a s mo H. exact H. }
  intros B.
  eapply mspec_bind with (Q1 := fun _ s mo => s = s0 /\ OWN X (Gg (gs_fds s') (gs_fs s')) (gs_p s0) mo).
  - apply mspec_sys. intros s mo [-> ->]. split; [exact I|]. intros rsp mo' evs Hst.
    exists tt. split; [exact (dec_rdW_lps s0 fd B n r bs s' mo2 rsp mo' evs Hn EF EFS ER Hst)|].
    split; [reflexivity|].
    destruct (read_step_ghost s0 fd B n r bs s' mo2 rsp mo' evs EF EFS ER Hst) as (E1 & E2 & E3).
    eapply own_g_node; [exact Ho| exact Hst| exact I| exact E3| exact E1| exact E2].
  - intros u. apply mspec_pointwise. intros s mo [-> H].
    eapply mspec_bind with (Q1 := fun _ s mo' => s = s' /\ mo' = mo); [apply mspec_put; intros s3 mo3 [_ ->]; split; reflexivity|].
    intros u'. apply mspec_ret. intros s3 mo3 [-> ->]. split; [| split; reflexivity].
    unfold own_g. rewrite (read_resW_p _ _ _ _ _ _ ER). exact H.
Qed.

(** lps has no readv node on a device fd (Lib/Nodes [nsafe] at NReadvF); [read_resW] answers none there. *)
Lemma readv_nsafe : forall s fd n r bs s' mo B0 n0 B1 n1, m_fds mo = gs_fds s ->
  read_resW s fd n = Some (r, bs, s') -> nsafe (NReadvF fd B0 n0 B1 n1) mo.
Proof.
  intros s fd n r bs s' mo B0 n0 B1 n1 EF ER. cbn [nsafe]. rewrite EF. unfold read_resW in ER. cbv zeta in ER.
  destruct (fd_lookup (gs_fds s) (wz fd)) as [[]|]; try exact I; discriminate ER.
Qed.

Lemma g_sys_readv2W_spec : forall X fd n0 n1 s0 r bs s',
  fd_rangeb fd = true -> 0 < n0 -> 0 < n1 -> n0 + n1 <= 0x7ffff000 -> read_resW s0 fd (n0 + n1) = Some (r, bs, s') ->
  mspec (fun s mo => s = s0 /\ own_g X s mo) (g_sys_readv2W fd n0 n1)
        (fun rb s mo => own_g X s mo /\ rb = (r, map bv_unsigned bs) /\ s = s').
Proof.
  intros X fd n0 n1 s0 r bs s' Hr H0 H1 Hn ER. unfold g_sys_readv2W.
  eapply mspec_bind; [apply mspec_get|]. intros s1.
  apply mspec_pointwise. intros s2 mo2 [-> (-> & Ho)].
  assert (Hc : fd_rangeb fd && (0 <? n0) && (0 <? n1) && (n0 + n1 <=? 0x7ffff000) = true).
  { rewrite Hr. replace (0 <? n0) with true by (symmetry; apply Z.ltb_lt; lia).
    replace (0 <? n1) with true by (symmetry; apply Z.ltb_lt; lia).
    replace (n0 + n1 <=? 0x7ffff000) with true by (symmetry; apply Z.leb_le; lia). reflexivity. }
  rewrite Hc, ER.
  destruct (own_g_ghost _ _ _ Ho) as [EF EFS].
  eapply mspec_bind with (Q1 := fun _ s mo => s = s0 /\ mo = mo2); [eapply mspec_conseq; [apply pick_z_spec| |]|].
  { intros s mo H. exact H. } { intros a s mo H. exact H. }
  intros B0.
  eapply mspec_bind with (Q1 := fun _ s mo => s = s0 /\ mo = mo2); [eapply mspec_conseq; [apply pick_z_spec| |]|].
  { intros s mo H. exact H. } { intros a s mo H. exact H. }
  intros B1.
  eapply mspec_bind with (Q1 := fun _ s mo => s = s0 /\ OWN X (Gg (gs_fds s') (gs_fs s')) (gs_p s0) mo).
  - apply mspec_sys. intros s mo [-> ->]. split; [exact (readv_nsafe s0 fd (n0 + n1) r bs s' mo2 B0 n0 B1 n1 EF ER)|]. intros rsp mo' evs Hst.
    exists tt. split; [exact (dec_rv2W_lps s0 fd B0 n0 B1 n1 r bs s' mo2 rsp mo' evs ltac:(lia) EF EFS ER Hst)|].
    split; [reflexivity|].
    destruct (readv_step_ghost s0 fd B0 n0 B1 n1 r bs s' mo2 rsp mo' evs EF EFS ER Hst) as (E1 & E2 & E3).
    eapply own_g_node; [exact Ho| exact Hst| exact (readv_nsafe s0 fd (n0 + n1) r bs s' mo2 B0 n0 B1 n1 EF ER)| exact E3| exact E1| exact E2].
  - intros u. apply mspec_pointwise. intros s mo [-> H].
    eapply mspec_bind with (Q1 := fun _ s mo' => s = s' /\ mo' = mo); [apply mspec_put; intros s3 mo3 [_ ->]; split; reflexivity|].
    intros u'. apply mspec_ret. intros s3 mo3 [-> ->]. split; [| split; reflexivity].
    unfold own_g. rewrite (read_resW_p _ _ _ _ _ _ ER). exact H.
Qed.

(** __stdio_read on a read fd of a held file: defined; at most [len] bytes; the fd still reads the file. *)
Lemma mg_stdio_read_spec : forall X f len s0 p F off,
  fd_rangeb (mf_fd f) = true -> rfile s0 (mf_fd f) p F off -> 1 <= len <= 0x7ffff000 - FBUFSIZ ->
  mspec (fun s mo => s = s0 /\ GR X s mo) (mg_stdio_read f len)
        (fun bf s mo => GR X s mo /\ mf_fd (snd bf) = mf_fd f /\ zlen (fst bf) <= len
                        /\ (zlen (fst bf) = 0 -> mf_eof (snd bf) = true \/ False)
                        /\ exists off', rfile s (mf_fd f) p F off').
Proof.
  intros X f len s0 p F off Hr Hrf Hl. unfold mg_stdio_read, FBUFSIZ in *.
  set (Q1 := fun (rb : Z * list Z) s mo => GR X s mo /\ fst rb = zlen (snd rb) /\ zlen (snd rb) <= len - 1 + 1024
                                          /\ exists off', rfile s (mf_fd f) p F off').
  eapply mspec_bind with (Q1 := Q1).
  - destruct (Z.eqb_spec len 1) as [E1|E1].
    + destruct (read_resW_rf s0 (mf_fd f) 1024 p F off Hrf ltac:(lia)) as (s' & ER & Hrf' & _ & _).
      intros s mo [-> [Ho Hw]].
      eapply etwf_mono; [exact (g_sys_readW_spec X (mf_fd f) 1024 s0 _ _ s' Hr ltac:(lia) ER s0 mo (conj eq_refl Ho))|].
      intros [rb st] mo' H. cbn [fst snd] in H |- *. destruct H as (Ho' & -> & ->).
      unfold Q1. cbn [fst snd]. split; [split; [exact Ho'| exact (proj1 (read_resW_gwf _ _ _ _ _ _ Hw ER))]|].
      pose proof (lsub_zlen_min F off 1024) as Hz.
      destruct Hrf as (_ & _ & Hoff & _). specialize (Hz ltac:(lia) ltac:(lia)).
      assert (Em : zlen (map bv_unsigned (gz_bytes (lsub F off 1024))) = zlen (lsub F off 1024))
        by (unfold zlen; rewrite length_map, gz_bytes_length; reflexivity).
      rewrite Em. split; [reflexivity|]. split; [lia|]. exists (off + zlen (lsub F off 1024)). exact Hrf'.
    + destruct (read_resW_rf s0 (mf_fd f) (len - 1 + 1024) p F off Hrf ltac:(lia)) as (s' & ER & Hrf' & _ & _).
      intros s mo [-> [Ho Hw]].
      eapply etwf_mono; [exact (g_sys_readv2W_spec X (mf_fd f) (len - 1) 1024 s0 _ _ s' Hr ltac:(lia) ltac:(lia) ltac:(lia) ER
                                  s0 mo (conj eq_refl Ho))|].
      intros [rb st] mo' H. cbn [fst snd] in H |- *. destruct H as (Ho' & -> & ->).
      unfold Q1. cbn [fst snd]. split; [split; [exact Ho'| exact (proj1 (read_resW_gwf _ _ _ _ _ _ Hw ER))]|].
      pose proof (lsub_zlen_min F off (len - 1 + 1024)) as Hz.
      destruct Hrf as (_ & _ & Hoff & _). specialize (Hz ltac:(lia) ltac:(lia)).
      assert (Em : zlen (map bv_unsigned (gz_bytes (lsub F off (len - 1 + 1024)))) = zlen (lsub F off (len - 1 + 1024)))
        by (unfold zlen; rewrite length_map, gz_bytes_length; reflexivity).
      rewrite Em. split; [reflexivity|]. split; [lia|]. exists (off + zlen (lsub F off (len - 1 + 1024))). exact Hrf'.
  - intros [r bs]. apply mspec_pointwise. intros s mo (Ho & Er & Hb & Hrf'). cbn [fst snd] in Er, Hb.
    assert (Hr0 : 0 <= r) by (rewrite Er; unfold zlen; lia).
    replace (r <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
    destruct (Z.eqb_spec r 0) as [R0|R0].
    + apply mspec_ret. intros s' mo' [-> ->]. cbn [fst snd mf_with_eof mf_fd mf_eof].
      split; [exact Ho|]. split; [reflexivity|]. split; [unfold zlen; cbn [length Z.of_nat]; lia|].
      split; [intros _; left; reflexivity| exact Hrf'].
    + destruct (Z.leb_spec r (len - 1)) as [R1|R1].
      * apply mspec_ret. intros s' mo' [-> ->]. cbn [fst snd].
        split; [exact Ho|]. split; [reflexivity|]. split; [lia|]. split; [intros E; lia| exact Hrf'].
      * apply mspec_ret. intros s' mo' [-> ->]. cbn [fst snd mf_with_buf mf_fd].
        split; [exact Ho|]. split; [reflexivity|].
        assert (Lf : zlen (firstn (Z.to_nat len) bs) = len) by (unfold zlen in *; rewrite length_firstn; lia).
        split; [lia|]. split; [intros E; lia| exact Hrf'].
Qed.

(** fread's loop: defined while the fuel exceeds the bytes it still wants. *)
Lemma mg_fread_loop_spec : forall fuel X f len s0 p F off,
  fd_rangeb (mf_fd f) = true -> rfile s0 (mf_fd f) p F off -> len <= 0x7ffff000 - FBUFSIZ ->
  (Z.to_nat len < fuel)%nat ->
  mspec (fun s mo => s = s0 /\ GR X s mo) (mg_fread_loop fuel f len) (fun _ s mo => GR X s mo).
Proof.
  induction fuel as [|fuel IH]; intros X f len s0 p F off Hr Hrf Hl Hf; [lia|].
  cbn [mg_fread_loop].
  destruct (Z.leb_spec len 0) as [L0|L0]; [apply mspec_ret; intros s mo [_ H]; exact H|].
  destruct (mf_eof f) eqn:Ee; [apply mspec_ret; intros s mo [_ H]; exact H|].
  eapply mspec_bind; [apply (mg_stdio_read_spec X f len s0 p F off Hr Hrf ltac:(lia))|].
  intros [bs f']. apply mspec_pointwise. intros s mo (Ho & Efd & Hb & _ & off' & Hrf').
  cbn [fst snd] in Efd, Hb.
  destruct (Z.eqb_spec (zlen bs) 0) as [Z0|Z0]; [apply mspec_ret; intros s1 mo1 [-> ->]; exact Ho|].
  assert (Hz0 : 0 <= zlen bs) by (unfold zlen; lia).
  unfold FBUFSIZ in *.
  eapply mspec_bind.
  - eapply mspec_pre; [apply (IH X f' (len - zlen bs) s p F off'); [rewrite Efd; exact Hr| rewrite Efd; exact Hrf'| lia|]|].
    + lia.
    + intros s1 mo1 [-> ->]. split; [reflexivity| exact Ho].
  - intros r. destruct r as [rest f'']. apply mspec_ret. intros s1 mo1 H. exact H.
Qed.

(** S3's TD_fread: fread(buf, 1, MG_BUFLEN, f) on a read FILE ([rfF]) whose fd is in range. *)
Lemma tdW_fread : forall (f : mfile) (s0 : GSt) (p : Fs.ino) (F : list Z) (pos : Z),
  rfF s0 f p F pos -> fd_rangeb (mf_fd f) = true ->
  tdW (fun s => s = s0) (mg_fread f MG_BUFLEN) (fun _ _ => True).
Proof.
  intros f s0 p F pos (Hwr & off & Hrf & _) Hr X. unfold mg_fread, MG_BUFLEN.
  cbv zeta.
  set (k := Z.min (zlen (mf_buf f)) 16384).
  assert (Hk : 0 <= k <= 16384) by (unfold k; assert (0 <= zlen (mf_buf f)) by (unfold zlen; lia); lia).
  eapply mspec_bind.
  - eapply mspec_pre; [apply (mg_fread_loop_spec (S (Z.to_nat (16384 - k))) X
                              (mf_with_buf (skipn (Z.to_nat k) (mf_buf f)) f) (16384 - k) s0 p F off);
                         [exact Hr| exact Hrf| unfold FBUFSIZ; lia| lia]|].
    intros s mo [-> H]. split; [reflexivity| exact H].
  - intros [rest f']. apply mspec_ret. intros s mo H. split; [exact I| exact H].
Qed.

End WithCeiling.
