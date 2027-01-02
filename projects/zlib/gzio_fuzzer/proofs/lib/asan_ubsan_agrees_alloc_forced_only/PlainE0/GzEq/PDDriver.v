(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/Spec/ProgDetDriver.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 450 of its 632 lines of code are new or changed and 273 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/ubsan_agrees_alloc_forced_only/PlainE0/GzEq/PDDriver.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Uapi.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem ITree Nodes Decode Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Malloc Monad Stdio Driver Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzH Require Import GzioNodesMF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt GzProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzEq Require Import GzRef GzCanon PDW PDNodes PDMalloc PDStdio.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Ltac splits := repeat (lazymatch goal with |- _ /\ _ => split | |- _ => fail end).

(* ------------------------------------------------------------------------- *)
(* The diagnostics                                                           *)
(* ------------------------------------------------------------------------- *)

Definition diag_bytes (d : diag_msg) : list Z :=
  match d with
  | DUsage a => msg_usage a
  | DCannotOpen p => msg_cannot_open p
  | DReadError p => msg_read_error p
  | DOom => concat pieces_oom
  | DTooBig => msg_too_big
  | DShortHdr => msg_short_hdr
  | DCfgOverrun => msg_cfg_overrun
  end.

Definition diag_short (d : diag_msg) : Prop :=
  match d with DUsage a | DCannotOpen a | DReadError a => zlength a < 2^32 | _ => True end.

Lemma concat_pieces_usage : forall a, concat (pieces_usage a) = msg_usage a.
Proof. intros a. unfold pieces_usage, msg_usage. cbn [concat]. rewrite !app_nil_l, app_nil_r. reflexivity. Qed.
Lemma concat_pieces_cannot_open : forall a, concat (pieces_cannot_open a) = msg_cannot_open a.
Proof. intros a. unfold pieces_cannot_open, msg_cannot_open. cbn [concat]. rewrite !app_nil_l. reflexivity. Qed.
Lemma concat_pieces_read_error : forall a, concat (pieces_read_error a) = msg_read_error a.
Proof. intros a. unfold pieces_read_error, msg_read_error. cbn [concat]. rewrite !app_nil_l. reflexivity. Qed.

Section Diag.
Context {St : Type}.
Variable X : list event -> Prop.

Lemma s_diag_W : forall d tr0 (Kt : St -> Model -> list bool -> Prop), diag_short d ->
  mspecW no_enomemG X (fun s mo w tr => Kt s mo w /\ tr = tr0) (@s_diag St d)
               (fun _ s mo w tr => Kt s mo w /\ tr = tr0 ++ evw 2 (diag_bytes d)).
Proof.
  intros d tr0 Kt Hd. destruct d as [a|a|a| | | |]; cbn [s_diag diag_bytes diag_short] in *.
  - eapply mspecW_post; [apply stderr_fprintf_W; repeat constructor; unfold zlength in *; cbn; lia|].
    intros _ s mo w tr [HK ->]. split; [exact HK|]. rewrite concat_pieces_usage. reflexivity.
  - eapply mspecW_post; [apply stderr_fprintf_W; repeat constructor; unfold zlength in *; cbn; lia|].
    intros _ s mo w tr [HK ->]. split; [exact HK|]. rewrite concat_pieces_cannot_open. reflexivity.
  - eapply mspecW_post; [apply stderr_fprintf_W; repeat constructor; unfold zlength in *; cbn; lia|].
    intros _ s mo w tr [HK ->]. split; [exact HK|]. rewrite concat_pieces_read_error. reflexivity.
  - apply stderr_fwrite_W. vm_compute. reflexivity.
  - eapply mspecW_post; [apply stderr_fprintf_W; repeat constructor; vm_compute; reflexivity|].
    intros _ s mo w tr [HK ->]. split; [exact HK|]. reflexivity.
  - apply stderr_fwrite_W. vm_compute. reflexivity.
  - apply stderr_fwrite_W. vm_compute. reflexivity.
Qed.

End Diag.

(* ------------------------------------------------------------------------- *)
(* The fd table and the open                                                 *)
(* ------------------------------------------------------------------------- *)

Lemma alloc_fd_std : alloc_fd fds_std = Z_to_bv 64 3.
Proof. vm_compute. reflexivity. Qed.

Lemma fd_freeb_std : forall mo, m_fds mo = fds_std -> fd_freeb mo = true.
Proof. intros mo H. unfold fd_freeb. rewrite H, alloc_fd_std. vm_compute. reflexivity. Qed.

Lemma filter_idem : forall {A} (f : A -> bool) (l : list A), List.filter f (List.filter f l) = List.filter f l.
Proof.
  intros A f l. induction l as [|a l IH]; [reflexivity|]. cbn [List.filter].
  destruct (f a) eqn:E; [cbn [List.filter]; rewrite E, IH; reflexivity| exact IH].
Qed.

Lemma fd_insert_insert : forall l k e e', fd_insert (fd_insert l k e) k e' = fd_insert l k e'.
Proof.
  intros l k e e'. unfold fd_insert. cbn [List.filter fst]. rewrite bv_eqb_refl. cbn [negb]. f_equal. apply filter_idem.
Qed.

Lemma fd_remove_insert_std : forall e, fd_remove (fd_insert fds_std (Z_to_bv 64 3) e) (Z_to_bv 64 3) = fds_std.
Proof. intros e. vm_compute. reflexivity. Qed.

Lemma open_class_cases : forall path fs,
  (openable_b (map (Z_to_bv 8) path) fs = false /\ open_class path fs = OCFail)
  \/ (openable_b (map (Z_to_bv 8) path) fs = true /\ path_eqb (map (Z_to_bv 8) path) dot_path = true /\ open_class path fs = OCDir)
  \/ (openable_b (map (Z_to_bv 8) path) fs = true /\ path_eqb (map (Z_to_bv 8) path) dot_path = false /\
      exists data, fs_lookup fs (map (Z_to_bv 8) path) = Some data /\ open_class path fs = OCFile data).
Proof.
  intros path fs. unfold openable_b, open_class. cbv zeta.
  destruct (path_max <=? length (map (Z_to_bv 8) path))%nat; [left; auto|].
  destruct (map (Z_to_bv 8) path) as [|c p'] eqn:E; [left; auto|].
  destruct (path_eqb (c :: p') dot_path) eqn:Ed; [right; left; auto|].
  destruct (fs_lookup fs (c :: p')) as [data|] eqn:Ef; [right; right; eauto| left; auto].
Qed.

Lemma Z_to_bv_3 : forall v, 3 <= v <= 4096 -> Z_to_bv 64 v = Z_to_bv 64 3 -> v = 3.
Proof.
  intros v Hv E. apply (f_equal bv_unsigned) in E. rewrite !unsigned_lit in E by lia. exact E.
Qed.

(* ------------------------------------------------------------------------- *)
(* Arithmetic of the read loop (the source's)                              *)
(* ------------------------------------------------------------------------- *)

Lemma firstn_add_skipn : forall {A} n k (l : list A), (n <= length l)%nat ->
  firstn n l ++ firstn k (skipn n l) = firstn (n + k) l.
Proof.
  intros A n. induction n as [|n IH]; intros k l H; [reflexivity|].
  destruct l as [|x l]; cbn in H; [lia|]. cbn [firstn skipn app Nat.add]. f_equal. apply IH. lia.
Qed.

Lemma firstn_prefix_len : forall {A} n c (l : list A), (n <= length l)%nat ->
  firstn n l ++ firstn c (skipn n l) = firstn (n + length (firstn c (skipn n l))) l.
Proof.
  intros A n c l H. rewrite <- firstn_add_skipn by exact H. f_equal.
  rewrite length_firstn. rewrite firstn_min_length. reflexivity.
Qed.

Lemma file_read_lit : forall data n cnt, 0 <= cnt < 2^64 -> Z.of_nat n < 2^64 ->
  file_read data (Z_to_bv 64 (Z.of_nat n)) (Z_to_bv 64 cnt) = firstn (Z.to_nat cnt) (skipn n data).
Proof.
  intros data n cnt Hc Hn. rewrite file_read_unguarded. unfold word_to_nat. rewrite !unsigned_lit by lia.
  rewrite Nat2Z.id. reflexivity.
Qed.

Definition capk (c : Z) : Prop := exists k, (k <= 10)%nat /\ c = 65536 * 2 ^ (Z.of_nat k).

Lemma capk_le : forall c, capk c -> 65536 <= c <= 67108864.
Proof.
  intros c (k & Hk & ->). split.
  - pose proof (Z.pow_le_mono_r 2 0 (Z.of_nat k) ltac:(lia) ltac:(lia)). lia.
  - pose proof (Z.pow_le_mono_r 2 (Z.of_nat k) 10 ltac:(lia) ltac:(lia)). change (2^10) with 1024 in *. lia.
Qed.

Lemma capk_double : forall c, capk c -> c < 67108864 -> capk (c * 2).
Proof.
  intros c (k & Hk & ->) Hlt. exists (S k). split.
  - destruct (Nat.eq_dec k 10) as [->|NE]; [cbn in Hlt; lia| lia].
  - rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. lia.
Qed.

Lemma size_ok : forall n, 0 <= n <= 2^62 -> size_overflows n = false.
Proof. intros n Hn. unfold size_overflows. apply Z.leb_gt. lia. Qed.

Lemma zlength_map_bv : forall (data : list byte), zlength (map bv_unsigned data) = zlength data.
Proof. intros. unfold zlength. rewrite length_map. reflexivity. Qed.

(* ------------------------------------------------------------------------- *)
(* The driver                                                                *)
(* ------------------------------------------------------------------------- *)

(** The ghost the harness reads: lps's initial fd table and the input file system. *)
Definition Gh (fs : Fs) (s : GSt) : Prop := gs_fds s = fds_std /\ gs_fs s = fs.

Section Drv.
Context {CE__ : Ceiling}.

(** The allocator invariant the driver carries to the harness, with its malloc / free specs. *)
Variable Ia : PState -> Prop.
Hypothesis Ia_malloc : forall X n (K : assnW (St:=PState)), fstable K -> size_overflows n = false ->
  mspecW no_enomemG X (fun s mo w tr => K s mo w tr /\ Ia s) (raw_malloc n)
    (fun r s mo w tr => (K s mo w tr /\ Ia s) /\ r <> None).
Hypothesis Ia_free : forall X p (K : assnW (St:=PState)), fstable K ->
  mspecW no_enomemG X (fun s mo w tr => K s mo w tr /\ Ia s) (raw_free p) (fun _ s mo w tr => K s mo w tr /\ Ia s).

Lemma lift_Ia : forall {A} X (c : Monad.M PState A) (K : assnW (St:=GSt)) (R : A -> Prop),
  fstableG K ->
  (forall Kp : assnW (St:=PState), fstable Kp ->
     mspecW no_enomemG X (fun s mo w tr => Kp s mo w tr /\ Ia s) c (fun a s mo w tr => (Kp s mo w tr /\ Ia s) /\ R a)) ->
  mspecW no_enomemG X (fun s mo w tr => K s mo w tr /\ Ia (gs_p s)) (lift c)
    (fun a s mo w tr => (K s mo w tr /\ Ia (gs_p s)) /\ R a).
Proof.
  intros A X c K R HK Hc. apply mspecW_pointwise. intros s0 mo0 w0 tr0 H0.
  eapply mspecW_conseq; [apply (mspecW_lift_at X c s0 (fun p mo w tr => K (set_p p s0) mo w tr /\ Ia p)); apply Hc| |].
  - intros p mo w tr p' mo' Hp Hso Hfd Hfs. exact (HK (set_p p s0) mo w tr p' mo' Hp Hso Hfd Hfs).
  - intros s mo w tr (-> & -> & -> & ->). split; [reflexivity|]. cbv beta. rewrite set_p_gs_p. exact H0.
  - intros a s mo w tr (p & -> & (HKp & HI) & HR). split; [split; [exact HKp| exact HI]| exact HR].
Qed.

Lemma drv_malloc_Ia : forall X n (K : assnW (St:=GSt)), fstableG K -> size_overflows n = false ->
  mspecW no_enomemG X (fun s mo w tr => K s mo w tr /\ Ia (gs_p s)) (drv_malloc_g n)
    (fun r s mo w tr => (K s mo w tr /\ Ia (gs_p s)) /\ r <> None).
Proof.
  intros X n K HK Hn. unfold drv_malloc_g. apply lift_Ia; [exact HK|]. intros Kp HKp. apply Ia_malloc; assumption.
Qed.

Lemma drv_free_Ia : forall X p (K : assnW (St:=GSt)), fstableG K ->
  mspecW no_enomemG X (fun s mo w tr => K s mo w tr /\ Ia (gs_p s)) (drv_free_g p)
    (fun _ s mo w tr => K s mo w tr /\ Ia (gs_p s)).
Proof.
  intros X p K HK. unfold drv_free_g.
  eapply mspecW_post; [apply (lift_Ia X (raw_free p) K (fun _ => True)); [exact HK|]|].
  - intros Kp HKp. eapply mspecW_post; [apply Ia_free; exact HKp|]. intros u s mo w tr H. split; [exact H| exact I].
  - intros u s mo w tr [H _]. exact H.
Qed.

Section ReadLoop.
Variable X : list event -> Prop.
Variable rstage : Z.
Variable fs : Fs.
Variable path : list Z.
Variable tr0 : list event.
Variable w1 : list bool.

Local Notation mspecG := (mspecW no_enomemG X).

Definition Ifile (p : list byte) (data : list byte) (st : @rd_st bptr) : assnW (St:=GSt) :=
  fun s mo w tr => exists n, rd_content st = map bv_unsigned (firstn n data) /\ (n <= length data)%nat
    /\ m_fds mo = fd_insert fds_std (Z_to_bv 64 3) (FdFile p (Z_to_bv 64 (Z.of_nat n)))
    /\ m_fs mo = fs /\ fs_lookup fs p = Some data
    /\ Z.of_nat n <= rd_cap st /\ capk (rd_cap st) /\ ps_so (gs_p s) = stdout_init /\ Gh fs s /\ Ia (gs_p s)
    /\ w = w1 /\ tr = tr0.

Definition Qfile (p : list byte) (data : list byte) (r : rd_result (ptr:=bptr)) : assnW (St:=GSt) :=
  fun s mo w tr => m_fs mo = fs /\ ps_so (gs_p s) = stdout_init /\ Gh fs s /\ Ia (gs_p s) /\ w = w1 /\
    match r with
    | RdExit => 67108864 <= zlength data /\ tr = tr0 ++ evw 2 msg_too_big
    | RdDone _ content => content = map bv_unsigned data /\ zlength data < 67108864 /\ tr = tr0
        /\ exists off, m_fds mo = fd_insert fds_std (Z_to_bv 64 3) (FdFile p off)
    end.

Definition Kobs (fds : list (word * FdEntry)) (so : stdout_st) (tr1 : list event) : assnW (St:=GSt) :=
  fun s mo w tr => m_fds mo = fds /\ m_fs mo = fs /\ ps_so (gs_p s) = so /\ Gh fs s /\ w = w1 /\ tr = tr1.

Lemma Kobs_fstable : forall fds so tr1, fstableG (Kobs fds so tr1).
Proof using fs w1.
  intros fds so tr1 s mo w tr p' mo' (H1 & H2 & H3 & (H4 & H4') & H5 & H6) Hso Hfd Hfs.
  unfold Kobs, Gh. cbn [set_p gs_p gs_fds gs_fs].
  split; [rewrite Hfd; exact H1|]. split; [rewrite Hfs; exact H2|]. split; [rewrite Hso; exact H3|].
  split; [split; assumption|]. split; assumption.
Qed.

Lemma read_loop_body_file_W : forall p data st,
  mspecG (Ifile p data st) (read_loop_body io_g drv_malloc_g drv_free_g rstage 3 path st)
    (fun r => match r with inl st' => Ifile p data st' | inr v => Qfile p data v end).
Proof.
  intros p data st. unfold read_loop_body.
  apply mspecW_pointwise. intros s0 mo0 w2 tr1 (n & Hc & Hn & Hfd & Hfs & Hdata & Hcap & Hk & Hso & HG & HI & -> & ->).
  pose proof (capk_le _ Hk) as Hkb.
  assert (Hlen : zlength (rd_content st) = Z.of_nat n).
  { rewrite Hc. unfold zlength. rewrite length_map, length_firstn. lia. }
  eapply mspecW_bind with (Q1 := fun g s mo w tr => match g with
       | None => Qfile p data RdExit s mo w tr
       | Some st1 => Ifile p data st1 s mo w tr /\ rd_content st1 = rd_content st /\ Z.of_nat n < rd_cap st1 end).
  - destruct (Z.eqb_spec (zlength (rd_content st)) (rd_cap st)) as [Eq|NE].
    + destruct (MAX_INPUT <=? rd_cap st) eqn:Emax.
      * apply Z.leb_le in Emax. unfold MAX_INPUT in Emax.
        eapply mspecW_seq.
        { eapply mspecW_pre; [apply (s_diag_W X DTooBig tr0 (fun s mo w => s = s0 /\ mo = mo0 /\ w = w1)); exact I|].
          intros s mo w tr (-> & -> & -> & ->). auto. }
        intros _. apply mspecW_ret. intros s mo w tr ((-> & -> & ->) & ->). unfold Qfile.
        splits; try assumption; try reflexivity.
        assert (Z.of_nat n = 67108864) by lia. unfold zlength. lia.
      * apply Z.leb_gt in Emax. unfold MAX_INPUT in Emax.
        eapply mspecW_bind.
        { eapply mspecW_pre; [apply (drv_malloc_Ia X (rd_cap st * 2) (Kobs (m_fds mo0) stdout_init tr0));
            [apply Kobs_fstable| apply size_ok; lia]|].
          intros s mo w tr (-> & -> & -> & ->). unfold Kobs. splits; auto. }
        intros [nb|]; [|apply mspecW_pure; intros []; reflexivity].
        apply mspecW_pure. intros _.
        eapply mspecW_seq; [apply drv_free_Ia; apply Kobs_fstable|]. intros _.
        apply mspecW_ret. intros s mo w tr ((Hfd' & Hfs' & Hso' & HG' & -> & ->) & HI'). unfold Ifile. cbn [rd_content rd_cap].
        split; [|split; [reflexivity| lia]].
        exists n. splits; auto; try congruence; try lia. apply capk_double; [exact Hk| lia].
    + apply mspecW_ret. intros s mo w tr (-> & -> & -> & ->). split; [|split; [reflexivity| lia]].
      exists n. splits; auto.
  - intros [st1|]; [|apply mspecW_ret; intros s mo w tr H; exact H].
    apply mspecW_pointwise.
    intros s1 mo1 w3 tr1' ((n' & Hc1 & Hn1 & Hfd1 & Hfs1 & _ & Hcap1 & Hk1 & Hso1 & HG1 & HI1 & -> & ->) & Hc' & Hlt).
    assert (En : n' = n).
    { rewrite Hc in Hc'. rewrite Hc1 in Hc'. apply (f_equal (@length Z)) in Hc'. rewrite !length_map, !length_firstn in Hc'. lia. }
    subst n'.
    pose proof (capk_le _ Hk1) as Hkb1.
    eapply mspecW_bind with (Q1 := fun s' s mo w tr => s = s1 /\ mo = mo1 /\ w = w1 /\ tr = tr0); [apply mspecW_get; auto|].
    intros _.
    cbv zeta. rewrite Hlen.
    set (cnt := Z.min (rd_cap st1 - Z.of_nat n) 65536).
    assert (Hcnt : 0 < cnt <= rd_cap st1 - Z.of_nat n) by (unfold cnt; lia).
    assert (Hlk : fd_lookup (m_fds mo1) (Z_to_bv 64 3) = Some (FdFile p (Z_to_bv 64 (Z.of_nat n)))).
    { rewrite Hfd1, fd_lookup_insert, bv_eqb_refl. reflexivity. }
    eapply mspecW_bind with (Q1 := fun a s mo w tr => s = s1 /\ w = w1 /\ tr = tr0 /\ m_fs mo = fs /\
        a = RdData (file_read data (Z_to_bv 64 (Z.of_nat n)) (Z_to_bv 64 cnt)) /\
        m_fds mo = fd_insert fds_std (Z_to_bv 64 3)
          (FdFile p (Z_to_bv 64 (Z.of_nat n + Z.of_nat (length (file_read data (Z_to_bv 64 (Z.of_nat n)) (Z_to_bv 64 cnt))))))).
    { apply msysW_plain; [exact I| reflexivity|].
      intros s mo w tr rsp mo' evs a (-> & -> & -> & ->) Hst Hd.
      rewrite <- Hfs1 in Hdata.
      destruct (stepG_read_file 3 rstage cnt mo1 w1 rsp mo' evs a p (Z_to_bv 64 (Z.of_nat n)) data ltac:(lia) Hlk Hdata ltac:(apply rw_pos_lit_false; lia) Hst Hd)
        as (-> & -> & ->).
      rewrite app_nil_r. splits; [reflexivity| reflexivity| reflexivity| rewrite m_fs_with_fds; exact Hfs1| reflexivity|].
      rewrite m_fds_with_fds, Hfd1, fd_insert_insert. unfold len_word. rewrite lit_add_lit. reflexivity. }
    intros a. apply mspecW_pointwise. intros s2 mo2 w4 tr2 (-> & -> & -> & Hfs2 & -> & Hfd2).
    rewrite (file_read_lit data n cnt) in Hfd2 |- * by lia.
    set (bs := firstn (Z.to_nat cnt) (skipn n data)) in *.
    destruct (Nat.eqb_spec (length bs) 0) as [E0|NE0].
    + apply mspecW_ret. intros s mo w tr (-> & -> & -> & ->). unfold Qfile.
      assert (Hsk : skipn n data = []).
      { apply length_zero_iff_nil in E0. unfold bs in E0.
        destruct (skipn n data) as [|x l] eqn:Esk; [reflexivity|]. exfalso.
        destruct (Z.to_nat cnt) eqn:Ec; [lia|]. cbn in E0. discriminate. }
      assert (Hnd : n = length data).
      { pose proof (length_skipn n data) as L. rewrite Hsk in L. cbn in L. lia. }
      splits; try assumption; try reflexivity.
      * rewrite Hc1. f_equal. subst n. apply firstn_all.
      * unfold zlength. lia.
      * exists (Z_to_bv 64 (Z.of_nat n + Z.of_nat (length bs))). exact Hfd2.
    + apply mspecW_ret. intros s mo w tr (-> & -> & -> & ->). unfold Ifile. cbn [rd_content rd_cap].
      exists (n + length bs)%nat. splits; auto.
      * rewrite Hc1. unfold u8s_of_bytes. rewrite <- map_app. f_equal. apply firstn_prefix_len. exact Hn1.
      * unfold bs. rewrite length_firstn, length_skipn. lia.
      * rewrite Hfd2. f_equal. f_equal. f_equal. lia.
      * unfold bs. rewrite length_firstn. lia.
Qed.

Definition Idir (st : @rd_st bptr) : assnW (St:=GSt) :=
  fun s mo w tr => fd_lookup (m_fds mo) (Z_to_bv 64 3) = Some FdDir /\ m_fs mo = fs /\ ps_so (gs_p s) = stdout_init
                 /\ Gh fs s /\ Ia (gs_p s) /\ w = w1 /\ tr = tr0 /\ rd_content st = [] /\ rd_cap st = 65536.

Definition Qdir (r : rd_result (ptr:=bptr)) : assnW (St:=GSt) :=
  fun s mo w tr => r = RdExit /\ m_fs mo = fs /\ ps_so (gs_p s) = stdout_init /\ Gh fs s /\ Ia (gs_p s)
                 /\ tr = tr0 ++ evw 2 (msg_read_error path).

Lemma read_loop_body_dir_W : forall st, zlength path < 2^32 ->
  mspecG (Idir st) (read_loop_body io_g drv_malloc_g drv_free_g rstage 3 path st)
    (fun r => match r with inl st' => Idir st' | inr v => Qdir v end).
Proof.
  intros st Hpath. unfold read_loop_body.
  apply mspecW_pointwise. intros s0 mo0 w0 tr1 (Hfd & Hfs & Hso & HG & HI & -> & -> & Hc & Hcap).
  rewrite Hc, Hcap. cbn [zlength length Z.of_nat]. change (0 =? 65536) with false. cbv iota.
  eapply mspecW_bind with (Q1 := fun g s mo w tr => g = Some st /\ s = s0 /\ mo = mo0 /\ w = w1 /\ tr = tr0);
    [apply mspecW_ret; intros s mo w tr (-> & -> & -> & ->); auto|].
  intros g. apply mspecW_pointwise. intros s1 mo1 w2 tr2 (-> & -> & -> & -> & ->).
  eapply mspecW_bind with (Q1 := fun s' s mo w tr => s = s0 /\ mo = mo0 /\ w = w1 /\ tr = tr0); [apply mspecW_get; auto|].
  intros _.
  cbv zeta. rewrite Hcap, Hc. change (Z.min (65536 - zlength (@nil Z)) 65536) with 65536.
  eapply mspecW_bind with (Q1 := fun a s mo w tr => s = s0 /\ mo = mo0 /\ w = w1 /\ tr = tr0 /\ exists e, a = RdErr e).
  { apply msysW_plain; [exact I| reflexivity|].
    intros s mo w tr rsp mo' evs a (-> & -> & -> & ->) Hst Hd.
    destruct (stepG_read_dir 3 rstage 65536 mo0 w1 rsp mo' evs a ltac:(lia) Hfd Hst Hd) as (-> & -> & He).
    rewrite app_nil_r. auto. }
  intros a. apply mspecW_pointwise. intros s2 mo2 w3 tr3 (-> & -> & -> & -> & e & ->).
  eapply mspecW_seq.
  { eapply mspecW_pre; [apply (s_diag_W X (DReadError path) tr0 (fun s mo w => s = s0 /\ mo = mo0 /\ w = w1)); exact Hpath|].
    intros s mo w tr (-> & -> & -> & ->). auto. }
  intros _. apply mspecW_ret. intros s mo w tr ((-> & -> & ->) & ->). unfold Qdir. splits; auto.
Qed.

End ReadLoop.

(* ------------------------------------------------------------------------- *)
(* The reference's trace at the driver's open                                *)
(* ------------------------------------------------------------------------- *)

Context {RIS : Type}.
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable ri_init2 : M RSt (RIS + Z).
Variable ri_inflate : RIS -> list Z -> Z -> M RSt (RIS * Z * list Z * Z * option (list Z)).
Variable ri_reset : RIS -> RIS.
Variable ri_end : RIS -> M RSt Z.
Variable rfuel : nat.

Local Notation ftrace := (file_traceG strerror vsnprintf ri_init2 ri_inflate ri_reset ri_end rfuel).
Local Notation ctrace := (ctraceG_of strerror vsnprintf ri_init2 ri_inflate ri_reset ri_end rfuel).
Local Notation rcalls := (gz_calls strerror vsnprintf ri_init2 ri_inflate ri_reset ri_end rfuel).

(** canonG's trace once argv has two entries: the driver's open of [path], answered ([ok]) or not. *)
Definition ra_traceG (path : list Z) (fs : Fs) (ok : bool) (w : list bool) : option ctraceG :=
  match (if ok then open_class path fs else OCFail) with
  | OCFail => Some (mkCTG [(2, msg_cannot_open path)] 2 fs)
  | OCDir => Some (mkCTG [(2, msg_read_error path)] 2 fs)
  | OCFile data => ftrace (map bv_unsigned data) fs w
  end.

Lemma ctrace_2 : forall argv fs ok w, Z.of_nat (length argv) = 2 -> ctrace argv fs ok w = ra_traceG (nth 1 argv []) fs ok w.
Proof. intros argv fs ok w H. unfold ctraceG_of. rewrite H. reflexivity. Qed.

Lemma ctrace_usage : forall argv fs ok w, Z.of_nat (length argv) <> 2 ->
  ctrace argv fs ok w = Some (mkCTG [(2, msg_usage (nth 0 argv []))] 2 fs).
Proof. intros argv fs ok w H. unfold ctraceG_of. apply Z.eqb_neq in H. rewrite H. reflexivity. Qed.

Section ReadAll.
Variable X : list event -> Prop.
Variable rstage : Z.
Variable fs : Fs.
Variable path : list Z.
Variable tr0 : list event.
Variable w0 : list bool.
Hypothesis Hpath : zlength path < 2^32.

Local Notation mspecG := (mspecW no_enomemG X).

Definition Qra (r : rd_result (ptr:=bptr)) : assnW (St:=GSt) :=
  fun s mo w tr => m_fs mo = fs /\ ps_so (gs_p s) = stdout_init /\ Gh fs s /\ Ia (gs_p s) /\
    match r with
    | RdExit => exists ct, ra_traceG path fs (negb (hd false w0)) (tl w0) = Some ct /\ cg_code ct = 2 /\ cg_fs ct = fs
                /\ tr = tr0 ++ evws (cg_out ct)
    | RdDone _ content => exists data, open_class path fs = OCFile data /\ content = map bv_unsigned data
                /\ zlength data < 67108864 /\ hd false w0 = false /\ w = tl w0 /\ tr = tr0 /\ m_fds mo = fds_std
    end.

Lemma read_all_W :
  mspecG (fun s mo w tr => m_fds mo = fds_std /\ m_fs mo = fs /\ ps_so (gs_p s) = stdout_init /\ Gh fs s
                         /\ Ia (gs_p s) /\ w = w0 /\ tr = tr0)
    (read_all io_g drv_malloc_g drv_free_g rstage path) Qra.
Proof.
  unfold read_all. apply mspecW_pointwise. intros s0 mo0 w1 tr1 (Hfd0 & Hfs0 & Hso0 & HG0 & HI0 & -> & ->).
  set (p := map (Z_to_bv 8) path).
  assert (Hrf : fs_refusable (NOpen p) mo0 = openable_b p fs).
  { rewrite refusable_open, (fd_freeb_std mo0 Hfd0), Hfs0. reflexivity. }
  eapply mspecW_bind with (Q1 := fun a s mo w tr => s = s0 /\ tr = tr0 /\ m_fs mo = fs /\
      match a with
      | SErr _ => mo = mo0 /\ (openable_b p fs = true -> hd false w0 = true)
      | SVal v => v = 3 /\ openable_b p fs = true /\ hd false w0 = false /\ w = tl w0
                  /\ m_fds mo = fd_insert fds_std (Z_to_bv 64 3) (if path_eqb p dot_path then FdDir else FdFile p (Z_to_bv 64 0))
      end).
  { apply msysW_node; [exact I|].
    intros s mo w tr rsp mo' evs a (-> & -> & -> & ->) Hst Hd.
    destruct (stepW_open p mo0 w0 rsp mo' evs a Hst Hd) as (-> & Ha). rewrite app_nil_r.
    destruct a as [e|v].
    - destruct Ha as (-> & Hb). rewrite <- Hrf. auto.
    - destruct Ha as (Hv & Hr & Hr' & Hb & ->). rewrite Hfd0, alloc_fd_std in Hv. apply Z_to_bv_3 in Hv; [|exact Hr]. subst v.
      rewrite Hrf in Hr'. rewrite m_fs_with_fds, m_fds_with_fds. rewrite Hfd0.
      unfold wrest. rewrite Hrf, Hr'. splits; auto. }
  intros a. apply mspecW_pointwise. intros s1 mo1 w2 tr2 (-> & -> & Hfs1 & Ha).
  destruct a as [e|v].
  - destruct Ha as (-> & Hb).
    eapply mspecW_seq.
    { eapply mspecW_pre; [apply (s_diag_W X (DCannotOpen path) tr0 (fun s mo w => s = s0 /\ mo = mo0 /\ w = w2)); exact Hpath|].
      intros s mo w tr (-> & -> & -> & ->). auto. }
    intros _. apply mspecW_ret. intros s mo w tr ((-> & -> & ->) & ->). unfold Qra. splits; auto.
    exists (mkCTG [(2, msg_cannot_open path)] 2 fs). splits; try reflexivity.
    + unfold ra_traceG. destruct (negb (hd false w0)) eqn:Eok; [|reflexivity].
      destruct (open_class_cases path fs) as [(_ & ->)|[(Hop & _)|(Hop & _)]]; [reflexivity| |];
        fold p in Hop; rewrite (Hb Hop) in Eok; discriminate Eok.
    + cbn [cg_out evws map concat fst snd]. rewrite app_nil_r. reflexivity.
  - destruct Ha as (-> & Hop & Hb & -> & Hfd1).
    eapply mspecW_bind.
    { eapply mspecW_pre; [apply (drv_malloc_Ia X 65536 (Kobs fs (tl w0) (m_fds mo1) stdout_init tr0));
        [apply Kobs_fstable| apply size_ok; lia]|].
      intros s mo w tr (-> & -> & -> & ->). unfold Kobs. splits; auto. }
    intros [buf|]; [|apply mspecW_pure; intros []; reflexivity]. apply mspecW_pure. intros _.
    destruct (open_class_cases path fs) as [(Hop' & _)|[(_ & Hdot & Hcl)|(_ & Hndot & data & Hdata & Hcl)]];
      [fold p in Hop'; congruence| |].
    + fold p in Hdot. rewrite Hdot in Hfd1.
      eapply mspecW_bind.
      { eapply mspecW_pre.
        - apply (mspecW_loop no_enomemG X (read_loop_body io_g drv_malloc_g drv_free_g rstage 3 path)
                  (Idir fs tr0 (tl w0)) (Qdir fs path tr0)).
          intros st. apply read_loop_body_dir_W. exact Hpath.
        - intros s mo w tr ((Hfd & Hfs & Hso & HG & -> & ->) & HI). unfold Idir. cbn [rd_content rd_cap]. splits; auto.
          rewrite Hfd, Hfd1, fd_lookup_insert, bv_eqb_refl. reflexivity. }
      intros r. apply mspecW_pointwise. intros s2 mo2 w3 tr3 (-> & Hfs2 & Hso2 & HG2 & HI2 & ->).
      apply mspecW_ret. intros s mo w tr (-> & -> & -> & ->). unfold Qra. splits; auto.
      exists (mkCTG [(2, msg_read_error path)] 2 fs). splits; try reflexivity.
      * unfold ra_traceG. rewrite Hb. cbn [negb]. rewrite Hcl. reflexivity.
      * cbn [cg_out evws map concat fst snd]. rewrite app_nil_r. reflexivity.
    + fold p in Hndot, Hdata. rewrite Hndot in Hfd1.
      eapply mspecW_bind.
      { eapply mspecW_pre.
        - apply (mspecW_loop no_enomemG X (read_loop_body io_g drv_malloc_g drv_free_g rstage 3 path)
                  (Ifile fs tr0 (tl w0) p data) (Qfile fs tr0 (tl w0) p data)).
          intros st. apply read_loop_body_file_W.
        - intros s mo w tr ((Hfd & Hfs & Hso & HG & -> & ->) & HI). unfold Ifile. exists 0%nat. cbn [rd_content rd_cap firstn map].
          splits; auto; try lia.
          + rewrite Hfd, Hfd1. reflexivity.
          + exists 0%nat. split; [lia| reflexivity]. }
      intros r. destruct r as [|buf' content].
      * apply mspecW_ret. intros s mo w tr (Hfs2 & Hso2 & HG2 & HI2 & _ & Hbig & ->). unfold Qra. splits; auto.
        exists (mkCTG [(2, msg_too_big)] 2 fs). splits; try reflexivity.
        unfold ra_traceG. rewrite Hb. cbn [negb]. rewrite Hcl. unfold file_traceG. cbv zeta.
        rewrite zlength_map_bv. destruct (Z.leb_spec 67108864 (zlength data)); [reflexivity| lia].
      * apply mspecW_pointwise. intros s2 mo2 w3 tr3 (Hfs2 & Hso2 & HG2 & HI2 & -> & -> & Hsmall & -> & off & Hfd2).
        eapply mspecW_bind with (Q1 := fun _ s mo w tr => s = s2 /\ m_fs mo = fs /\ w = tl w0 /\ tr = tr0 /\ m_fds mo = fds_std).
        { apply msysW_plain; [exact I| reflexivity|].
          intros s mo w tr rsp mo' evs a (-> & -> & -> & ->) Hst Hd.
          assert (Hlk : fd_lookup (m_fds mo2) (Z_to_bv 64 3) <> None).
          { rewrite Hfd2, fd_lookup_insert, bv_eqb_refl. discriminate. }
          destruct (stepG_close_open 3 mo2 (tl w0) rsp mo' evs Hlk Hst) as (-> & ->).
          rewrite app_nil_r, m_fs_with_fds, m_fds_with_fds, Hfd2, fd_remove_insert_std. splits; auto. }
        intros _. apply mspecW_ret. intros s mo w tr (-> & Hfs3 & -> & -> & Hfd3). unfold Qra. splits; auto.
        exists data. splits; auto.
Qed.

End ReadAll.

(* ------------------------------------------------------------------------- *)
(* main_model                                                                *)
(* ------------------------------------------------------------------------- *)

(** What the harness needs from the driver, and what it gives back: the calls end where the reference's
    [gz_calls] ends (the file system, the rest of the word), [run]'s status is the adapter's verdict, and the
    lines are on stdout (the first written, the rest buffered).  [NM] is the row's premise on the input file
    system (gzio's two name premises, at the row). *)
Definition run_pre (fs : Fs) (wh : list bool) (tr0 : list event) : assnW (St:=GSt) :=
  fun s mo w tr => m_fds mo = fds_std /\ m_fs mo = fs /\ ps_so (gs_p s) = stdout_init /\ Gh fs s /\ Ia (gs_p s)
    /\ w = wh /\ tr = tr0.

Definition run_post (fs : Fs) (payload : list Z) (ncalls : nat) (wh : list bool) (tr0 : list event) (status : Z)
    : assnW (St:=GSt) :=
  fun s mo w tr => exists rcs fds' w', rcalls payload ncalls fds_std fs wh = Some (rcs, fds', m_fs mo, w')
    /\ status = (if bad_of rcs then 78 else 0)
    /\ zlength (so_buf (ps_so (gs_p s))) < 2^62
    /\ tr ++ evw 1 (so_buf (ps_so (gs_p s))) = tr0 ++ evw 1 (concat (map dec_line rcs)).

Variable NM : Fs -> Prop.
Variable run : Z -> list Z -> M GSt Z.
Hypothesis H_RUN : forall X fs cfg payload wh tr0, zlength payload < 67108864 -> Forall (fun b => 0 <= b < 256) payload ->
  NM fs ->
  mspecW no_enomemG X (run_pre fs wh tr0) (run cfg payload)
    (fun status => run_post fs payload (Z.to_nat (Z.land cfg 3 + 1)) wh tr0 status).

(** The payload is bytes of the input file (the harness's decoder reads them as unsigned chars). *)
Lemma Forall_skipn_ok : forall {A} (P : A -> Prop) n l, Forall P l -> Forall P (skipn n l).
Proof. intros A P n. induction n as [|n IH]; intros [|x l] H; cbn; auto. inversion H; subst. apply IH. assumption. Qed.

Lemma bytes_nonneg : forall (data : list byte), Forall (fun b => 0 <= b < 256) (map bv_unsigned data).
Proof.
  intros data. induction data as [|x data IH]; cbn; constructor; [| exact IH].
  pose proof (bv_unsigned_in_range _ x) as Hr.
  split; [lia | first [exact (proj2 Hr) | (unfold bv_modulus in Hr; simpl in Hr; lia)]].
Qed.

Section Main.
Variable X : list event -> Prop.
Variable rstage : Z.
Variable fs : Fs.
Variable tr0 : list event.
Variable w0 : list bool.

Local Notation mspecG := (mspecW no_enomemG X).

Definition Qmain (argv : list (list Z)) (code : Z) : assnW (St:=GSt) :=
  fun s mo w tr => exists ct, ctrace argv fs (negb (hd false w0)) (tl w0) = Some ct /\ code = cg_code ct
     /\ m_fs mo = cg_fs ct /\ zlength (so_buf (ps_so (gs_p s))) < 2^62
     /\ tr ++ evw 1 (so_buf (ps_so (gs_p s))) = tr0 ++ evws (cg_out ct).

Lemma err_exit_W : forall d buf fds w1 tr1, diag_short d ->
  mspecG (fun s mo w tr => Kobs fs w1 fds stdout_init tr1 s mo w tr /\ Ia (gs_p s))
    (mbind (io_diag io_g d) (fun _ => mbind (drv_free_g buf) (fun _ => mret 2)))
    (fun c s mo w tr => c = 2 /\ m_fs mo = fs /\ ps_so (gs_p s) = stdout_init /\ tr = tr1 ++ evw 2 (diag_bytes d)).
Proof.
  intros d buf fds w1 tr1 Hd.
  eapply mspecW_seq with (R := fun s mo w tr => Kobs fs w1 fds stdout_init (tr1 ++ evw 2 (diag_bytes d)) s mo w tr /\ Ia (gs_p s)).
  { eapply mspecW_conseq; [apply (s_diag_W X d tr1 (fun s mo w => m_fds mo = fds /\ m_fs mo = fs
        /\ ps_so (gs_p s) = stdout_init /\ Gh fs s /\ w = w1 /\ Ia (gs_p s))); exact Hd| |].
    - intros s mo w tr ((H1 & H2 & H3 & H4 & H5 & H6) & HI). splits; auto.
    - intros _ s mo w tr ((H1 & H2 & H3 & H4 & H5 & HI) & H6). unfold Kobs. splits; auto. }
  intros _. eapply mspecW_seq; [apply drv_free_Ia; apply Kobs_fstable|]. intros _.
  apply mspecW_ret. intros s mo w tr ((H1 & H2 & H3 & H4 & H5 & H6) & HI). auto.
Qed.

Lemma ftrace_ok : forall content wh, zlength content < 67108864 ->
  ~ zlength content < HDR_MIN -> ~ zlength content < HDR_MIN + Z.land (le16 content) 0x7fff ->
  ftrace content fs wh =
    match rcalls (skipn (Z.to_nat (6 + Z.land (le16 content) 0x7fff)) content)
                 (Z.to_nat (Z.land (if 0 <? Z.land (le16 content) 0x7fff then znth content 2 else 0) 3 + 1)) fds_std fs wh with
    | Some (rcs, _, fs', _) => Some (mkCTG [(1, concat (map dec_line rcs))] (exit_of content rcs) fs')
    | None => None
    end.
Proof.
  intros content wh Hb H1 H2. unfold file_traceG, HDR_MIN, le16 in *.
  destruct (Z.leb_spec 67108864 (zlength content)); [lia|]. destruct (Z.ltb_spec (zlength content) 6); [lia|].
  unfold cfg_len, payload_of, cfg_calls, cfg_word in *.
  destruct (Z.ltb_spec (zlength content) (6 + Z.land (znth content 0 + znth content 1 * 256) 32767)); [lia|].
  reflexivity.
Qed.

Lemma main_model_W : forall argv, Forall (fun a => zlength a < 2^32) argv -> NM fs ->
  mspecG (fun s mo w tr => m_fds mo = fds_std /\ m_fs mo = fs /\ ps_so (gs_p s) = stdout_init /\ Gh fs s
                         /\ Ia (gs_p s) /\ w = w0 /\ tr = tr0)
    (main_model io_g drv_malloc_g drv_free_g rstage (fun _ => mret tt) run (mret 0) argv) (Qmain argv).
Proof.
  intros argv Hargv HNM. unfold main_model.
  assert (Hnth : forall i, zlength (nth i argv []) < 2^32).
  { intros i. destruct (nth_in_or_default i argv []) as [Hin| ->]; [|unfold zlength; cbn; lia].
    exact (proj1 (Forall_forall _ _) Hargv _ Hin). }
  apply mspecW_pointwise. intros s0 mo0 w1 tr1 (Hfd0 & Hfs0 & Hso0 & HG0 & HI0 & -> & ->).
  destruct (Z.eqb_spec (Z.of_nat (length argv)) 2) as [E2|NE2]; cbn [negb].
  - eapply mspecW_bind; [eapply mspecW_pre; [apply (read_all_W X rstage fs (nth 1 argv []) tr0 w0 (Hnth 1%nat))|]|].
    { intros s mo w tr (-> & -> & -> & ->). splits; auto. }
    intros [|buf content].
    + apply mspecW_ret. intros s mo w tr (Hfs & Hso & HG & HI & ct & Hct & Hcode & Hcfs & ->). exists ct.
      rewrite ctrace_2 by exact E2. splits; [exact Hct| congruence| congruence| rewrite Hso; unfold zlength; cbn; lia|].
      rewrite Hso. cbn [so_buf stdout_init evw map]. rewrite app_nil_r. reflexivity.
    + apply mspecW_pointwise. intros s1 mo1 w2 tr2 (Hfs1 & Hso1 & HG1 & HI1 & data & Hcl & -> & Hsmall & Hb & -> & -> & Hfd1).
      assert (Hct : forall wh, ctrace argv fs (negb (hd false w0)) wh = ftrace (map bv_unsigned data) fs wh).
      { intros wh. rewrite ctrace_2 by exact E2. unfold ra_traceG. rewrite Hb. cbn [negb]. rewrite Hcl. reflexivity. }
      pose proof (zlength_map_bv data) as Hzl.
      set (content := map bv_unsigned data) in *.
      assert (Herr : forall d, diag_short d -> (forall wh, ftrace content fs wh = Some (mkCTG [(2, diag_bytes d)] 2 fs)) ->
                mspecG (fun s mo w tr => s = s1 /\ mo = mo1 /\ w = tl w0 /\ tr = tr0)
                  (mbind (io_diag io_g d) (fun _ => mbind (drv_free_g buf) (fun _ => mret 2))) (Qmain argv)).
      { intros d Hd Hft. eapply mspecW_conseq; [apply (err_exit_W d buf (m_fds mo1) (tl w0) tr0 Hd)| |].
        - intros s mo w tr (-> & -> & -> & ->). unfold Kobs. splits; auto.
        - intros c s mo w tr (-> & Hfs & Hso & ->). exists (mkCTG [(2, diag_bytes d)] 2 fs). rewrite Hct, Hft.
          splits; auto; rewrite Hso; [unfold zlength; cbn; lia|]. cbn [so_buf stdout_init evw map cg_out evws concat fst snd].
          rewrite !app_nil_r. reflexivity. }
      cbv zeta.
      destruct (Z.ltb_spec (zlength content) HDR_MIN) as [Hshort|Hlong].
      * apply Herr; [exact I|]. intros wh. unfold file_traceG, HDR_MIN in *.
        destruct (Z.leb_spec 67108864 (zlength content)); [lia|]. destruct (Z.ltb_spec (zlength content) 6); [reflexivity| lia].
      * destruct (Z.ltb_spec (zlength content) (HDR_MIN + Z.land (le16 content) 0x7fff)) as [Hov|Hok].
        -- apply Herr; [exact I|]. intros wh. unfold file_traceG, HDR_MIN, cfg_len, cfg_word, le16 in *.
           destruct (Z.leb_spec 67108864 (zlength content)); [lia|]. destruct (Z.ltb_spec (zlength content) 6); [lia|].
           destruct (Z.ltb_spec (zlength content) (6 + Z.land (znth content 0 + znth content 1 * 256) 32767)); [reflexivity| lia].
        -- set (cfg := if 0 <? Z.land (le16 content) 0x7fff then znth content 2 else 0) in *.
           set (payload := skipn (Z.to_nat (6 + Z.land (le16 content) 0x7fff)) content) in *.
           eapply mspecW_seq with (R := run_pre fs (tl w0) tr0).
           { apply mspecW_ret. intros s mo w tr (-> & -> & -> & ->). unfold run_pre. splits; auto. }
           intros _.
           eapply mspecW_bind.
           { apply H_RUN; [| | exact HNM].
             - subst payload. unfold zlength in *. rewrite length_skipn. lia.
             - subst payload content. apply Forall_skipn_ok, bytes_nonneg. }
           intros status. apply mspecW_pointwise. intros s2 mo2 w3 tr3 (rcs & fds' & w' & Hrc & -> & Hz & Htr).
           assert (Hft : ctrace argv fs (negb (hd false w0)) (tl w0)
                         = Some (mkCTG [(1, concat (map dec_line rcs))] (exit_of content rcs) (m_fs mo2))).
           { rewrite Hct, (ftrace_ok content (tl w0)) by lia. fold cfg payload. rewrite Hrc. reflexivity. }
           eapply mspecW_bind with (Q1 := fun st' s mo w tr => s = s2 /\ mo = mo2 /\ w = w3 /\ tr = tr3
               /\ st' = exit_of content rcs).
           { unfold exit_of, cfg_word. fold (le16 content). destruct (Z.testbit (le16 content) 15).
             - eapply mspecW_bind with (Q1 := fun n s mo w tr => (s = s2 /\ mo = mo2 /\ w = w3 /\ tr = tr3) /\ n = 0);
                 [apply mspecW_ret; intros s mo w tr H; split; [exact H| reflexivity]|].
               intros n. apply mspecW_pure. intros ->. apply mspecW_ret. intros s mo w tr (-> & -> & -> & ->).
               splits; reflexivity.
             - apply mspecW_ret. intros s mo w tr (-> & -> & -> & ->). splits; auto. }
           intros status'. apply mspecW_pointwise. intros s3 mo3 w4 tr4 (-> & -> & -> & -> & ->).
           eapply mspecW_seq.
           { eapply mspecW_pre; [apply (drv_free_W X buf
               (fun s mo w tr => m_fs mo = m_fs mo2 /\ ps_so (gs_p s) = ps_so (gs_p s2) /\ tr = tr3))|].
             - intros s mo w tr p' mo' (H1 & H2 & H3) Hso Hfd Hfs. cbn [set_p gs_p]. splits; congruence.
             - intros s mo w tr (-> & -> & -> & ->). splits; auto. }
           intros _. apply mspecW_ret. intros s mo w tr (Hfs & Hso & ->).
           exists (mkCTG [(1, concat (map dec_line rcs))] (exit_of content rcs) (m_fs mo2)). rewrite Hso.
           splits; [exact Hft| reflexivity| exact Hfs| exact Hz|].
           cbn [cg_out evws map concat fst snd]. rewrite app_nil_r. exact Htr.
  - eapply mspecW_seq.
    { eapply mspecW_pre; [apply (s_diag_W X (DUsage (nth 0 argv [])) tr0 (fun s mo w => s = s0 /\ mo = mo0 /\ w = w0)); exact (Hnth 0%nat)|].
      intros s mo w tr (-> & -> & -> & ->). auto. }
    intros _. apply mspecW_ret. intros s mo w tr ((-> & -> & ->) & ->). exists (mkCTG [(2, msg_usage (nth 0 argv []))] 2 fs).
    rewrite ctrace_usage by exact NE2. cbn [cg_code cg_out cg_fs evws map concat fst snd].
    splits; auto; rewrite Hso0; [unfold zlength; cbn; lia|]. cbn [so_buf stdout_init evw map]. rewrite !app_nil_r. reflexivity.
Qed.

End Main.

(* ------------------------------------------------------------------------- *)
(* The whole program                                                         *)
(* ------------------------------------------------------------------------- *)

(** What a whole run from word [w0] ends with: canonG's trace at [ok = negb (hd false w0)] and the harness's word
    [tl w0]. *)
Definition Xc (argv : list (list Z)) (fs : Fs) (w0 : list bool) (tr : list event) : Prop :=
  exists ct, ctrace argv fs (negb (hd false w0)) (tl w0) = Some ct /\ tr = cg_events ct.

Lemma ctrace_code : forall argv fs ok w ct, ctrace argv fs ok w = Some ct ->
  cg_code ct = 0 \/ cg_code ct = 2 \/ cg_code ct = 78.
Proof.
  intros argv fs ok w ct E. unfold ctraceG_of in E. destruct (negb _); [injection E as <-; auto|].
  destruct (if ok then open_class _ fs else OCFail) as [| |data]; try (injection E as <-; auto).
  unfold file_traceG, exit_of in E. cbv zeta in E.
  repeat match type of E with context [if ?c then _ else _] => destruct c end; try (injection E as <-; auto).
  all: destruct (rcalls _ _ _ _ _) as [[[[rcs fds'] fs'] w']|]; [|discriminate E].
  all: injection E as <-; cbn [cg_code].
  all: repeat match goal with |- context [if ?c then _ else _] => destruct c end; auto.
Qed.

Lemma exit_code_small : forall c, c = 0 \/ c = 2 \/ c = 78 -> exit_code c = Z_to_bv 64 c.
Proof. intros c [->|[->| ->]]; apply bv_eq; vm_compute; reflexivity. Qed.

(** The program with this harness: startup, main_model, exit. *)
Definition prog_with_r (rstage : Z) (argv : list (list Z)) : M GSt Empty_set :=
  mbind startup_g (fun _ =>
  mbind (main_model io_g drv_malloc_g drv_free_g rstage (fun _ => mret tt) run (mret 0) argv) (fun code =>
  exit_model io_g code)).

Section Prog.
Variable rstage : Z.
Variable fs : Fs.
Variable argv : list (list Z).
Variable w0 : list bool.
Hypothesis Hargv : Forall (fun a => zlength a < 2^32) argv.
Hypothesis HNM : NM fs.

Local Notation X := (Xc argv fs w0).
Local Notation mspecG := (mspecW no_enomemG X).

Definition P0 : assnW (St:=GSt) := fun s mo w tr => m_fds mo = fds_std /\ m_fs mo = fs /\ ps_so (gs_p s) = stdout_init
  /\ Gh fs s /\ Ia (gs_p s) /\ w = w0 /\ tr = [].

Lemma startup_W : mspecG P0 startup_g (fun _ => P0).
Proof.
  unfold startup_g. eapply mspecW_seq with (R := P0); [|intros _; apply mspecW_ret; auto].
  apply msysW_plain; [exact I| reflexivity|].
  intros s mo w tr rsp mo' evs a (H1 & H2 & H3 & H4 & H5 & H6 & H7) Hst _.
  destruct (stepG_set_tid mo w rsp mo' evs Hst) as (-> & Hfd & Hfs). rewrite app_nil_r.
  unfold P0. splits; congruence.
Qed.

Lemma exit_model_W : forall code,
  mspecG (Qmain fs [] w0 argv code) (exit_model io_g code) (fun _ _ _ _ _ => False).
Proof.
  intros code. unfold exit_model. apply mspecW_pointwise. intros s0 mo0 w1 tr1 (ct & Hct & Hcode & Hfs & Hl & Htr).
  eapply mspecW_seq.
  { eapply mspecW_pre; [apply (stdout_exit_flush_W (fun g => ps_so (gs_p g)) (fun so g => set_p (set_so_ps so (gs_p g)) g)
        X (fun _ _ => eq_refl) (fun _ => True) (fun _ _ _ => I) (fun mo w => m_fs mo = cg_fs ct) (ps_so (gs_p s0)) tr1 Hl)|].
    intros s mo w tr (-> & -> & -> & ->). unfold SoA. auto. }
  intros _. apply msysW_exit. intros s mo w tr (Hfs' & ->). exists ct. split; [exact Hct|].
  rewrite Htr, Hfs', Hcode, exit_code_small by exact (ctrace_code _ _ _ _ _ Hct). unfold cg_events. reflexivity.
Qed.

Lemma prog_with_W : mspecG P0 (prog_with_r rstage argv) (fun _ _ _ _ _ => False).
Proof using Hargv HNM H_RUN Ia_malloc Ia_free.
  unfold prog_with_r. eapply mspecW_seq; [apply startup_W|]. intros _.
  eapply mspecW_bind; [eapply mspecW_pre; [apply (main_model_W X rstage fs [] w0 argv Hargv HNM)|]|].
  - intros s mo w tr H. exact H.
  - intros code. apply exit_model_W.
Qed.

End Prog.

(** The program tree from lps's initial model [mo], for every word [w0]: every exit along a path that follows
    [w0] is canonG's trace at that word. *)
Theorem prog_twfW : forall segs rstage mo argv w0,
  Forall (fun a => zlength a < 2^32) (argv_Z argv) -> m_fds mo = fds_std -> NM (m_fs mo) ->
  Ia (ps_init (reservedZ segs)) ->
  twfW no_enomemG (Xc (argv_Z argv) (m_fs mo) w0)
    (ebind (B := unit) (prog_with_r rstage (argv_Z argv) (gs_init segs mo)) (fun p => match fst p : Empty_set with end))
    mo w0 [] (fun _ _ _ _ => True).
Proof.
  intros segs rstage mo argv w0 Hargv Hfd HNM HI. apply twfW_ebind.
  eapply twfW_mono.
  - apply (prog_with_W rstage (m_fs mo) (argv_Z argv) w0 Hargv HNM). unfold P0, Gh, gs_init. cbn [gs_p gs_fds gs_fs].
    splits; auto.
  - intros p mo' w' tr' [].
Qed.

End Drv.
