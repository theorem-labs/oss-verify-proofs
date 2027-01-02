(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*            (          ,          ): ROM-BLIND SYSTEM CALLS.

   A system call reads user memory through [in_mem] = [ms_read_byte]: writable memory first, then the ROM.  The
   run's ROM ([seg_rom] of the image ++ the vDSO pair) EXTENDS the image's: it answers the same at every address the
   image's ROM answers, and also at the vDSO pages.  A call whose every SOURCE byte is readable under the image's ROM
   therefore answers the same under the run's ROM.  This file states the generic part (input-memory extension, the
   Sys congruences) and proves it for openat (the path string). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Syscall Uapi.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Fs Require Import Open Namei File.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Nodes.
(*            (   ): the ROM replacement is AS/ShapeAlg's [rz_setrom] (the body of TopLevel's set_rom), so
   [blind] is the body of ShapeAlg's [rz_cert] and no node kit loads TopLevel *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.AS.ShapeAlg.
Import ListNotations.
Open Scope bv_scope.

(* ------------------------------------------------------------------------- *)
(* 1. Memory extension, and the input with another memory                     *)
(* ------------------------------------------------------------------------- *)

Definition mext (mp1 mp2 : word -> option byte) : Prop := forall a b, mp1 a = Some b -> mp2 a = Some b.

Definition with_mem (i : SyscallInput) (mp : word -> option byte) : SyscallInput :=
  mkInput (in_sysno i) (in_args i) mp (in_wmem i).

Lemma sys_input_set_rom : forall segs ms r x8,
  sys_input segs (ShapeAlg.rz_setrom r ms) x8 = with_mem (sys_input segs ms x8) (ms_read_byte (ShapeAlg.rz_setrom r ms)).
Proof. intros. reflexivity. Qed.

Lemma mext_set_rom : forall ms r, mext (ms_rom ms) r -> mext (ms_read_byte ms) (ms_read_byte (ShapeAlg.rz_setrom r ms)).
Proof.
  intros ms r H a b. unfold ms_read_byte. cbn [ShapeAlg.rz_setrom ms_mem ms_rom].
  destruct (ms_mem ms a) as [b'|]; [exact (fun E => E)| apply H].
Qed.

Lemma bind_input_l : forall {A} (k : SyscallInput -> Sys A) i m o, bind input k i m o <-> k i i m o.
Proof.
  intros A k i m o. unfold bind, input. destruct o as [x m2 evs|]; split.
  - intros (x0 & m1 & evs1 & evs2 & H1 & H2 & H3). injection H1 as -> -> ->. cbn in H3. subst evs. exact H2.
  - intros H. exists i, m, [], evs. split; [reflexivity|]. split; [exact H| reflexivity].
  - intros [H | (x0 & m1 & evs1 & H1 & H2)]; [discriminate|]. injection H1 as -> -> ->. exact H2.
  - intros H. right. exists i, m, []. split; [reflexivity| exact H].
Qed.

(* A Sys value that never reads its input: conversion compares the two sides once every stuck match that RETURNS a
   Sys (and so is applied to the input) is cased on. *)
Ltac sys_indep :=
  first
  [ (split; intros HH; exact HH)
  | (match goal with |- ?A <-> ?B =>
       let A' := eval hnf in A in let B' := eval hnf in B in change (A' <-> B') end);
    (match goal with |- context [match ?x with _ => _ end] => destruct x end);
    sys_indep ].

(* ------------------------------------------------------------------------- *)
(* 2. C-string scans: a scan that reaches its NUL reads only Some bytes       *)
(* ------------------------------------------------------------------------- *)

Section Scan.
  Variables mp1 mp2 : word -> option byte.
  Hypothesis EXT : mext mp1 mp2.

  Lemma rca_ext : forall K a p, read_cstr_aux mp1 a K = CstrOk p ->
    forall k, read_cstr_aux mp2 a k = read_cstr_aux mp1 a k.
  Proof.
    induction K as [|K IH]; intros a p H k; [discriminate H|].
    cbn [read_cstr_aux] in H.
    destruct (negb (access_okb a 1)) eqn:Ea; [discriminate H|].
    destruct (mp1 a) as [b|] eqn:Eb; [|discriminate H].
    destruct k as [|k]; [reflexivity|]. cbn [read_cstr_aux]. rewrite Ea, Eb, (EXT a b Eb).
    destruct (bv_eqb b (Z_to_bv 8 0)) eqn:Ez; [reflexivity|].
    destruct (read_cstr_aux mp1 (a + 1) K) as [r| |] eqn:Er; try discriminate H.
    rewrite (IH (a + 1) r Er k). reflexivity.
  Qed.

  Lemma cal_ext : forall K a p, read_cstr_aux mp1 a K = CstrOk p ->
    forall k, cstr_access_len_aux mp2 a k = cstr_access_len_aux mp1 a k.
  Proof using mp1 mp2 EXT.
    induction K as [|K IH]; intros a p H k; [discriminate H|].
    cbn [read_cstr_aux] in H.
    destruct (negb (access_okb a 1)) eqn:Ea; [discriminate H|].
    destruct (mp1 a) as [b|] eqn:Eb; [|discriminate H].
    destruct k as [|k]; [reflexivity|]. cbn [cstr_access_len_aux]. rewrite Ea, Eb, (EXT a b Eb).
    destruct (bv_eqb b (Z_to_bv 8 0)) eqn:Ez; [reflexivity|].
    destruct (read_cstr_aux mp1 (a + 1) K) as [r| |] eqn:Er; try discriminate H.
    rewrite (IH (a + 1) r Er k). reflexivity.
  Qed.

  Lemma read_cstr_ext : forall K a p, read_cstr_aux mp1 a K = CstrOk p -> read_cstr mp2 a = read_cstr mp1 a.
  Proof using mp1 mp2 EXT. intros K a p H. unfold read_cstr. exact (rca_ext K a p H path_max). Qed.

  Lemma getname_recopies_ext : forall K a p, read_cstr_aux mp1 a K = CstrOk p ->
    getname_recopies mp2 a = getname_recopies mp1 a.
  Proof using mp1 mp2 EXT. intros K a p H. unfold getname_recopies. rewrite (rca_ext K a p H embedded_name_max). reflexivity. Qed.
End Scan.

(* ------------------------------------------------------------------------- *)
(* 3. Sys congruence between an input and the same input with more memory     *)
(* ------------------------------------------------------------------------- *)

Section Cong.
  Variable i : SyscallInput.
  Variable mp : word -> option byte.
  Local Notation j := (with_mem i mp).

  Definition seq {A} (s1 s2 : Sys A) : Prop := forall m o, s1 j m o <-> s2 i m o.

  Lemma bind_seq : forall {A B} (c1 c2 : Sys A) (k1 k2 : A -> Sys B),
    seq c1 c2 -> (forall x, seq (k1 x) (k2 x)) -> seq (bind c1 k1) (bind c2 k2).
  Proof.
    intros A B c1 c2 k1 k2 Hc Hk m o. unfold bind. destruct o as [y m2 evs|]; split.
    - intros (x & m1 & e1 & e2 & A1 & A2 & A3). exists x, m1, e1, e2.
      split; [apply Hc; exact A1|]. split; [apply Hk; exact A2| exact A3].
    - intros (x & m1 & e1 & e2 & A1 & A2 & A3). exists x, m1, e1, e2.
      split; [apply Hc; exact A1|]. split; [apply Hk; exact A2| exact A3].
    - intros [A1 | (x & m1 & e1 & A1 & A2)]; [left; apply Hc; exact A1|].
      right. exists x, m1, e1. split; [apply Hc; exact A1| apply Hk; exact A2].
    - intros [A1 | (x & m1 & e1 & A1 & A2)]; [left; apply Hc; exact A1|].
      right. exists x, m1, e1. split; [apply Hc; exact A1| apply Hk; exact A2].
  Qed.

  Lemma pure_seq : forall {A} (x : A), seq (pure x) (pure x).
  Proof. intros A x m o. reflexivity. Qed.

  Lemma record_copyins_seq : forall reads (s1 s2 : Sys SyscallEffect),
    seq s1 s2 -> seq (record_copyins reads s1) (record_copyins reads s2).
  Proof. intros reads s1 s2 H. unfold record_copyins. apply bind_seq; [exact H| intros x; apply pure_seq]. Qed.

  Lemma getname_refusals_seq : forall lead p (s1 s2 : Sys SyscallEffect),
    getname_alloc_reads lead mp p = getname_alloc_reads lead (in_mem i) p ->
    seq s1 s2 -> seq (getname_refusals lead p s1) (getname_refusals lead p s2).
  Proof.
    intros lead p s1 s2 Er H m o. unfold getname_refusals. change (in_mem (with_mem i mp)) with mp. rewrite Er. split.
    - intros [A1 | (B & reads & e & C1 & C2 & C3 & C4)]; [left; apply H; exact A1|].
      right. split; [intros X; apply B; apply H; exact X|].
      exists reads, e. split; [exact C1|]. split; [exact C2|]. split; [exact C3|].
      intros m1 evs1 X. apply (C4 m1 evs1). apply H. exact X.
    - intros [A1 | (B & reads & e & C1 & C2 & C3 & C4)]; [left; apply H; exact A1|].
      right. split; [intros X; apply B; apply H; exact X|].
      exists reads, e. split; [exact C1|]. split; [exact C2|]. split; [exact C3|].
      intros m1 evs1 X. apply (C4 m1 evs1). apply H. exact X.
  Qed.

  Lemma walk_refusals_seq : forall md p (s1 s2 : Sys SyscallEffect),
    (forall m, walk_reached md j m p = walk_reached md i m p) ->
    seq s1 s2 -> seq (walk_refusals md p s1) (walk_refusals md p s2).
  Proof.
    intros md p s1 s2 Er H m o. unfold walk_refusals. rewrite (Er m). split.
    - intros [A1 | (B & es & e & C1 & C2 & C3 & C4)]; [left; apply H; exact A1|].
      right. split; [intros X; apply B; apply H; exact X|].
      exists es, e. split; [exact C1|]. split; [exact C2|]. split; [exact C3|].
      intros m1 evs1 X. apply (C4 m1 evs1). apply H. exact X.
    - intros [A1 | (B & es & e & C1 & C2 & C3 & C4)]; [left; apply H; exact A1|].
      right. split; [intros X; apply B; apply H; exact X|].
      exists es, e. split; [exact C1|]. split; [exact C2|]. split; [exact C3|].
      intros m1 evs1 X. apply (C4 m1 evs1). apply H. exact X.
  Qed.
End Cong.

(* ------------------------------------------------------------------------- *)
(* 4. openat                                                                  *)
(* ------------------------------------------------------------------------- *)

Section Openat.
  Variable i : SyscallInput.
  Variable mp : word -> option byte.
  Hypothesis EXT : mext (in_mem i) mp.
  Variable pathp : word.
  Variables (K : nat) (q : list byte).
  Hypothesis SCAN : read_cstr_aux (in_mem i) pathp K = CstrOk q.
  Local Notation j := (with_mem i mp).

  Lemma read_cstr_j : read_cstr (in_mem j) pathp = read_cstr (in_mem i) pathp.
  Proof. exact (read_cstr_ext (in_mem i) mp EXT K pathp q SCAN). Qed.

  Lemma openat_resolved_seq : forall p flags m, seq i mp (openat_resolved_spec p flags m) (openat_resolved_spec p flags m).
  Proof. intros p flags m m' o. sys_indep. Qed.

  Lemma unused_fd_none_seq : forall m, seq i mp (unused_fd_none_spec m) (unused_fd_none_spec m).
  Proof. intros m m' o. sys_indep. Qed.

  Lemma err_ret_seq : forall e, seq i mp (err_ret e) (err_ret e).
  Proof. intros e m o. split; intros H; exact H. Qed.

  Lemma unmodeled_seq : forall {A}, seq i mp (@unmodeled A) unmodeled.
  Proof. intros A m o. split; intros H; exact H. Qed.

  Lemma openat_body_seq : forall m dirfd flags,
    seq i mp (openat_body_spec j m dirfd pathp flags) (openat_body_spec i m dirfd pathp flags).
  Proof.
    intros m dirfd flags. unfold openat_body_spec. rewrite read_cstr_j.
    destruct (read_cstr (in_mem i) pathp) as [p| |]; [|apply err_ret_seq|apply err_ret_seq].
    destruct (path_eqb p []); [apply err_ret_seq|].
    destruct (negb (bv_eqb dirfd AT_FDCWD32)); [apply unmodeled_seq| apply openat_resolved_seq].
  Qed.

  Lemma openat_core_seq : forall dirfd flags,
    seq i mp (openat_core_spec dirfd pathp flags) (openat_core_spec dirfd pathp flags).
  Proof.
    intros dirfd flags m o. unfold openat_core_spec.
    rewrite !bind_input_l; cbv beta. rewrite !bind_get_model; cbv beta.
    assert (Ef : openat_name_fetched j pathp = openat_name_fetched i pathp).
    { unfold openat_name_fetched. rewrite read_cstr_j. reflexivity. }
    rewrite Ef.
    destruct (negb (modeled_open_flags flags)); [apply unmodeled_seq|].
    destruct (openat_name_fetched i pathp && lowest_fd_none (m_fds m)); [apply unused_fd_none_seq|].
    apply walk_refusals_seq; [|apply openat_body_seq].
    intros m'. unfold walk_reached. rewrite read_cstr_j. reflexivity.
  Qed.

  Lemma openat_seq : forall dirfd flags, seq i mp (openat_spec dirfd pathp flags) (openat_spec dirfd pathp flags).
  Proof using i mp EXT pathp K q SCAN.
    intros dirfd flags m o. unfold openat_spec. rewrite !bind_input_l; cbv beta. revert m o.
    assert (Ec : cstr_access_len_aux (in_mem j) pathp path_max = cstr_access_len_aux (in_mem i) pathp path_max).
    { exact (cal_ext (in_mem i) mp EXT K pathp q SCAN path_max). }
    rewrite Ec.
    apply getname_refusals_seq.
    - unfold getname_alloc_reads. rewrite (getname_recopies_ext (in_mem i) mp EXT K pathp q SCAN). reflexivity.
    - apply record_copyins_seq. apply openat_core_seq.
  Qed.
End Openat.

(* ------------------------------------------------------------------------- *)
(* 5. The iovec import under a memory extension                               *)
(* ------------------------------------------------------------------------- *)

Section IovExt.
  Variables mp1 mp2 : word -> option byte.
  Hypothesis EXT : mext mp1 mp2.

  Lemma rba_ext : forall k a bs, read_bytes_aux mp1 a k = Some bs -> read_bytes_aux mp2 a k = Some bs.
  Proof.
    induction k as [|k IH]; intros a bs H; [exact H|]. cbn [read_bytes_aux] in *.
    destruct (mp1 a) as [b|] eqn:Eb; [|discriminate H]. rewrite (EXT a b Eb).
    destruct (read_bytes_aux mp1 (a + 1) k) as [r|] eqn:Er; [|discriminate H]. rewrite (IH _ _ Er). exact H.
  Qed.

  Lemma read_u64_ext : forall a v, read_u64 mp1 a = Some v -> read_u64 mp2 a = Some v.
  Proof.
    intros a v H. unfold read_u64 in *. rewrite read_bytes_map_eq in *.
    destruct (read_bytes_aux mp1 a (word_to_nat (Z_to_bv 64 8))) as [bs|] eqn:E; [|discriminate H].
    rewrite (rba_ext _ _ _ E). exact H.
  Qed.

  Lemma rie_ext : forall a, read_iovec_entry mp1 a <> IovFault -> read_iovec_entry mp2 a = read_iovec_entry mp1 a.
  Proof.
    intros a H. unfold read_iovec_entry in *.
    destruct (read_u64 mp1 a) as [b|] eqn:E1; [|exfalso; apply H; reflexivity].
    destruct (read_u64 mp1 (a + 8)) as [l|] eqn:E2; [|exfalso; apply H; reflexivity].
    rewrite (read_u64_ext _ _ E1), (read_u64_ext _ _ E2). reflexivity.
  Qed.

  Lemma iea_ext : forall a, read_iovec_entry mp1 a <> IovFault -> iovec_entry_accesses mp2 a = iovec_entry_accesses mp1 a.
  Proof.
    intros a H. unfold read_iovec_entry in H. unfold iovec_entry_accesses.
    destruct (read_u64 mp1 a) as [b|] eqn:E1; [|exfalso; apply H; reflexivity].
    destruct (read_u64 mp1 (a + 8)) as [l|] eqn:E2; [|exfalso; apply H; reflexivity].
    rewrite (read_u64_ext _ _ E1), (read_u64_ext _ _ E2). reflexivity.
  Qed.

  Lemma cia_ext : forall k a r, copy_iovecs_aux mp1 a k = ImpOk r ->
    copy_iovecs_aux mp2 a k = ImpOk r /\ copy_iovecs_accesses mp2 a k = copy_iovecs_accesses mp1 a k.
  Proof.
    induction k as [|k IH]; intros a r H; [split; [exact H| reflexivity]|].
    cbn [copy_iovecs_aux copy_iovecs_accesses] in *.
    destruct (read_iovec_entry mp1 a) as [b l| |] eqn:Er; try discriminate H.
    assert (Hn : read_iovec_entry mp1 a <> IovFault) by (rewrite Er; discriminate).
    rewrite (rie_ext a Hn), (iea_ext a Hn), Er.
    destruct (copy_iovecs_aux mp1 (a + 16) k) as [r'| |] eqn:Ec; try discriminate H.
    destruct (IH _ _ Ec) as [IH1 IH2]. rewrite IH1, IH2. split; [exact H| reflexivity].
  Qed.

  Lemma import_ext : forall a n r, import_iovecs mp1 a n = ImpOk r ->
    import_iovecs mp2 a n = ImpOk r /\ import_iovecs_accesses mp2 a n = import_iovecs_accesses mp1 a n.
  Proof using mp1 mp2 EXT.
    intros a n r H. unfold import_iovecs, import_iovecs_accesses in *.
    destruct (bv_eqb n (Z_to_bv 64 1)).
    - destruct (negb (access_okb a 16)); [discriminate H|].
      destruct (read_iovec_entry mp1 a) as [b l| |] eqn:Er; try discriminate H.
      assert (Hn : read_iovec_entry mp1 a <> IovFault) by (rewrite Er; discriminate).
      rewrite (rie_ext a Hn), (iea_ext a Hn), Er. split; [exact H| reflexivity].
    - destruct (bv_eqb n (Z_to_bv 64 0)); [split; [exact H| reflexivity]|].
      destruct (Z.ltb IOV_MAX (bv_unsigned n)); [discriminate H|].
      destruct (negb (access_okb a (16 * bv_unsigned n))); [discriminate H|].
      destruct (copy_iovecs_aux mp1 a (word_to_nat n)) as [r'| |] eqn:Ec; try discriminate H.
      destruct (cia_ext _ _ _ Ec) as [C1 C2]. rewrite C1, C2. split; [exact H| reflexivity].
  Qed.
End IovExt.

Lemma bytes_in_ext : forall mp1 mp2 a bs, mext mp1 mp2 -> bytes_in mp1 a bs -> bytes_in mp2 a bs.
Proof.
  intros mp1 mp2 a bs E (H0 & H1 & H2). split; [exact H0|]. split; [exact H1|]. intros k Hk.
  specialize (H2 k Hk). destruct (nth_error bs k) as [b|] eqn:En; [apply E; exact H2|].
  apply nth_error_None in En. lia.
Qed.

Lemma iov_ok_ext : forall mp1 mp2 iov bs, mext mp1 mp2 -> iov_ok mp1 iov bs -> iov_ok mp2 iov bs.
Proof. intros mp1 mp2 iov bs E (H1 & H2 & H3). split; [exact H1|]. split; [exact H2| exact (bytes_in_ext _ _ _ _ E H3)]. Qed.

(* ------------------------------------------------------------------------- *)
(* 6. BLIND: the call answers the same under the extended ROM                 *)
(* ------------------------------------------------------------------------- *)

Definition blind (segs : list Segment) (ms : machine_state) (mo : Model) (x8 : word) (r : word -> option byte) : Prop :=
  forall o, syscall_spec (sys_input segs (ShapeAlg.rz_setrom r ms) x8) mo o <-> syscall_spec (sys_input segs ms x8) mo o.

Lemma bind_input_seq : forall i mp {A} (k : SyscallInput -> Sys A),
  (forall m o, k (with_mem i mp) (with_mem i mp) m o <-> k i i m o) -> seq i mp (bind input k) (bind input k).
Proof. intros i mp A k H m o. rewrite !bind_input_l. apply H. Qed.

Lemma alt_seq : forall i mp {A} (c1 c2 : Sys A), seq i mp c1 c1 -> seq i mp c2 c2 -> seq i mp (alt c1 c2) (alt c1 c2).
Proof.
  intros i mp A c1 c2 H1 H2 m o. unfold alt. split.
  - intros [X|X]; [left; apply H1; exact X| right; apply H2; exact X].
  - intros [X|X]; [left; apply H1; exact X| right; apply H2; exact X].
Qed.

(* The structural congruence for a Sys term that never reads [in_mem]: binds split, an [input] bind is passed the
   input itself (whose [in_mem] the continuation must not read: [change] checks it by conversion), a match that
   RETURNS a Sys is cased on, a named spec is unfolded once, and a leaf closes by conversion. *)
Ltac seqt :=
  lazymatch goal with
  | |- seq ?i ?mp (bind input ?k) (bind input ?k) =>
      apply bind_input_seq; intros ?m ?o; cbv beta;
      lazymatch goal with |- ?F (with_mem i mp) ?m' ?o' <-> ?G i ?m' ?o' =>
        change F with G; let HS := fresh "HS" in assert (HS : seq i mp G G) by seqt; exact (HS m' o') end
  | |- seq ?i ?mp (bind ?c ?k) (bind ?c ?k) =>
      apply bind_seq; [seqt | let x := fresh "x" in intros x; cbv beta; seqt]
  | |- seq ?i ?mp (alt ?c1 ?c2) (alt ?c1 ?c2) => apply alt_seq; seqt
  | |- seq ?i ?mp (match ?x with _ => _ end) _ => destruct x; cbv beta iota; seqt
  | |- seq ?i ?mp ?S ?S =>
      first [ (let m := fresh "m" in let o := fresh "o" in intros m o; split; intros HH; exact HH)
            | (let S' := eval red in S in progress change (seq i mp S' S'); seqt) ]
  end.

(* the dispatch computed at a known number: the goal becomes [arm j m o <-> arm i m o] *)
Ltac arm_open E :=
  let o := fresh "o" in
  intros o; rewrite sys_input_set_rom;
  match type of E with bv_unsigned ?x = ?N =>
  match goal with |- syscall_spec (with_mem ?i ?mp) ?m _ <-> _ =>
    unfold syscall_spec, dispatch; change (in_sysno (with_mem i mp)) with x; change (in_sysno i) with x;
    rewrite E;
    let v := eval hnf in (lookup_arm spec_table N) in change (lookup_arm spec_table N) with v;
    cbv beta iota; cbn [sa_spec]; cbv beta
  end end.

(* [F j m o <-> G i m o] with [F] and [G] the same Sys up to the input's memory *)
Ltac fin_seq :=
  lazymatch goal with |- ?F (with_mem ?i ?mp) ?m ?o <-> ?G ?i ?m ?o =>
    change F with G; let HS := fresh "HS" in assert (HS : seq i mp G G) by seqt; exact (HS m o) end.

Ltac noread_blind E := arm_open E; fin_seq.

Section NoRead.
  Variables (segs : list Segment) (ms : machine_state) (mo : Model) (x8 : word) (r : word -> option byte).
  Lemma blind_57 : bv_unsigned x8 = 57%Z -> blind segs ms mo x8 r.
  Proof. intros E. Time (noread_blind E). Qed.
  Lemma blind_93 : bv_unsigned x8 = 93%Z -> blind segs ms mo x8 r.
  Proof. intros E. Time (noread_blind E). Qed.
  Lemma blind_94 : bv_unsigned x8 = 94%Z -> blind segs ms mo x8 r.
  Proof. intros E. Time (noread_blind E). Qed.
  Lemma blind_215 : bv_unsigned x8 = 215%Z -> blind segs ms mo x8 r.
  Proof. intros E. Time (noread_blind E). Qed.

  (* ioctl at a channel fd (the only kind whose arm reads no user memory in every request: SIOCGIFINDEX on a
     datagram socket reads its argument) *)
  Lemma blind_29 : forall ch, bv_unsigned x8 = 29%Z ->
    fd_lookup (m_fds mo) (fd32 (areg ms 10)) = Some (FdChannel ch) -> blind segs ms mo x8 r.
  Proof.
    intros ch E Hfd. arm_open E.
    unfold ioctl_spec. rewrite !bind_get_model. cbv beta.
    change (in_arg (with_mem (sys_input segs ms x8) (ms_read_byte (ShapeAlg.rz_setrom r ms))) 0) with (areg ms 10).
    change (in_arg (sys_input segs ms x8) 0) with (areg ms 10).
    rewrite Hfd. cbv iota. Time fin_seq.
  Qed.
End NoRead.

Lemma blind_56 : forall segs ms mo x8 r K q, bv_unsigned x8 = 56%Z -> mext (ms_rom ms) r ->
  read_cstr_aux (ms_read_byte ms) (areg ms 11) K = CstrOk q -> blind segs ms mo x8 r.
Proof.
  intros segs ms mo x8 r K q E Hext Hscan o. rewrite sys_input_set_rom.
  set (i := sys_input segs ms x8). set (mp := ms_read_byte (ShapeAlg.rz_setrom r ms)).
  assert (EXT : mext (in_mem i) mp) by exact (mext_set_rom ms r Hext).
  rewrite (syscall_spec_56 (with_mem i mp)) by exact E. rewrite (syscall_spec_56 i) by exact E.
  change (in_arg (with_mem i mp) 0) with (in_arg i 0). change (in_arg (with_mem i mp) 1) with (in_arg i 1).
  change (in_arg (with_mem i mp) 2) with (in_arg i 2).
  exact (openat_seq i mp EXT (in_arg i 1) K q Hscan (fd32 (in_arg i 0)) (in_arg i 2) mo o).
Qed.

Section NoRead2.
  Variables (segs : list Segment) (ms : machine_state) (mo : Model) (x8 : word) (r : word -> option byte).
  Lemma blind_63 : bv_unsigned x8 = 63%Z -> blind segs ms mo x8 r.
  Proof. intros E. Time (noread_blind E). Qed.
  Lemma blind_222 : bv_unsigned x8 = 222%Z -> blind segs ms mo x8 r.
  Proof. intros E. Time (noread_blind E). Qed.
End NoRead2.

(* writev at a channel fd with a reader, from the node's facts ([at_node]'s NWritev clause): every iovec field and
   every buffer byte is readable under the old ROM, so the import, the gather and the copy-in ledger are the same,
   and RelSpec's exact characterisation answers the same at both inputs *)
Lemma blind_66 : forall segs ms mo x8 r fd bufs ch, bv_unsigned x8 = 66%Z -> mext (ms_rom ms) r ->
  at_node segs (NWritev fd bufs) ms ->
  fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some (FdChannel ch) -> w_is0 ch = false -> m_channel_reader mo = true ->
  blind segs ms mo x8 r.
Proof.
  intros segs ms mo x8 r fd bufs ch E Hext Hat Hfdl Hw Hrd o.
  destruct Hat as (Hsvc & Hfd & Ha0 & Ha2 & Hcnt & Htot & Hrom & Hiotop & iovs & Hiov & Hbufs).
  unfold MAX_RW_COUNT in Htot.
  destruct (iovs_ok_of_at segs ms iovs bufs Hrom Hbufs ltac:(lia)) as [Hok HlenT].
  pose proof (Forall2_length Hbufs) as Hleq.
  rewrite sys_input_set_rom.
  set (i := sys_input segs ms x8). set (mp := ms_read_byte (ShapeAlg.rz_setrom r ms)).
  assert (EXT : mext (in_mem i) mp) by exact (mext_set_rom ms r Hext).
  set (j := with_mem i mp).
  assert (Hsp : forall k, in_sysno k = x8 -> in_arg k 0 = areg ms 10 -> in_arg k 1 = areg ms 11 ->
            in_arg k 2 = areg ms 12 ->
            (syscall_spec k mo o <-> writev_spec (Z_to_bv 64 fd) (areg ms 11) (Z_to_bv 64 (Z.of_nat (length iovs))) k mo o)).
  { intros k Hk0 Hk1 Hk2 Hk3. rewrite syscall_spec_66 by (rewrite Hk0; exact E).
    rewrite Hk1, Hk2, Hk3, Ha0, Ha2, Hleq. rewrite fd32_id by (rewrite unsigned_lit; lia). reflexivity. }
  rewrite (Hsp j eq_refl eq_refl eq_refl eq_refl), (Hsp i eq_refl eq_refl eq_refl eq_refl).
  assert (Hcnt32 : iovcnt32 (Z_to_bv 64 (Z.of_nat (length iovs))) = Z_to_bv 64 (Z.of_nat (length iovs))).
  { unfold iovcnt32, abi_low32. rewrite unsigned_lit by lia. rewrite Z.mod_small by lia. reflexivity. }
  assert (Hin : bytes_in (in_mem i) (bv_unsigned (areg ms 11)) (iovec_bytes iovs)) by exact (bytes_at_in _ _ _ _ Hrom Hiov).
  assert (HimpG : forall mq, bytes_in mq (bv_unsigned (areg ms 11)) (iovec_bytes iovs) ->
            import_iovecs mq (areg ms 11) (iovcnt32 (Z_to_bv 64 (Z.of_nat (length iovs)))) = ImpOk iovs).
  { intros mq Hq. rewrite Hcnt32. rewrite <- (wa_unsigned_id (areg ms 11)).
    apply (import_iovecs_bytes_in iovs bufs); [exact Hq| exact HlenT| lia | unfold TASK_SIZE; lia | unfold MAX_RW_COUNT; lia]. }
  pose proof (HimpG _ Hin) as Himp_i.
  pose proof (HimpG _ (bytes_in_ext _ _ _ _ EXT Hin)) as Himp_j.
  assert (Hok_j : Forall2 (iov_ok mp) iovs bufs).
  { eapply Forall2_impl; [intros a b Hab; exact (iov_ok_ext _ _ _ _ EXT Hab)| exact Hok]. }
  assert (Hg_i : gather_iovecs (in_mem i) iovs = Some (concat bufs)) by (apply gather_iovecs_ok; exact Hok).
  assert (Hg_j : gather_iovecs mp iovs = Some (concat bufs)) by (apply gather_iovecs_ok; exact Hok_j).
  assert (Htotal : iovs_total iovs = Z.of_nat (length (concat bufs))) by (eapply iovs_total_ok; exact Hok).
  assert (HCA : import_iovecs_accesses mp (areg ms 11) (iovcnt32 (Z_to_bv 64 (Z.of_nat (length iovs))))
              = import_iovecs_accesses (in_mem i) (areg ms 11) (iovcnt32 (Z_to_bv 64 (Z.of_nat (length iovs))))).
  { exact (proj2 (import_ext (in_mem i) mp EXT _ _ _ Himp_i)). }
  assert (Hmax : (iovs_total iovs <= MAX_RW_COUNT)%Z) by (rewrite Htotal; unfold MAX_RW_COUNT; lia).
  destruct (concat bufs) as [|b0 bs'] eqn:Ebs.
  - assert (Ht0 : iovs_total iovs = 0%Z) by (rewrite Htotal; reflexivity).
    rewrite (writev_chan_zero_outcome _ _ _ j mo o ch iovs Hfdl Hw Himp_j Ht0).
    rewrite (writev_chan_zero_outcome _ _ _ i mo o ch iovs Hfdl Hw Himp_i Ht0).
    change (in_mem j) with mp. rewrite HCA. reflexivity.
  - assert (Hbs1 : (1 <= Z.of_nat (length (b0 :: bs')))%Z) by (cbn [length]; lia).
    pose proof (writev_chan_outcome _ _ _ j mo o ch iovs (b0 :: bs') Hfdl Hw Hrd Himp_j Hmax Hg_j Hbs1) as Wj.
    pose proof (writev_chan_outcome _ _ _ i mo o ch iovs (b0 :: bs') Hfdl Hw Hrd Himp_i Hmax Hg_i Hbs1) as Wi.
    cbv zeta in Wj, Wi. rewrite Wj, Wi. change (in_mem j) with mp. rewrite HCA. reflexivity.
Qed.
