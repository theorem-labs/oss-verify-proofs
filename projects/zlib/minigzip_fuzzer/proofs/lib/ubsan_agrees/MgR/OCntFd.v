(** * MgR.OCntFd — few opens keep the lowest descriptor free (       , minigzip H_ROOM by Route C, pieces C4 and C5,
      2026-11-03)

    - [fd_freeb_small]: a table of at most 4096 entries has a free lowest descriptor.  lps's [alloc_fd] scans 0..4095
      and answers 4096 when all are taken, so a taken answer means 4097 distinct keys.
    - [nstep_fds_len] (C4): a step at a node lps answers adds at most one table entry, and only at an open.  A read,
      write, lseek or readv rewrites an entry that is there; a close removes one; brk, mmap, munmap and mprotect touch
      only memory ([Lib.Nodes.nstep_mm_vm_only], with [nsafe]'s no-NORESERVE for mmap).
    - [tsafe_room_of_ocnt] (C5): along a tree [nsafe] holds at ([H_SAFE]), a start table of [L] entries and at most
      [k] opens on every branch with [L + k <= 4096] give [open_room] at every node.
    No Axiom, no Admitted. NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import ITree Nodes RelSpecF.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgEq Require Import MgRefuse MgSoundStmt.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgR Require Import OCnt.
Import ListNotations.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* A small table has a free lowest descriptor                                *)
(* ------------------------------------------------------------------------- *)

Definition keys (fds : list (word * FdEntry)) : list Z := map (fun p => bv_unsigned (fst p)) fds.

Lemma lookup_in_keys : forall fds k e, fd_lookup fds k = Some e -> In (bv_unsigned k) (keys fds).
Proof.
  induction fds as [|[k' e'] r IH]; intros k e H; cbn [fd_lookup] in H; [discriminate H|].
  cbn [keys map fst]. destruct (bv_eqb k' k) eqn:E.
  - left. apply bv_eqb_eq in E. subst. reflexivity.
  - right. exact (IH k e H).
Qed.

Lemma bv_succ_unsigned : forall (c : word), bv_unsigned c + 1 < 2 ^ 64 -> bv_unsigned (c + 1)%bv = bv_unsigned c + 1.
Proof.
  intros c Hc. rewrite bv_add_unsigned. replace (bv_unsigned (1 : word)) with 1 by reflexivity.
  apply bv_wrap_small. unfold bv_modulus. change (Z.of_N 64) with 64.
  pose proof (bv_unsigned_in_range 64 c) as Hr. lia.
Qed.

Lemma alloc_aux_full : forall fuel fds (cand : word),
  bv_unsigned cand + Z.of_nat fuel < 2 ^ 64 -> fd_lookup fds (alloc_fd_aux fds cand fuel) <> None ->
  forall z, bv_unsigned cand <= z <= bv_unsigned cand + Z.of_nat fuel -> In z (keys fds).
Proof.
  induction fuel as [|f IH]; intros fds cand Hb Hs z Hz; cbn [alloc_fd_aux] in Hs.
  - destruct (fd_lookup fds cand) as [e|] eqn:E; [|contradiction].
    replace z with (bv_unsigned cand) by lia. exact (lookup_in_keys _ _ _ E).
  - destruct (fd_lookup fds cand) as [e|] eqn:E; [|contradiction].
    destruct (Z.eq_dec z (bv_unsigned cand)) as [->|Hne]; [exact (lookup_in_keys _ _ _ E)|].
    pose proof (bv_succ_unsigned cand ltac:(lia)) as Hu.
    apply (IH fds (cand + 1)%bv); [rewrite Hu; lia| exact Hs| rewrite Hu; lia].
Qed.

Lemma nodup_map_ofnat : forall l, List.NoDup l -> List.NoDup (map Z.of_nat l).
Proof.
  induction l as [|a l IH]; intros H; cbn [map]; [apply List.NoDup_nil|]. inversion H as [|? ? Ha Hl]; subst.
  apply List.NoDup_cons; [| exact (IH Hl)]. intros Hin. apply in_map_iff in Hin as (b & Eb & Hb).
  apply Nat2Z.inj in Eb. subst. contradiction.
Qed.

Lemma fd_lookup_alloc_none : forall fds, (length fds <= 4096)%nat -> fd_lookup fds (alloc_fd fds) = None.
Proof.
  intros fds Hl. destruct (fd_lookup fds (alloc_fd fds)) as [e|] eqn:E; [|reflexivity]. exfalso.
  assert (Hs : fd_lookup fds (alloc_fd_aux fds (Z_to_bv 64 0) 4096) <> None)
    by (unfold alloc_fd in E; rewrite E; discriminate).
  assert (H0 : bv_unsigned (Z_to_bv 64 0) = 0)
    by (apply Z_to_bv_small; unfold bv_modulus; change (Z.of_N 64) with 64; lia).
  assert (Hall : forall z, 0 <= z <= 4096 -> In z (keys fds)).
  { intros z Hz. apply (alloc_aux_full 4096 fds (Z_to_bv 64 0)); [rewrite H0; lia| exact Hs| rewrite H0; lia]. }
  assert (Hincl : incl (map Z.of_nat (seq 0 4097)) (keys fds)).
  { intros z Hz. apply in_map_iff in Hz as (i & <- & Hi). apply in_seq in Hi. apply Hall. lia. }
  assert (Hnd : List.NoDup (map Z.of_nat (seq 0 4097))) by (apply nodup_map_ofnat, seq_NoDup).
  pose proof (NoDup_incl_length Hnd Hincl) as Hle. unfold keys in Hle.
  rewrite !length_map, length_seq in Hle. lia.
Qed.

Lemma fd_freeb_small : forall mo, (length (m_fds mo) <= 4096)%nat -> fd_freeb mo = true.
Proof. intros mo Hl. unfold fd_freeb. rewrite (fd_lookup_alloc_none _ Hl). reflexivity. Qed.

(* ------------------------------------------------------------------------- *)
(* C4: a step adds at most one entry, and only at an open                    *)
(* ------------------------------------------------------------------------- *)

Lemma len_filter_le : forall (f : word * FdEntry -> bool) l, (length (List.filter f l) <= length l)%nat.
Proof. intros f l. induction l as [|a l IH]; cbn [List.filter length]; [lia|]. destruct (f a); cbn [length]; lia. Qed.

Lemma len_insert : forall fds k e, (length (fd_insert fds k e) <= S (length fds))%nat.
Proof.
  intros fds k e. unfold fd_insert. cbn [length].
  pose proof (len_filter_le (fun p => negb (bv_eqb (fst p) k)) fds). lia.
Qed.

Lemma len_filter_lt : forall fds k e0, fd_lookup fds k = Some e0 ->
  (length (List.filter (fun p => negb (bv_eqb (fst p) k)) fds) < length fds)%nat.
Proof.
  induction fds as [|[k' e'] r IH]; intros k e0 H; cbn [fd_lookup] in H; [discriminate H|].
  cbn [List.filter length fst]. destruct (bv_eqb k' k) eqn:E; cbn [negb].
  - pose proof (len_filter_le (fun p => negb (bv_eqb (fst p) k)) r). lia.
  - cbn [length]. specialize (IH k e0 H). lia.
Qed.

Lemma len_insert_some : forall fds k e e0, fd_lookup fds k = Some e0 -> (length (fd_insert fds k e) <= length fds)%nat.
Proof. intros fds k e e0 H. unfold fd_insert. cbn [length]. pose proof (len_filter_lt fds k e0 H). lia. Qed.

Lemma len_remove : forall fds k, (length (fd_remove fds k) <= length fds)%nat.
Proof. intros fds k. unfold fd_remove. apply len_filter_le. Qed.

Lemma m_fds_with_fds' : forall fds mo, m_fds (with_fds fds mo) = fds.
Proof. reflexivity. Qed.

Lemma m_fds_with_fs' : forall fs mo, m_fds (with_fs fs mo) = m_fds mo.
Proof. reflexivity. Qed.

(** Take a step's relation apart: conjunctions, disjunctions, witnesses, branches, outcome equations. *)
Local Ltac dh :=
  repeat match goal with
  | H : False |- _ => contradiction
  | H : _ /\ _ |- _ => destruct H
  | H : _ \/ _ |- _ => destruct H
  | H : exists _, _ |- _ => destruct H
  | H : ?x = _ |- _ => is_var x; subst x
  | H : _ = ?x |- _ => is_var x; subst x
  | H : _ = _ |- _ => discriminate H
  | H : Monad.Ok _ _ _ = Monad.Ok _ _ _ |- _ => injection H; clear H; intros
  | H : context [if ?b then _ else _] |- _ => destruct b eqn:?
  | H : context [match ?e with _ => _ end] |- _ => destruct e eqn:?
  end.

(** Close a length goal: unchanged, a fresh entry, a rewritten entry that was there, a removed one. *)
Local Ltac close_len :=
  rewrite ?m_fds_with_fds', ?m_fds_with_fs', ?m_fds_with_tid, ?m_fds_with_urandom, ?m_fds_with_fd_unpinned;
  first
    [ lia
    | match goal with
      | |- (length (fd_insert ?f ?k ?e) <= _)%nat =>
          first [ match goal with H : fd_lookup f k = Some ?e0 |- _ =>
                    pose proof (len_insert_some f k e e0 H); lia end
                | pose proof (len_insert f k e); lia ]
      | |- (length (fd_remove ?f ?k) <= _)%nat => pose proof (len_remove f k); lia
      end ].

Theorem nstep_fds_len : forall n mo rsp mo' evs, nsafe n mo -> nstep n mo rsp mo' evs ->
  (length (m_fds mo') <= length (m_fds mo) + (if is_openb n then 1 else 0))%nat.
Proof.
  intros n mo rsp mo' evs Hs H.
  assert (Hmm : forall n0, n0 = n ->
            match n0 with NBrk _ | NMunmap _ _ | NMprotect _ _ _ => True
            | NMmap _ _ _ flags => mmap_noreserve_b (Z_to_bv 64 flags) = false | _ => False end ->
            (length (m_fds mo') <= length (m_fds mo) + (if is_openb n then 1 else 0))%nat).
  { intros n0 -> Hn. destruct (nstep_mm_vm_only n mo rsp mo' evs Hn H) as ((Hfd & _) & _).
    rewrite Hfd. lia. }
  destruct n; cbn [is_openb];
    try (apply (Hmm _ eq_refl); first [exact I | eapply mmap_safe_noreserve; exact Hs
                                      | eapply mmap_safe_noreserve; exact (proj1 Hs)]);
    cbn [nstep] in H; unfold open_result, write_res, lseek_res, writev_res, wcreate_res, unlink_res, create_res in H;
    (* the open and unlink relations of Lib/OpenShort, Lib/RelSpec and Lib/RelSpecF *)
    unfold OpenShort.orel0x, OpenShort.oshort, orel, urel, ures_of, oarm_rel, create_arm_rel, unlink_arm_rel,
      resolved_rel, open_ok_rel, wr_ok_rel, txt_rel in H;
    cbv zeta in H; dh; close_len.
Qed.

(* ------------------------------------------------------------------------- *)
(* C5: few opens give open_room along the tree                               *)
(* ------------------------------------------------------------------------- *)

Theorem tsafe_room_of_ocnt : forall {R} (t : itree node R) mo k,
  tsafe nstep nsafe t mo -> ocnt t k -> (length (m_fds mo) + k <= 4096)%nat -> tsafe nstep open_room t mo.
Proof.
  intros R t. induction t as [r|n f IH|f IH]; intros mo k Hs Ho Hl; cbn [tsafe ocnt] in *.
  - exact I.
  - destruct Hs as [Hns Hk]. split.
    + unfold open_room. destruct n; try exact I; cbn [is_openb] in Ho; apply fd_freeb_small;
        destruct k as [|k]; first [contradiction | lia].
    + intros rsp mo' evs Hst. pose proof (nstep_fds_len n mo rsp mo' evs Hns Hst) as Hlen.
      destruct (is_openb n).
      * destruct k as [|k]; [contradiction|]. apply (IH rsp mo' k (Hk _ _ _ Hst) (Ho rsp)). lia.
      * apply (IH rsp mo' k (Hk _ _ _ Hst) (Ho rsp)). lia.
  - intros bs. exact (IH bs mo k (Hs bs) (Ho bs) Hl).
Qed.
