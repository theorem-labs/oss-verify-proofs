(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (RomBase.sys_rob at the nodes). *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/Lib/NodesA.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67; 126 of its 153 lines of code are new or changed and 377 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzAH/TrapKR.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Uapi.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs Progress.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct AsanAcctShape.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import MState Mem ITree Nodes Decode RzCPS NodesA RelSpec RelSpecF
  ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.FO Require Import FOCore FOStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout RT_iface.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* openat at a read word: lps's answers are the node relation's              *)
(* ------------------------------------------------------------------------- *)

(** [RelSpec.open_out] at an entry is [Nodes.open_result]'s answers, with the name's reads recorded. *)
Lemma open_out_result : forall R mo ent o,
  open_out R mo (fun fd => with_fds (fd_insert (m_fds mo) fd ent) mo) o <->
  exists core m', open_result mo ent core m' /\ o = Ok (with_copyins R core) m' [].
Proof.
  intros R mo ent o. unfold open_out, open_result. split.
  - intros [(e & He & ->) | (Hfree & ->)].
    + exists (efferr e), mo. split; [left; exists e; split; [exact He | split; reflexivity] | reflexivity].
    + exists (eff0 (alloc_fd (m_fds mo))), (with_fds (fd_insert (m_fds mo) (alloc_fd (m_fds mo)) ent) mo).
      split; [right; split; [exact Hfree | split; reflexivity] | reflexivity].
  - intros (core & m' & [(e & He & -> & ->) | (Hfree & -> & ->)] & ->).
    + left. exists e. split; [exact He | reflexivity].
    + right. split; [exact Hfree | reflexivity].
Qed.

Section OpenNKit.
Variable segs : list Segment.

(** lps's answers to openat at a read word, through the node relation (at any segment list). *)
Lemma open_charN_g : forall ms mo p,
  open_at segs p ms ->
  (* lps' read_cstr refuses an address from TASK_SIZE up, so the path lies
     below it (as Lib/NodesA.open_char; Lib/NodesA.open_at_below gives it from the visibility fact) *)
  bv_unsigned (areg ms 11) + Z.of_nat (length p) < TASK_SIZE ->
  forall o, syscall_spec (sys_input segs ms (Z_to_bv 64 56)) mo o <->
            exists core m', nstep (NOpen p) mo core m' []
                            /\ o = Ok (with_copyins (open_reads (sys_input segs ms (Z_to_bv 64 56)) (areg ms 11)) core)
                                      m' [].
Proof.
  intros ms mo path (Hsvc & Ha0 & Hfl & Hnz & Hsl & Hdd & Hrom & Hp) Hts.
  pose proof (bytes_at_in _ _ _ _ Hrom Hp) as Hin.
  set (i := sys_input segs ms (Z_to_bv 64 56)).
  assert (Hmf : modeled_open_flags (areg ms 12) = true) by (apply modeled_open_flags_rd; exact Hfl).
  assert (Hsp : forall o, syscall_spec i mo o <-> openat_spec AT_FDCWD32 (areg ms 11) (areg ms 12) i mo o).
  { intros o. subst i. rewrite syscall_spec_56 by reflexivity. rewrite in_a0_si, in_a1_si, in_a2_si, Ha0.
    rewrite AT_FDCWD32_eq. reflexivity. }
  assert (Hmem : in_mem i = ms_read_byte ms) by reflexivity.
  rewrite <- (wa_unsigned_id (areg ms 11)) in Hsp |- *.
  set (R := open_reads i (wa (bv_unsigned (areg ms 11)))).
  intros o. rewrite Hsp. cbn [nstep].
  (* NodesA's open_char, case by case, with the node's errno named *)
  destruct (Nat.leb_spec0 path_max (length path)) as [Hlong|Hshort].
  - replace (path_max <=? length path)%nat with true by (symmetry; apply Nat.leb_le; lia).
    assert (Hu : openat_spec AT_FDCWD32 (wa (bv_unsigned (areg ms 11))) (areg ms 12) i mo o
                 <-> o = Ok (with_copyins R (mkEffect (errno_ret ENAMETOOLONG) [] [])) mo []).
    { apply (openat_toolong_outcome _ _ _ _ _ Hmf).
      unfold read_cstr. rewrite Hmem. apply (read_cstr_aux_toolong_bytes_in path_max path); [exact Hlong|exact Hnz|intros _; lia|].
      apply bytes_in_app in Hin as [Hin _]. exact Hin. }
    rewrite Hu. split.
    + intros ->. exists (efferr ENAMETOOLONG), mo. split; [split; [reflexivity | split; reflexivity] | reflexivity].
    + intros (core & m' & (_ & -> & ->) & ->). reflexivity.
  - replace (path_max <=? length path)%nat with false by (symmetry; apply Nat.leb_gt; lia).
    assert (Hc : read_cstr (in_mem i) (wa (bv_unsigned (areg ms 11))) = CstrOk path).
    { unfold read_cstr. rewrite Hmem. apply (read_cstr_aux_bytes_in path path_max); [lia|exact Hnz|exact Hts|exact Hin]. }
    destruct path as [|c path']; cbv beta iota.
    + assert (Hu : openat_spec AT_FDCWD32 (wa (bv_unsigned (areg ms 11))) (areg ms 12) i mo o
                   <-> o = Ok (with_copyins R (mkEffect (errno_ret ENOENT) [] [])) mo [])
        by apply (openat_empty_outcome _ _ _ _ _ Hmf _ Hc).
      rewrite Hu. split.
      * intros ->. exists (efferr ENOENT), mo. split; [split; [reflexivity | split; reflexivity] | reflexivity].
      * intros (core & m' & (_ & -> & ->) & ->). reflexivity.
    + destruct (path_eqb (c :: path') dot_path) eqn:Hdot; cbv beta iota.
      * assert (Hu : openat_spec AT_FDCWD32 (wa (bv_unsigned (areg ms 11))) (areg ms 12) i mo o
                     <-> open_out R mo (fun fd => with_fds (fd_insert (m_fds mo) fd FdDir) mo) o).
        { apply path_eqb_eq in Hdot. rewrite Hdot in Hc.
          apply (openat_dot_outcome _ _ _ _ _ Hmf eq_refl Hfl). exact Hc. }
        rewrite Hu, open_out_result. split.
        -- intros (core & m' & Hr & ->). exists core, m'. split; [split; [reflexivity | exact Hr] | reflexivity].
        -- intros (core & m' & (_ & Hr) & ->). exists core, m'. split; [exact Hr | reflexivity].
      * assert (Hnd : path_is_dirref (c :: path') = false)
          by (unfold path_is_dirref; rewrite Hdot, Hdd; reflexivity).
        destruct (fs_lookup (m_fs mo) (c :: path')) as [d|] eqn:Hfs; cbv beta iota.
        -- assert (Hu : openat_spec AT_FDCWD32 (wa (bv_unsigned (areg ms 11))) (areg ms 12) i mo o
                        <-> open_out R mo (fun fd => with_fds (fd_insert (m_fds mo) fd
                                                                (FdFile (c :: path') (Z_to_bv 64 0))) mo) o)
             by (apply (openat_file_outcome _ _ _ _ _ Hmf eq_refl Hfl _ d);
                 [exact Hc| discriminate| exact Hsl| exact Hnd| exact Hfs]).
           rewrite Hu, open_out_result. split.
           ++ intros (core & m' & Hr & ->). exists core, m'. split; [split; [reflexivity | exact Hr] | reflexivity].
           ++ intros (core & m' & (_ & Hr) & ->). exists core, m'. split; [exact Hr | reflexivity].
        -- assert (Hu : openat_spec AT_FDCWD32 (wa (bv_unsigned (areg ms 11))) (areg ms 12) i mo o
                        <-> o = Ok (with_copyins R (mkEffect (errno_ret ENOENT) [] [])) mo [])
             by (apply (openat_absent_outcome _ _ _ _ _ Hmf eq_refl Hfl (c :: path'));
                 [exact Hc| discriminate| exact Hsl| exact Hnd| exact Hfs]).
           rewrite Hu. split.
           ++ intros ->. exists (efferr ENOENT), mo. split; [split; [reflexivity | split; reflexivity] | reflexivity].
           ++ intros (core & m' & (_ & -> & ->) & ->). reflexivity.
Qed.

End OpenNKit.

(** lps's answers to openat at a read word, through the node relation. *)
Lemma open_charN : forall ms mo p,
  open_at asegs p ms ->
  bv_unsigned (areg ms 11) + Z.of_nat (length p) < TASK_SIZE ->
  forall o, syscall_spec (sys_input asegs ms (Z_to_bv 64 56)) mo o <->
            exists core m', nstep (NOpen p) mo core m' []
                            /\ o = Ok (with_copyins (open_reads (sys_input asegs ms (Z_to_bv 64 56)) (areg ms 11)) core)
                                      m' [].
Proof. exact (open_charN_g asegs). Qed.

(** A read open's steps: a plain return with no event; the model keeps its file system and (on success) gains one fd. *)
Lemma open_nstep_shape : forall p mo rsp m',
  nstep (NOpen p) mo rsp m' [] ->
  (exists r, rsp = mkEffect r [] []) /\ vm_same mo m' /\ (m' = mo \/ exists fds, m' = with_fds fds mo).
Proof.
  intros p mo rsp m' H. cbn [nstep] in H. destruct H as [_ H].
  assert (Hor : forall ent, open_result mo ent rsp m' ->
            (exists r, rsp = mkEffect r [] []) /\ vm_same mo m' /\ (m' = mo \/ exists fds, m' = with_fds fds mo)).
  { intros ent [(e & _ & -> & ->) | (_ & -> & ->)].
    - split; [eexists; reflexivity|]. split; [apply vm_same_refl| left; reflexivity].
    - split; [eexists; reflexivity|]. split; [apply vm_same_with_fds| right; eexists; reflexivity]. }
  destruct (path_max <=? length p)%nat.
  { destruct H as [-> ->]. split; [eexists; reflexivity|]. split; [apply vm_same_refl| left; reflexivity]. }
  destruct p as [|c p'].
  { destruct H as [-> ->]. split; [eexists; reflexivity|]. split; [apply vm_same_refl| left; reflexivity]. }
  destruct (path_eqb (c :: p') dot_path); [exact (Hor _ H)|].
  destruct (fs_lookup (m_fs mo) (c :: p')); [exact (Hor _ H)|].
  destruct H as [-> ->]. split; [eexists; reflexivity|]. split; [apply vm_same_refl| left; reflexivity].
Qed.

(** The trap's node at a read word, from the abstraction's view and lps's [nsafe]. *)
Lemma open_at_of_node : forall p ms mo, at_node asegs (NOpen p) ms -> nsafe (NOpen p) mo -> open_at asegs p ms.
Proof.
  intros p ms mo (Hsvc & Ha0 & Hfl & Hnz & Hrom & Hp & _) (Hsl & Hdd).
  exact (conj Hsvc (conj Ha0 (conj Hfl (conj Hnz (conj Hsl (conj Hdd (conj Hrom Hp))))))).
Qed.


Section FcntlNKit.
Variable segs : list Segment.

(** lps's answers to fcntl(fd, F_SETFD, _) are the node relation's (at any segment list). *)
Lemma fcntl_charN_g : forall ms mo fd,
  at_node segs (NFcntl fd) ms ->
  forall o, syscall_spec (sys_input segs ms (Z_to_bv 64 25)) mo o <->
            exists core m', nstep (NFcntl fd) mo core m' [] /\ o = Ok core m' [].
Proof.
  intros ms mo fd (Hsvc & Hfd & Ha0 & Ha1) o.
  assert (Hd : syscall_spec (sys_input segs ms (Z_to_bv 64 25)) mo o <->
               fcntl_spec (Z_to_bv 64 fd) F_SETFD (in_arg (sys_input segs ms (Z_to_bv 64 25)) 2)
                 (sys_input segs ms (Z_to_bv 64 25)) mo o).
  { rewrite syscall_spec_25 by reflexivity. rewrite in_a0_si, in_a1_si, Ha0, Ha1.
    rewrite fd32_id by (rewrite unsigned_lit; lia). reflexivity. }
  rewrite Hd. cbn [nstep].
  destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)) as [e|] eqn:Hlk.
  - rewrite (fcntl_setfd_outcome _ _ _ _ _ _ Hlk). split.
    + intros ->. exists (eff0 (Z_to_bv 64 0)), mo. split; [split; [reflexivity | split; reflexivity] | reflexivity].
    + intros (core & m' & (_ & -> & ->) & ->). reflexivity.
  - rewrite (fcntl_ebadf_outcome _ _ _ _ _ _ Hlk). split.
    + intros ->. exists (efferr EBADF), mo. split; [split; [reflexivity | split; reflexivity] | reflexivity].
    + intros (core & m' & (_ & -> & ->) & ->). reflexivity.
Qed.

End FcntlNKit.

(** lps's answers to fcntl(fd, F_SETFD, _) are the node relation's. *)
Lemma fcntl_charN : forall ms mo fd,
  at_node asegs (NFcntl fd) ms ->
  forall o, syscall_spec (sys_input asegs ms (Z_to_bv 64 25)) mo o <->
            exists core m', nstep (NFcntl fd) mo core m' [] /\ o = Ok core m' [].
Proof. exact (fcntl_charN_g asegs). Qed.
