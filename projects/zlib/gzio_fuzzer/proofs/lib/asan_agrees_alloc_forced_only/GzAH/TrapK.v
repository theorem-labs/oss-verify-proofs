(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the channel-reader premise; a system call's reads over the larger read-only backing). *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/pem/proofs/lib/Lib/RzCPS.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 354 of its 421 lines of code are new or changed and 454 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: made from lib/asan_halts_any_exit/GzAH/TrapK.v of this fuzz target, with its module paths changed; 1 of its 422 lines of code is new or changed. *)

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import q1c5.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs Progress.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct AsanAcctShape.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import MState Mem ITree Nodes RzCPS NodesA RelSpec RelSpecF ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.FO Require Import FOCore FOStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.FO Require Import RzCfg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require PropExec.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout RT_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require D_defs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* Write-create openat                                                       *)
(* ------------------------------------------------------------------------- *)

(** An answer of write-create openat: a plain return with no event, at a model that differs from the trap's only in
    the fd table and the file system. *)
Lemma wcreate_res_ok_shape : forall fl p mo e m' ev, wcreate_res fl p mo (Ok e m' ev) ->
  ev = [] /\ (exists r, e = mkEffect r [] []) /\ vm_same mo m'
  /\ (m' = mo \/ exists fds fs, m' = with_fds fds (with_fs fs mo)).
Proof.
  intros fl p mo e m' ev H. unfold wcreate_res, create_res in H. cbv zeta in H. split_res H;
    repeat match goal with
           | H : _ \/ _ |- _ => destruct H
           | H : exists _, _ |- _ => destruct H
           | H : _ /\ _ |- _ => destruct H
           | H : Ok _ _ _ = Ok _ _ _ |- _ => apply Ok_inj in H as (-> & -> & ->)
           end;
    (split; [reflexivity|]); (split; [eexists; reflexivity|]); (split; [repeat split; reflexivity|]);
    first [left; reflexivity | right; do 2 eexists; reflexivity].
Qed.

(** The trap's machine state under the abstraction is the real one with the hidden bytes hidden: an openat of a
    visible plain name is one of the real state too, and the name's bytes are visible. *)
Lemma at_openF_transfer : forall (H : word -> bool) ms p fl, H_off_segments asegs H ->
  at_node asegs (NOpenF p fl) (restrict H ms) ->
  at_node asegs (NOpenF p fl) ms
  /\ (forall i, (i < length (p ++ [Z_to_bv 8 0]))%nat -> H (wa (bv_unsigned (areg ms 11) + Z.of_nat i)) = false).
Proof.
  intros H ms p fl HH (Hsvc & Ha0 & Ha2 & Hnz & Hrom & Hp & Hlt).
  rewrite restrict_mem, restrict_areg in Hp. rewrite restrict_areg in Hlt.
  destruct (bytes_at_restrict asegs H HH _ _ _ Hp) as [Hp' Hvis].
  split; [|exact Hvis]. exact (conj Hsvc (conj Ha0 (conj Ha2 (conj Hnz (conj Hrom (conj Hp' Hlt)))))).
Qed.

(** openat reads the name and its NUL, where it is visible. *)
Lemma openF_reads_avoid : forall (H : word -> bool) ms p fl,
  at_node asegs (NOpenF p fl) ms ->
  (forall i, (i < length (p ++ [Z_to_bv 8 0]))%nat -> H (wa (bv_unsigned (areg ms 11) + Z.of_nat i)) = false) ->
  ranges_avoid H (open_reads (sys_input asegs ms (Z_to_bv 64 56)) (areg ms 11)).
Proof.
  intros H ms p fl (Hsvc & Ha0 & Ha2 & Hnz & Hrom & Hp & _) Hvis. unfold open_reads.
  apply ranges_avoid_cons; [|apply ranges_avoid_nil'].
  pose proof (bytes_at_in _ _ _ _ Hrom Hp) as Hin.
  pose proof (cstr_access_len_le p (in_mem (sys_input asegs ms (Z_to_bv 64 56))) (bv_unsigned (areg ms 11))
                path_max Hin Hnz) as Hle.
  pose proof Hp as (Hb0 & Hb1 & _). rewrite length_app in Hb1. cbn [length] in Hb1.
  rewrite <- (wa_unsigned_id (areg ms 11)).
  apply (range_avoids_of_visible H _ _); [lia| lia|]. intros k Hk. apply Hvis. rewrite length_app. cbn [length]. lia.
Qed.

Section OpenFKit.
Variable segs : list Segment.

(** The openat's answers, read through lps's spec at the real machine state (at any segment list). *)
Lemma openF_char_g : forall ms mo p fl,
  at_node segs (NOpenF p fl) ms -> nsafe (NOpenF p fl) mo ->
  forall o, syscall_spec (sys_input segs ms (Z_to_bv 64 56)) mo o <->
            after_copyins (open_reads (sys_input segs ms (Z_to_bv 64 56)) (areg ms 11))
                          (wcreate_res (Z.ldiff fl open_ignored_flags) p mo) o.
Proof.
  intros ms mo p fl (Hsvc & Ha0 & Ha2 & Hnz & Hrom & Hp & Hlt) (Hfl & Hw & Hne & Hlen & Hsl & Hnd) o.
  pose proof (bytes_at_in _ _ _ _ Hrom Hp) as Hin.
  set (i := sys_input segs ms (Z_to_bv 64 56)).
  assert (Hc : read_cstr (in_mem i) (wa (bv_unsigned (areg ms 11))) = CstrOk p).
  { unfold read_cstr. change (in_mem i) with (ms_read_byte ms).
    apply (read_cstr_aux_bytes_in p path_max);
      [unfold NAME_MAX, path_max in *; lia|exact Hnz|unfold TASK_SIZE; lia|exact Hin]. }
  assert (Hfl' : Z.ldiff (bv_unsigned (Z_to_bv 64 fl)) open_ignored_flags = Z.ldiff fl open_ignored_flags)
    by (rewrite unsigned_lit by lia; reflexivity).
  subst i. rewrite syscall_spec_56 by reflexivity. rewrite in_a0_si, in_a1_si, in_a2_si, Ha0, Ha2.
  rewrite AT_FDCWD32_eq. rewrite <- (wa_unsigned_id (areg ms 11)). rewrite <- Hfl'.
  apply openat_wcreate_outcome; [reflexivity | rewrite Hfl'; exact Hw | exact Hc | exact Hne | exact Hsl | exact Hnd
                                 | exact Hlen].
Qed.

End OpenFKit.

(** The openat's answers, read through lps's spec at the real machine state. *)
Lemma openF_char : forall ms mo p fl,
  at_node asegs (NOpenF p fl) ms -> nsafe (NOpenF p fl) mo ->
  forall o, syscall_spec (sys_input asegs ms (Z_to_bv 64 56)) mo o <->
            after_copyins (open_reads (sys_input asegs ms (Z_to_bv 64 56)) (areg ms 11))
                          (wcreate_res (Z.ldiff fl open_ignored_flags) p mo) o.
Proof. exact (openF_char_g asegs). Qed.

(** the name's access length reads only the name and its NUL, so two byte maps that both hold them
    give the same length. *)
Lemma cstr_access_len_agree : forall str mp1 mp2 a fuel,
  bytes_in mp1 a (str ++ [Z_to_bv 8 0]) -> bytes_in mp2 a (str ++ [Z_to_bv 8 0]) -> ~ In (Z_to_bv 8 0) str ->
  cstr_access_len_aux mp1 (wa a) fuel = cstr_access_len_aux mp2 (wa a) fuel.
Proof.
  induction str as [|b str IH]; intros mp1 mp2 a fuel H1 H2 Hnz; destruct fuel as [|fuel];
    cbn [cstr_access_len_aux]; try reflexivity.
  - destruct (access_okb (wa a) 1); cbn [negb]; [|reflexivity].
    cbn [app] in H1, H2. apply bytes_in_cons in H1 as [Hb1 _]. apply bytes_in_cons in H2 as [Hb2 _].
    rewrite Hb1, Hb2, bv_eqb_refl. reflexivity.
  - destruct (access_okb (wa a) 1); cbn [negb]; [|reflexivity].
    cbn [app] in H1, H2. apply bytes_in_cons in H1 as [Hb1 H1]. apply bytes_in_cons in H2 as [Hb2 H2].
    rewrite Hb1, Hb2. rewrite wa_succ.
    rewrite (IH mp1 mp2 (a + 1) fuel H1 H2 (fun H => Hnz (or_intror H))). reflexivity.
Qed.

(** the name's reads at a tail are those at the segment list (the name is in visible memory). *)
Lemma open_reads_tail : forall segs tail ms p x8,
  ~ In (Z_to_bv 8 0) p -> ms_rom ms = PropExec.seg_rom segs ->
  bytes_at segs (ms_mem ms) (bv_unsigned (areg ms 11)) (p ++ [Z_to_bv 8 0]) ->
  open_reads (sys_input (segs ++ tail) (set_rom (PropExec.seg_rom (segs ++ tail)) ms) x8)
             (areg (set_rom (PropExec.seg_rom (segs ++ tail)) ms) 11)
  = open_reads (sys_input segs ms x8) (areg ms 11).
Proof.
  intros segs tail ms p x8 Hnz Hrom Hp. unfold open_reads. rewrite !in_mem_si.
  change (areg (set_rom (PropExec.seg_rom (segs ++ tail)) ms) 11) with (areg ms 11).
  rewrite <- (wa_unsigned_id (areg ms 11)).
  rewrite (cstr_access_len_agree p (ms_read_byte (set_rom (PropExec.seg_rom (segs ++ tail)) ms)) (ms_read_byte ms)
             (bv_unsigned (areg ms 11)) path_max).
  - reflexivity.
  - exact (bytes_at_in (segs ++ tail) (set_rom (PropExec.seg_rom (segs ++ tail)) ms) _ _ eq_refl
             (bytes_at_app_tail segs tail _ _ _ Hp)).
  - exact (bytes_at_in segs ms _ _ Hrom Hp).
  - exact Hnz.
Qed.

(** the trap's node at a tail (the run's ROM, the same visible bytes). *)
Lemma at_openF_tail : forall tail ms p fl, at_node asegs (NOpenF p fl) ms ->
  at_node (asegs ++ tail) (NOpenF p fl) (set_rom (PropExec.seg_rom (asegs ++ tail)) ms).
Proof.
  intros tail ms p fl (Hsvc & Ha0 & Ha2 & Hnz & Hrom & Hp & Hlt).
  exact (conj Hsvc (conj Ha0 (conj Ha2 (conj Hnz (conj (eq_refl (PropExec.seg_rom (asegs ++ tail)))
           (conj (bytes_at_app_tail asegs tail _ _ _ Hp) Hlt)))))).
Qed.

(** lps's openat answers at a tail are those at [asegs]. *)
Lemma openF_eqv : forall tail ms mo p fl o,
  at_node asegs (NOpenF p fl) ms -> nsafe (NOpenF p fl) mo ->
  syscall_spec (sys_input (asegs ++ tail) (set_rom (PropExec.seg_rom (asegs ++ tail)) ms) (Z_to_bv 64 56)) mo o
  <-> syscall_spec (sys_input asegs ms (Z_to_bv 64 56)) mo o.
Proof.
  intros tail ms mo p fl o Hat Hns.
  pose proof Hat as (_ & _ & _ & Hnz & Hrom & Hp & _).
  pose proof (openF_char_g (asegs ++ tail) _ mo p fl (at_openF_tail tail ms p fl Hat) Hns o) as E1.
  pose proof (openF_char_g asegs ms mo p fl Hat Hns o) as E2.
  rewrite (open_reads_tail asegs tail ms p (Z_to_bv 64 56) Hnz Hrom Hp) in E1.
  exact (iff_trans E1 (iff_sym E2)).
Qed.

(* ------------------------------------------------------------------------- *)
(* unlinkat of a plain name                                                  *)
(* ------------------------------------------------------------------------- *)

(** An answer of unlinkat: a plain return with no event, at a model that differs from the trap's only in the file
    system. *)
Lemma unlink_res_ok_shape : forall rmdir p mo e m' ev, unlink_res rmdir p mo (Ok e m' ev) ->
  ev = [] /\ (exists r, e = mkEffect r [] []) /\ vm_same mo m' /\ (m' = mo \/ exists fs, m' = with_fs fs mo).
Proof.
  intros rmdir p mo e m' ev H. unfold unlink_res in H. cbv zeta in H.
  destruct (fs_under (m_fs mo) p);
    [ | destruct (fs_lookup (m_fs mo) p); [ destruct rmdir; [| destruct (fd_names_path (m_fds mo) p)] | ] ];
    cbv beta iota in H;
    repeat match goal with
           | H : _ \/ _ |- _ => destruct H
           | H : exists _, _ |- _ => destruct H
           | H : _ /\ _ |- _ => destruct H
           | H : Ok _ _ _ = Ok _ _ _ |- _ => apply Ok_inj in H as (-> & -> & ->)
           | H : Ok _ _ _ = Unmodeled |- _ => discriminate H
           end;
    (split; [reflexivity|]); (split; [eexists; reflexivity|]); (split; [repeat split; reflexivity|]);
    first [left; reflexivity | right; eexists; reflexivity].
Qed.

(** The trap's machine state under the abstraction is the real one with the hidden bytes hidden: an unlinkat of a
    visible plain name is one of the real state too, and the name's bytes are visible. *)
Lemma at_unlinkF_transfer : forall (H : word -> bool) ms p rmdir, H_off_segments asegs H ->
  at_node asegs (NUnlinkat p rmdir) (restrict H ms) ->
  at_node asegs (NUnlinkat p rmdir) ms
  /\ (forall i, (i < length (p ++ [Z_to_bv 8 0]))%nat -> H (wa (bv_unsigned (areg ms 11) + Z.of_nat i)) = false).
Proof.
  intros H ms p rmdir HH (Hsvc & Ha0 & Ha2 & Hnz & Hrom & Hp & Hlt).
  rewrite restrict_mem, restrict_areg in Hp. rewrite restrict_areg in Hlt.
  destruct (bytes_at_restrict asegs H HH _ _ _ Hp) as [Hp' Hvis].
  split; [|exact Hvis]. exact (conj Hsvc (conj Ha0 (conj Ha2 (conj Hnz (conj Hrom (conj Hp' Hlt)))))).
Qed.

(** unlinkat reads the name and its NUL, where it is visible. *)
Lemma unlinkF_reads_avoid : forall (H : word -> bool) ms p rmdir,
  at_node asegs (NUnlinkat p rmdir) ms ->
  (forall i, (i < length (p ++ [Z_to_bv 8 0]))%nat -> H (wa (bv_unsigned (areg ms 11) + Z.of_nat i)) = false) ->
  ranges_avoid H (open_reads (sys_input asegs ms (Z_to_bv 64 35)) (areg ms 11)).
Proof.
  intros H ms p rmdir (Hsvc & Ha0 & Ha2 & Hnz & Hrom & Hp & _) Hvis. unfold open_reads.
  apply ranges_avoid_cons; [|apply ranges_avoid_nil'].
  pose proof (bytes_at_in _ _ _ _ Hrom Hp) as Hin.
  pose proof (cstr_access_len_le p (in_mem (sys_input asegs ms (Z_to_bv 64 35))) (bv_unsigned (areg ms 11))
                path_max Hin Hnz) as Hle.
  pose proof Hp as (Hb0 & Hb1 & _). rewrite length_app in Hb1. cbn [length] in Hb1.
  rewrite <- (wa_unsigned_id (areg ms 11)).
  apply (range_avoids_of_visible H _ _); [lia| lia|]. intros k Hk. apply Hvis. rewrite length_app. cbn [length]. lia.
Qed.

(** A plain name lps's unlinkat takes (nsafe's path part). *)
Definition upath_ok (p : list byte) : Prop :=
  p <> [] /\ (length p <= NAME_MAX)%nat /\ path_has_slash p = false /\ path_is_dirref p = false.

(** lps's decline reads only the fd table and the file system. *)
Lemma unlink_unmod_obs : forall rmdir p mo0 mo, m_fds mo0 = m_fds mo /\ m_fs mo0 = m_fs mo ->
  ~ unlink_res rmdir p mo0 Unmodeled -> ~ unlink_res rmdir p mo Unmodeled.
Proof.
  intros rmdir p mo0 mo [Efd Efs] H0 H. apply H0. unfold unlink_res in *. cbv zeta in *. rewrite Efd, Efs.
  destruct (fs_under (m_fs mo) p);
    [ | destruct (fs_lookup (m_fs mo) p); [ destruct rmdir; [| destruct (fd_names_path (m_fds mo) p)] | ] ];
    cbv beta iota in H |- *;
    first [ reflexivity
          | exfalso; repeat match goal with
                            | H : _ \/ _ |- _ => destruct H
                            | H : exists _, _ |- _ => destruct H
                            | H : _ /\ _ |- _ => destruct H
                            end; discriminate ].
Qed.

(** An answer rules out the decline. *)
Lemma unlink_ok_no_unmod : forall rmdir p mo e m' ev, unlink_res rmdir p mo (Ok e m' ev) ->
  ~ unlink_res rmdir p mo Unmodeled.
Proof.
  intros rmdir p mo e m' ev Hok H. unfold unlink_res in *. cbv zeta in *.
  destruct (fs_under (m_fs mo) p);
    [ | destruct (fs_lookup (m_fs mo) p); [ destruct rmdir; [| destruct (fd_names_path (m_fds mo) p)] | ] ];
    cbv beta iota in Hok, H;
    repeat match goal with
           | H : _ \/ _ |- _ => destruct H
           | H : exists _, _ |- _ => destruct H
           | H : _ /\ _ |- _ => destruct H
           end; discriminate.
Qed.

Section UnlinkFKit.
Variable segs : list Segment.

(** unlinkat's answers, read through lps's spec at the real machine state (at any segment list). *)
Lemma unlinkF_char_g : forall ms mo p rmdir,
  at_node segs (NUnlinkat p rmdir) ms -> upath_ok p ->
  forall o, syscall_spec (sys_input segs ms (Z_to_bv 64 35)) mo o <->
            after_copyins (open_reads (sys_input segs ms (Z_to_bv 64 35)) (areg ms 11)) (unlink_res rmdir p mo) o.
Proof.
  intros ms mo p rmdir (Hsvc & Ha0 & Ha2 & Hnz & Hrom & Hp & Hlt) (Hne & Hlen & Hsl & Hnd) o.
  pose proof (bytes_at_in _ _ _ _ Hrom Hp) as Hin.
  set (i := sys_input segs ms (Z_to_bv 64 35)).
  assert (Hc : read_cstr (in_mem i) (wa (bv_unsigned (areg ms 11))) = CstrOk p).
  { unfold read_cstr. change (in_mem i) with (ms_read_byte ms).
    apply (read_cstr_aux_bytes_in p path_max);
      [unfold NAME_MAX, path_max in *; lia|exact Hnz|unfold TASK_SIZE; lia|exact Hin]. }
  set (flw := Z_to_bv 64 (if rmdir then AT_REMOVEDIR else 0)).
  assert (Hfl : modeled_unlink_flags flw = true) by (subst flw; destruct rmdir; vm_compute; reflexivity).
  assert (Hrm : unlink_rmdir flw = rmdir) by (subst flw; destruct rmdir; vm_compute; reflexivity).
  subst i. rewrite syscall_spec_35 by reflexivity. rewrite in_a0_si, in_a1_si, in_a2_si, Ha0, Ha2.
  rewrite AT_FDCWD32_eq. fold flw. rewrite <- Hrm.
  rewrite <- (wa_unsigned_id (areg ms 11)).
  apply unlinkat_plain_outcome; [reflexivity | exact Hfl | exact Hc | exact Hne | exact Hsl | exact Hnd | exact Hlen].
Qed.

End UnlinkFKit.

(** unlinkat's answers, read through lps's spec at the real machine state. *)
Lemma unlinkF_char : forall ms mo p rmdir,
  at_node asegs (NUnlinkat p rmdir) ms -> upath_ok p ->
  forall o, syscall_spec (sys_input asegs ms (Z_to_bv 64 35)) mo o <->
            after_copyins (open_reads (sys_input asegs ms (Z_to_bv 64 35)) (areg ms 11)) (unlink_res rmdir p mo) o.
Proof. exact (unlinkF_char_g asegs). Qed.

(** the trap's node at a tail. *)
Lemma at_unlinkF_tail : forall tail ms p rmdir, at_node asegs (NUnlinkat p rmdir) ms ->
  at_node (asegs ++ tail) (NUnlinkat p rmdir) (set_rom (PropExec.seg_rom (asegs ++ tail)) ms).
Proof.
  intros tail ms p rmdir (Hsvc & Ha0 & Ha2 & Hnz & Hrom & Hp & Hlt).
  exact (conj Hsvc (conj Ha0 (conj Ha2 (conj Hnz (conj (eq_refl (PropExec.seg_rom (asegs ++ tail)))
           (conj (bytes_at_app_tail asegs tail _ _ _ Hp) Hlt)))))).
Qed.

(** lps's unlinkat answers at a tail are those at [asegs]. *)
Lemma unlinkF_eqv : forall tail ms mo p rmdir o,
  at_node asegs (NUnlinkat p rmdir) ms -> upath_ok p ->
  syscall_spec (sys_input (asegs ++ tail) (set_rom (PropExec.seg_rom (asegs ++ tail)) ms) (Z_to_bv 64 35)) mo o
  <-> syscall_spec (sys_input asegs ms (Z_to_bv 64 35)) mo o.
Proof.
  intros tail ms mo p rmdir o Hat Hpath.
  pose proof Hat as (_ & _ & _ & Hnz & Hrom & Hp & _).
  pose proof (unlinkF_char_g (asegs ++ tail) _ mo p rmdir (at_unlinkF_tail tail ms p rmdir Hat) Hpath o) as E1.
  pose proof (unlinkF_char_g asegs ms mo p rmdir Hat Hpath o) as E2.
  rewrite (open_reads_tail asegs tail ms p (Z_to_bv 64 35) Hnz Hrom Hp) in E1.
  exact (iff_trans E1 (iff_sym E2)).
Qed.

(* ------------------------------------------------------------------------- *)
(* A trap with two classes of answers                                        *)
(* ------------------------------------------------------------------------- *)

(** Silent alternatives split by a class bit, each class inhabited, are the two classes' continuations. *)
Lemma t_alt_emit_cls : forall {I : Type} (cls : I -> bool) (it if' : I) (T1 T2 : TSet),
  cls it = true -> cls if' = false -> T1 [] -> T2 [] ->
  t_eq (t_alt (fun i => t_emit [] (if cls i then T1 else T2))) (t_alt2 T1 T2).
Proof.
  intros I cls it if' T1 T2 Ht Hf H1 H2 tr. unfold t_alt, t_alt2. split.
  - intros [i Hi]. destruct (cls i); [left; exact (proj1 (t_emit_nil_eq T1 H1 tr) Hi)
                                      | right; exact (proj1 (t_emit_nil_eq T2 H2 tr) Hi)].
  - intros [Hi|Hi].
    + exists it. rewrite Ht. exact (proj2 (t_emit_nil_eq T1 H1 tr) Hi).
    + exists if'. rewrite Hf. exact (proj2 (t_emit_nil_eq T2 H2 tr) Hi).
Qed.

Section TrapB.
Variable segs : list Segment.
Variable segtop : Z.

Lemma ast_trapA : forall A Pm PM (I : Type) (i0 : I) (K : I -> machine_state -> Prop) (KM : I -> Model -> Prop)
    ms mo x8,
  AST segtop A Pm PM (mkCfg ms mo) ->
  ms_svc_pending ms = Some x8 ->
  (forall i, mat_stable (KM i)) ->
  (forall tail, tail_ok tail -> exists (eff : I -> SyscallEffect) (mdl : I -> Model),
     (forall i, syscall_spec (sys_input (segs ++ tail) (set_rom (PropExec.seg_rom (segs ++ tail)) ms) x8) mo
                  (Ok (eff i) (mdl i) []))
     /\ (forall r, syscall_spec (sys_input (segs ++ tail) (set_rom (PropExec.seg_rom (segs ++ tail)) ms) x8) mo r ->
           exists i, r = Ok (eff i) (mdl i) [])
     /\ (forall i, vm_same mo (mdl i))
     /\ (forall i, io_eff (eff i))
     /\ (forall i, ranges_avoid (HID A mo) (syscall_effect_accesses (eff i)))
     /\ (forall i, K i (nretA (restrict (HID A mo) ms) (eff i)))
     /\ (forall i, KM i (mdl i))
     /\ (forall i, ~ spurious_refusal_cfg rz_cfg
                       (sys_input (segs ++ tail) (set_rom (PropExec.seg_rom (segs ++ tail)) ms) x8) mo (eff i))) ->
  cps segs (eq (mkCfg ms mo)) (fun c => exists i, AST segtop A (K i) (KM i) c).
Proof.
  intros A Pm PM I i0 K KM ms mo x8 Hc Hsvc Hms Hall T c E Hk tail Htl. subst c.
  destruct (Hall tail Htl) as (eff & mdl & Hs & Hcpl & Hvm & Hio & Hav & HK & HKM & Hns).
  assert (Erm : restrict (HID A mo) (set_rom (PropExec.seg_rom (segs ++ tail)) ms)
                = set_rom (PropExec.seg_rom (segs ++ tail)) (restrict (HID A mo) ms)) by reflexivity.
  destruct (RzCPS.ast_node_core (segs ++ tail) segtop A (at_rom (PropExec.seg_rom (segs ++ tail)) Pm) PM I
              (fun _ => []) (fun i => at_rom (PropExec.seg_rom (segs ++ tail)) (K i)) KM
              (set_rom (PropExec.seg_rom (segs ++ tail)) ms) mo x8 eff mdl
              (RzCPS.AST_at_rom segtop A Pm PM (PropExec.seg_rom (segs ++ tail)) ms mo Hc) Hsvc Hs Hcpl
              Hvm Hio Hav) as (nx & Hnd & Hnx).
  - intros i. exists (nretA (restrict (HID A mo) ms) (eff i)). split; [exact (HK i)|].
    rewrite Erm, nretA_set_rom. reflexivity.
  - exact HKM.
  - exact Hms.
  - exact Hns.
  - unfold run_cfg. cbn [cfg_ms cfg_model].
    assert (HT : forall i, realizes (segs ++ tail) (nx i) T).
    { intros i. destruct (RzCPS.AST_of_at_rom segtop A (K i) (KM i) (PropExec.seg_rom (segs ++ tail)) (nx i) (Hnx i))
        as (c' & Hc' & Hnxe).
      rewrite Hnxe. exact (Hk c' (ex_intro (fun j => AST segtop A (K j) (KM j) c') i Hc') tail Htl). }
    apply (rz_conseq (segs ++ tail) _ (t_alt (fun _ : I => t_emit [] T))).
    + exact (rz_node (segs ++ tail) _ I (fun _ => []) nx (fun _ => T) i0 Hnd HT).
    + intros tr. pose proof (t_emit_nil_eq T (realizes_nonempty (segs ++ tail) _ _ (HT i0)) tr) as Et. split.
      * intros [_ Ht]. exact (proj1 Et Ht).
      * intros Ht. exists i0. exact (proj2 Et Ht).
Qed.

(** One trap, every answer lps gives listed ([eff i] / [mdl i] for [i : I]) at every tail, none spurious, none with an
    event, split by [cls] into two inhabited classes: one continuation per class ([cps2], the [true] class first).  At
    the equivalence row's configuration a refusable openat / unlinkat keeps both its refusals and its other answers.
    PER TAIL, as [ast_trapA]. *)
Lemma ast_trapB : forall A Pm PM (I : Type) (cls : I -> bool) (it if' : I) (K : I -> machine_state -> Prop)
    (KM : I -> Model -> Prop) ms mo x8,
  cls it = true -> cls if' = false ->
  AST segtop A Pm PM (mkCfg ms mo) ->
  ms_svc_pending ms = Some x8 ->
  (forall i, mat_stable (KM i)) ->
  (forall tail, tail_ok tail -> exists (eff : I -> SyscallEffect) (mdl : I -> Model),
     (forall i, syscall_spec (sys_input (segs ++ tail) (set_rom (PropExec.seg_rom (segs ++ tail)) ms) x8) mo
                  (Ok (eff i) (mdl i) []))
     /\ (forall r, syscall_spec (sys_input (segs ++ tail) (set_rom (PropExec.seg_rom (segs ++ tail)) ms) x8) mo r ->
           exists i, r = Ok (eff i) (mdl i) [])
     /\ (forall i, vm_same mo (mdl i))
     /\ (forall i, io_eff (eff i))
     /\ (forall i, ranges_avoid (HID A mo) (syscall_effect_accesses (eff i)))
     /\ (forall i, K i (nretA (restrict (HID A mo) ms) (eff i)))
     /\ (forall i, KM i (mdl i))
     /\ (forall i, ~ spurious_refusal_cfg rz_cfg
                       (sys_input (segs ++ tail) (set_rom (PropExec.seg_rom (segs ++ tail)) ms) x8) mo (eff i))) ->
  cps2 segs (eq (mkCfg ms mo)) (fun c => exists i, cls i = true /\ AST segtop A (K i) (KM i) c)
                               (fun c => exists i, cls i = false /\ AST segtop A (K i) (KM i) c).
Proof.
  intros A Pm PM I cls it if' K KM ms mo x8 Ht Hf Hc Hsvc Hms Hall T1 T2 c E Hk1 Hk2 tail Htl. subst c.
  destruct (Hall tail Htl) as (eff & mdl & Hs & Hcpl & Hvm & Hio & Hav & HK & HKM & Hns).
  assert (Erm : restrict (HID A mo) (set_rom (PropExec.seg_rom (segs ++ tail)) ms)
                = set_rom (PropExec.seg_rom (segs ++ tail)) (restrict (HID A mo) ms)) by reflexivity.
  destruct (RzCPS.ast_node_core (segs ++ tail) segtop A (at_rom (PropExec.seg_rom (segs ++ tail)) Pm) PM I
              (fun _ => []) (fun i => at_rom (PropExec.seg_rom (segs ++ tail)) (K i)) KM
              (set_rom (PropExec.seg_rom (segs ++ tail)) ms) mo x8 eff mdl
              (RzCPS.AST_at_rom segtop A Pm PM (PropExec.seg_rom (segs ++ tail)) ms mo Hc) Hsvc Hs Hcpl
              Hvm Hio Hav) as (nx & Hnd & Hnx).
  - intros i. exists (nretA (restrict (HID A mo) ms) (eff i)). split; [exact (HK i)|].
    rewrite Erm, nretA_set_rom. reflexivity.
  - exact HKM.
  - exact Hms.
  - exact Hns.
  - unfold run_cfg. cbn [cfg_ms cfg_model].
    assert (HT : forall i, realizes (segs ++ tail) (nx i) (if cls i then T1 else T2)).
    { intros i. destruct (RzCPS.AST_of_at_rom segtop A (K i) (KM i) (PropExec.seg_rom (segs ++ tail)) (nx i) (Hnx i))
        as (c' & Hc' & Hnxe).
      rewrite Hnxe. destruct (cls i) eqn:Hci.
      - exact (Hk1 c' (ex_intro (fun j => cls j = true /\ AST segtop A (K j) (KM j) c') i (conj Hci Hc')) tail Htl).
      - exact (Hk2 c' (ex_intro (fun j => cls j = false /\ AST segtop A (K j) (KM j) c') i (conj Hci Hc')) tail Htl). }
    apply (rz_conseq (segs ++ tail) _ (t_alt (fun i => t_emit [] (if cls i then T1 else T2)))).
    + exact (rz_node (segs ++ tail) _ I (fun _ => []) nx (fun i => if cls i then T1 else T2) it Hnd HT).
    + apply (t_alt_emit_cls cls it if' T1 T2 Ht Hf).
      * pose proof (realizes_nonempty (segs ++ tail) _ _ (HT it)) as H1. rewrite Ht in H1. exact H1.
      * pose proof (realizes_nonempty (segs ++ tail) _ _ (HT if')) as H2. rewrite Hf in H2. exact H2.
Qed.

(** [ast_trapA] from the old premises at [segs]: per tail, lps's answers at the tail are those
    at [segs], and the spurious-refusal test agrees both ways. *)
Lemma ast_trapA_eqv : forall A Pm PM (I : Type) (i0 : I) (K : I -> machine_state -> Prop) (KM : I -> Model -> Prop)
    ms mo x8 (eff : I -> SyscallEffect) (mdl : I -> Model),
  AST segtop A Pm PM (mkCfg ms mo) ->
  ms_svc_pending ms = Some x8 ->
  (forall tail, tail_ok tail -> forall o,
     syscall_spec (sys_input (segs ++ tail) (set_rom (PropExec.seg_rom (segs ++ tail)) ms) x8) mo o
     <-> syscall_spec (sys_input segs ms x8) mo o) ->
  (forall tail, tail_ok tail -> forall e,
     ~ spurious_refusal_cfg rz_cfg (sys_input segs ms x8) mo e ->
     ~ spurious_refusal_cfg rz_cfg (sys_input (segs ++ tail) (set_rom (PropExec.seg_rom (segs ++ tail)) ms) x8) mo e) ->
  (forall tail, tail_ok tail -> forall e,
     ~ spurious_refusal_cfg rz_cfg (sys_input (segs ++ tail) (set_rom (PropExec.seg_rom (segs ++ tail)) ms) x8) mo e ->
     ~ spurious_refusal_cfg rz_cfg (sys_input segs ms x8) mo e) ->
  (forall i, syscall_spec (sys_input segs ms x8) mo (Ok (eff i) (mdl i) [])) ->
  (forall r, syscall_spec (sys_input segs ms x8) mo r -> exists i, r = Ok (eff i) (mdl i) []) ->
  (forall i, vm_same mo (mdl i)) ->
  (forall i, io_eff (eff i)) ->
  (forall i, ranges_avoid (HID A mo) (syscall_effect_accesses (eff i))) ->
  (forall i, K i (nretA (restrict (HID A mo) ms) (eff i))) ->
  (forall i, KM i (mdl i)) ->
  (forall i, mat_stable (KM i)) ->
  (forall i, ~ spurious_refusal_cfg rz_cfg (sys_input segs ms x8) mo (eff i)) ->
  cps segs (eq (mkCfg ms mo)) (fun c => exists i, AST segtop A (K i) (KM i) c).
Proof.
  intros A Pm PM I i0 K KM ms mo x8 eff mdl Hc Hsvc Heq Hsf Hsb Hs Hcpl Hvm Hio Hav HK HKM Hms Hns.
  apply (ast_trapA A Pm PM I i0 K KM ms mo x8 Hc Hsvc Hms).
  intros tail Htl. exists eff, mdl.
  refine (conj _ (conj _ (conj Hvm (conj Hio (conj Hav (conj HK (conj HKM _))))))).
  - intros i. exact (proj2 (Heq tail Htl _) (Hs i)).
  - intros r Hr. exact (Hcpl r (proj1 (Heq tail Htl r) Hr)).
  - intros i. exact (Hsf tail Htl (eff i) (Hns i)).
Qed.

(** [ast_trapB] from the old premises at [segs], as [ast_trapA_eqv]. *)
Lemma ast_trapB_eqv : forall A Pm PM (I : Type) (cls : I -> bool) (it if' : I) (K : I -> machine_state -> Prop)
    (KM : I -> Model -> Prop) ms mo x8 (eff : I -> SyscallEffect) (mdl : I -> Model),
  cls it = true -> cls if' = false ->
  AST segtop A Pm PM (mkCfg ms mo) ->
  ms_svc_pending ms = Some x8 ->
  (forall tail, tail_ok tail -> forall o,
     syscall_spec (sys_input (segs ++ tail) (set_rom (PropExec.seg_rom (segs ++ tail)) ms) x8) mo o
     <-> syscall_spec (sys_input segs ms x8) mo o) ->
  (forall tail, tail_ok tail -> forall e,
     ~ spurious_refusal_cfg rz_cfg (sys_input segs ms x8) mo e ->
     ~ spurious_refusal_cfg rz_cfg (sys_input (segs ++ tail) (set_rom (PropExec.seg_rom (segs ++ tail)) ms) x8) mo e) ->
  (forall tail, tail_ok tail -> forall e,
     ~ spurious_refusal_cfg rz_cfg (sys_input (segs ++ tail) (set_rom (PropExec.seg_rom (segs ++ tail)) ms) x8) mo e ->
     ~ spurious_refusal_cfg rz_cfg (sys_input segs ms x8) mo e) ->
  (forall i, syscall_spec (sys_input segs ms x8) mo (Ok (eff i) (mdl i) [])) ->
  (forall r, syscall_spec (sys_input segs ms x8) mo r -> exists i, r = Ok (eff i) (mdl i) []) ->
  (forall i, vm_same mo (mdl i)) ->
  (forall i, io_eff (eff i)) ->
  (forall i, ranges_avoid (HID A mo) (syscall_effect_accesses (eff i))) ->
  (forall i, K i (nretA (restrict (HID A mo) ms) (eff i))) ->
  (forall i, KM i (mdl i)) ->
  (forall i, mat_stable (KM i)) ->
  (forall i, ~ spurious_refusal_cfg rz_cfg (sys_input segs ms x8) mo (eff i)) ->
  cps2 segs (eq (mkCfg ms mo)) (fun c => exists i, cls i = true /\ AST segtop A (K i) (KM i) c)
                               (fun c => exists i, cls i = false /\ AST segtop A (K i) (KM i) c).
Proof.
  intros A Pm PM I cls it if' K KM ms mo x8 eff mdl Ht Hf Hc Hsvc Heq Hsf Hsb Hs Hcpl Hvm Hio Hav HK HKM Hms Hns.
  apply (ast_trapB A Pm PM I cls it if' K KM ms mo x8 Ht Hf Hc Hsvc Hms).
  intros tail Htl. exists eff, mdl.
  refine (conj _ (conj _ (conj Hvm (conj Hio (conj Hav (conj HK (conj HKM _))))))).
  - intros i. exact (proj2 (Heq tail Htl _) (Hs i)).
  - intros r Hr. exact (Hcpl r (proj1 (Heq tail Htl r) Hr)).
  - intros i. exact (Hsf tail Htl (eff i) (Hns i)).
Qed.

End TrapB.
