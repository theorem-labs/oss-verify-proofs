(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import FunctionalExtensionality.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Uapi.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.GzW.S1.CatSim
  ubsan_halts.GzW.S1.ExitSim Asan.AS.ShapeAlg Asan.AS.AsanAcct Asan.AS.AsanAcctShape.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Exec ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes
  ubsan_halts.Lib.Decode Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.Lib.RomBlind.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.FO.FOCore Core.FO.FOStep.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(*            (   ): the node certificate of a call that reads no user memory, at a literal call number *)
Lemma blind_233 : forall segs ms mo x8 r, bv_unsigned x8 = 233 -> RomBlind.blind segs ms mo x8 r.
Proof. intros segs ms mo x8 r E. Time (RomBlind.noread_blind E). Qed.

Lemma blind_lit : forall segs ms mo r n,
  (n = 57 \/ n = 63 \/ n = 93 \/ n = 94 \/ n = 215 \/ n = 222 \/ n = 233) ->
  RomBlind.blind segs ms mo (Z_to_bv 64 n) r.
Proof.
  intros segs ms mo r n Hn.
  destruct Hn as [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]];
    [ apply RomBlind.blind_57 | apply RomBlind.blind_63 | apply RomBlind.blind_93 | apply RomBlind.blind_94
    | apply RomBlind.blind_215 | apply RomBlind.blind_222 | apply blind_233 ]; rewrite unsigned_lit by lia; reflexivity.
Qed.

Section Transfer.
Variable segs : list Segment.
Variable H : word -> bool.
Hypothesis HH : H_off_segments segs H.

Lemma seg_rom_hidden : forall a, H a = true -> seg_rom segs a = None.
Proof.
  intros a Ha. unfold seg_rom. rewrite (memory_read1_hidden segs H HH a Ha). reflexivity.
Qed.

Lemma mrd_restrict : forall m a b, mrd segs (mrestrict H m) a = Some b -> H a = false /\ mrd segs m a = Some b.
Proof.
  intros m a b E. unfold mrd, mrestrict in *. destruct (H a) eqn:Ha.
  - rewrite (seg_rom_hidden a Ha) in E. discriminate.
  - split; [reflexivity| exact E].
Qed.

Lemma bytes_at_restrict : forall m a bs, bytes_at segs (mrestrict H m) a bs ->
  bytes_at segs m a bs /\ (forall i, (i < length bs)%nat -> H (wa (a + Z.of_nat i)) = false).
Proof using segs H HH.
  intros m a bs (H0 & H1 & H2). split.
  - split; [exact H0|]. split; [exact H1|]. intros i Hi. specialize (H2 i Hi).
    destruct (nth_error bs i) as [b|] eqn:E; [|apply nth_error_None in E; lia].
    exact (proj2 (mrd_restrict m _ b H2)).
  - intros i Hi. specialize (H2 i Hi). destruct (nth_error bs i) as [b|] eqn:E; [|apply nth_error_None in E; lia].
    exact (proj1 (mrd_restrict m _ b H2)).
Qed.

Lemma wview_restrict_some : forall m a, wview segs (mrestrict H m) a <> None -> H a = false /\ wview segs (mrestrict H m) a = wview segs m a.
Proof.
  intros m a E. unfold wview, mrestrict in *. destruct (H a) eqn:Ha.
  - rewrite (HH a Ha) in E. exfalso. apply E. reflexivity.
  - split; reflexivity.
Qed.

Lemma wr_at_restrict : forall m a n, wr_at segs (mrestrict H m) a n ->
  wr_at segs m a n /\ (forall i, 0 <= i < n -> H (wa (a + i)) = false).
Proof using segs H HH.
  intros m a n (H0 & H1 & H2). split.
  - split; [exact H0|]. split; [exact H1|]. intros i Hi. specialize (H2 i Hi).
    destruct (wview_restrict_some m _ H2) as [_ E]. rewrite <- E. exact H2.
  - intros i Hi. exact (proj1 (wview_restrict_some m _ (H2 i Hi))).
Qed.

Lemma range_avoids_of_visible : forall a n, 0 <= a -> a + Z.of_nat n <= 2^64 ->
  (forall i, (i < n)%nat -> H (wa (a + Z.of_nat i)) = false) -> range_avoids H (wa a) n.
Proof.
  intros a n Ha Han Hv k Hk. unfold woff. unfold wa. rewrite Z_to_bv_unsigned.
  unfold bv_wrap. change (bv_modulus 64) with (2^64).
  destruct (Z.eq_dec a (2^64)) as [E|NE]; [subst; cbn in Hk; lia|].
  rewrite (Z.mod_small a (2^64)) by lia. exact (Hv k Hk).
Qed.

End Transfer.

Lemma restrict_areg : forall H ms r, areg (restrict H ms) r = areg ms r.
Proof. reflexivity. Qed.

Lemma restrict_svc : forall H ms, ms_svc_pending (restrict H ms) = ms_svc_pending ms.
Proof. reflexivity. Qed.

Lemma vm_same_refl : forall mo, vm_same mo mo.
Proof. intros. repeat split; reflexivity. Qed.

Lemma vm_same_with_fds : forall mo f, vm_same mo (with_fds f mo).
Proof. intros mo f. repeat split; reflexivity. Qed.

Lemma io_eff_mkEffect : forall r ws, io_eff (mkEffect r ws []).
Proof. intros. repeat split; reflexivity. Qed.

Lemma io_eff_copyins : forall R eff, io_eff eff -> io_eff (with_copyins R eff).
Proof. intros R [r ws zs us cs ci] H. exact H. Qed.

Lemma ranges_avoid_nil' : forall H, ranges_avoid H [].
Proof. intros H a n []. Qed.

(*         (               item (a), lps         ): the open kit below is         's NodesA edition 2b (FREE
   P6 of minigzip, Section OpenKit, md5          there), which carries mgz-afw1's 7706 open_ent; the open
   resolves the name from the model's cwd, given beside the model's descriptors and tree (open_ent p cwd fs). *)
Section OpenKit.
Variable segs : list Segment.

(* mgz-afw1 (lps         ): the read-only open's descriptor on the resolution of [p] from the folder [cwd] in
   the tree [fs] (the walk of [RelSpecF.ores_of] at word 0, as Lib/Decode's [open_ent]): a folder answers [FdDir]
   of its key, a file [FdFile] of its inode at offset 0, /dev/null and /dev/urandom their read-only device
   descriptors (Lib/Decode's [open_ent_dev]); any other resolution (absent, loop, outside) gives no descriptor.
   [open_ent_ores]: at a model, it reads the model's cwd and tree. *)
Definition open_ent (p : list byte) (cwd : Fs.path) (fs : Fs) : option FdEntry :=
  if (path_max <=? length p)%nat then None
  else match p with
       | [] => None
       | _ :: _ => match Fs.wr_res (Fs.resolve_res (oword_md 0) fs cwd p) with
                   | Fs.RFound k Fs.EDir => Some (FdDir k)
                   | Fs.RFound _ (Fs.EFile ino) => Some (FdFile ino (Z_to_bv 64 0))
                   | Fs.RFound _ (Fs.EDev Fs.DevNull) => Some (FdDevNull true false)
                   | Fs.RFound _ (Fs.EDev Fs.DevUrandom) => Some (FdUrandom true false)
                   | _ => None
                   end
       end.

Lemma open_ent_ores : forall p mo,
  open_ent p (m_cwd mo) (m_fs mo) =
  if (path_max <=? length p)%nat then None
  else match p with
       | [] => None
       | _ :: _ => match RelSpecF.ores_of 0 mo p with
                   | Fs.RFound k Fs.EDir => Some (FdDir k)
                   | Fs.RFound _ (Fs.EFile ino) => Some (FdFile ino (Z_to_bv 64 0))
                   | Fs.RFound _ (Fs.EDev Fs.DevNull) => Some (FdDevNull true false)
                   | Fs.RFound _ (Fs.EDev Fs.DevUrandom) => Some (FdUrandom true false)
                   | _ => None
                   end
       end.
Proof. intros p mo. reflexivity. Qed.

Definition open_at (path : list byte) (ms : machine_state) : Prop :=
  ms_svc_pending ms = Some (Z_to_bv 64 56) /\ areg ms 10 = Z_to_bv 64 (-100) /\
  Z.ldiff (bv_unsigned (areg ms 12)) open_ignored_flags = 0 /\ ~ In (Z_to_bv 8 0) path /\
  path_has_slash path = false /\ path_eqb path dotdot_path = false /\
  ms_rom ms = seg_rom segs /\ bytes_at segs (ms_mem ms) (bv_unsigned (areg ms 11)) (path ++ [Z_to_bv 8 0]).

Lemma cstr_access_len_le : forall str mp a fuel, bytes_in mp a (str ++ [Z_to_bv 8 0]) -> ~ In (Z_to_bv 8 0) str ->
  (cstr_access_len_aux mp (wa a) fuel <= S (length str))%nat.
Proof.
  induction str as [|b str IH]; intros mp a fuel Hin Hnz; destruct fuel as [|fuel]; cbn [cstr_access_len_aux]; try lia.
  - destruct (access_okb (wa a) 1); cbn [negb]; [|lia].
    cbn [app] in Hin. apply bytes_in_cons in Hin as [Hb _]. rewrite Hb. rewrite bv_eqb_refl. cbn. lia.
  - destruct (access_okb (wa a) 1); cbn [negb]; [|lia].
    cbn [app] in Hin. apply bytes_in_cons in Hin as [Hb Hin]. rewrite Hb.
    assert (Hne : bv_eqb b (Z_to_bv 8 0) = false).
    { destruct (bv_eqb b (Z_to_bv 8 0)) eqn:E; [|reflexivity]. apply bv_eqb_eq in E. exfalso. apply Hnz. left. congruence. }
    rewrite Hne. rewrite wa_succ. cbn [length]. specialize (IH mp (a + 1) fuel Hin (fun H => Hnz (or_intror H))). lia.
Qed.

(* mgz-afw1: [open_char] (the old model's openat outcome lemmas) is not in this edition.  In its place, the
   7706b902 read-only open at an [open_at] state, as RelSpecF's openat relation [orel] at word 0 gives it (Section
   OGen: [openat_o_sound], [openat_o_complete]): every answer is a walk refusal or the resolved arm's, and every
   [orel] answer is one (where the resolution is modeled).  The base for a new ast_open_br. *)
Lemma open_char_orel : forall ms mo path,
  open_at path ms ->
  bv_unsigned (areg ms 11) + Z.of_nat (length path) < TASK_SIZE ->
  path <> [] -> (length path < path_max)%nat -> proc_self_fd path = None -> lowest_fd_none (m_fds mo) = false ->
  let i := sys_input segs ms (Z_to_bv 64 56) in
  (forall eff mo' evs, syscall_spec i mo (Ok eff mo' evs) ->
     evs = [] /\ RelSpecF.orel 0 path mo (with_copyins [] eff) mo') /\
  (res_modeled (RelSpecF.ores_of 0 mo path) -> forall rsp mo', RelSpecF.orel 0 path mo rsp mo' ->
     exists eff, with_copyins [] eff = rsp /\ syscall_spec i mo (Ok eff mo' [])).
Proof.
  intros ms mo path (Hsvc & Ha0 & Hfl & Hnz & Hsl & Hdd & Hrom & Hp) Hts Hne Hlen Hpfd Hfree. cbv zeta.
  pose proof (bytes_at_in _ _ _ _ Hrom Hp) as Hin.
  assert (Hsp : forall o, syscall_spec (sys_input segs ms (Z_to_bv 64 56)) mo o <->
                  openat_spec AT_FDCWD32 (areg ms 11) (areg ms 12) (sys_input segs ms (Z_to_bv 64 56)) mo o).
  { intros o. rewrite syscall_spec_56 by reflexivity. rewrite in_a0_si, in_a1_si, in_a2_si, Ha0.
    rewrite AT_FDCWD32_eq. reflexivity. }
  assert (Hc : read_cstr (in_mem (sys_input segs ms (Z_to_bv 64 56))) (areg ms 11) = CstrOk path).
  { rewrite <- (wa_unsigned_id (areg ms 11)). unfold read_cstr.
    change (in_mem (sys_input segs ms (Z_to_bv 64 56))) with (ms_read_byte ms).
    apply (read_cstr_aux_bytes_in path path_max); [lia|exact Hnz|exact Hts|exact Hin]. }
  split.
  - intros eff mo' evs H. apply Hsp in H.
    eapply RelSpecF.openat_o_sound;
      first [exact H | exact Hfl | exact Hc | exact Hne | exact Hpfd | exact Hfree | reflexivity].
  - intros Hmodl rsp mo' Hr.
    assert (Hx : exists eff, with_copyins [] eff = rsp /\
                   openat_spec AT_FDCWD32 (areg ms 11) (areg ms 12) (sys_input segs ms (Z_to_bv 64 56)) mo (Ok eff mo' [])).
    { eapply RelSpecF.openat_o_complete;
        first [exact Hr | exact Hmodl | exact Hfl | exact Hc | exact Hne | exact Hpfd | exact Hfree | reflexivity]. }
    destruct Hx as (eff & E & H). exists eff. split; [exact E| apply Hsp; exact H].
Qed.

Lemma open_reads_avoid : forall (H : word -> bool) ms path,
  open_at path ms ->
  (forall i, (i < length (path ++ [Z_to_bv 8 0]))%nat -> H (wa (bv_unsigned (areg ms 11) + Z.of_nat i)) = false) ->
  ranges_avoid H (open_reads (sys_input segs ms (Z_to_bv 64 56)) (areg ms 11)).
Proof.
  intros H ms path (Hsvc & Ha0 & Hfl & Hnz & Hsl & Hdd & Hrom & Hp) Hvis. unfold open_reads.
  apply ranges_avoid_cons; [|apply ranges_avoid_nil'].
  pose proof (bytes_at_in _ _ _ _ Hrom Hp) as Hin.
  pose proof (cstr_access_len_le path (in_mem (sys_input segs ms (Z_to_bv 64 56))) (bv_unsigned (areg ms 11)) path_max Hin Hnz) as Hle.
  pose proof Hp as (Hb0 & Hb1 & _). rewrite length_app in Hb1. cbn [length] in Hb1.
  rewrite <- (wa_unsigned_id (areg ms 11)).
  apply (range_avoids_of_visible H _ _); [lia| lia|]. intros k Hk. apply Hvis. rewrite length_app. cbn [length]. lia.
Qed.

(* ----          (FREE P6, NodesA edition 2b, lps         ): the read-only open kit ----
   [open_char]: at an [open_at] state, openat at word 0 on ANY name is OpenShort's [orel0x] (the two names getname
   answers itself, else RelSpecF's [orel] at word 0: a walk refusal [oerrs], or the resolved arm), sound, complete and
   never declined where the resolution is modeled.  [open_spec_copyins]: every answer's copy-in ledger is the name
   read, or one of getname_flags' allocation reads; [open_eff_avoids]: both avoid a hiding map that shows the name.
   [open_mdl]: the model of the resolved arm's descriptor (a device's open also unpins it, Decode's [dev_ent]).
   The node rules [ast_open_fail] / [ast_open_br] (Section Rules) use these. *)

Lemma proc_self_fd_noslash : forall p, path_has_slash p = false -> proc_self_fd p = None.
Proof.
  intros p H. unfold proc_self_fd.
  destruct (path_strip_prefix proc_self_fd_prefix p) as [n|] eqn:E; [|reflexivity].
  apply path_strip_prefix_app in E. subst p. unfold path_has_slash in H.
  rewrite existsb_app in H. apply orb_false_iff in H as [H _]. vm_compute in H. discriminate H.
Qed.

Lemma read_arm_noci : forall i m r ce m' evs,
  openat_read_spec r m i m (Ok ce m' evs) -> eff_copyins ce = [].
Proof.
  intros i m r ce m' evs H.
  destruct r as [k e| | | | | |]; [destruct e as [ino| |d|lk]; [| |destruct d|] | | | | | |];
    cbn [openat_read_spec] in H; sys_open_unfold; inv_sys; reflexivity.
Qed.

Definition open_mdl (ent : FdEntry) (mo : Model) : Model :=
  with_fds (fd_insert (m_fds mo) (alloc_fd (m_fds mo)) ent)
    (if dev_ent ent then with_fd_unpinned (alloc_fd (m_fds mo)) mo else mo).

Lemma vm_same_open_mdl : forall ent mo, vm_same mo (open_mdl ent mo).
Proof.
  intros ent mo. unfold open_mdl. destruct (dev_ent ent); [|apply vm_same_with_fds].
  unfold vm_same. repeat split; reflexivity.
Qed.

Lemma open_mdl_fds : forall ent mo, m_fds (open_mdl ent mo) = fd_insert (m_fds mo) (alloc_fd (m_fds mo)) ent.
Proof. intros ent mo. unfold open_mdl. destruct (dev_ent ent); reflexivity. Qed.

Lemma open_mdl_fs : forall ent mo, m_fs (open_mdl ent mo) = m_fs mo.
Proof. intros ent mo. unfold open_mdl. destruct (dev_ent ent); reflexivity. Qed.

Lemma open_mdl_cwd : forall ent mo, m_cwd (open_mdl ent mo) = m_cwd mo.
Proof. intros ent mo. unfold open_mdl. destruct (dev_ent ent); reflexivity. Qed.

Lemma open_mdl_plain : forall ent mo, dev_ent ent = false ->
  open_mdl ent mo = with_fds (fd_insert (m_fds mo) (alloc_fd (m_fds mo)) ent) mo.
Proof. intros ent mo H. unfold open_mdl. rewrite H. reflexivity. Qed.

Lemma wc0_facts : forall eff r, with_copyins [] eff = mkEffect r [] [] -> io_eff eff /\ eff_writes eff = [].
Proof.
  intros eff r H. split; [split; [|split]|].
  - apply (f_equal eff_zeros) in H. exact H.
  - apply (f_equal eff_unmaps) in H. exact H.
  - apply (f_equal eff_copies) in H. exact H.
  - apply (f_equal eff_writes) in H. exact H.
Qed.

(** The resolution of a nonempty short name from the folder [cwd] of the tree [fs] is one the open models. *)
Definition open_modeled (p : list byte) (cwd : Fs.path) (fs : Fs) : Prop :=
  p <> [] -> (length p < path_max)%nat -> res_modeled (Fs.wr_res (Fs.resolve_res (RelSpecF.oword_md 0) fs cwd p)).

Lemma open_ent_some : forall p mo ent, open_ent p (m_cwd mo) (m_fs mo) = Some ent ->
  p <> [] /\ (length p < path_max)%nat /\ open_ent_dev (RelSpecF.ores_of 0 mo p) ent.
Proof.
  intros p mo ent H. rewrite open_ent_ores in H.
  destruct (Nat.leb_spec0 path_max (length p)) as [Hl|Hl].
  - replace (path_max <=? length p)%nat with true in H by (symmetry; apply Nat.leb_le; exact Hl). discriminate H.
  - replace (path_max <=? length p)%nat with false in H by (symmetry; apply Nat.leb_gt; lia).
    destruct p as [|b q]; [discriminate H|]. split; [discriminate|]. split; [lia|].
    revert H. destruct (RelSpecF.ores_of 0 mo (b :: q)) as [k e| | | | | |];
      [destruct e as [ino| |d|lk]; [| |destruct d|] | | | | | |]; cbn [open_ent_dev]; intros H;
      cbn beta iota in H; try discriminate H; injection H as <-; reflexivity.
Qed.

Lemma open_ent_dev_modeled : forall r ent, open_ent_dev r ent -> res_modeled r.
Proof. intros [k e| | | | | |] ent H; cbn [open_ent_dev res_modeled] in *; try contradiction; exact I. Qed.

Lemma open_ent_dev_rel : forall mo r ent rsp mo', open_ent_dev r ent ->
  (resolved_rel mo r rsp mo' <-> open_ok_rel mo ent (dev_ent ent) rsp mo').
Proof.
  intros mo r ent rsp mo' H.
  destruct r as [k e| | | | | |]; [destruct e as [ino| |d|lk]; [| |destruct d|] | | | | | |];
    cbn [open_ent_dev] in H; try contradiction; subst ent; reflexivity.
Qed.

Lemma open_ent_none : forall p mo rsp mo', open_ent p (m_cwd mo) (m_fs mo) = None -> p <> [] ->
  (length p < path_max)%nat -> resolved_rel mo (RelSpecF.ores_of 0 mo p) rsp mo' ->
  mo' = mo /\ exists e, rsp = efferr_r e /\ 1 <= e <= 4095.
Proof.
  intros p mo rsp mo' H Hne Hl Hr. rewrite open_ent_ores in H.
  replace (path_max <=? length p)%nat with false in H by (symmetry; apply Nat.leb_gt; exact Hl).
  destruct p as [|b q]; [congruence|].
  revert H Hr. destruct (RelSpecF.ores_of 0 mo (b :: q)) as [k e| | | | | |];
    [destruct e as [ino| |d|lk]; [| |destruct d|] | | | | | |]; cbn [resolved_rel]; intros H Hr;
    cbn beta iota in H; try discriminate H; try contradiction.
  all: destruct Hr as [-> ->]; split; [reflexivity|]; eexists; split; [reflexivity|];
    unfold ELOOP, ENOENT, ENOTDIR; lia.
Qed.

Lemma orel0x_enomem : forall p mo, orel0x p mo (efferr_r ENOMEM) mo.
Proof.
  intros p mo. unfold orel0x. destruct (path_max <=? length p)%nat.
  - split; [right; reflexivity| reflexivity].
  - destruct p as [|b q].
    + split; [right; reflexivity| reflexivity].
    + left. exists ENOMEM. split; [apply enomem_oerrs| split; reflexivity].
Qed.

Lemma open_at_cstr : forall ms path, open_at path ms ->
  bv_unsigned (areg ms 11) + Z.of_nat (length path) < TASK_SIZE ->
  (path = [] /\ read_cstr (in_mem (sys_input segs ms (Z_to_bv 64 56))) (areg ms 11) = CstrOk [])
  \/ ((path_max <= length path)%nat /\ read_cstr (in_mem (sys_input segs ms (Z_to_bv 64 56))) (areg ms 11) = CstrTooLong)
  \/ (path <> [] /\ (length path < path_max)%nat
      /\ read_cstr (in_mem (sys_input segs ms (Z_to_bv 64 56))) (areg ms 11) = CstrOk path).
Proof.
  intros ms path (Hsvc & Ha0 & Hfl & Hnz & Hsl & Hdd & Hrom & Hp) Hts.
  pose proof (bytes_at_in _ _ _ _ Hrom Hp) as Hin.
  change (in_mem (sys_input segs ms (Z_to_bv 64 56))) with (ms_read_byte ms).
  rewrite <- (wa_unsigned_id (areg ms 11)). unfold read_cstr.
  destruct (Nat.leb_spec0 path_max (length path)) as [Hlong|Hshort].
  - right; left. split; [exact Hlong|].
    apply (read_cstr_aux_toolong_bytes_in path_max path); [exact Hlong| exact Hnz | intros _; lia |].
    apply bytes_in_app in Hin as [Hin _]. exact Hin.
  - assert (Hc : read_cstr_aux (ms_read_byte ms) (wa (bv_unsigned (areg ms 11))) path_max = CstrOk path).
    { apply (read_cstr_aux_bytes_in path path_max); [lia|exact Hnz|exact Hts|exact Hin]. }
    rewrite Hc. destruct path as [|b q].
    + left. split; reflexivity.
    + right; right. split; [discriminate|]. split; [lia| reflexivity].
Qed.

(*            (   ): the path scan reaches its NUL, for [RomBlind.blind_56] (any fuel past the name) *)
Lemma open_at_scan : forall ms path, open_at path ms ->
  bv_unsigned (areg ms 11) + Z.of_nat (length path) < TASK_SIZE ->
  read_cstr_aux (ms_read_byte ms) (areg ms 11) (S (length path)) = CstrOk path.
Proof.
  intros ms path (Hsvc & Ha0 & Hfl & Hnz & Hsl & Hdd & Hrom & Hp) Hts.
  pose proof (bytes_at_in _ _ _ _ Hrom Hp) as Hin.
  rewrite <- (wa_unsigned_id (areg ms 11)).
  apply (read_cstr_aux_bytes_in path (S (length path))); [lia|exact Hnz|exact Hts|exact Hin].
Qed.

(** THE READ-ONLY OPEN at an [open_at] state, on any name, with a free descriptor. *)
Lemma open_char : forall ms mo path,
  open_at path ms ->
  bv_unsigned (areg ms 11) + Z.of_nat (length path) < TASK_SIZE -> lowest_fd_none (m_fds mo) = false ->
  (path <> [] -> (length path < path_max)%nat -> res_modeled (RelSpecF.ores_of 0 mo path)) ->
  let i := sys_input segs ms (Z_to_bv 64 56) in
  ~ syscall_spec i mo Unmodeled /\
  (forall eff mo' evs, syscall_spec i mo (Ok eff mo' evs) -> evs = [] /\ orel0x path mo (with_copyins [] eff) mo') /\
  (forall rsp mo', orel0x path mo rsp mo' -> exists eff, with_copyins [] eff = rsp /\ syscall_spec i mo (Ok eff mo' [])).
Proof.
  intros ms mo path Hat Hts Hfree Hmd. cbv zeta.
  pose proof Hat as (Hsvc & Ha0 & Hfl & Hnz & Hsl & Hdd & Hrom & Hp).
  assert (Hsp : forall o, syscall_spec (sys_input segs ms (Z_to_bv 64 56)) mo o <->
                  openat_spec AT_FDCWD32 (areg ms 11) (areg ms 12) (sys_input segs ms (Z_to_bv 64 56)) mo o).
  { intros o. rewrite syscall_spec_56 by reflexivity. rewrite in_a0_si, in_a1_si, in_a2_si, Ha0.
    rewrite AT_FDCWD32_eq. reflexivity. }
  destruct (open_at_cstr ms path Hat Hts) as [(-> & Hc) | [(Hl & Hc) | (Hne & Hl & Hc)]].
  - assert (Hsh : (read_cstr (in_mem (sys_input segs ms (Z_to_bv 64 56))) (areg ms 11) = CstrTooLong /\ ENOENT = ENAMETOOLONG)
                  \/ (read_cstr (in_mem (sys_input segs ms (Z_to_bv 64 56))) (areg ms 11) = CstrOk [] /\ ENOENT = ENOENT))
      by (right; split; [exact Hc| reflexivity]).
    split; [|split].
    + intros H. apply Hsp in H. exact (openat_short_modeled _ _ _ _ _ _ Hfl Hsh H).
    + intros eff mo' evs H. apply Hsp in H. exact (openat_short_sound _ _ _ _ _ _ Hfl Hsh eff mo' evs H).
    + intros rsp mo' Hr. destruct (openat_short_complete AT_FDCWD32 _ _ _ _ _ Hfl Hsh rsp mo' Hr) as (eff & E & H).
      exists eff. split; [exact E| apply Hsp; exact H].
  - assert (Hsh : (read_cstr (in_mem (sys_input segs ms (Z_to_bv 64 56))) (areg ms 11) = CstrTooLong
                   /\ ENAMETOOLONG = ENAMETOOLONG)
                  \/ (read_cstr (in_mem (sys_input segs ms (Z_to_bv 64 56))) (areg ms 11) = CstrOk []
                      /\ ENAMETOOLONG = ENOENT))
      by (left; split; [exact Hc| reflexivity]).
    assert (Eo : forall rsp mo', orel0x path mo rsp mo' <-> oshort ENAMETOOLONG mo rsp mo').
    { intros rsp mo'. unfold orel0x.
      replace (path_max <=? length path)%nat with true by (symmetry; apply Nat.leb_le; exact Hl). reflexivity. }
    split; [|split].
    + intros H. apply Hsp in H. exact (openat_short_modeled _ _ _ _ _ _ Hfl Hsh H).
    + intros eff mo' evs H. apply Hsp in H. rewrite Eo. exact (openat_short_sound _ _ _ _ _ _ Hfl Hsh eff mo' evs H).
    + intros rsp mo' Hr. apply Eo in Hr. destruct (openat_short_complete AT_FDCWD32 _ _ _ _ _ Hfl Hsh rsp mo' Hr) as (eff & E & H).
      exists eff. split; [exact E| apply Hsp; exact H].
  - pose proof (proc_self_fd_noslash path Hsl) as Hpfd. specialize (Hmd Hne Hl).
    split; [|split].
    + intros H. apply Hsp in H.
      exact (openat_o_modeled _ _ _ _ _ path 0 eq_refl Hfl eq_refl Hc Hne Hpfd Hfree Hmd H).
    + intros eff mo' evs H. apply Hsp in H. rewrite (orel0x_plain path mo _ _ Hne Hl).
      exact (openat_o_sound _ _ _ _ _ path 0 eq_refl Hfl eq_refl Hc Hne Hpfd Hfree eff mo' evs H).
    + intros rsp mo' Hr. apply (orel0x_plain path mo _ _ Hne Hl) in Hr.
      destruct (openat_o_complete _ _ _ _ _ path 0 eq_refl Hfl eq_refl Hc Hne Hpfd Hfree rsp mo' Hmd Hr) as (eff & E & H).
      exists eff. split; [exact E| apply Hsp; exact H].
Qed.

(** The copy-in ledger of every answer: the name read ([open_reads]), or one of getname_flags' allocation reads. *)
Lemma open_spec_copyins : forall ms mo path eff mo' evs,
  open_at path ms -> bv_unsigned (areg ms 11) + Z.of_nat (length path) < TASK_SIZE ->
  lowest_fd_none (m_fds mo) = false ->
  syscall_spec (sys_input segs ms (Z_to_bv 64 56)) mo (Ok eff mo' evs) ->
  eff_copyins eff = open_reads (sys_input segs ms (Z_to_bv 64 56)) (areg ms 11)
  \/ In (eff_copyins eff) (Namei.getname_alloc_reads [] (in_mem (sys_input segs ms (Z_to_bv 64 56))) (areg ms 11)).
Proof.
  intros ms mo path eff mo' evs Hat Hts Hfree H.
  pose proof Hat as (Hsvc & Ha0 & Hfl & Hnz & Hsl & Hdd & Hrom & Hp).
  rewrite syscall_spec_56 in H by reflexivity.
  rewrite in_a0_si, in_a1_si, in_a2_si, Ha0, AT_FDCWD32_eq in H.
  unfold openat_spec in H. apply bind_input_iff in H. cbv beta in H. unfold Namei.getname_refusals in H.
  destruct H as [H | (_ & reads & e & Hr & _ & Ho & _)].
  - apply record_copyins_iff in H. destruct H as (ce & Hc & ->). left.
    cbn [eff_copyins with_copyins].
    assert (Hce : eff_copyins ce = []).
    { destruct (open_at_cstr ms path Hat Hts) as [(-> & Hs) | [(Hl & Hs) | (Hne & Hl & Hs)]].
      - apply (proj1 (osh_core_iff AT_FDCWD32 _ _ _ _ ENOENT Hfl (or_intror (conj Hs eq_refl)) _)) in Hc.
        injection Hc as -> _ _. reflexivity.
      - apply (proj1 (osh_core_iff AT_FDCWD32 _ _ _ _ ENAMETOOLONG Hfl (or_introl (conj Hs eq_refl)) _)) in Hc.
        injection Hc as -> _ _. reflexivity.
      - pose proof (proc_self_fd_noslash path Hsl) as Hpfd.
        apply (proj1 (o_core_iff AT_FDCWD32 _ _ _ _ path 0 Hfl eq_refl Hs Hne Hpfd Hfree _)) in Hc.
        destruct Hc as [Hb | (_ & es & e & _ & _ & Ho & _)].
        + apply (proj1 (obody_iff _ _ _ _ _ path 0 eq_refl Hfl eq_refl Hs Hne Hpfd _)) in Hb.
          exact (read_arm_noci _ _ _ _ _ _ Hb).
        + injection Ho as -> _ _. reflexivity. }
    rewrite Hce, app_nil_r. reflexivity.
  - injection Ho as -> _ _. right. exact Hr.
Qed.

(** getname_flags re-copies only a name of EMBEDDED_NAME_MAX bytes or more. *)
Lemma recopies_long : forall ms path, open_at path ms ->
  bv_unsigned (areg ms 11) + Z.of_nat (length path) < TASK_SIZE ->
  Namei.getname_recopies (in_mem (sys_input segs ms (Z_to_bv 64 56))) (areg ms 11) = true ->
  (Namei.embedded_name_max <= length path)%nat.
Proof.
  intros ms path (Hsvc & Ha0 & Hfl & Hnz & Hsl & Hdd & Hrom & Hp) Hts Er.
  destruct (Nat.le_gt_cases Namei.embedded_name_max (length path)) as [Hle|Hgt]; [exact Hle|]. exfalso.
  pose proof (bytes_at_in _ _ _ _ Hrom Hp) as Hb.
  assert (Ec : read_cstr_aux (in_mem (sys_input segs ms (Z_to_bv 64 56))) (areg ms 11) Namei.embedded_name_max = CstrOk path).
  { rewrite <- (wa_unsigned_id (areg ms 11)).
    apply (read_cstr_aux_bytes_in path Namei.embedded_name_max); [exact Hgt| exact Hnz| exact Hts| exact Hb]. }
  (* the rewrite stays in the goal: [rewrite Ec in Er] cost the kernel 25 s at Qed *)
  revert Er. unfold Namei.getname_recopies. rewrite Ec. intros Er. exact (Bool.diff_false_true Er).
Qed.

Lemma getname_reads_avoid : forall (H : word -> bool) ms path reads,
  open_at path ms -> bv_unsigned (areg ms 11) + Z.of_nat (length path) < TASK_SIZE ->
  (forall i, (i < length (path ++ [Z_to_bv 8 0]))%nat -> H (wa (bv_unsigned (areg ms 11) + Z.of_nat i)) = false) ->
  In reads (Namei.getname_alloc_reads [] (in_mem (sys_input segs ms (Z_to_bv 64 56))) (areg ms 11)) ->
  ranges_avoid H reads.
Proof.
  intros H ms path reads Hat Hts Hvis Hin.
  unfold Namei.getname_alloc_reads in Hin. destruct (Namei.getname_recopies _ _) eqn:Er.
  - destruct Hin as [<- | [<- | []]]; [apply ranges_avoid_nil'|].
    pose proof (recopies_long ms path Hat Hts Er) as Hlong.
    pose proof Hat as (_ & _ & _ & _ & _ & _ & _ & Hp).
    pose proof Hp as (Hb0 & Hb1 & _). rewrite length_app in Hb1. cbn [length] in Hb1.
    apply ranges_avoid_cons; [|apply ranges_avoid_nil'].
    rewrite <- (wa_unsigned_id (areg ms 11)).
    apply (range_avoids_of_visible H _ _); [lia| lia|]. intros k Hk. apply Hvis. rewrite length_app. cbn [length]. lia.
  - destruct Hin as [<- | []]. apply ranges_avoid_nil'.
Qed.

Lemma open_eff_avoids : forall (H : word -> bool) ms mo path eff mo' evs,
  open_at path ms -> bv_unsigned (areg ms 11) + Z.of_nat (length path) < TASK_SIZE ->
  lowest_fd_none (m_fds mo) = false ->
  (forall i, (i < length (path ++ [Z_to_bv 8 0]))%nat -> H (wa (bv_unsigned (areg ms 11) + Z.of_nat i)) = false) ->
  syscall_spec (sys_input segs ms (Z_to_bv 64 56)) mo (Ok eff mo' evs) -> eff_writes eff = [] ->
  ranges_avoid H (syscall_effect_accesses eff).
Proof.
  intros H ms mo path eff mo' evs Hat Hts Hfree Hvis Hs Hw.
  unfold syscall_effect_accesses. rewrite Hw. cbn [write_accesses]. rewrite app_nil_r.
  destruct (open_spec_copyins ms mo path eff mo' evs Hat Hts Hfree Hs) as [E | Hin].
  - rewrite E. exact (open_reads_avoid H ms path Hat Hvis).
  - exact (getname_reads_avoid H ms path _ Hat Hts Hvis Hin).
Qed.

End OpenKit.

Section Rules.
Variable segs : list Segment.
Variable segtop : Z.
Hypothesis Hwx : wx_segs_nowrap segs.
Hypothesis Hsegs : segs_below_b segs segtop = true.
Local Notation open_at := (open_at segs).

(*            (   ): the certificate of a node whose call reads no user memory (close, read) *)
Local Ltac cert_nr := intros ?r ?Hr; apply blind_lit; lia.

(*            (   ): the certificate of an openat node, from the path scan of [open_at] *)
Lemma open_cert : forall ms mo path, open_at path ms ->
  bv_unsigned (areg ms 11) + Z.of_nat (length path) < TASK_SIZE -> rz_cert segs (mkCfg ms mo).
Proof.
  intros ms mo path Hat Hts x8 Hx _ r Hr. cbn [cfg_ms cfg_model] in Hx, Hr |- *.
  pose proof Hat as (Hsvc & _). rewrite Hsvc in Hx. injection Hx as <-.
  assert (E : bv_unsigned (Z_to_bv 64 56) = 56) by (rewrite unsigned_lit by lia; reflexivity).
  exact (RomBlind.blind_56 segs ms mo _ r (S (length path)) path E Hr (open_at_scan segs ms path Hat Hts)).
Qed.

Lemma AST_off : forall A Pm PM c, AST segtop A Pm PM c -> H_off_segments segs (HID A (cfg_model c)).
Proof using segs segtop Hsegs. intros A Pm PM c (Hmc & _). exact (HID_off segs segtop Hsegs A _ Hmc). Qed.

Lemma ast_exit : forall A Pm PM c code fs,
  AST segtop A Pm PM c ->
  (forall ms, Pm ms -> (ms_svc_pending ms = Some (Z_to_bv 64 93) \/ ms_svc_pending ms = Some (Z_to_bv 64 94))
                       /\ areg ms 10 = code) ->
  (forall mo, PM mo -> m_fs mo = fs) ->
  realizes segs c (t_exit (bv_and code (Z_to_bv 64 255)) fs).
Proof using Hwx Hsegs.
  intros A Pm PM [ms mo] code fs (Hmc & HPm & HPM & _) Hm HM. cbn [cfg_ms cfg_model] in *.
  destruct (Hm _ HPm) as [Hsvc Ha0]. rewrite restrict_svc in Hsvc. rewrite restrict_areg in Ha0.
  pose proof Hmc as (_ & _ & Hh & _). rewrite <- (HM mo HPM), <- Ha0.
  destruct Hsvc as [Hsvc|Hsvc]; apply (rz_exit segs ms mo _ Hh Hsvc); unfold is_exit_no; rewrite unsigned_lit by lia; auto.
Qed.

Lemma ast_node1 : forall A Pm PM K KM,
  mat_stable KM ->
  (forall ms mo, AST segtop A Pm PM (mkCfg ms mo) ->
     exists x8 eff mdl, ms_svc_pending ms = Some x8
       /\ (forall r, RomBlind.mext (ms_rom ms) r -> RomBlind.blind segs ms mo x8 r)
       /\ (forall r, syscall_spec (sys_input segs ms x8) mo r <-> r = Ok eff mdl [])
       /\ vm_same mo mdl /\ io_eff eff /\ ranges_avoid (HID A mo) (syscall_effect_accesses eff)
       /\ K (nretA (restrict (HID A mo) ms) eff) /\ KM mdl) ->
  cps segs (AST segtop A Pm PM) (AST segtop A K KM).
Proof using Hwx Hsegs.
  intros A Pm PM K KM HKM Hnode T [ms mo] Hc Hk.
  destruct (Hnode ms mo Hc) as (x8 & eff & mdl & Hsvc & Hbl & Hchar & Hvm & Hio & Hav & HK & HKMm).
  destruct (ast_node_core segs segtop A Pm PM unit (fun _ => []) (fun _ => K) (fun _ => KM) ms mo x8
             (fun _ => eff) (fun _ => mdl) Hc Hsvc) as (nx & Hnd & Hnx).
  - intros []. apply Hchar. reflexivity.
  - intros r Hr. exists tt. apply Hchar. exact Hr.
  - intros []. exact Hvm.
  - intros []. exact Hio.
  - intros []. exact Hav.
  - intros []. exact HK.
  - intros []. exact HKMm.
  - intros []. exact HKM.
  - intros []. exact (unique_not_spurious _ _ _ _ _ _ Hchar).
  - apply (rz_silent1 segs _ (nx tt) T).
    + destruct Hnd as [H1 H2]. split; [intros []; exact (H1 tt)|].
      intros e st Hs. destruct (H2 e st Hs) as ([] & -> & ->). exists tt. split; reflexivity.
    + intros x8' Hx' _ r Hr. cbn [cfg_ms cfg_model] in Hx', Hr |- *. rewrite Hsvc in Hx'. injection Hx' as <-.
      exact (Hbl r Hr).
    + exact (Hk _ (Hnx tt)).
Qed.

Lemma ast_close : forall A Pm PM K KM fd,
  3 <= fd < 2^32 -> mat_stable KM ->
  (forall ms, Pm ms -> ms_svc_pending ms = Some (Z_to_bv 64 57) /\ areg ms 10 = Z_to_bv 64 fd
                       /\ K (nretA ms (eff0 (Z_to_bv 64 0)))) ->
  (forall mo, PM mo -> fd_lookup (m_fds mo) (Z_to_bv 64 fd) <> None
                       /\ KM (with_fds (fd_remove (m_fds mo) (Z_to_bv 64 fd)) mo)) ->
  cps segs (AST segtop A Pm PM) (AST segtop A K KM).
Proof using Hwx Hsegs.
  intros A Pm PM K KM fd Hfd HKM Hm HM. apply ast_node1; [exact HKM|].
  intros ms mo (Hmc & HPm & HPM & _). cbn [cfg_ms cfg_model] in *.
  destruct (Hm _ HPm) as (Hsvc & Ha0 & HK). destruct (HM _ HPM) as (Hlk & HKMm).
  rewrite restrict_svc in Hsvc. rewrite restrict_areg in Ha0.
  destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)) as [e|] eqn:Hl; [|congruence].
  exists (Z_to_bv 64 57), (eff0 (Z_to_bv 64 0)), (with_fds (fd_remove (m_fds mo) (Z_to_bv 64 fd)) mo).
  split; [exact Hsvc|]. split; [cert_nr|]. split.
  { intros r. rewrite syscall_spec_57 by reflexivity. rewrite in_a0_si, Ha0.
    rewrite fd32_id by (rewrite unsigned_lit; lia). apply (close_outcome _ _ _ _ _ Hl). }
  split; [apply vm_same_with_fds|]. split; [apply io_eff_mkEffect|]. split; [apply ranges_avoid_nil'|].
  split; assumption.
Qed.

Lemma ast_ioctl : forall A Pm PM K KM fd,
  0 <= fd <= 2 -> mat_stable KM ->
  (forall ms, Pm ms -> ms_svc_pending ms = Some (Z_to_bv 64 29) /\ areg ms 10 = Z_to_bv 64 fd
                       /\ areg ms 11 = Z_to_bv 64 21523 /\ K (nretA ms (efferr ENOTTY))) ->
  (forall mo, PM mo -> (exists c, fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some (FdChannel c)) /\ KM mo) ->
  cps segs (AST segtop A Pm PM) (AST segtop A K KM).
Proof using Hwx Hsegs.

  intros A Pm PM K KM fd Hfd HKM Hm HM. apply ast_node1; [exact HKM|].
  intros ms mo (Hmc & HPm & HPM & _). cbn [cfg_ms cfg_model] in *.
  destruct (Hm _ HPm) as (Hsvc & Ha0 & Ha1 & HK). destruct (HM _ HPM) as ([ch Hl] & HKMm).
  rewrite restrict_svc in Hsvc. rewrite restrict_areg in Ha0, Ha1.
  exists (Z_to_bv 64 29), (efferr ENOTTY), mo.
  split; [exact Hsvc|].
  split; [intros r _; apply (RomBlind.blind_29 segs ms mo _ r ch);
           [rewrite unsigned_lit by lia; reflexivity| rewrite Ha0, fd32_id by (rewrite unsigned_lit; lia); exact Hl]|].
  split.
  { intros r. rewrite syscall_spec_29 by reflexivity. rewrite in_a0_si, in_a1_si, Ha0, Ha1.
    rewrite fd32_id by (rewrite unsigned_lit; lia).
    apply (ioctl_tty_outcome _ _ _ _ _ _ Hl); [discriminate|]. vm_compute. reflexivity. }
  split; [apply vm_same_refl|]. split; [apply io_eff_mkEffect|]. split; [apply ranges_avoid_nil'|].
  split; assumption.
Qed.

(** R1 (       's vendored lps): a read at a position where [off + count] passes 2^63 - 1 is -EINVAL
    ([ast_read_einval]); this rule takes the other side as a premise. *)
Lemma ast_read_file : forall A Pm PM K KM fd buf count p off data,
  3 <= fd < 2^32 -> 0 < count <= 0x7ffff000 -> buf + count <= 0x800000000000 -> mat_stable KM ->
  rw_pos_einvalb off count = false ->
  let bs := file_read data off (Z_to_bv 64 count) in
  (forall ms, Pm ms -> ms_svc_pending ms = Some (Z_to_bv 64 63) /\ areg ms 10 = Z_to_bv 64 fd
                       /\ areg ms 11 = Z_to_bv 64 buf /\ areg ms 12 = Z_to_bv 64 count /\ wr_at segs (ms_mem ms) buf count
                       /\ K (nretA ms (mkEffect (len_word bs) (delivered_writes (Z_to_bv 64 buf) bs) []))) ->
  (forall mo, PM mo -> fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some (FdFile p off) /\ Fs.fs_ino_data (m_fs mo) p = data
                       /\ KM (with_fds (fd_insert (m_fds mo) (Z_to_bv 64 fd) (FdFile p (off + len_word bs)%bv)) mo)) ->
  cps segs (AST segtop A Pm PM) (AST segtop A K KM).
Proof using Hwx Hsegs.
  intros A Pm PM K KM fd buf count p off data Hfd Hcnt Hbuf HKM Hpos bs Hm HM. apply ast_node1; [exact HKM|].
  intros ms mo Hc. pose proof (AST_off A Pm PM _ Hc) as HH. destruct Hc as (Hmc & HPm & HPM & _). cbn [cfg_ms cfg_model] in *.
  destruct (Hm _ HPm) as (Hsvc & Ha0 & Ha1 & Ha2 & W & HK). destruct (HM _ HPM) as (Hlk & Hfs & HKMm).
  rewrite restrict_svc in Hsvc. rewrite restrict_areg in Ha0, Ha1, Ha2. rewrite restrict_mem in W.
  destruct (wr_at_restrict segs _ HH _ _ _ W) as [Wf Hvis].
  pose proof Wf as (Hb0 & _ & _).
  assert (Hlen : Z.of_nat (length bs) <= count).
  { subst bs. rewrite file_read_unguarded, length_firstn. unfold word_to_nat. rewrite unsigned_lit by lia. lia. }
  destruct (wr_at_read_bytes_map segs ms buf count (len_word bs) Wf) as [w Hw].
  { unfold len_word. rewrite unsigned_lit; lia. }
  exists (Z_to_bv 64 63), (mkEffect (len_word bs) (delivered_writes (Z_to_bv 64 buf) bs) []),
    (with_fds (fd_insert (m_fds mo) (Z_to_bv 64 fd) (FdFile p (off + len_word bs)%bv)) mo).
  split; [exact Hsvc|]. split; [cert_nr|]. split.
  { intros r. rewrite syscall_spec_63 by reflexivity. rewrite in_a0_si, in_a1_si, in_a2_si, Ha0, Ha1, Ha2.
    rewrite fd32_id by (rewrite unsigned_lit; lia).
    assert (Hacc : access_okb (Z_to_bv 64 buf) (bv_unsigned (Z_to_bv 64 count)) = true) by (apply access_okb_wr; unfold TASK_SIZE; lia).
    assert (Hcl : Z_to_bv 64 (rw_count_clamp (Z_to_bv 64 count)) = Z_to_bv 64 count).
    { rewrite rw_count_clamp_small by (unfold MAX_RW_COUNT; rewrite unsigned_lit; lia). apply Z_to_bv_bv_unsigned. }
    assert (Hpos' : rw_pos_einvalb off (bv_unsigned (Z_to_bv 64 count)) = false) by (rewrite unsigned_lit by lia; exact Hpos).
    pose proof (read_file_outcome (Z_to_bv 64 fd) (Z_to_bv 64 buf) (Z_to_bv 64 count) (sys_input segs ms (Z_to_bv 64 63)) mo r
                  p off data w Hlk Hacc Hpos' Hfs) as R.
    rewrite Hcl in R. apply R. rewrite in_wmem_si. exact Hw. }
  split; [apply vm_same_with_fds|]. split; [apply io_eff_mkEffect|]. split; [|split; assumption].

  unfold syscall_effect_accesses. cbn [eff_copyins eff_writes app].
  destruct bs as [|b bs'] eqn:Ebs; cbn [delivered_writes write_accesses]; [apply ranges_avoid_nil'|].
  apply ranges_avoid_cons; [|apply ranges_avoid_nil'].
  apply (range_avoids_of_visible _ buf (length (b :: bs'))); [lia| lia|].
  intros i Hi. apply Hvis. lia.
Qed.

(** R1 (       's vendored lps): [rw_verify_area]'s position test, -EINVAL, nothing moves. *)
Lemma ast_read_einval : forall A Pm PM K KM fd buf count p off,
  3 <= fd < 2^32 -> 0 < count <= 0x7ffff000 -> 0 <= buf -> buf + count <= 0x800000000000 -> mat_stable KM ->
  rw_pos_einvalb off count = true ->
  (forall ms, Pm ms -> ms_svc_pending ms = Some (Z_to_bv 64 63) /\ areg ms 10 = Z_to_bv 64 fd
                       /\ areg ms 11 = Z_to_bv 64 buf /\ areg ms 12 = Z_to_bv 64 count
                       /\ K (nretA ms (efferr EINVAL))) ->
  (forall mo, PM mo -> fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some (FdFile p off) /\ KM mo) ->
  cps segs (AST segtop A Pm PM) (AST segtop A K KM).
Proof using Hwx Hsegs.
  intros A Pm PM K KM fd buf count p off Hfd Hcnt Hb0 Hbuf HKM Hpos Hm HM. apply ast_node1; [exact HKM|].
  intros ms mo (Hmc & HPm & HPM & _). cbn [cfg_ms cfg_model] in *.
  destruct (Hm _ HPm) as (Hsvc & Ha0 & Ha1 & Ha2 & HK). destruct (HM _ HPM) as (Hlk & HKMm).
  rewrite restrict_svc in Hsvc. rewrite restrict_areg in Ha0, Ha1, Ha2.
  exists (Z_to_bv 64 63), (efferr EINVAL), mo.
  split; [exact Hsvc|]. split; [cert_nr|]. split.
  { intros r. rewrite syscall_spec_63 by reflexivity. rewrite in_a0_si, in_a1_si, in_a2_si, Ha0, Ha1, Ha2.
    rewrite fd32_id by (rewrite unsigned_lit; lia).
    assert (Hacc : access_okb (Z_to_bv 64 buf) (bv_unsigned (Z_to_bv 64 count)) = true) by (apply access_okb_wr; unfold TASK_SIZE; lia).
    apply (read_file_einval_outcome _ _ _ _ _ _ p off Hlk Hacc). rewrite unsigned_lit by lia. exact Hpos. }
  split; [apply vm_same_refl|]. split; [apply io_eff_mkEffect|]. split; [apply ranges_avoid_nil'|].
  split; assumption.
Qed.

Lemma ast_read_dir : forall A Pm PM K KM fd buf count,
  3 <= fd < 2^32 -> 0 < count <= 0x7ffff000 -> 0 <= buf -> buf + count <= 0x800000000000 -> mat_stable KM ->
  (forall ms, Pm ms -> ms_svc_pending ms = Some (Z_to_bv 64 63) /\ areg ms 10 = Z_to_bv 64 fd
                       /\ areg ms 11 = Z_to_bv 64 buf /\ areg ms 12 = Z_to_bv 64 count
                       /\ K (nretA ms (efferr EISDIR))) ->
  (forall mo, PM mo -> (exists q, fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some (FdDir q)) /\ KM mo) ->
  cps segs (AST segtop A Pm PM) (AST segtop A K KM).
Proof using Hwx Hsegs.
  intros A Pm PM K KM fd buf count Hfd Hcnt Hb0 Hbuf HKM Hm HM. apply ast_node1; [exact HKM|].
  intros ms mo (Hmc & HPm & HPM & _). cbn [cfg_ms cfg_model] in *.
  destruct (Hm _ HPm) as (Hsvc & Ha0 & Ha1 & Ha2 & HK). destruct (HM _ HPM) as (Hlk & HKMm).
  rewrite restrict_svc in Hsvc. rewrite restrict_areg in Ha0, Ha1, Ha2.
  exists (Z_to_bv 64 63), (efferr EISDIR), mo.
  split; [exact Hsvc|]. split; [cert_nr|]. split.
  { intros r. rewrite syscall_spec_63 by reflexivity. rewrite in_a0_si, in_a1_si, in_a2_si, Ha0, Ha1, Ha2.
    rewrite fd32_id by (rewrite unsigned_lit; lia).
    assert (Hacc : access_okb (Z_to_bv 64 buf) (bv_unsigned (Z_to_bv 64 count)) = true) by (apply access_okb_wr; unfold TASK_SIZE; lia).
    destruct Hlk as [q Hlk]. apply (read_dir_outcome _ _ _ _ _ _ _ Hlk Hacc). }
  split; [apply vm_same_refl|]. split; [apply io_eff_mkEffect|]. split; [apply ranges_avoid_nil'|].
  split; assumption.
Qed.

Lemma nretA_copyins : forall ms R eff, nretA ms (with_copyins R eff) = nretA ms eff.
Proof. reflexivity. Qed.

Lemma open_at_transfer : forall (H : word -> bool) ms path, H_off_segments segs H ->
  open_at path (restrict H ms) ->
  open_at path ms /\ (forall i, (i < length (path ++ [Z_to_bv 8 0]))%nat -> H (wa (bv_unsigned (areg ms 11) + Z.of_nat i)) = false).
Proof.
  intros H ms path HH (Hsvc & Ha0 & Hfl & Hnz & Hsl & Hdd & Hrom & Hp).
  rewrite restrict_mem, restrict_areg in Hp. destruct (bytes_at_restrict segs H HH _ _ _ Hp) as [Hp' Hvis].
  split; [|exact Hvis]. exact (conj Hsvc (conj Ha0 (conj Hfl (conj Hnz (conj Hsl (conj Hdd (conj Hrom Hp'))))))).
Qed.

(*        port727: HID hides every address from TASK_SIZE up, so a path whose bytes are all visible lies below
   TASK_SIZE: the premise the ported read_cstr_aux lemmas ask (through open_char). *)
Lemma open_at_below : forall A mo ms path, open_at path ms ->
  (forall i, (i < length (path ++ [Z_to_bv 8 0]))%nat -> HID A mo (wa (bv_unsigned (areg ms 11) + Z.of_nat i)) = false) ->
  bv_unsigned (areg ms 11) + Z.of_nat (length path) < TASK_SIZE.
Proof.
  intros A mo ms path (_ & _ & _ & _ & _ & _ & _ & Hp) Hvis.
  pose proof Hp as (Hb0 & Hb1 & _). rewrite length_app in Hb1. cbn [length] in Hb1.
  assert (Hlt : (length path < length (path ++ [Z_to_bv 8 0]))%nat) by (rewrite length_app; cbn [length]; lia).
  specialize (Hvis (length path) Hlt). unfold HID in Hvis.
  apply orb_false_elim in Hvis as [_ Hvis]. apply Z.leb_gt in Hvis.
  unfold wa in Hvis. rewrite Z_to_bv_unsigned in Hvis. unfold bv_wrap in Hvis.
  change (bv_modulus 64) with (2^64) in Hvis.
  rewrite (Z.mod_small (bv_unsigned (areg ms 11) + Z.of_nat (length path)) (2^64)) in Hvis by lia.
  unfold TASK_SIZE. lia.
Qed.

(*         (               item (a), lps         ): [ast_open_fail] and [ast_open_br] over the          [open_char]
   (        's NodesA edition 2b, this tree's RzCPS: no run tail).  The name resolves from the model's cwd
   ([open_ent path cwd fs]); every refusal is an errno of the range (the walk's [oerrs], the resolved arm's
   [openat_errnos], getname's ENOMEM, the two short names'); each answer is a node of its own (the copy-in ledgers
   differ), so the node rule runs over the outcome set itself. *)
Lemma ast_open_fail : forall A Pm PM (Ke : Z -> machine_state -> Prop) KMe path cwd fs,
  mat_stable KMe -> open_ent path cwd fs = None -> open_modeled path cwd fs ->
  (forall ms, Pm ms -> open_at path ms /\ forall e, 1 <= e <= 4095 -> Ke e (nretA ms (efferr e))) ->
  (forall mo, PM mo -> m_fs mo = fs /\ m_cwd mo = cwd /\ fd_lookup (m_fds mo) (alloc_fd (m_fds mo)) = None /\ KMe mo) ->
  cps segs (AST segtop A Pm PM) (fun c => exists e, 1 <= e <= 4095 /\ AST segtop A (Ke e) KMe c).
Proof using Hwx Hsegs.
  intros A Pm PM Ke KMe path cwd fs HKM Hcl Hmd Hm HM T [ms mo] Hc Hk.
  pose proof (AST_off A Pm PM _ Hc) as HH. pose proof Hc as (Hmc & HPm & HPM & _). cbn [cfg_ms cfg_model] in *.
  destruct (Hm _ HPm) as (Hat & HK). destruct (HM _ HPM) as (Hfs & Hcwd & Hfr & HKMm).
  assert (Hfree : lowest_fd_none (m_fds mo) = false) by (unfold lowest_fd_none; rewrite Hfr; reflexivity).
  destruct (open_at_transfer _ ms path HH Hat) as [Hat' Hvis].
  pose proof (open_at_below A mo ms path Hat' Hvis) as Hts.
  pose proof Hat' as (Hsvc & Ha0 & Hfl & Hnz & Hsl & Hdd & Hrom & Hp).
  assert (Hmd' : path <> [] -> (length path < path_max)%nat -> res_modeled (RelSpecF.ores_of 0 mo path)).
  { intros H1 H2. unfold RelSpecF.ores_of. rewrite Hfs, Hcwd. exact (Hmd H1 H2). }
  assert (Hcl' : open_ent path (m_cwd mo) (m_fs mo) = None) by (rewrite Hcwd, Hfs; exact Hcl).
  pose proof (open_char segs ms mo path Hat' Hts Hfree Hmd') as Hch.
  cbv zeta in Hch. destruct Hch as (Hnu & Hsnd & Hcmp).
  set (inp := sys_input segs ms (Z_to_bv 64 56)) in *.
  assert (Href : forall eff mo' evs, syscall_spec inp mo (Ok eff mo' evs) ->
            evs = [] /\ mo' = mo /\ exists e, with_copyins [] eff = efferr_r e /\ 1 <= e <= 4095).
  { intros eff mo' evs Hs. destruct (Hsnd eff mo' evs Hs) as [-> Hr]. split; [reflexivity|].
    destruct (orel0x_cases path) as [(Hne & Hl) | Hsh].
    - apply (orel0x_plain path mo _ _ Hne Hl) in Hr.
      destruct Hr as [(e & He & E & ->) | Hr].
      + split; [reflexivity|]. exists e. split; [exact E| exact (oerrs_range _ _ _ _ He)].
      + change (resolved_rel mo (RelSpecF.ores_of 0 mo path) (with_copyins [] eff) mo') in Hr.
        destruct (open_ent_none path mo _ _ Hcl' Hne Hl Hr) as [-> (e & E & He)].
        split; [reflexivity|]. exists e. split; [exact E| exact He].
    - destruct (orel0x_short path mo _ _ Hsh Hr) as [-> (e & E & He)].
      split; [reflexivity|]. exists e. split; [exact E| exact (orel0x_short_range e He)]. }
  set (I := {y : Z * SyscallEffect | syscall_spec inp mo (Ok (snd y) mo []) /\ 1 <= fst y <= 4095
                                       /\ with_copyins [] (snd y) = efferr_r (fst y)}).
  destruct (Hcmp _ _ (orel0x_enomem path mo)) as (effE & EE & HsE).
  assert (HrE : 1 <= ENOMEM <= 4095) by (unfold ENOMEM; lia).
  pose (i0 := (exist _ (ENOMEM, effE) (conj HsE (conj HrE EE)) : I)).
  destruct (ast_node_core segs segtop A Pm PM I (fun _ => []) (fun y => Ke (fst (proj1_sig y))) (fun _ => KMe)
             ms mo (Z_to_bv 64 56) (fun y => snd (proj1_sig y)) (fun _ => mo) Hc) as (nx & Hnd & Hnx).
  - exact Hsvc.
  - intros [[e eff] (Hs & X2 & X3)]. exact Hs.
  - intros r Hr. destruct r as [eff mo' evs|]; [|exfalso; exact (Hnu Hr)].
    destruct (Href eff mo' evs Hr) as (-> & -> & e & E & He).
    exists (exist _ (e, eff) (conj Hr (conj He E))). reflexivity.
  - intros _. apply vm_same_refl.
  - intros [[e eff] (X1 & X2 & E)]. exact (proj1 (wc0_facts eff _ E)).
  - intros [[e eff] (Hs & X2 & E)].
    exact (open_eff_avoids segs (HID A mo) ms mo path eff _ [] Hat' Hts Hfree Hvis Hs (proj2 (wc0_facts eff _ E))).
  - intros [[e eff] (X1 & He & E)]. cbn [proj1_sig fst snd] in He, E |- *.
    rewrite <- (nretA_copyins _ [] eff), E. exact (HK e He).
  - intros _. exact HKMm.
  - intros _. exact HKM.
  - intros y. apply no_spurious_sysno. vm_compute. intuition congruence.
  - assert (Hall : forall y, realizes segs (nx y) T).
    { intros y. apply Hk. exists (fst (proj1_sig y)). split; [exact (proj1 (proj2 (proj2_sig y)))| exact (Hnx y)]. }
    pose proof (realizes_nonempty segs _ _ (Hall i0)) as N.
    eapply rz_conseq.
    + exact (rz_node segs _ I (fun _ => []) nx (fun _ => T) i0 Hnd (open_cert ms mo path Hat' Hts) Hall).
    + intros tr. split.
      * intros [y Hy]. exact (proj1 (t_emit_nil_eq T N tr) Hy).
      * intros Ht. exists i0. exact (proj2 (t_emit_nil_eq T N tr) Ht).
Qed.

(*         (as         ): the open of a name that resolves to an entry ([open_ent] = Some ent: a folder, a file,
   /dev/null or /dev/urandom): a refusal (any errno of the range; the model unchanged), or the lowest free descriptor
   bound to ent in [open_mdl] (a device's open also unpins it). *)
Lemma ast_open_br : forall A Pm PM (Ke : Z -> machine_state -> Prop) KMe (Ko : word -> machine_state -> Prop)
    (KMo : word -> Model -> Prop) path cwd fs ent,
  mat_stable KMe -> (forall fdw, mat_stable (KMo fdw)) -> open_ent path cwd fs = Some ent ->
  (forall ms, Pm ms -> open_at path ms /\ (forall e, 1 <= e <= 4095 -> Ke e (nretA ms (efferr e)))
                       /\ (forall fdw, Ko fdw (nretA ms (eff0 fdw)))) ->
  (forall mo, PM mo -> m_fs mo = fs /\ m_cwd mo = cwd /\ KMe mo /\ fd_lookup (m_fds mo) (alloc_fd (m_fds mo)) = None
                       /\ KMo (alloc_fd (m_fds mo)) (open_mdl ent mo)) ->
  cps2 segs (AST segtop A Pm PM) (fun c => exists e, 1 <= e <= 4095 /\ AST segtop A (Ke e) KMe c)
                                  (fun c => exists fdw, AST segtop A (Ko fdw) (KMo fdw) c).
Proof using Hwx Hsegs.
  intros A Pm PM Ke KMe Ko KMo path cwd fs ent HKMe HKMo Hent Hm HM T1 T2 [ms mo] Hc Hk1 Hk2.
  pose proof (AST_off A Pm PM _ Hc) as HH. pose proof Hc as (Hmc & HPm & HPM & _). cbn [cfg_ms cfg_model] in *.
  destruct (Hm _ HPm) as (Hat & HKe & HKo). destruct (HM _ HPM) as (Hfs & Hcwd & HKMem & Hfr & HKMom).
  assert (Hfree : lowest_fd_none (m_fds mo) = false) by (unfold lowest_fd_none; rewrite Hfr; reflexivity).
  destruct (open_at_transfer _ ms path HH Hat) as [Hat' Hvis].
  pose proof (open_at_below A mo ms path Hat' Hvis) as Hts.
  pose proof Hat' as (Hsvc & Ha0 & Hfl & Hnz & Hsl & Hdd & Hrom & Hp).
  assert (Hent' : open_ent path (m_cwd mo) (m_fs mo) = Some ent) by (rewrite Hcwd, Hfs; exact Hent).
  destruct (open_ent_some path mo ent Hent') as (Hne & Hl & Hdev).
  assert (Hmd' : path <> [] -> (length path < path_max)%nat -> res_modeled (RelSpecF.ores_of 0 mo path))
    by (intros _ _; exact (open_ent_dev_modeled _ _ Hdev)).
  pose proof (open_char segs ms mo path Hat' Hts Hfree Hmd') as Hch.
  cbv zeta in Hch. destruct Hch as (Hnu & Hsnd & Hcmp).
  set (inp := sys_input segs ms (Z_to_bv 64 56)) in *.
  set (fdw := alloc_fd (m_fds mo)) in *.
  assert (Hcls : forall eff mo' evs, syscall_spec inp mo (Ok eff mo' evs) ->
            evs = [] /\ ((mo' = mo /\ exists e, with_copyins [] eff = efferr_r e /\ 1 <= e <= 4095)
                         \/ (mo' = open_mdl ent mo /\ with_copyins [] eff = mkEffect fdw [] []))).
  { intros eff mo' evs Hs. destruct (Hsnd eff mo' evs Hs) as [-> Hr]. split; [reflexivity|].
    apply (orel0x_plain path mo _ _ Hne Hl) in Hr.
    destruct Hr as [(e & He & E & ->) | Hr].
    - left. split; [reflexivity|]. exists e. split; [exact E| exact (oerrs_range _ _ _ _ He)].
    - change (resolved_rel mo (RelSpecF.ores_of 0 mo path) (with_copyins [] eff) mo') in Hr.
      apply (open_ent_dev_rel mo _ ent _ _ Hdev) in Hr.
      destruct Hr as [(e & He & E & ->) | (_ & E & ->)].
      + left. split; [reflexivity|]. exists e. split; [exact E| exact (openat_errnos_range e He)].
      + right. split; [reflexivity| exact E]. }
  set (I := sum {y : Z * SyscallEffect | syscall_spec inp mo (Ok (snd y) mo []) /\ 1 <= fst y <= 4095
                                           /\ with_copyins [] (snd y) = efferr_r (fst y)}
                {eff : SyscallEffect | syscall_spec inp mo (Ok eff (open_mdl ent mo) [])
                                         /\ with_copyins [] eff = eff0 fdw}).
  set (effI := fun i : I => match i with inl y => snd (proj1_sig y) | inr x => proj1_sig x end).
  set (mdl := fun i : I => match i with inl _ => mo | inr _ => open_mdl ent mo end).
  set (K := fun i : I => match i with inl y => Ke (fst (proj1_sig y)) | inr _ => Ko fdw end).
  set (KM := fun i : I => match i with inl _ => KMe | inr _ => KMo fdw end).
  destruct (Hcmp _ _ (orel0x_enomem path mo)) as (effE & EE & HsE).
  assert (HrE : 1 <= ENOMEM <= 4095) by (unfold ENOMEM; lia).
  pose (iE := (inl (exist _ (ENOMEM, effE) (conj HsE (conj HrE EE))) : I)).
  assert (Hok : orel0x path mo (mkEffect fdw [] []) (open_mdl ent mo)).
  { apply (orel0x_plain path mo _ _ Hne Hl). right.
    change (resolved_rel mo (RelSpecF.ores_of 0 mo path) (mkEffect fdw [] []) (open_mdl ent mo)).
    apply (open_ent_dev_rel mo _ ent _ _ Hdev). right. split; [exact Hfr| split; reflexivity]. }
  destruct (Hcmp _ _ Hok) as (effO & EO & HsO).
  pose (iO := (inr (exist _ effO (conj HsO EO)) : I)).
  destruct (ast_node_core segs segtop A Pm PM I (fun _ => []) K KM ms mo (Z_to_bv 64 56) effI mdl Hc)
    as (nx & Hnd & Hnx).
  - exact Hsvc.
  - intros [[[e eff] (Hs & X2 & X3)] | [eff (Hs & X2)]]; exact Hs.
  - intros r Hr. destruct r as [eff mo' evs|]; [|exfalso; exact (Hnu Hr)].
    destruct (Hcls eff mo' evs Hr) as [-> [(-> & e & E & He) | (-> & E)]].
    + exists (inl (exist _ (e, eff) (conj Hr (conj He E)))). reflexivity.
    + exists (inr (exist _ eff (conj Hr E))). reflexivity.
  - intros [y|x]; [apply vm_same_refl| apply vm_same_open_mdl].
  - intros [[[e eff] (X1 & X2 & E)] | [eff (X1 & E)]]; exact (proj1 (wc0_facts eff _ E)).
  - intros [[[e eff] (Hs & X2 & E)] | [eff (Hs & E)]];
      exact (open_eff_avoids segs (HID A mo) ms mo path eff _ [] Hat' Hts Hfree Hvis Hs (proj2 (wc0_facts eff _ E))).
  - intros [[[e eff] (X1 & He & E)] | [eff (X1 & E)]]; cbn [K effI proj1_sig fst snd] in *.
    + rewrite <- (nretA_copyins _ [] eff), E. exact (HKe e He).
    + rewrite <- (nretA_copyins _ [] eff), E. exact (HKo fdw).
  - intros [y|x]; [exact HKMem| exact HKMom].
  - intros [y|x]; [exact HKMe| apply HKMo].
  - intros i. apply no_spurious_sysno. vm_compute. intuition congruence.
  - assert (Hall : forall i, realizes segs (nx i) (match i with inl _ => T1 | inr _ => T2 end)).
    { intros [y|x].
      - apply Hk1. exists (fst (proj1_sig y)). split; [exact (proj1 (proj2 (proj2_sig y)))| exact (Hnx (inl y))].
      - apply Hk2. exists fdw. exact (Hnx (inr x)). }
    pose proof (realizes_nonempty segs _ _ (Hall iE)) as N1.
    pose proof (realizes_nonempty segs _ _ (Hall iO)) as N2.
    eapply rz_conseq.
    + exact (rz_node segs _ I (fun _ => []) nx (fun i => match i with inl _ => T1 | inr _ => T2 end) iO Hnd
               (open_cert ms mo path Hat' Hts) Hall).
    + intros tr. unfold t_alt2. split.
      * intros [[y|x] Hi]; [left; exact (proj1 (t_emit_nil_eq T1 N1 tr) Hi)| right; exact (proj1 (t_emit_nil_eq T2 N2 tr) Hi)].
      * intros [Ht|Ht]; [exists iE; exact (proj2 (t_emit_nil_eq T1 N1 tr) Ht)
                        | exists iO; exact (proj2 (t_emit_nil_eq T2 N2 tr) Ht)].
Qed.

End Rules.
