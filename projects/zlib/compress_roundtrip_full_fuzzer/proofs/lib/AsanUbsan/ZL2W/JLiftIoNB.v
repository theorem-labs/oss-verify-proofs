(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*          (          , G8e item 2a): the B twin of JK3's                        by the A -> B name map (W5A.A ->
   W5B.A, W5D.ImplJA -> W5E.ImplJA, RtImageA.rta_psegs -> RtImageB.rtb_psegs, JLiftIo -> JLiftIoB); proofs unchanged.
   User: ZL2W/DiagIoJFB (the discharge of DiagIoIfaceJFB.open_implJF). NEW. *)
(** * ZL2W.JLiftIoNB, the B twin (        ,                       ) of ZL2W.JLiftIoN (          ,           ;                     , item 2): the harness's STREAM open, the node
    NOpen (Lib/Nodes' no-follow open at the v5 flag words, RelSpec.open_v5_flags), at JM.  NEW.
    ZL2W/JLiftIo lost its v5 NOpen section at         's CALL C (the v6 driver opens by NOpenR).  The v6 harness's
    file pass opens its stream by NOpen (ZL2W/DiagIoIfaceJF.open_implJF), so this file writes the NOpen node lemma
    again on TODAY's JLiftIo (Required; its lemmas are called with the Section's instance arguments), in the shape of
    JLiftIo's NOpenR section (JM_node_open):
    - kernel side ([openN_char_j]): Lib/RelSpec's OpenV5 section (openat_v5_sound / openat_v5_complete /
      openat_v5_modeled) for a name below PATH_MAX, and Lib/NodesRt's OpenLong section for a longer one (the fetch
      refusal: -ENAMETOOLONG, or the injected -ENOMEM of getname_refusals); so the node relation is Lib/NodesRt's
      [nstep_rt], with its ENOMEM answer for a long name;
    - model side: the instance's step at NOpen is [nstep_rt] under a GUARD [G] (hypothesis [H_open]), read only through
      the fd table, the files and the cwd ([G_tr]), decidable ([G_dec]), and Lib/Nodes' [nsafe (NOpen p)] for a name
      below PATH_MAX ([G_short]).  Lib/Nodes' [nsafe (NOpen p)] (   's guard: a long name never steps) and Lib/NodesRt's
      [nsafe_rt (NOpen p)] (a long name always may) both meet them ([nsafe_open_*], [nsafe_rt_open_*]).  Where the
      guard fails, the model takes no step (the stuck arm).
    - [one_component_modeled]: the resolution of a nonempty one-component name that is not at the outside is always
      one the open models (Lib/OpenGuard's one_component_local without its cwd premise: a cwd that is not a folder
      answers RNotDir, a missing one RAbsent), so MR needs no fact of the cwd's kind. *)

From Stdlib Require Import ZArith NArith List Lia Bool FunctionalExtensionality.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.SpinAlg
  Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Exec ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes
  Core.Lib.NodesRt Asan.Lib.RzCPS Asan.Lib.NodesA Asan.Lib.NodesA_wv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Lib.Decode.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.Lib.RomBlind.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Lib.OpenGuard.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.FO.FOCore Core.FO.RzCfg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.ImplJAProofs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.JLiftIoB.
Import ListNotations.
Local Notation asegs := RtImageB.rtb_psegs.

(** A nonempty name with no separator, not at the outside of [cwd], resolves (no follow) to a modeled answer, whatever
    [cwd] holds. *)
Lemma one_component_modeled : forall fs cwd p,
  p <> [] -> (forall b, In b p -> bv_eqb b Fs.path_slash_byte = false) -> Fs.at_outside cwd p = false ->
  res_modeled (Fs.wr_res (Fs.resolve_res (Fs.WalkFull false false) fs cwd p)).
Proof.
  intros fs cwd p Non NoSlash Local.
  assert (Start : Fs.resolve_start cwd p = cwd).
  { destruct p as [|b rest]; [contradiction|]. unfold Fs.resolve_start, Fs.path_absolute.
    rewrite (NoSlash b (or_introl eq_refl)). reflexivity. }
  assert (Split : Fs.path_split p = [p]).
  { unfold Fs.path_split. pose proof (Fs.path_split_aux_app_noslash p [] [] NoSlash) as E.
    rewrite !app_nil_r in E. rewrite E. cbn [Fs.path_split_aux]. rewrite rev_involutive. reflexivity. }
  assert (NE : Fs.comp_nonempty p = true) by (destruct p; [contradiction|reflexivity]).
  unfold Fs.resolve_res, Fs.walk_from. rewrite Start.
  destruct (Fs.fs_lookup fs cwd) as [e|]; [|exact I].
  rewrite Fs.walk_unfold, Split. cbn [Fs.walk_comps]. rewrite NE. cbn [negb].
  destruct e as [ino| |d|lk]; try exact I.
  destruct (Fs.comp_kind p); cbn [Fs.mode_parent Fs.mode_follow Fs.mode_dir Fs.mode_create Fs.walk_comps] in *;
    rewrite ?Local; cbn [negb andb orb];
    repeat match goal with |- context [Fs.fs_lookup ?s ?k] => destruct (Fs.fs_lookup s k) as [[?| |?|?]|] end;
    exact I.
Qed.

(** lps's openat at an NOpen node (the v5 flag words) is [nstep_rt]'s open: every answer of lps is one of
    [nstep_rt], every [nstep_rt] answer is lps's, and the call is modeled: for a long name always (OpenLong), for a
    shorter one at a model where Lib/Nodes' [nsafe] holds (OpenV5). *)
Lemma openN_char_j : forall ms mo path,
  at_node asegs (NOpen path) ms -> ((length path < path_max)%nat -> nsafe (NOpen path) mo) ->
  let i := sys_input asegs ms (Z_to_bv 64 56) in
  ~ syscall_spec i mo Unmodeled /\
  (forall eff mo' evs, syscall_spec i mo (Ok eff mo' evs) -> nstep_rt (NOpen path) mo (strip eff) mo' evs) /\
  (forall rsp mo' evs, nstep_rt (NOpen path) mo rsp mo' evs ->
     exists eff, strip eff = rsp /\ syscall_spec i mo (Ok eff mo' evs)).
Proof.
  intros ms mo path Hat Hsf. cbv zeta.
  pose proof Hat as (Hsvc & Ha0 & Hfl & Hnz & Hrom & Hp & Hlo).
  pose proof (bytes_at_in _ _ _ _ Hrom Hp) as Hin.
  set (i := sys_input asegs ms (Z_to_bv 64 56)).
  assert (Hsp : forall o, syscall_spec i mo o <-> openat_spec AT_FDCWD32 (areg ms 11) (areg ms 12) i mo o).
  { intros o. subst i. rewrite syscall_spec_56 by reflexivity. rewrite in_a0_si, in_a1_si, in_a2_si, Ha0.
    rewrite AT_FDCWD32_eq. reflexivity. }
  assert (Hmem : in_mem i = ms_read_byte ms) by reflexivity.
  rewrite <- (wa_unsigned_id (areg ms 11)) in Hsp.
  destruct (Nat.leb_spec0 path_max (length path)) as [Hlong|Hshort].
  - assert (Hb : (path_max <=? length path)%nat = true) by (apply Nat.leb_le; exact Hlong).
    assert (Hc : read_cstr (in_mem i) (wa (bv_unsigned (areg ms 11))) = CstrTooLong).
    { unfold read_cstr. rewrite Hmem. apply (read_cstr_aux_toolong_bytes_in path_max path); [exact Hlong|exact Hnz| |].
      - intros _. unfold TASK_SIZE. lia.
      - apply bytes_in_app in Hin as [Hin' _]. exact Hin'. }
    split; [|split].
    + intros H. apply Hsp in H. exact (long_modeled _ _ _ _ _ Hfl Hc H).
    + intros eff mo' evs H. apply Hsp in H. destruct (long_sound _ _ _ _ _ Hfl Hc _ _ _ H) as (-> & -> & Hr).
      cbn [nstep_rt]. rewrite Hb. cbv beta iota. split; [reflexivity|]. split; [reflexivity|]. exact Hr.
    + intros rsp mo' evs H. cbn [nstep_rt] in H. rewrite Hb in H. cbv beta iota in H.
      destruct H as (-> & -> & [-> | ->]).
      * eexists. split; [|apply Hsp; exact (long_complete_toolong _ _ _ _ mo Hfl Hc)]. reflexivity.
      * eexists. split; [|apply Hsp; exact (long_complete_nomem _ _ _ _ mo Hfl Hc)]. reflexivity.
  - assert (Hb : (path_max <=? length path)%nat = false) by (apply Nat.leb_gt; lia).
    destruct (Hsf ltac:(lia)) as (Hne & Hsl & Hlen & Hout & Hfree).
    assert (Hc : read_cstr (in_mem i) (wa (bv_unsigned (areg ms 11))) = CstrOk path).
    { unfold read_cstr. rewrite Hmem.
      apply (read_cstr_aux_bytes_in path path_max); [lia|exact Hnz|unfold TASK_SIZE; lia|exact Hin]. }
    pose proof (OpenGuard.no_slash_procfd path Hne Hsl) as Hpfd.
    assert (Hmodl : res_modeled (open_res_of mo path)).
    { unfold open_res_of, open_md. exact (one_component_modeled (m_fs mo) (m_cwd mo) path Hne Hsl Hout). }
    split; [|split].
    + intros H. apply Hsp in H. exact (openat_v5_modeled _ _ _ _ _ _ eq_refl Hfl Hc Hne Hpfd Hfree Hmodl H).
    + intros eff mo' evs H. apply Hsp in H.
      destruct (openat_v5_sound _ _ _ _ _ _ eq_refl Hfl Hc Hne Hpfd Hfree _ _ _ H) as [-> Hr].
      cbn [nstep_rt]. rewrite Hb. cbv beta iota. cbn [nstep]. split; [reflexivity|exact Hr].
    + intros rsp mo' evs H. cbn [nstep_rt] in H. rewrite Hb in H. cbv beta iota in H. cbn [nstep] in H.
      destruct H as (-> & Hr).
      destruct (openat_v5_complete _ _ _ _ _ _ eq_refl Hfl Hc Hne Hpfd Hfree _ _ Hmodl Hr) as (eff & <- & H).
      exists eff. split; [reflexivity|]. apply Hsp. exact H.
Qed.

(** The copy-in ledger of every answer: the name read ([open_reads]), or one of getname_flags' allocation reads
    (JLiftIo's open_spec_copyins_j at the v5 flag words). *)
Lemma openN_spec_copyins : forall ms mo path eff mo' evs,
  at_node asegs (NOpen path) ms -> ((length path < path_max)%nat -> nsafe (NOpen path) mo) ->
  syscall_spec (sys_input asegs ms (Z_to_bv 64 56)) mo (Ok eff mo' evs) ->
  eff_copyins eff = open_reads (sys_input asegs ms (Z_to_bv 64 56)) (areg ms 11)
  \/ In (eff_copyins eff) (Namei.getname_alloc_reads [] (in_mem (sys_input asegs ms (Z_to_bv 64 56))) (areg ms 11)).
Proof.
  intros ms mo path eff mo' evs Hat Hsf H.
  pose proof Hat as (Hsvc & Ha0 & Hfl & Hnz & Hrom & Hp & Hlo).
  pose proof (bytes_at_in _ _ _ _ Hrom Hp) as Hin.
  rewrite syscall_spec_56 in H by reflexivity.
  rewrite in_a0_si, in_a1_si, in_a2_si, Ha0, AT_FDCWD32_eq in H.
  unfold openat_spec in H. apply bind_input_iff in H. cbv beta in H. unfold Namei.getname_refusals in H.
  destruct H as [H | (_ & reads & e & Hr & _ & Ho & _)].
  - apply record_copyins_iff in H. destruct H as (ce & Hc & ->). left.
    cbn [eff_copyins with_copyins].
    assert (Hce : eff_copyins ce = []).
    { destruct (Nat.leb_spec0 path_max (length path)) as [Hlong|Hshort].
      - assert (Hcs : read_cstr (in_mem (sys_input asegs ms (Z_to_bv 64 56))) (areg ms 11) = CstrTooLong).
        { change (in_mem (sys_input asegs ms (Z_to_bv 64 56))) with (ms_read_byte ms).
          rewrite <- (wa_unsigned_id (areg ms 11)). unfold read_cstr.
          apply (read_cstr_aux_toolong_bytes_in path_max path); [exact Hlong|exact Hnz| |].
          - intros _. unfold TASK_SIZE. lia.
          - apply bytes_in_app in Hin as [Hin' _]. exact Hin'. }
        apply (proj1 (long_core _ _ _ _ _ Hfl Hcs _)) in Hc. injection Hc as E1 _ _. subst ce. reflexivity.
      - destruct (Hsf ltac:(lia)) as (Hne & Hsl & _ & _ & Hfree).
        assert (Hcs : read_cstr (in_mem (sys_input asegs ms (Z_to_bv 64 56))) (areg ms 11) = CstrOk path).
        { change (in_mem (sys_input asegs ms (Z_to_bv 64 56))) with (ms_read_byte ms).
          rewrite <- (wa_unsigned_id (areg ms 11)). unfold read_cstr.
          apply (read_cstr_aux_bytes_in path path_max); [lia|exact Hnz|unfold TASK_SIZE; lia|exact Hin]. }
        pose proof (OpenGuard.no_slash_procfd path Hne Hsl) as Hpfd.
        apply (proj1 (open_core_iff _ _ _ _ _ path Hfl Hcs Hne Hpfd Hfree _)) in Hc.
        unfold walk_refusals in Hc.
        destruct Hc as [Hb | (_ & es & e & _ & _ & Ho & _)].
        + apply (proj1 (open_body_resolved _ _ _ _ _ path eq_refl Hfl Hcs Hne Hpfd _)) in Hb.
          exact (read_arm_noci _ _ _ _ _ _ Hb).
        + injection Ho as E1 _ _. subst ce. reflexivity. }
    rewrite Hce, app_nil_r. reflexivity.
  - injection Ho as -> _ _. right. exact Hr.
Qed.

Lemma openN_reads_avoid : forall (H : word -> bool) ms path,
  ms_rom ms = seg_rom asegs -> ~ In (Z_to_bv 8 0) path ->
  bytes_at asegs (ms_mem ms) (bv_unsigned (areg ms 11)) (path ++ [Z_to_bv 8 0]) ->
  (forall i, (i < length (path ++ [Z_to_bv 8 0]))%nat -> H (wa (bv_unsigned (areg ms 11) + Z.of_nat i)) = false) ->
  ranges_avoid H (open_reads (sys_input asegs ms (Z_to_bv 64 56)) (areg ms 11)).
Proof.
  intros H ms path Hrom Hnz Hp Hvis. unfold open_reads.
  apply ranges_avoid_cons; [|apply ranges_avoid_nil'].
  pose proof (bytes_at_in _ _ _ _ Hrom Hp) as Hin.
  pose proof (cstr_access_len_le path (in_mem (sys_input asegs ms (Z_to_bv 64 56))) (bv_unsigned (areg ms 11)) path_max Hin Hnz) as Hle.
  pose proof Hp as (Hb0 & Hb1 & _). rewrite length_app in Hb1. cbn [length] in Hb1.
  rewrite <- (wa_unsigned_id (areg ms 11)).
  apply (range_avoids_of_visible H _ _); [lia| lia|]. intros k Hk. apply Hvis. rewrite length_app. cbn [length]. lia.
Qed.

(** getname_flags re-copies only a name of EMBEDDED_NAME_MAX bytes or more. *)
Lemma recopiesN_long : forall ms path,
  ms_rom ms = seg_rom asegs -> ~ In (Z_to_bv 8 0) path ->
  bytes_at asegs (ms_mem ms) (bv_unsigned (areg ms 11)) (path ++ [Z_to_bv 8 0]) ->
  bv_unsigned (areg ms 11) + Z.of_nat (length path) < TASK_SIZE ->
  Namei.getname_recopies (in_mem (sys_input asegs ms (Z_to_bv 64 56))) (areg ms 11) = true ->
  (Namei.embedded_name_max <= length path)%nat.
Proof.
  intros ms path Hrom Hnz Hp Hts Er.
  destruct (Nat.le_gt_cases Namei.embedded_name_max (length path)) as [Hle|Hgt]; [exact Hle|]. exfalso.
  pose proof (bytes_at_in _ _ _ _ Hrom Hp) as Hb.
  assert (Ec : read_cstr_aux (in_mem (sys_input asegs ms (Z_to_bv 64 56))) (areg ms 11) Namei.embedded_name_max = CstrOk path).
  { rewrite <- (wa_unsigned_id (areg ms 11)).
    apply (read_cstr_aux_bytes_in path Namei.embedded_name_max); [exact Hgt| exact Hnz| exact Hts| exact Hb]. }
  (* the rewrite stays in the goal (JLiftIo: [rewrite Ec in Er] cost the kernel 25 s at Qed) *)
  revert Er. unfold Namei.getname_recopies. rewrite Ec. intros Er. exact (Bool.diff_false_true Er).
Qed.

Lemma getnameN_reads_avoid : forall (H : word -> bool) ms path reads,
  ms_rom ms = seg_rom asegs -> ~ In (Z_to_bv 8 0) path ->
  bytes_at asegs (ms_mem ms) (bv_unsigned (areg ms 11)) (path ++ [Z_to_bv 8 0]) ->
  bv_unsigned (areg ms 11) + Z.of_nat (length path) < TASK_SIZE ->
  (forall i, (i < length (path ++ [Z_to_bv 8 0]))%nat -> H (wa (bv_unsigned (areg ms 11) + Z.of_nat i)) = false) ->
  In reads (Namei.getname_alloc_reads [] (in_mem (sys_input asegs ms (Z_to_bv 64 56))) (areg ms 11)) ->
  ranges_avoid H reads.
Proof.
  intros H ms path reads Hrom Hnz Hp Hts Hvis Hin.
  unfold Namei.getname_alloc_reads in Hin. destruct (Namei.getname_recopies _ _) eqn:Er.
  - destruct Hin as [<- | [<- | []]]; [apply ranges_avoid_nil'|].
    pose proof (recopiesN_long ms path Hrom Hnz Hp Hts Er) as Hlong.
    pose proof Hp as (Hb0 & Hb1 & _). rewrite length_app in Hb1. cbn [length] in Hb1.
    apply ranges_avoid_cons; [|apply ranges_avoid_nil'].
    rewrite <- (wa_unsigned_id (areg ms 11)).
    apply (range_avoids_of_visible H _ _); [lia| lia|]. intros k Hk. apply Hvis. rewrite length_app. cbn [length]. lia.
  - destruct Hin as [<- | []]. apply ranges_avoid_nil'.
Qed.

Lemma openN_eff_avoids : forall (H : word -> bool) ms mo path eff mo' evs,
  at_node asegs (NOpen path) ms -> ((length path < path_max)%nat -> nsafe (NOpen path) mo) ->
  (forall i, (i < length (path ++ [Z_to_bv 8 0]))%nat -> H (wa (bv_unsigned (areg ms 11) + Z.of_nat i)) = false) ->
  syscall_spec (sys_input asegs ms (Z_to_bv 64 56)) mo (Ok eff mo' evs) -> eff_writes eff = [] ->
  ranges_avoid H (syscall_effect_accesses eff).
Proof.
  intros H ms mo path eff mo' evs Hat Hsf Hvis Hs Hw.
  pose proof Hat as (Hsvc & Ha0 & Hfl & Hnz & Hrom & Hp & Hlo).
  assert (Hts : bv_unsigned (areg ms 11) + Z.of_nat (length path) < TASK_SIZE) by (unfold TASK_SIZE; lia).
  unfold syscall_effect_accesses. rewrite Hw. cbn [write_accesses]. rewrite app_nil_r.
  destruct (openN_spec_copyins ms mo path eff mo' evs Hat Hsf Hs) as [E | Hin].
  - rewrite E. exact (openN_reads_avoid H ms path Hrom Hnz Hp Hvis).
  - exact (getnameN_reads_avoid H ms path _ Hrom Hnz Hp Hts Hvis Hin).
Qed.

(** the stream open's descriptor: the entry of the no-follow resolution ([RelSpec.open_res_of]) *)
Definition open_entN (p : list byte) (mo : Model) : option FdEntry :=
  match open_res_of mo p with
  | Fs.RFound k Fs.EDir => Some (FdDir k)
  | Fs.RFound _ (Fs.EFile ino) => Some (FdFile ino (Z_to_bv 64 0))
  | Fs.RFound _ (Fs.EDev Fs.DevNull) => Some (FdDevNull true false)
  | Fs.RFound _ (Fs.EDev Fs.DevUrandom) => Some (FdUrandom true false)
  | _ => None
  end.

(** [nstep_rt]'s open reads its model only through the fd table, the files and the cwd: an answer at [a] is the same
    answer at [b] (an effect with no writes, no zeros, no unmaps and no copies), the model kept on both sides, or (a
    name below PATH_MAX) bound on both sides to the resolution's entry at the free descriptor *)
Lemma nstepN_tr : forall path a b rsp a' evs,
  m_fds a = m_fds b -> m_fs a = m_fs b -> m_cwd a = m_cwd b -> nstep_rt (NOpen path) a rsp a' evs ->
  evs = [] /\ (exists r, rsp = mkEffect r [] []) /\
  ((a' = a /\ nstep_rt (NOpen path) b rsp b [])
   \/ (exists ent, (length path < path_max)%nat /\ open_entN path a = Some ent
                   /\ fd_lookup (m_fds a) (alloc_fd (m_fds a)) = None
                   /\ a' = open_mdl ent a /\ nstep_rt (NOpen path) b rsp (open_mdl ent b) [])).
Proof.
  intros path a b rsp a' evs Ef Efs Ec H.
  assert (Eo : open_errs a path = open_errs b path) by (unfold open_errs; rewrite Efs, Ec; reflexivity).
  assert (Er : open_res_of a path = open_res_of b path) by (unfold open_res_of; rewrite Efs, Ec; reflexivity).
  revert H. cbn [nstep_rt]. destruct (path_max <=? length path)%nat eqn:Hb; intros H.
  - destruct H as (-> & -> & Hr). split; [reflexivity|].
    split; [destruct Hr as [-> | ->]; eexists; reflexivity|].
    left. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity| exact Hr].
  - apply Nat.leb_gt in Hb.
    cbn [nstep] in H |- *. destruct H as (-> & H). split; [reflexivity|].
    unfold open_rel in H |- *.
    destruct H as [(e & He & -> & ->) | H].
    { split; [exists (errno_ret e); reflexivity|]. left. split; [reflexivity|].
      split; [reflexivity|]. left. exists e. rewrite <- Eo. auto. }
    unfold open_entN. rewrite <- Er.
    destruct (open_res_of a path) as [k e| | | | | |]; [destruct e as [ino| |d|lk]; [| |destruct d|] | | | | | |];
      cbn [resolved_rel] in H |- *; try contradiction.
    all: try (destruct H as [-> ->]; split; [unfold efferr_r; eexists; reflexivity|];
              left; split; [reflexivity|]; split; [reflexivity|]; right; split; reflexivity; fail).
    all: unfold open_ok_rel in H |- *; destruct H as [(e & He & -> & ->) | (Hf & -> & ->)];
         [ split; [unfold efferr_r; eexists; reflexivity|]; left; split; [reflexivity|]; split; [reflexivity|];
           right; left; exists e; auto
         | split; [eexists; reflexivity|]; right; eexists; split; [exact Hb|]; split; [reflexivity|];
           split; [exact Hf|]; split; [reflexivity|]; split; [reflexivity|]; right; right;
           unfold open_mdl; rewrite <- Ef; split; [exact Hf| split; reflexivity] ].
Qed.

(** The two guards     / Lib/NodesRt name meet the Section's three guard facts. *)
Lemma nsafe_open_tr : forall p a b, m_fds a = m_fds b -> m_fs a = m_fs b -> m_cwd a = m_cwd b ->
  nsafe (NOpen p) a -> nsafe (NOpen p) b.
Proof. intros p a b Ef Efs Ec H. cbn [nsafe] in H |- *. rewrite <- Ef, <- Ec. exact H. Qed.

Lemma nsafe_open_dec : forall p m, nsafe (NOpen p) m \/ ~ nsafe (NOpen p) m.
Proof.
  intros p m. cbn [nsafe].
  destruct p as [|c q]; [right; intros (H & _); exact (H eq_refl)|].
  destruct (forallb (fun b => negb (bv_eqb b Fs.path_slash_byte)) (c :: q)) eqn:Es.
  2:{ right. intros (_ & Hs & _). apply Bool.not_true_iff_false in Es. apply Es. apply forallb_forall.
      intros b Hb. rewrite (Hs b Hb). reflexivity. }
  assert (Hs : forall b, In b (c :: q) -> bv_eqb b Fs.path_slash_byte = false).
  { intros b Hb. rewrite forallb_forall in Es. specialize (Es b Hb).
    destruct (bv_eqb b Fs.path_slash_byte); [discriminate Es| reflexivity]. }
  destruct (Nat.ltb_spec0 (length (c :: q)) path_max) as [Hl|Hl]; [|right; intros (_ & _ & X & _); exact (Hl X)].
  destruct (Fs.at_outside (m_cwd m) (c :: q)) eqn:Eo; [right; intros (_ & _ & _ & X & _); discriminate X|].
  destruct (lowest_fd_none (m_fds m)) eqn:Ef; [right; intros (_ & _ & _ & _ & X); discriminate X|].
  left. split; [discriminate|]. split; [exact Hs|]. split; [exact Hl|]. split; reflexivity.
Qed.

Lemma nsafe_open_short : forall p m, nsafe (NOpen p) m -> (length p < path_max)%nat -> nsafe (NOpen p) m.
Proof. intros p m H _. exact H. Qed.

Lemma nsafe_rt_open_tr : forall p a b, m_fds a = m_fds b -> m_fs a = m_fs b -> m_cwd a = m_cwd b ->
  nsafe_rt (NOpen p) a -> nsafe_rt (NOpen p) b.
Proof.
  intros p a b Ef Efs Ec. cbn [nsafe_rt]. destruct (path_max <=? length p)%nat; intros H; [exact I|].
  exact (nsafe_open_tr p a b Ef Efs Ec H).
Qed.

Lemma nsafe_rt_open_dec : forall p m, nsafe_rt (NOpen p) m \/ ~ nsafe_rt (NOpen p) m.
Proof.
  intros p m. cbn [nsafe_rt]. destruct (path_max <=? length p)%nat; [left; exact I| exact (nsafe_open_dec p m)].
Qed.

Lemma nsafe_rt_open_short : forall p m, nsafe_rt (NOpen p) m -> (length p < path_max)%nat -> nsafe (NOpen p) m.
Proof.
  intros p m H Hl. revert H. cbn [nsafe_rt].
  replace (path_max <=? length p)%nat with false by (symmetry; apply Nat.leb_gt; exact Hl). intros H. exact H.
Qed.

Section JLiftIoN.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : rt_sig.
Context {St : Type}.

(** the instance facts: JLiftIo's, as its NOpenR section asks them *)
Hypothesis ARTM_ms : forall Σ, mat_stable (ARTM RT Σ).
Hypothesis ARTM_vm : forall Σ mo mo', vm_same mo mo' -> ARTM RT Σ mo -> ARTM RT Σ mo'.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> same_but_materialized mo mo' -> MR mm mo'.
Hypothesis MR_fdfs : forall mm mo, MR mm mo -> m_fds mo = m_fds mm /\ m_fs mo = m_fs mm.
Hypothesis MR_wfds : forall mm mo f, MR mm mo ->
  fd_lookup f (Z_to_bv 64 1) = fd_lookup (m_fds mo) (Z_to_bv 64 1) ->
  fd_lookup f (Z_to_bv 64 2) = fd_lookup (m_fds mo) (Z_to_bv 64 2) -> MR (with_fds f mm) (with_fds f mo).
Hypothesis MR_std : forall mm mo, MR mm mo ->
  fd_lookup (m_fds mo) (Z_to_bv 64 1) <> None /\ fd_lookup (m_fds mo) (Z_to_bv 64 2) <> None.
Hypothesis MR_cwd : forall mm mo, MR mm mo -> m_cwd mo = m_cwd mm.
Hypothesis MR_unpin : forall mm mo n, MR mm mo -> MR (with_fd_unpinned n mm) (with_fd_unpinned n mo).
Hypothesis H_noexit : forall n mo code mo', match n with NExit _ => False | _ => True end -> ~ nexit n mo code mo'.

(** the stream open's guard, and the model's open: not silent, and [nstep_rt] where the guard holds *)
Variable G : list byte -> Model -> Prop.
Hypothesis G_tr : forall p a b, m_fds a = m_fds b -> m_fs a = m_fs b -> m_cwd a = m_cwd b -> G p a -> G p b.
Hypothesis G_dec : forall p m, G p m \/ ~ G p m.
Hypothesis G_short : forall p m, G p m -> (length p < path_max)%nat -> nsafe (NOpen p) m.
Hypothesis H_open_ns : forall path, ~ silent (NOpen path).
Hypothesis H_open : forall path mo rsp mo' evs,
  step (NOpen path) mo rsp mo' evs <-> G path mo /\ nstep_rt (NOpen path) mo rsp mo' evs.

Local Notation JMs := (JM step nexit silent MR RT (St := St)).

(** the openat node's blindness, from the path scan at the node's config (JLiftIoB.blind_open_gh at NOpen) *)
Lemma blind_openN_gh : forall Σ ms1 path ms mo, at_node asegs (NOpen path) ms1 ->
  GH RT Σ ms1 (mkCfg ms mo) -> forall r, RomBlind.mext (ms_rom ms) r -> RomBlind.blind asegs ms mo (Z_to_bv 64 56) r.
Proof.
  intros Σ ms1 path ms mo Hat HG r Hr. pose proof Hat as (Hsvc & Ha0 & Hfl & Hnz & Hrom & Hp & Hlo).
  pose proof HG as HG0. unfold GH, ASTA in HG0. destruct HG0 as (Hmc & HPm & _ & _). cbn [cfg_ms cfg_model] in HPm.
  pose proof (AST_off asegs SEGTOP_A asegs_below _ _ _ _ HG) as HH. cbn [cfg_model] in HH.
  set (H := HID (rt_allow RT Σ) mo) in *.
  assert (Hp' : bytes_at asegs (mrestrict H (ms_mem ms)) (bv_unsigned (areg ms 11)) (path ++ [Z_to_bv 8 0])).
  { rewrite <- restrict_mem, <- (restrict_areg H ms 11), <- HPm. exact Hp. }
  destruct (bytes_at_restrict asegs H HH _ _ _ Hp') as [Hpr _].
  assert (Hromr : ms_rom ms = seg_rom asegs) by (rewrite <- Hrom, HPm; reflexivity).
  assert (Hlor : bv_unsigned (areg ms 11) + Z.of_nat (length path) < TASK_SIZE).
  { rewrite <- (restrict_areg H ms 11), <- HPm. unfold TASK_SIZE. lia. }
  pose proof (bytes_at_in _ _ _ _ Hromr Hpr) as Hin.
  assert (Hscan : read_cstr_aux (ms_read_byte ms) (areg ms 11) (S (length path)) = CstrOk path).
  { rewrite <- (wa_unsigned_id (areg ms 11)).
    apply (read_cstr_aux_bytes_in path (S (length path))); [lia|exact Hnz|exact Hlor|exact Hin]. }
  assert (E : bv_unsigned (Z_to_bv 64 56) = 56%Z) by (rewrite unsigned_lit by lia; reflexivity).
  exact (RomBlind.blind_56 asegs ms mo _ r (S (length path)) path E Hr Hscan).
Qed.

(** OPEN at the trap (NOpen, the stream open at the v5 flag words): where the guard fails the model takes no step (the
    stuck arm); where it holds, every answer of lps (for a long name -ENAMETOOLONG or -ENOMEM; for a shorter one an
    errno, or the lowest free fd bound to the resolution's entry, a device also unpinned) is the model's, at every
    MR-related model *)
Lemma JM_node_openN : forall {A} (dec : resp -> option A) path s Σ ms1,
  at_node asegs (NOpen path) ms1 ->
  JMs (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.msys (NOpen path) dec) s
    (fun a s' Σ' ms' => Σ' = Σ /\ s' = s /\ exists rsp, dec rsp = Some a /\ ms' = nret ms1 rsp) Σ ms1.
Proof using step nexit silent MR RT St ARTM_ms ARTM_vm MR_mat MR_fdfs MR_wfds MR_std MR_cwd MR_unpin H_noexit G G_tr G_dec G_short H_open_ns H_open.
  intros A dec path s Σ ms1 Hat. pose proof Hat as (Hsvc & Ha0 & Hfl & Hnz & Hrom & Hp & Hlo).
  apply (JLiftIoB.JM_nodeE step nexit silent MR RT ARTM_ms ARTM_vm MR_mat (NOpen path) dec s Σ ms1 (Z_to_bv 64 56)
           Hsvc (H_open_ns path) (fun ms mo _ HG _ => blind_openN_gh Σ ms1 path ms mo Hat HG));
    [| intros mo code mo'; apply H_noexit; exact I].
  intros ms mo mm0 HG HMR0.
  destruct (G_dec path mo) as [Gd | NG].
  2:{ left. intros mm HMR rsp mo' ev Hst. apply H_open in Hst. apply NG.
      destruct (MR_fdfs _ _ HMR) as [Ef Efs]. pose proof (MR_cwd _ _ HMR) as Ec.
      exact (G_tr path mm mo (eq_sym Ef) (eq_sym Efs) (eq_sym Ec) (proj1 Hst)). }
  right.
  pose proof HG as HG0. unfold GH, ASTA in HG0. destruct HG0 as (Hmc & HPm & _ & _). cbn [cfg_ms cfg_model] in HPm.
  pose proof Hmc as (_ & _ & Hh & _).
  pose proof (AST_off asegs SEGTOP_A asegs_below _ _ _ _ HG) as HH. cbn [cfg_model] in HH.
  set (H := HID (rt_allow RT Σ) mo) in *.
  assert (Hp' : bytes_at asegs (mrestrict H (ms_mem ms)) (bv_unsigned (areg ms 11)) (path ++ [Z_to_bv 8 0])).
  { rewrite <- restrict_mem, <- (restrict_areg H ms 11), <- HPm. exact Hp. }
  destruct (bytes_at_restrict asegs H HH _ _ _ Hp') as [Hpr Hvis].
  assert (Hromr : ms_rom ms = seg_rom asegs) by (rewrite <- Hrom, HPm; reflexivity).
  assert (Hatr : at_node asegs (NOpen path) ms).
  { cbn [at_node].
    split; [rewrite <- (restrict_svc H ms), <- HPm; exact Hsvc|].
    split; [rewrite <- (restrict_areg H ms 10), <- HPm; exact Ha0|].
    split; [rewrite <- (restrict_areg H ms 12), <- HPm; exact Hfl|].
    split; [exact Hnz|]. split; [exact Hromr|]. split; [exact Hpr|].
    rewrite <- (restrict_areg H ms 11), <- HPm. exact Hlo. }
  assert (Hsf : (length path < path_max)%nat -> nsafe (NOpen path) mo) by (intros Hl; exact (G_short path mo Gd Hl)).
  assert (HfrE : (length path < path_max)%nat -> fd_lookup (m_fds mo) (alloc_fd (m_fds mo)) = None).
  { intros Hl. destruct (Hsf Hl) as (_ & _ & _ & _ & Hf). exact (JLiftIoB.open_free mo Hf). }
  pose proof (openN_char_j ms mo path Hatr Hsf) as Hch. cbv zeta in Hch. destruct Hch as (Hnu & Hsnd & Hcmp).
  set (inp := sys_input asegs ms (Z_to_bv 64 56)) in *.
  assert (Hoff : injected_family_off alloc_forced_cfg inp = false).
  { apply (nonalloc_family_on asegs (NOpen path) ms (Z_to_bv 64 56) I Hatr). exact (proj1 Hatr). }
  assert (Hcls : forall eff mo' evs, syscall_spec inp mo (Ok eff mo' evs) ->
            evs = [] /\ io_eff eff /\ eff_writes eff = [] /\
            ((mo' = mo /\ nstep_rt (NOpen path) mo (strip eff) mo [])
             \/ (exists ent, (length path < path_max)%nat /\ open_entN path mo = Some ent /\ mo' = open_mdl ent mo
                             /\ nstep_rt (NOpen path) mo (strip eff) (open_mdl ent mo) []))).
  { intros eff mo' evs Hs. pose proof (Hsnd eff mo' evs Hs) as Hr.
    destruct (nstepN_tr path mo mo _ mo' evs eq_refl eq_refl eq_refl Hr) as (-> & (r & Er) & Hsh).
    destruct (wc0_facts eff r Er) as [Hio Hw].
    split; [reflexivity|]. split; [exact Hio|]. split; [exact Hw|].
    destruct Hsh as [(-> & Hr2) | (ent & Hl & Hoe & _ & -> & Hr2)]; [left; auto| right; exists ent; auto]. }
  set (Ix := sum {eff : SyscallEffect | syscall_spec inp mo (Ok eff mo [])}
                 {x : SyscallEffect * FdEntry | (length path < path_max)%nat /\ open_entN path mo = Some (snd x)
                                                /\ syscall_spec inp mo (Ok (fst x) (open_mdl (snd x) mo) [])}).
  exists Ix, (fun _ _ => True),
    (fun _ i => match i with inl x => proj1_sig x | inr x => fst (proj1_sig x) end),
    (fun _ i => match i with inl _ => mo | inr x => open_mdl (snd (proj1_sig x)) mo end),
    (fun _ => []),
    (fun mm i => match i with inl _ => mm | inr x => open_mdl (snd (proj1_sig x)) mm end).
  split; [intros [[eff Hs] | [[eff ent] (Hl & Hoe & Hs)]] _; exact Hs|].
  split.
  { intros e m' ev Hs _. destruct (Hcls e m' ev Hs) as (-> & _ & _ & [(-> & _) | (ent & Hl & Hoe & -> & _)]).
    - exists (inl (exist _ e Hs)). split; [exact I| split; [reflexivity| split; reflexivity]].
    - exists (inr (exist _ (e, ent) (conj Hl (conj Hoe Hs)))). split; [exact I| split; [reflexivity| split; reflexivity]]. }
  split.
  { intros e m' ev Hs. destruct (Hcls e m' ev Hs) as (_ & _ & _ & [(-> & _) | (ent & _ & _ & -> & _)]).
    - exact Hh.
    - unfold open_mdl. destruct (Decode.dev_ent ent); exact Hh. }
  split; [exact Hnu|].
  split.
  { intros [[eff Hs] | [[eff ent] (Hl & Hoe & Hs)]] _; cbn [proj1_sig fst snd];
      destruct (Hcls _ _ _ Hs) as (_ & _ & Hw & _);
      exact (openN_eff_avoids H ms mo path eff _ [] Hatr Hsf Hvis Hs Hw). }
  split; [intros i _; unfold rz_cfg; apply spurious_refusal_family_on; exact Hoff|].
  split; [intros [x|x] _; [apply vm_same_refl| apply vm_same_open_mdl]|].
  split; [intros [[eff Hs] | [[eff ent] (Hl & Hoe & Hs)]] _; cbn [proj1_sig fst snd];
          exact (proj1 (proj2 (Hcls _ _ _ Hs)))|].
  split.
  { intros mm HMR rsp mo' evs. destruct (MR_fdfs _ _ HMR) as [Ef Efs]. pose proof (MR_cwd _ _ HMR) as Ec.
    rewrite H_open. split.
    - intros (_ & Hr).
      destruct (nstepN_tr path mm mo rsp mo' evs (eq_sym Ef) (eq_sym Efs) (eq_sym Ec) Hr)
        as (-> & (r & Er) & [(-> & Hr2) | (ent & Hl & Hoe & _ & -> & Hr2)]).
      + destruct (Hcmp _ _ _ Hr2) as (eff & E & Hs).
        exists (inl (exist _ eff Hs)). cbn [proj1_sig]. split; [exact I|].
        split; [symmetry; exact E|]. split; reflexivity.
      + destruct (Hcmp _ _ _ Hr2) as (eff & E & Hs).
        assert (Hoe' : open_entN path mo = Some ent).
        { revert Hoe. unfold open_entN, open_res_of. rewrite Ec, Efs. intros Hoe. exact Hoe. }
        exists (inr (exist _ (eff, ent) (conj Hl (conj Hoe' Hs)))). cbn [proj1_sig fst snd]. split; [exact I|].
        split; [symmetry; exact E|]. split; reflexivity.
    - intros ([[eff Hs] | [[eff ent] (Hl & Hoe & Hs)]] & _ & -> & -> & ->); cbn [proj1_sig fst snd].
      + split; [exact (G_tr path mo mm Ef Efs Ec Gd)|].
        destruct (Hcls _ _ _ Hs) as (_ & _ & _ & [(_ & Hr) | (ent & Hl & _ & Eq & _)]).
        * destruct (nstepN_tr path mo mm _ mo [] Ef Efs Ec Hr) as (_ & _ & [(_ & Hr2) | (ent & _ & _ & Hf & Eq & _)]).
          -- exact Hr2.
          -- exfalso. exact (JLiftIoB.open_mdl_neq ent mo Hf (eq_sym Eq)).
        * exfalso. exact (JLiftIoB.open_mdl_neq ent mo (HfrE Hl) (eq_sym Eq)).
      + split; [exact (G_tr path mo mm Ef Efs Ec Gd)|].
        cbn [fst snd] in Hs, Hoe. destruct (Hcls _ _ _ Hs) as (_ & _ & _ & [(Eq & _) | (ent' & _ & _ & Eq & Hr)]).
        * exfalso. exact (JLiftIoB.open_mdl_neq ent mo (HfrE Hl) Eq).
        * apply JLiftIoB.open_mdl_inj in Eq. subst ent'.
          destruct (nstepN_tr path mo mm _ _ [] Ef Efs Ec Hr) as (_ & _ & [(Eq & _) | (ent' & _ & _ & Hf & Eq & Hr2)]).
          -- exfalso. exact (JLiftIoB.open_mdl_neq ent mo (HfrE Hl) Eq).
          -- apply JLiftIoB.open_mdl_inj in Eq. subst ent'. exact Hr2. }
  intros mm [[eff Hs] | [[eff ent] (Hl & Hoe & Hs)]] HMR _; cbn [proj1_sig fst snd].
  - exact HMR.
  - destruct (MR_fdfs _ _ HMR) as [Ef _]. destruct (MR_std _ _ HMR) as [H1 H2].
    pose proof (HfrE Hl) as Hfr. rewrite Ef in Hfr, H1, H2. unfold open_mdl. rewrite Ef.
    destruct (Decode.dev_ent ent).
    + apply MR_wfds; [apply MR_unpin; exact HMR| |];
        change (m_fds (with_fd_unpinned (alloc_fd (m_fds mm)) mo)) with (m_fds mo); rewrite Ef;
        [exact (JLiftIoB.alloc_keep12 (m_fds mm) ent Hfr H1 H2 1 (or_introl eq_refl))
        | exact (JLiftIoB.alloc_keep12 (m_fds mm) ent Hfr H1 H2 2 (or_intror eq_refl))].
    + apply MR_wfds; [exact HMR| |]; rewrite Ef;
        [exact (JLiftIoB.alloc_keep12 (m_fds mm) ent Hfr H1 H2 1 (or_introl eq_refl))
        | exact (JLiftIoB.alloc_keep12 (m_fds mm) ent Hfr H1 H2 2 (or_intror eq_refl))].
Qed.

End JLiftIoN.
