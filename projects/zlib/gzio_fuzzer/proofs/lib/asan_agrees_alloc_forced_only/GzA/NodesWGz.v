(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Uapi.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import CatSim ExitSim ShapeAlg AsanAcct AsanAcctShape.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Exec ITree Nodes Decode RzCPS NodesA RelSpecF.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section WSrc.
Variable segs : list Segment.

(* the facts both arms share: the syscall's input and the source bytes it reads *)
Lemma write_src_facts : forall ms fd buf bs,
  3 <= fd < 2^32 -> 0 < Z.of_nat (length bs) <= 0x7ffff000 -> 0 <= buf -> buf + Z.of_nat (length bs) <= 0x800000000000 ->
  areg ms 10 = Z_to_bv 64 fd -> areg ms 11 = Z_to_bv 64 buf -> areg ms 12 = Z_to_bv 64 (Z.of_nat (length bs)) ->
  ms_rom ms = seg_rom segs -> bytes_at segs (ms_mem ms) buf bs ->
  let i := sys_input segs ms (Z_to_bv 64 64) in
  let cnt := Z_to_bv 64 (Z.of_nat (length bs)) in
  (forall o mo, syscall_spec i mo o <-> write_spec (Z_to_bv 64 fd) (Z_to_bv 64 buf) cnt i mo o)
  /\ bv_unsigned cnt = Z.of_nat (length bs)
  /\ access_okb (Z_to_bv 64 buf) (bv_unsigned cnt) = true /\ modeled_rw_range (Z_to_bv 64 buf) cnt = true
  /\ w_is0 cnt = false /\ write_source (in_mem i) (Z_to_bv 64 buf) cnt = bs /\ length bs <> 0%nat.
Proof.
  intros ms fd buf bs Hfd Hn Hb0 Hbuf Ha0 Ha1 Ha2 Hrom Bf i cnt.
  assert (Hcnt : bv_unsigned cnt = Z.of_nat (length bs)) by (subst cnt; apply unsigned_lit; lia).
  assert (Hacc : access_okb (Z_to_bv 64 buf) (bv_unsigned cnt) = true) by (subst cnt; apply access_okb_wr; unfold TASK_SIZE; lia).
  split.
  { intros o mo. subst i cnt. rewrite syscall_spec_64 by reflexivity. rewrite in_a0_si, in_a1_si, in_a2_si, Ha0, Ha1, Ha2.
    rewrite fd32_id by (rewrite unsigned_lit; lia). reflexivity. }
  split; [exact Hcnt|]. split; [exact Hacc|].
  split; [unfold modeled_rw_range; rewrite Hacc; apply Bool.orb_true_r|].
  split; [subst cnt; rewrite w_is0_lit by lia; apply Z.eqb_neq; lia|].
  split; [|lia].
  rewrite write_source_small by (rewrite Hcnt; unfold MAX_RW_COUNT; lia).
  apply readable_bytes_full. subst i cnt. rewrite in_mem_si.
  change (Z_to_bv 64 buf) with (wa buf). apply read_bytes_map_bytes_in; [|lia].
  exact (bytes_at_in _ _ _ _ Hrom Bf).
Qed.

End WSrc.

Section RulesW.
Variable segs : list Segment.
Variable segtop : Z.
Hypothesis Hwx : wx_segs_nowrap segs.
Hypothesis Hsegs : segs_below_b segs segtop = true.


Lemma ast_write_fileW : forall A Pm PM K KM fd buf bs p off data,
  3 <= fd < 2^32 -> 0 < Z.of_nat (length bs) <= 0x7ffff000 -> 0 <= buf -> buf + Z.of_nat (length bs) <= 0x800000000000 ->
  mat_stable KM -> modeled_file_gap data off bs = true ->
  (forall ms, Pm ms -> ms_svc_pending ms = Some (Z_to_bv 64 64) /\ areg ms 10 = Z_to_bv 64 fd
                       /\ areg ms 11 = Z_to_bv 64 buf /\ areg ms 12 = Z_to_bv 64 (Z.of_nat (length bs))
                       /\ ms_rom ms = seg_rom segs /\ bytes_at segs (ms_mem ms) buf bs
                       /\ K (nretA ms (with_copyins [(Z_to_bv 64 buf, length bs)] (mkEffect (len_word bs) [] [])))) ->
  (forall mo, PM mo -> fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some (FdFileW p off) /\ fs_lookup (m_fs mo) p = Some data
                       /\ KM (with_fds (fd_insert (m_fds mo) (Z_to_bv 64 fd) (FdFileW p (off + len_word bs)%bv))
                                       (with_fs (fs_set (m_fs mo) p (file_write data off bs)) mo))) ->
  cps segs (AST segtop A Pm PM) (AST segtop A K KM).
Proof using Hwx Hsegs.
  intros A Pm PM K KM fd buf bs p off data Hfd Hn Hb0 Hbuf HKM Hgap Hm HM. apply (ast_node1 segs segtop Hwx Hsegs); [exact HKM|].
  intros ms mo Hc. pose proof (AST_off segs segtop Hsegs A Pm PM _ Hc) as HH. destruct Hc as (Hmc & HPm & HPM & _). cbn [cfg_ms cfg_model] in *.
  destruct (Hm _ HPm) as (Hsvc & Ha0 & Ha1 & Ha2 & Hrom & B & HK). destruct (HM _ HPM) as (Hlk & Hfs & HKMm).
  rewrite restrict_svc in Hsvc. rewrite restrict_areg in Ha0, Ha1, Ha2. rewrite restrict_mem in B.
  change (ms_rom (restrict (HID A mo) ms)) with (ms_rom ms) in Hrom.
  destruct (bytes_at_restrict segs _ HH _ _ _ B) as [Bf Hvis].
  exists (Z_to_bv 64 64). split; [exact Hsvc|]. intros tail _.
  destruct (write_src_facts (segs ++ tail) (set_rom (seg_rom (segs ++ tail)) ms) fd buf bs Hfd Hn Hb0 Hbuf Ha0 Ha1 Ha2
              eq_refl (bytes_at_app_tail segs tail _ _ _ Bf)) as (Hsp & Hcnt & Hacc & Hrg & H0 & Hsrc & Hne).
  exists (with_copyins [(Z_to_bv 64 buf, length bs)] (mkEffect (len_word bs) [] [])),
    (with_fds (fd_insert (m_fds mo) (Z_to_bv 64 fd) (FdFileW p (off + len_word bs)%bv))
              (with_fs (fs_set (m_fs mo) p (file_write data off bs)) mo)).
  split.
  { intros r. rewrite Hsp. apply (write_filew_outcome _ _ _ _ _ _ p off data bs Hlk Hfs Hrg H0 Hacc Hsrc Hne Hgap). }
  split; [repeat split; reflexivity|]. split; [apply io_eff_copyins, io_eff_mkEffect|]. split; [|split; assumption].
  unfold syscall_effect_accesses. cbn [eff_copyins eff_writes with_copyins app write_accesses].
  apply ranges_avoid_cons; [|apply ranges_avoid_nil'].
  apply (range_avoids_of_visible _ buf (length bs)); [lia| lia|].
  intros i Hi. apply Hvis. exact Hi.
Qed.

Lemma ast_write_fileA : forall A Pm PM K KM fd buf bs p off data,
  3 <= fd < 2^32 -> 0 < Z.of_nat (length bs) <= 0x7ffff000 -> 0 <= buf -> buf + Z.of_nat (length bs) <= 0x800000000000 ->
  mat_stable KM -> rw_pos_einvalb off (Z.of_nat (length bs)) = false ->
  Z.of_nat (length data) + Z.of_nat (length bs) <= append_max_bytes ->   (* rw port: no EFBIG, no cut *)
  (forall ms, Pm ms -> ms_svc_pending ms = Some (Z_to_bv 64 64) /\ areg ms 10 = Z_to_bv 64 fd
                       /\ areg ms 11 = Z_to_bv 64 buf /\ areg ms 12 = Z_to_bv 64 (Z.of_nat (length bs))
                       /\ ms_rom ms = seg_rom segs /\ bytes_at segs (ms_mem ms) buf bs
                       /\ K (nretA ms (with_copyins [(Z_to_bv 64 buf, length bs)] (mkEffect (len_word bs) [] [])))) ->
  (forall mo, PM mo -> fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some (FdFileA p off) /\ fs_lookup (m_fs mo) p = Some data
                       /\ KM (with_fds (fd_insert (m_fds mo) (Z_to_bv 64 fd) (FdFileA p (append_new_pos data bs off)))
                                       (with_fs (fs_set (m_fs mo) p (file_write data (len_word data) bs)) mo))) ->
  cps segs (AST segtop A Pm PM) (AST segtop A K KM).
Proof using Hwx Hsegs.
  intros A Pm PM K KM fd buf bs p off data Hfd Hn Hb0 Hbuf HKM Hpos Hcap Hm HM. apply (ast_node1 segs segtop Hwx Hsegs); [exact HKM|].
  intros ms mo Hc. pose proof (AST_off segs segtop Hsegs A Pm PM _ Hc) as HH. destruct Hc as (Hmc & HPm & HPM & _). cbn [cfg_ms cfg_model] in *.
  destruct (Hm _ HPm) as (Hsvc & Ha0 & Ha1 & Ha2 & Hrom & B & HK). destruct (HM _ HPM) as (Hlk & Hfs & HKMm).
  rewrite restrict_svc in Hsvc. rewrite restrict_areg in Ha0, Ha1, Ha2. rewrite restrict_mem in B.
  change (ms_rom (restrict (HID A mo) ms)) with (ms_rom ms) in Hrom.
  destruct (bytes_at_restrict segs _ HH _ _ _ B) as [Bf Hvis].
  exists (Z_to_bv 64 64). split; [exact Hsvc|]. intros tail _.
  destruct (write_src_facts (segs ++ tail) (set_rom (seg_rom (segs ++ tail)) ms) fd buf bs Hfd Hn Hb0 Hbuf Ha0 Ha1 Ha2
              eq_refl (bytes_at_app_tail segs tail _ _ _ Bf)) as (Hsp & Hcnt & Hacc & Hrg & H0 & Hsrc & Hne).
  exists (with_copyins [(Z_to_bv 64 buf, length bs)] (mkEffect (len_word bs) [] [])),
    (with_fds (fd_insert (m_fds mo) (Z_to_bv 64 fd) (FdFileA p (append_new_pos data bs off)))
              (with_fs (fs_set (m_fs mo) p (file_write data (len_word data) bs)) mo)).
  split.
  { intros r. rewrite Hsp.
    (* RelSpecF.append_count is the count and append_efbigb is false (no
       append size cap), so both hold by computation *)
    assert (Hac : append_count data (Z_to_bv 64 (Z.of_nat (length bs))) = Z_to_bv 64 (Z.of_nat (length bs)))
      by reflexivity.
    assert (Hfb : append_efbigb data (Z_to_bv 64 (Z.of_nat (length bs))) = false) by reflexivity.
    pose proof (write_filea_outcome _ _ _ _ _ r p off data bs Hlk Hfs Hrg H0 Hacc
                  ltac:(rewrite Hac; exact Hsrc) Hne) as R.
    rewrite Hcnt, Hpos, Hfb in R. exact R. }
  split; [repeat split; reflexivity|]. split; [apply io_eff_copyins, io_eff_mkEffect|]. split; [|split; assumption].
  unfold syscall_effect_accesses. cbn [eff_copyins eff_writes with_copyins app write_accesses].
  apply ranges_avoid_cons; [|apply ranges_avoid_nil'].
  apply (range_avoids_of_visible _ buf (length bs)); [lia| lia|].
  intros i Hi. apply Hvis. exact Hi.
Qed.

End RulesW.
