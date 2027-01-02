(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the reservation the system-call return clears). *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/I_read.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, addresses and numbers changed; 174 of its 231 lines of code are new or changed and 478 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/GzB/I_writeH.v of this fuzz target, with its module paths changed. *)
                                                  
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Uapi.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA Nodes RzCPS NodesA SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Canon Stdio Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import R_small R_m2s R_thread I_consts I_qck RT_iface D_iface D_defs D_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import IcptGz. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import NodesWGz. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import I_writeHw I_writeHw2 I_readH.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Open Scope Z_scope.

(* GzA/NodesWGz's [ast_write_fileA] in the model: the same rule without the append size cap premise, which its proof
   does not use (there is no -EFBIG: [append_efbigb] is false and [append_count] is the count, by computation). *)
Lemma ast_write_fileA_nc : forall segs segtop (Hwx : wx_segs_nowrap segs) (Hsegs : segs_below_b segs segtop = true)
  A Pm PM K KM fd buf bs p off data,
  3 <= fd < 2^32 -> 0 < Z.of_nat (length bs) <= 0x7ffff000 -> 0 <= buf -> buf + Z.of_nat (length bs) <= 0x800000000000 ->
  mat_stable KM -> rw_pos_einvalb off (Z.of_nat (length bs)) = false ->
  (forall ms, Pm ms -> ms_svc_pending ms = Some (Z_to_bv 64 64) /\ areg ms 10 = Z_to_bv 64 fd
                       /\ areg ms 11 = Z_to_bv 64 buf /\ areg ms 12 = Z_to_bv 64 (Z.of_nat (length bs))
                       /\ ms_rom ms = seg_rom segs /\ bytes_at segs (ms_mem ms) buf bs
                       /\ K (nretA ms (with_copyins [(Z_to_bv 64 buf, length bs)] (mkEffect (len_word bs) [] [])))) ->
  (forall mo, PM mo -> fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some (FdFileA p off) /\ fs_lookup (m_fs mo) p = Some data
                       /\ KM (with_fds (fd_insert (m_fds mo) (Z_to_bv 64 fd) (FdFileA p (append_new_pos data bs off)))
                                       (with_fs (fs_set (m_fs mo) p (file_write data (len_word data) bs)) mo))) ->
  cps segs (AST segtop A Pm PM) (AST segtop A K KM).
Proof.
  intros segs segtop Hwx Hsegs A Pm PM K KM fd buf bs p off data Hfd Hn Hb0 Hbuf HKM Hpos Hm HM.
  apply (ast_node1 segs segtop Hwx Hsegs); [exact HKM|].
  intros ms mo Hc. pose proof (AST_off segs segtop Hsegs A Pm PM _ Hc) as HH. destruct Hc as (Hmc & HPm & HPM & _).
  cbn [cfg_ms cfg_model] in *.
  destruct (Hm _ HPm) as (Hsvc & Ha0 & Ha1 & Ha2 & Hrom & B & HK). destruct (HM _ HPM) as (Hlk & Hfs & HKMm).
  rewrite restrict_svc in Hsvc. rewrite restrict_areg in Ha0, Ha1, Ha2. rewrite restrict_mem in B.
  change (ms_rom (restrict (HID A mo) ms)) with (ms_rom ms) in Hrom.
  destruct (bytes_at_restrict segs _ HH _ _ _ B) as [Bf Hvis].
  exists (Z_to_bv 64 64). split; [exact Hsvc|]. intros tail _.
  (* the rz form (GzA/NodesWGz's ast_write_fileA): the source bytes and the ROM at the run's list *)
  destruct (write_src_facts (segs ++ tail) (set_rom (seg_rom (segs ++ tail)) ms) fd buf bs Hfd Hn Hb0 Hbuf Ha0 Ha1 Ha2
              eq_refl (bytes_at_app_tail segs tail _ _ _ Bf)) as (Hsp & Hcnt & Hacc & Hrg & H0 & Hsrc & Hne).
  exists (with_copyins [(Z_to_bv 64 buf, length bs)] (mkEffect (len_word bs) [] [])),
    (with_fds (fd_insert (m_fds mo) (Z_to_bv 64 fd) (FdFileA p (append_new_pos data bs off)))
              (with_fs (fs_set (m_fs mo) p (file_write data (len_word data) bs)) mo)).
  split.
  { intros r. rewrite Hsp.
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

Section XWriteH.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis AF_WR : forall Σ m, ART RT Σ m ->
  rw_cells bsegs m g_asan_inited [C1 (Z_to_bv 8 1)] /\ ro_cells bsegs m 0xca7b8 [C8 (Z_to_bv 64 0xc727c)] /\ m2s_cells m.
Hypothesis AF_SHW : forall Σ m p n, ART RT Σ m -> 0 < n -> rng_class RT Σ p n -> qc_words m p n /\ region_in_mem p n.
Hypothesis AF_FS : forall Σ mo fs, ARTM RT Σ mo -> ARTM RT Σ (with_fs fs mo).
Hypothesis RIP : rip_stmt.

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK, kLowMemEnd, kHighShadowEnd, kHighMemEnd in *; lia.

(* the part both arms share, from the syscall's return on: the READ_RANGE check and the post *)
Lemma write_after : forall (Σ : rts RT) PMc (ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m m1 : mem) (usp fd buf : Z) (bs : list byte) (lo : Z) junk junk1 c2 (T : TSet),
  mat_stable PMc ->
  0 <= fd < 2^32 -> 0 < Z.of_nat (length bs) <= 0x7ffff000 -> 0 < buf -> buf + Z.of_nat (length bs) <= 2^47 ->
  0x7fff7f800000 <= lo -> lo + 0x10000 <= usp -> usp + 16 <= USTACK_TOP -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  ART RT Σ m -> acc bsegs m buf (Z.of_nat (length bs)) -> rng_class RT Σ buf (Z.of_nat (length bs)) ->
  munch [(usp - 2144, usp)] m m1 -> wmono bsegs m m1 -> mem_inv bsegs m1 ->
  rw_cells bsegs m1 (usp + -2128) [CB 2080 junk] ->
  rw_cells bsegs m1 (usp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  rw_cells bsegs m1 (usp + -2144) [CB 8 junk1; C8 (Z_to_bv 64 0x49590)] ->
  stk bsegs m1 lo (usp + -2144) ->
  ASTA RT Σ PMc (eq (MS (mkR (Z_to_bv 64 0xc72a4) (Z_to_bv 64 (usp + -2144)) gp tp t0 t1 t2 (Z_to_bv 64 usp) (Z_to_bv 64 buf)
                        (Z_to_bv 64 (Z.of_nat (length bs))) (Z_to_bv 64 buf) (Z_to_bv 64 (Z.of_nat (length bs)))
                        (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 64)
                        (Z_to_bv 64 (Z.of_nat (length bs))) (Z_to_bv 64 fd) (Z_to_bv 64 1) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                   F (Z_to_bv 64 0xc2730) fc None m1 (seg_rom bsegs))) c2 ->
  (forall c3, ASTA RT Σ PMc
       (fun ms => exists m', ret_st ra (Z_to_bv 64 usp) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (len_word bs) fc m' ms
          /\ rt_after RT Σ usp lo m m' /\ rt_pres (rt_live RT Σ) (rt_frames RT Σ) usp m m') c3 -> rz bsegs c3 T) ->
  rz bsegs c2 T.
Proof using AF AF_WR AF_SHW RIP.
  intros Σ PMc ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m m1 usp fd buf bs lo junk junk1 c2 T
    HPM Hfd Hn Hb0 Hbt LO0 LOR SPT LOW ART0 ACCB RCB MU1 WM1 MI1 FRb FRt FRr ST1 Hc2 Hk.
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  pose proof (af_sp0_win RT AF Σ m ART0) as SP0W.
  assert (ART1 : ART RT Σ m1).
  { apply (af_frame RT AF Σ m m1 (usp - 2304) ART0); [ul| | exact WM1].
    intros a Ha. apply MU1. cbn. split; [intros Hin; apply Ha; left; ul| exact I]. }
  destruct (AF_WR Σ m1 ART1) as (_ & _ & M2S1).
  destruct (AF_SHW Σ m1 buf (Z.of_nat (length bs)) ART1 ltac:(lia) RCB) as (QW1 & RIM1).
  assert (BSH : buf + Z.of_nat (length bs) + 8 <= 0x7fff7fff \/ 0x10007fff7fff + 16 <= buf)
    by (unfold region_in_mem, kLowMemEnd, kHighShadowEnd in RIM1; lia).
  assert (ACC1 : acc bsegs m1 buf (Z.of_nat (length bs))).
  { intros i Hi. destruct (ACCB i Hi) as (b & Hb & Hok). exists b. split; [| exact Hok].
    apply (bytes_at_agree bsegs m m1 _ _ Hb). apply (agree_of_munch _ _ _ _ MU1). intros x Hx. cbn [length] in Hx.
    cbn. unfold shad, SHB in Hx. split; [| exact I]; intros Hin; Z.div_mod_to_equations; ul. }
  assert (CHK1 : chk_ok m1 buf (Z.of_nat (length bs))) by (split; [exact ACC1| split; [exact QW1| intros _; split; [exact RIM1| lia]]]).
  pose proof (write_walkB_pos_h RIP usp fd buf (Z.of_nat (length bs)) (Z.of_nat (length bs)) ra gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
                s10 s11 t3 t4 t5 t6 F fc m1 lo junk junk1 ST1 LO0 ltac:(ul) ltac:(ul) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                CHK1 M2S1 FRr FRb FRt MI1) as W2.
  unfold write_ret_post in W2.
  lazymatch type of W2 with evt bsegs _ ?X =>
    assert (W2' : forall ms, eq X ms -> evt bsegs _ ms) by (intros ms <-; exact W2) end.
  clear W2.
  unfold ASTA in Hc2.
  apply (cps_realizes bsegs _ _ _ c2 (ast_evt bsegs SEGTOP_A asegs_wx asegs_below _ _ _ _
           (mat_stable_and _ _ (af_mat_stable RT AF Σ) HPM) W2') Hc2). intros c3 Hc3.
  apply Hk.
  destruct (ASTA_unpack RT Σ _ _ c3 Hc3) as (ms3 & (m3 & (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & ->) & MU3 & WM3 & MI3 & ST3) & Hc3').
  assert (MUT : munch [(usp - 2208, usp)] m m3).
  { apply (munch_merge_h [(usp - 2144, usp)] [(usp + -2208, usp)] _ m m1 m3 MU1 MU3). intros x Hx. cbn in Hx |- *. intuition lia. }
  eapply ASTA_conseq; [exact Hc3'|]. intros ms <-. exists m3. split.
  { do 15 eexists. reflexivity. }
  split.
  - split; [| split; [exact MI3| split; [exact (wmono_trans bsegs m m1 m3 WM1 WM3)| exact ST3]]].
    apply (af_frame RT AF Σ m m3 (usp - 2304) ART0); [ul| | exact (wmono_trans bsegs m m1 m3 WM1 WM3)].
    intros a Ha. apply MUT. cbn. split; [intros Hin; apply Ha; left; ul| exact I].
  - intros a Ha. apply MUT. cbn. split; [| exact I].
    destruct (aclient_split_h RT AF Σ m usp _ ART0 Ha); ul.
Qed.

Theorem write_fileW_ok : write_icontract_fileW RT.
Proof using AF AF_WR AF_SHW AF_FS RIP.
  intros Σ F0 fs0 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    fd buf bs p off data lo Ha0 Ha1 Ha2 Hfd Hn Hb0 Hbt BS CHK HLK HFS HGAP ART0 MI0 CALL.
  subst a0 a1 a2.
  intros T c Hc Hk.
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  pose proof (af_sp0_win RT AF Σ m ART0) as SP0W.
  destruct CALL as (ST & LOW & LOR & SPT & SPA).
  set (usp := bv_unsigned sp) in *.
  pose proof (bv_unsigned_in_range 64 sp) as USR. unfold bv_modulus in USR. change (bv_unsigned sp) with usp in USR.
  assert (ESP : sp = Z_to_bv 64 usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  rewrite ESP in Hc.
  destruct (AF_WR Σ m ART0) as (AI & RW & M2S).
  destruct CHK as (CHKa & CHKs). destruct (CHKa ltac:(lia)) as (ACCB & RCB).
  assert (LO0 : 0x7fff7f800000 <= lo) by ul.
  pose proof (write_walkA_h usp fd buf (Z.of_nat (length bs)) ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                F fc m lo ST LO0 ltac:(ul) ltac:(ul) ltac:(lia) ltac:(lia) ltac:(lia) RW AI MI0) as W1.
  lazymatch type of W1 with evt bsegs _ ?X =>
    assert (W1' : forall ms, eq X ms -> evt bsegs _ ms) by (intros ms <-; exact W1) end.
  clear W1.
  apply (cps_realizes bsegs _ _ _ c (asta_evt RT AF Σ F0 fs0 _ _ W1') Hc). intros c1 Hc1.
  destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (m1 & junk & junk1 & -> & MU1 & WM1 & MI1 & FRb & FRt & FRr & ST1) & Hc1').
  assert (BS1 : bytes_at bsegs m1 buf bs).
  { apply (bytes_at_agree bsegs m m1 _ _ BS). apply (agree_of_munch _ _ _ _ MU1). intros x Hx. cbn [length] in Hx.
    cbn. split; [| exact I]. intros Hin. destruct CHKs; ul. }
  set (msA := MSsvc (mkR (Z_to_bv 64 0xc72a4) (Z_to_bv 64 (usp + -2144)) gp tp t0 t1 t2 (Z_to_bv 64 usp)
                       (Z_to_bv 64 buf) (Z_to_bv 64 fd) (Z_to_bv 64 buf) (Z_to_bv 64 (Z.of_nat (length bs))) (Z_to_bv 64 0)
                       (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 64) (Z_to_bv 64 (Z.of_nat (length bs)))
                       (Z_to_bv 64 fd) (Z_to_bv 64 1) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 0xc272c) (Z_to_bv 64 64) fc None m1 (seg_rom bsegs)) in *.
  unfold ASTA in Hc1'.
  apply (ast_write_fileW bsegs SEGTOP_A asegs_wx asegs_below (rt_allow RT Σ) (eq msA) (fun mo => ARTM RT Σ mo /\ PMfd F0 fs0 mo)
           (fun ms => nretA msA
                  (with_copyins [(Z_to_bv 64 buf, length bs)] (mkEffect (len_word bs) [] [])) = ms)
           (fun mo => ARTM RT Σ mo /\ PMfd (fd_insert F0 (Z_to_bv 64 fd) (FdFileW p (off + len_word bs)%bv))
                                          (fs_set fs0 p (file_write data off bs)) mo)
           fd buf bs p off data); [lia| lia| lia| ul| apply (ASTA_PM_mat_stable RT AF Σ)| exact HGAP| | | exact Hc1'|].
  - intros ms <-. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [reflexivity|]. split; [exact BS1| reflexivity].
  - intros mo (HAR & HF & HF2). split; [rewrite HF; exact HLK|]. split; [rewrite HF2; exact HFS|].
    split; [apply (af_with_fds RT AF); apply AF_FS; exact HAR|]. unfold PMfd. cbn. rewrite HF, HF2. split; reflexivity.
  - intros c2 Hc2. unfold msA in Hc2.
    rewrite nretA_copyins, nretA_MSsvc_wh, mkR_set_a0, pc_bdd94 in Hc2. cbn [apply_writes apply_zeros apply_unmaps] in Hc2.
    unfold len_word in Hc2.
    apply (write_after Σ _ ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m m1 usp fd buf bs lo
             junk junk1 c2 T (PMfd_mat_stable (fd_insert F0 (Z_to_bv 64 fd) (FdFileW p (off + len_word bs)%bv))
                                              (fs_set fs0 p (file_write data off bs)))); try assumption; try lia; try ul.
    intros c3 Hc3. apply Hk. rewrite ESP. exact Hc3.
Qed.

Theorem write_fileA_nc_ok : write_icontract_fileA_nc RT.
Proof using AF AF_WR AF_SHW AF_FS RIP.
  intros Σ F0 fs0 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    fd buf bs p off data lo Ha0 Ha1 Ha2 Hfd Hn Hb0 Hbt BS CHK HLK HFS HPOS ART0 MI0 CALL.
  subst a0 a1 a2.
  intros T c Hc Hk.
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  pose proof (af_sp0_win RT AF Σ m ART0) as SP0W.
  destruct CALL as (ST & LOW & LOR & SPT & SPA).
  set (usp := bv_unsigned sp) in *.
  pose proof (bv_unsigned_in_range 64 sp) as USR. unfold bv_modulus in USR. change (bv_unsigned sp) with usp in USR.
  assert (ESP : sp = Z_to_bv 64 usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  rewrite ESP in Hc.
  destruct (AF_WR Σ m ART0) as (AI & RW & M2S).
  destruct CHK as (CHKa & CHKs). destruct (CHKa ltac:(lia)) as (ACCB & RCB).
  assert (LO0 : 0x7fff7f800000 <= lo) by ul.
  pose proof (write_walkA_h usp fd buf (Z.of_nat (length bs)) ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                F fc m lo ST LO0 ltac:(ul) ltac:(ul) ltac:(lia) ltac:(lia) ltac:(lia) RW AI MI0) as W1.
  lazymatch type of W1 with evt bsegs _ ?X =>
    assert (W1' : forall ms, eq X ms -> evt bsegs _ ms) by (intros ms <-; exact W1) end.
  clear W1.
  apply (cps_realizes bsegs _ _ _ c (asta_evt RT AF Σ F0 fs0 _ _ W1') Hc). intros c1 Hc1.
  destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (m1 & junk & junk1 & -> & MU1 & WM1 & MI1 & FRb & FRt & FRr & ST1) & Hc1').
  assert (BS1 : bytes_at bsegs m1 buf bs).
  { apply (bytes_at_agree bsegs m m1 _ _ BS). apply (agree_of_munch _ _ _ _ MU1). intros x Hx. cbn [length] in Hx.
    cbn. split; [| exact I]. intros Hin. destruct CHKs; ul. }
  set (msA := MSsvc (mkR (Z_to_bv 64 0xc72a4) (Z_to_bv 64 (usp + -2144)) gp tp t0 t1 t2 (Z_to_bv 64 usp)
                       (Z_to_bv 64 buf) (Z_to_bv 64 fd) (Z_to_bv 64 buf) (Z_to_bv 64 (Z.of_nat (length bs))) (Z_to_bv 64 0)
                       (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 64) (Z_to_bv 64 (Z.of_nat (length bs)))
                       (Z_to_bv 64 fd) (Z_to_bv 64 1) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 0xc272c) (Z_to_bv 64 64) fc None m1 (seg_rom bsegs)) in *.
  unfold ASTA in Hc1'.
  apply (ast_write_fileA_nc bsegs SEGTOP_A asegs_wx asegs_below (rt_allow RT Σ) (eq msA) (fun mo => ARTM RT Σ mo /\ PMfd F0 fs0 mo)
           (fun ms => nretA msA
                  (with_copyins [(Z_to_bv 64 buf, length bs)] (mkEffect (len_word bs) [] [])) = ms)
           (fun mo => ARTM RT Σ mo /\ PMfd (fd_insert F0 (Z_to_bv 64 fd) (FdFileA p (append_new_pos data bs off)))
                                          (fs_set fs0 p (file_write data (len_word data) bs)) mo)
           fd buf bs p off data); [lia| lia| lia| ul| apply (ASTA_PM_mat_stable RT AF Σ)| exact HPOS| | | exact Hc1'|].
  - intros ms <-. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [reflexivity|]. split; [exact BS1| reflexivity].
  - intros mo (HAR & HF & HF2). split; [rewrite HF; exact HLK|]. split; [rewrite HF2; exact HFS|].
    split; [apply (af_with_fds RT AF); apply AF_FS; exact HAR|]. unfold PMfd. cbn. rewrite HF, HF2. split; reflexivity.
  - intros c2 Hc2. unfold msA in Hc2.
    rewrite nretA_copyins, nretA_MSsvc_wh, mkR_set_a0, pc_bdd94 in Hc2. cbn [apply_writes apply_zeros apply_unmaps] in Hc2.
    unfold len_word in Hc2.
    apply (write_after Σ _ ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m m1 usp fd buf bs lo
             junk junk1 c2 T (PMfd_mat_stable (fd_insert F0 (Z_to_bv 64 fd) (FdFileA p (append_new_pos data bs off)))
                                              (fs_set fs0 p (file_write data (len_word data) bs)))); try assumption; try lia; try ul.
    intros c3 Hc3. apply Hk. rewrite ESP. exact Hc3.
Qed.

Theorem write_fileA_ok : write_icontract_fileA RT.
Proof using AF AF_WR AF_SHW AF_FS RIP.
  intros Σ F0 fs0 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    fd buf bs p off data lo Ha0 Ha1 Ha2 Hfd Hn Hb0 Hbt BS CHK HLK HFS HPOS _.
  exact (write_fileA_nc_ok Σ F0 fs0 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
           t5 t6 F fc m fd buf bs p off data lo Ha0 Ha1 Ha2 Hfd Hn Hb0 Hbt BS CHK HLK HFS HPOS).
Qed.

End XWriteH.
