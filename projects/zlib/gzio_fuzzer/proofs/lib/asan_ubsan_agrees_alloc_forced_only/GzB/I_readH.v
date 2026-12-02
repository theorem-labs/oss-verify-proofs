(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the reservation the system-call return clears). *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/I_read.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, addresses and numbers changed; 136 of its 241 lines of code are new or changed and 430 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: made from lib/asan_ubsan_halts_any_exit/GzB/I_readH.v of this fuzz target, with its module paths changed; 2 of its 242 lines of code are new or changed and 1 line of the source is left out. *)
                                                  
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Uapi.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA Nodes RzCPS NodesA SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Canon Stdio Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import R_small R_m2s R_thread I_consts I_qck RT_iface D_iface D_defs D_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import IcptGz I_readHw I_readHw2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Open Scope Z_scope.

Lemma nretA_MSsvc_wh : forall R F pc x8 fc rv m ro r ws,
  nretA (MSsvc R F pc x8 fc rv m ro) (mkEffect r ws []) = MS (bvmap_set 10 r R) F (pc + Z_to_bv 64 4)%bv fc None
    (apply_writes (apply_zeros (apply_unmaps m []) []) ws) ro.
Proof. reflexivity. Qed.

Lemma pc_bdd94 : (Z_to_bv 64 0xc272c + Z_to_bv 64 4)%bv = Z_to_bv 64 0xc2730.
Proof. reflexivity. Qed.

Lemma rng_class_sub : forall RT Σ s n k, rng_class RT Σ s n -> 0 <= k <= n -> rng_class RT Σ s k.
Proof.
  intros RT Σ s n k H Hk. destruct H as [(p & q & Hin & H1 & H2)|[(f & q & Hin & H1 & H2)|[H|H]]].
  - left. exists p, q. split; [exact Hin| lia].
  - right; left. exists f, q. split; [exact Hin| lia].
  - right; right; left. lia.
  - right; right; right. lia.
Qed.

(* A/X_open's and A/D_clx's lemmas, restated: they are restated here *)
Lemma munch_merge_h : forall (W1 W2 W : list (Z * Z)) m1 m2 m3, munch W1 m1 m2 -> munch W2 m2 m3 ->
  (forall x, outside W x -> outside W1 x /\ outside W2 x) -> munch W m1 m3.
Proof. intros W1 W2 W m1 m2 m3 H1 H2 HW x Hx. destruct (HW _ Hx) as [A B]. rewrite (H2 x B). exact (H1 x A). Qed.

Lemma client_static_range_h : forall x, client_static x -> 0x10000 <= x < SEGTOP_A.
Proof.
  intros x [(lo & hi & Hin & Hx) _]. unfold CLIENT_STATIC in Hin.
  repeat (destruct Hin as [E|Hin]; [injection E as <- <-; unfold SEGTOP_A; lia|]). destruct Hin.
Qed.

(* Lib/NodesA's [ast_read_file] in the model: the same rule without its read position premise, through Lib/RelSpec's
   [read_file_outcome_any] (the scalar file read has no position test there). *)
Lemma ast_read_file_any : forall segs segtop (Hwx : wx_segs_nowrap segs) (Hsegs : segs_below_b segs segtop = true)
  A Pm PM K KM fd buf count p off data,
  3 <= fd < 2^32 -> 0 < count <= 0x7ffff000 -> buf + count <= 0x800000000000 -> mat_stable KM ->
  let bs := file_read data off (Z_to_bv 64 count) in
  (forall ms, Pm ms -> ms_svc_pending ms = Some (Z_to_bv 64 63) /\ areg ms 10 = Z_to_bv 64 fd
                       /\ areg ms 11 = Z_to_bv 64 buf /\ areg ms 12 = Z_to_bv 64 count /\ wr_at segs (ms_mem ms) buf count
                       /\ K (nretA ms (mkEffect (len_word bs) (delivered_writes (Z_to_bv 64 buf) bs) []))) ->
  (forall mo, PM mo -> fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some (FdFile p off) /\ fs_lookup (m_fs mo) p = Some data
                       /\ KM (with_fds (fd_insert (m_fds mo) (Z_to_bv 64 fd) (FdFile p (off + len_word bs)%bv)) mo)) ->
  cps segs (AST segtop A Pm PM) (AST segtop A K KM).
Proof.
  intros segs segtop Hwx Hsegs A Pm PM K KM fd buf count p off data Hfd Hcnt Hbuf HKM bs Hm HM.
  apply (ast_node1 segs segtop Hwx Hsegs); [exact HKM|].
  intros ms mo Hc. pose proof (AST_off segs segtop Hsegs A Pm PM _ Hc) as HH. destruct Hc as (Hmc & HPm & HPM & _).
  cbn [cfg_ms cfg_model] in *.
  destruct (Hm _ HPm) as (Hsvc & Ha0 & Ha1 & Ha2 & W & HK). destruct (HM _ HPM) as (Hlk & Hfs & HKMm).
  rewrite restrict_svc in Hsvc. rewrite restrict_areg in Ha0, Ha1, Ha2. rewrite restrict_mem in W.
  destruct (wr_at_restrict segs _ HH _ _ _ W) as [Wf Hvis].
  pose proof Wf as (Hb0 & _ & _).
  assert (Hlen : Z.of_nat (length bs) <= count).
  { subst bs. rewrite file_read_unguarded, length_firstn. unfold word_to_nat. rewrite unsigned_lit by lia. lia. }
  exists (Z_to_bv 64 63). split; [exact Hsvc|]. intros tail _.
  assert (Ea : forall n, areg (set_rom (seg_rom (segs ++ tail)) ms) n = areg ms n) by (intros n; reflexivity).
  (* the rz form (Lib/NodesA's ast_read_file): the buffer's writable run lifts to the run's list *)
  assert (Wr : wr_at (segs ++ tail) (ms_mem (set_rom (seg_rom (segs ++ tail)) ms)) buf count)
    by exact (wr_at_app_tail segs tail _ _ _ Wf).
  destruct (wr_at_read_bytes_map (segs ++ tail) (set_rom (seg_rom (segs ++ tail)) ms) buf count (len_word bs) Wr) as [w Hw].
  { unfold len_word. rewrite unsigned_lit; lia. }
  exists (mkEffect (len_word bs) (delivered_writes (Z_to_bv 64 buf) bs) []),
    (with_fds (fd_insert (m_fds mo) (Z_to_bv 64 fd) (FdFile p (off + len_word bs)%bv)) mo).
  split.
  { intros r. rewrite syscall_spec_63 by reflexivity. rewrite in_a0_si, in_a1_si, in_a2_si, !Ea, Ha0, Ha1, Ha2.
    rewrite fd32_id by (rewrite unsigned_lit; lia).
    assert (Hacc : access_okb (Z_to_bv 64 buf) (bv_unsigned (Z_to_bv 64 count)) = true) by (apply access_okb_wr; unfold TASK_SIZE; lia).
    assert (Hcl : Z_to_bv 64 (rw_count_clamp (Z_to_bv 64 count)) = Z_to_bv 64 count).
    { rewrite rw_count_clamp_small by (unfold MAX_RW_COUNT; rewrite unsigned_lit; lia). apply Z_to_bv_bv_unsigned. }
    pose proof (read_file_outcome_any (Z_to_bv 64 fd) (Z_to_bv 64 buf) (Z_to_bv 64 count)
                  (sys_input (segs ++ tail) (set_rom (seg_rom (segs ++ tail)) ms) (Z_to_bv 64 63))
                  mo r p off data w Hlk Hacc Hfs) as R.
    rewrite Hcl in R. apply R. rewrite in_wmem_si. exact Hw. }
  split; [apply vm_same_with_fds|]. split; [apply io_eff_mkEffect|]. split; [|split; assumption].
  unfold syscall_effect_accesses. cbn [eff_copyins eff_writes app].
  destruct bs as [|b bs'] eqn:Ebs; cbn [delivered_writes write_accesses]; [apply ranges_avoid_nil'|].
  apply ranges_avoid_cons; [|apply ranges_avoid_nil'].
  apply (range_avoids_of_visible _ buf (length (b :: bs'))); [lia| lia|].
  intros i Hi. apply Hvis. lia.
Qed.

Section XReadH.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis AF_RD : forall Σ m, ART RT Σ m ->
  rw_cells bsegs m g_asan_inited [C1 (Z_to_bv 8 1)] /\ rw_cells bsegs m g_REAL_read [C8 (Z_to_bv 64 e_musl_read)] /\ m2s_cells m.
Hypothesis AF_SHW : forall Σ m p n, ART RT Σ m -> 0 < n -> rng_class RT Σ p n -> qc_words m p n /\ region_in_mem p n.
Hypothesis RIP : rip_stmt.

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK, kLowMemEnd, kHighShadowEnd, kHighMemEnd in *; lia.

Lemma aclient_split_h : forall Σ m usp a, ART RT Σ m -> aclient (rt_live RT Σ) (rt_frames RT Σ) usp a ->
  usp <= a \/ a < rt_sp0 RT Σ - STACK_WIN.
Proof using AF.
  intros Σ m usp a ART0 [H|[H|[H|[H|H]]]].
  - left; lia.
  - right. pose proof (client_static_range_h a H). pose proof (af_sp0_range RT AF Σ m ART0). ul.
  - right. destruct H as (p & n & Hin & Hp). pose proof (af_live_range RT AF Σ m p n ART0 Hin). lia.
  - right. destruct H as (f & k & Hin & Hf). pose proof (af_frames_range RT AF Σ m f k ART0 Hin) as (_ & H2 & _).
    unfold fs_size in *. pose proof (Z.shiftl_nonneg 64 (Z.of_nat k)) as E. lia.
  - right. destruct H as (f & k & Hin & Hf). pose proof (af_frames_range RT AF Σ m f k ART0 Hin) as (_ & H2 & _).
    pose proof (af_sp0_range RT AF Σ m ART0). pose proof (af_sp0_win RT AF Σ m ART0).
    unfold shad, SHB in Hf. unfold STACK_WIN, USTACK_TOP, SEGTOP_A in *. Z.div_mod_to_equations. lia.
Qed.

Theorem read_heap_any_ok : read_icontract_heap_any RT.
Proof using AF AF_RD AF_SHW RIP.
  intros Σ F0 fs0 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    fd buf count p off data lo Ha0 Ha1 Ha2 Hfd Hcnt Hb0 Hbt CHK HLK HFS ART0 MI0 CALL bs.
  subst a0 a1 a2.
  intros T c Hc Hk.
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  pose proof (af_sp0_win RT AF Σ m ART0) as SP0W.
  destruct CALL as (ST & LOW & LOR & SPT & SPA).
  set (usp := bv_unsigned sp) in *.
  pose proof (bv_unsigned_in_range 64 sp) as USR. unfold bv_modulus in USR. change (bv_unsigned sp) with usp in USR.
  assert (ESP : sp = Z_to_bv 64 usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  rewrite ESP in Hc.
  destruct (AF_RD Σ m ART0) as (AI & RR & M2S).
  destruct CHK as (CHKa & CHKcl & CHKwr). destruct (CHKa ltac:(lia)) as (ACCB & RCB).
  destruct (AF_SHW Σ m buf count ART0 ltac:(lia) RCB) as (_ & RIMc).
  assert (BSH : buf + count + 8 <= 0x7fff7fff \/ 0x10007fff7fff + 16 <= buf) by (unfold region_in_mem, kLowMemEnd, kHighShadowEnd in RIMc; lia).
  assert (LO0 : 0x7fff7f800000 <= lo) by ul.
  pose proof (read_walkA_h usp fd buf count ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
                ST LO0 ltac:(ul) ltac:(ul) ltac:(lia) ltac:(lia) ltac:(lia) RR AI MI0) as W1.
  lazymatch type of W1 with evt bsegs _ ?X =>
    assert (W1' : forall ms, eq X ms -> evt bsegs _ ms) by (intros ms <-; exact W1) end.
  clear W1.
  apply (cps_realizes bsegs _ _ _ c (asta_evt RT AF Σ F0 fs0 _ _ W1') Hc). intros c1 Hc1.
  destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (m1 & junk & junk1 & -> & MU1 & WM1 & MI1 & FRb & FRt & FRr & ST1) & Hc1').
  set (msA := MSsvc (mkR (Z_to_bv 64 0xc7270) (Z_to_bv 64 (usp + -2144)) gp tp t0 t1 t2 (Z_to_bv 64 usp) (Z_to_bv 64 buf)
                       (Z_to_bv 64 fd) (Z_to_bv 64 buf) (Z_to_bv 64 count) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0)
                       (Z_to_bv 64 0) (Z_to_bv 64 63) (Z_to_bv 64 count) (Z_to_bv 64 fd) (Z_to_bv 64 1) s5 s6 s7 s8 s9 s10 s11
                       t3 t4 t5 t6)
                  F (Z_to_bv 64 0xc272c) (Z_to_bv 64 63) fc None m1 (seg_rom bsegs)) in *.
  assert (WR1 : wr_at bsegs m1 buf count) by exact (wr_at_transport bsegs m m1 _ _ CHKwr WM1).
  unfold ASTA in Hc1'.
  apply (ast_read_file_any bsegs SEGTOP_A asegs_wx asegs_below (rt_allow RT Σ) (eq msA) (fun mo => ARTM RT Σ mo /\ PMfd F0 fs0 mo)
           (fun ms => nretA msA (mkEffect (len_word bs) (delivered_writes (Z_to_bv 64 buf) bs) []) = ms)
           (fun mo => ARTM RT Σ mo /\ PMfd (fd_insert F0 (Z_to_bv 64 fd) (FdFile p (off + len_word bs)%bv)) fs0 mo)
           fd buf count p off data); [lia| lia| ul| exact (ASTA_PM_mat_stable RT AF Σ _ fs0)| | | exact Hc1'|].
  - intros ms <-. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [exact WR1| reflexivity].
  - intros mo (HAR & HF & HF2). rewrite HF, HF2. split; [exact HLK|]. split; [exact HFS|].
    split; [apply (af_with_fds RT AF); exact HAR| split; [reflexivity| exact HF2]].
  - intros c2 Hc2.
    set (r := Z.of_nat (length bs)) in *.
    assert (Hr : 0 <= r <= count).
    { subst r bs. rewrite file_read_unguarded, length_firstn. unfold word_to_nat. rewrite unsigned_lit by lia. lia. }
    set (m2 := write_to_mem m1 (wa buf) bs).
    assert (EQ : nretA msA (mkEffect (len_word bs) (delivered_writes (Z_to_bv 64 buf) bs) [])
                 = MS (mkR (Z_to_bv 64 0xc7270) (Z_to_bv 64 (usp + -2144)) gp tp t0 t1 t2 (Z_to_bv 64 usp) (Z_to_bv 64 buf)
                        (Z_to_bv 64 r) (Z_to_bv 64 buf) (Z_to_bv 64 count) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0)
                        (Z_to_bv 64 0) (Z_to_bv 64 63) (Z_to_bv 64 count) (Z_to_bv 64 fd) (Z_to_bv 64 1) s5 s6 s7 s8 s9 s10 s11
                        t3 t4 t5 t6)
                   F (Z_to_bv 64 0xc2730) fc None m2 (seg_rom bsegs)).
    { unfold msA. rewrite nretA_MSsvc_wh, mkR_set_a0, pc_bdd94, apply_mem_delivered. reflexivity. }
    rewrite EQ in Hc2. clear EQ.

    (* every byte of the buffer is client memory below the interceptor's frame or above the caller's sp *)
    assert (BCL : forall i, 0 <= i < count -> usp <= buf + i \/ buf + i < rt_sp0 RT Σ - STACK_WIN).
    { intros i Hi. exact (aclient_split_h Σ m usp (buf + i) ART0 (CHKcl i Hi)). }
    assert (BS2 : bytes_at bsegs m2 buf bs) by (apply bytes_at_write_same; ul).
    assert (MU2 : munch [(buf, buf + r)] m1 m2).
    { apply munch_write; [apply munch_refl| ul| ul|]. unfold inside. cbn. lia. }
    assert (WM2 : wmono bsegs m1 m2) by (apply wmono_write, wmono_refl).
    assert (MI2 : mem_inv bsegs m2).
    { apply mem_inv_store; [exact MI1|]. rewrite <- (Z.add_0_r buf). apply (wr_at_store_ok bsegs m1 _ count 0 _ WR1); lia. }

    assert (MU12 : munch [(usp - 2144, usp); (buf, buf + r)] m m2).
    { apply (munch_merge_h [(usp - 2144, usp)] [(buf, buf + r)] _ m m1 m2 MU1 MU2).
      intros x Hx. cbn in Hx |- *. intuition lia. }
    assert (WM12 : wmono bsegs m m2) by exact (wmono_trans bsegs m m1 m2 WM1 WM2).

    (* a byte of [buf, buf + r) that is not client memory with the frame's lower sp is not in the buffer *)
    assert (BUFC : forall a : word, ~ aclient (rt_live RT Σ) (rt_frames RT Σ) (usp - 2304) (bv_unsigned a) ->
              ~ (buf <= bv_unsigned a < buf + r)).
    { intros a Ha Hin. apply Ha.
      pose proof (CHKcl (bv_unsigned a - buf) ltac:(lia)) as AC1. replace (buf + (bv_unsigned a - buf)) with (bv_unsigned a) in AC1 by lia.
      destruct AC1 as [A1|A1]; [left; ul| right; exact A1]. }

    assert (FIN : forall c3 m3 (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      ASTA RT Σ (PMfd (fd_insert F0 (Z_to_bv 64 fd) (FdFile p (off + len_word bs)%bv)) fs0)
        (eq (MS (mkR ra (Z_to_bv 64 usp) gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 r) a1' a2' a3' a4' a5' a6' a7'
                     s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') F (ret_pc ra) fc None m3 (seg_rom bsegs))) c3 ->
      munch [(usp + -2208, usp)] m2 m3 -> wmono bsegs m2 m3 -> mem_inv bsegs m3 -> stk bsegs m3 lo usp ->
      rz bsegs c3 T).
    { intros c3 m3 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' Hc3 MU3 WM3 MI3 ST3. apply Hk.
      assert (MUT : munch [(usp - 2208, usp); (buf, buf + r)] m m3).
      { apply (munch_merge_h _ [(usp + -2208, usp)] _ m m2 m3 MU12 MU3). intros x Hx. cbn in Hx |- *. intuition lia. }
      eapply ASTA_conseq; [exact Hc3|]. intros ms <-. exists m3. split.
      { rewrite ESP. do 15 eexists. reflexivity. }
      split; [split; [| split; [exact MI3| split; [exact (wmono_trans bsegs m m2 m3 WM12 WM3)| exact ST3]]]|].
      - apply (af_frame RT AF Σ m m3 (usp - 2304) ART0); [ul| | exact (wmono_trans bsegs m m2 m3 WM12 WM3)].
        intros a Ha. apply MUT. cbn. split; [intros Hin; apply Ha; left; ul|]. split; [| exact I].
        exact (BUFC a Ha).
      - split.
        + intros a Ha Hout. apply MUT. cbn in Hout |- *. split; [| exact Hout].
          destruct (aclient_split_h Σ m usp _ ART0 Ha); ul.
        + apply (bytes_at_agree bsegs m2 m3 _ _ BS2). apply (agree_of_munch _ _ _ _ MU3). intros x Hx. cbn [length] in Hx.
          cbn. split; [| exact I]. intros Hin. destruct (BCL (x - buf) ltac:(lia)); ul. }

    assert (AG2 : agree_on (fun x => usp - 2144 <= x < usp) m1 m2).
    { apply (agree_of_munch _ _ _ _ MU2). intros x Hx. cbn. split; [| exact I]. intros Hin.
      destruct (BCL (x - buf) ltac:(lia)); ul. }
    pose proof (rw_cells_agree bsegs m1 m2 _ _ FRr ltac:(apply (agree_sub _ _ _ _ AG2); intros x Hx; cbn in Hx; lia) WM2) as FRr2.
    pose proof (rw_cells_agree bsegs m1 m2 _ _ FRb ltac:(apply (agree_sub _ _ _ _ AG2); intros x Hx; cbn in Hx; lia) WM2) as FRb2.
    pose proof (rw_cells_agree bsegs m1 m2 _ _ FRt ltac:(apply (agree_sub _ _ _ _ AG2); intros x Hx; cbn in Hx; lia) WM2) as FRt2.
    assert (ST2 : stk bsegs m2 lo (usp + -2144)) by (apply stk_write; [exact ST1| ul| ul]).
    destruct (Z.eq_dec r 0) as [R0|R0].
    + (* end of file *)
      rewrite R0 in Hc2.
      pose proof (read_walkB_eof_h usp fd buf count ra gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m2 lo junk junk1
                    ST2 LO0 ltac:(ul) ltac:(ul) ltac:(lia) ltac:(lia) ltac:(lia) FRr2 FRb2 FRt2 MI2) as W2.
      lazymatch type of W2 with evt bsegs _ ?X =>
        assert (W2' : forall ms, eq X ms -> evt bsegs _ ms) by (intros ms <-; exact W2) end.
      clear W2.
      apply (cps_realizes bsegs _ _ _ c2 (asta_evt RT AF Σ _ fs0 _ _ W2') Hc2). intros c3 Hc3.
      destruct (ASTA_unpack RT Σ _ _ c3 Hc3) as (ms3 & ((t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & ->) & ST3) & Hc3').
      rewrite <- R0 in Hc3'.
      exact (FIN c3 m2 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' Hc3' (munch_refl _ _) (wmono_refl bsegs _) MI2 ST3).
    + (* r >= 1 bytes read: the WRITE_RANGE check over them, at m2 *)
      assert (ART2 : ART RT Σ m2).
      { apply (af_frame RT AF Σ m m2 (usp - 2304) ART0); [ul| | exact WM12].
        intros a Ha. apply MU12. cbn. split; [intros Hin; apply Ha; left; ul|]. split; [| exact I].
        exact (BUFC a Ha). }
      destruct (AF_RD Σ m2 ART2) as (_ & _ & M2S2).
      destruct (AF_SHW Σ m2 buf r ART2 ltac:(lia) (rng_class_sub RT Σ buf count r RCB ltac:(lia))) as (QW2 & RIM2).
      assert (ACC2 : acc bsegs m2 buf r).
      { intros i Hi. destruct (ACCB i ltac:(lia)) as (b & Hb & Hok). exists b. split; [| exact Hok].
        apply (bytes_at_agree bsegs m m2 _ _ Hb). apply (agree_of_munch _ _ _ _ MU12). intros x Hx. cbn [length] in Hx.
        cbn. unfold shad, SHB in Hx. split; [| split; [| exact I]]; intros Hin; Z.div_mod_to_equations; ul. }
      assert (CHK2 : chk_ok m2 buf r) by (split; [exact ACC2| split; [exact QW2| intros _; split; [exact RIM2| lia]]]).
      pose proof (read_walkB_pos_h RIP usp fd buf count r ra gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m2 lo
                    junk junk1 ST2 LO0 ltac:(ul) ltac:(ul) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                    CHK2 M2S2 FRr2 FRb2 FRt2 MI2) as W2.
      unfold read_ret_post in W2.
      lazymatch type of W2 with evt bsegs _ ?X =>
        assert (W2' : forall ms, eq X ms -> evt bsegs _ ms) by (intros ms <-; exact W2) end.
      clear W2.
      apply (cps_realizes bsegs _ _ _ c2 (asta_evt RT AF Σ _ fs0 _ _ W2') Hc2). intros c3 Hc3.
      destruct (ASTA_unpack RT Σ _ _ c3 Hc3) as (ms3 & (m3 & (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & ->) & MU3 & WM3 & MI3 & ST3) & Hc3').
      exact (FIN c3 m3 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' Hc3' MU3 WM3 MI3 ST3).
Qed.

Theorem read_heap_ok : read_icontract_heap RT.
Proof using AF AF_RD AF_SHW RIP.
  intros Σ F0 fs0 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    fd buf count p off data lo Ha0 Ha1 Ha2 Hfd Hcnt Hb0 Hbt CHK HLK HFS _.
  exact (read_heap_any_ok Σ F0 fs0 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
           t5 t6 F fc m fd buf count p off data lo Ha0 Ha1 Ha2 Hfd Hcnt Hb0 Hbt CHK HLK HFS).
Qed.

End XReadH.
