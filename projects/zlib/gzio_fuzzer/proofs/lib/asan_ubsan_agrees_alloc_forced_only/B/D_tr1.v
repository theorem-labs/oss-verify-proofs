(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (STACK_SPAN as the guaranteed stack span). *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/D_tr1.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 108 of its 219 lines of code are new or changed and 483 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/D_tr1.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Uapi.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA Nodes RzCPS NodesA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Canon Stdio Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface D_iface D_defs D_kit D_libiface D_clx D_rlkit D_trpro D_trwalk D_trdefs X_atexit X_atx D_cost.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma tr_calls_range : forall L c0, 1 <= tr_calls L c0 <= 4.
Proof.
  intros L c0. unfold tr_calls. destruct (L =? 0); [lia|].
  change 3 with (Z.ones 2). rewrite Z.land_ones by lia. pose proof (Z.mod_pos_bound (bv_unsigned c0) (2^2) ltac:(lia)). lia.
Qed.

Section Tr1.
Variable RT : rt_sig.
Variable OUT_rep : stdout_st -> mem -> Prop.
Variable ERR_rep : mem -> Prop.
Variable IO_FP : list (Z * Z).
Variable XENV : mem -> Prop.
Variable XENV_FP : list (Z * Z).
Variable LIB : mem -> Prop.
Variable fs : Fs.
Hypothesis AF : art_facts RT.
Hypothesis AF_DRV : forall Σ m, ART RT Σ m -> drv_consts m.
Hypothesis MAL : malloc_contract_ok RT.
Hypothesis MCP : memcpy_icontract RT e_memcpy.
Hypothesis OUT_loc : forall so, fp_local IO_FP (OUT_rep so).
Hypothesis ERR_loc : fp_local IO_FP ERR_rep.
Hypothesis XENV_loc : fp_local XENV_FP XENV.
Hypothesis LIB_loc : fp_local LIB_FP LIB.
Hypothesis IO_img : forall x, in_ranges IO_FP x -> client_static x /\ ~ drv_cell x /\ outside LIB_FP x.
Hypothesis XENV_img : forall x, in_ranges XENV_FP x -> client_static x /\ ~ drv_cell x /\ outside IO_FP x /\ outside LIB_FP x.

Hypothesis XTR : tr_xenv XENV XENV_FP.

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, ASTK, USTACK_TOP, RT_STACK, FUZZ_STACK, FUZZ_COST, CREDIT_DRV, g_read_stage in *; lia.

Definition TPRE (Σ : rts RT) (usp buf cap cp L pp plen : Z) (c0b : byte) (payload : list byte)
    (c0 c1 c2 c3 c4 c5 c6 c7 : word) (m : mem) : Prop :=
  ART RT Σ m /\ mem_inv bsegs m /\ CLX OUT_rep ERR_rep XENV LIB stdout_init m /\ main_frame m usp c0 c1 c2 c3 c4 c5 c6 c7
  /\ stk bsegs m (rt_sp0 RT Σ - ASTK) (usp - 80)
  /\ usp mod 16 = 0 /\ rt_sp0 RT Σ - ASTK + 0x100000 <= usp /\ usp <= rt_sp0 RT Σ /\ 0x7fff80000000 <= rt_sp0 RT Σ
  /\ rt_live RT Σ = [(buf, cap)] /\ rt_frames RT Σ = [] /\ CREDIT_DRV - loop_cost cap <= rt_credit RT Σ /\ cap <= 67108864
  /\ buf <= cp /\ cp + 1 <= buf + cap /\ (0 < L -> bytes_at bsegs m cp [c0b]) /\ 0 <= L < 32768
  /\ buf <= pp /\ pp + plen <= buf + cap /\ bytes_at bsegs m pp payload /\ plen = Z.of_nat (length payload) /\ plen < 2^26
  /\ usp + 16 <= USTACK_TOP /\ rt_vsh RT Σ = [].

Theorem tr_start : forall (Σ : rts RT) (usp buf cap cp L pp plen : Z) (c0b : byte) (payload : list byte)
    (gp t0 t1 t2 a4 a5 a6 a7 x0 x1 x2 x3 x4 x5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (c0 c1 c2 c3 c4 c5 c6 c7 : word)
    (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  TPRE Σ usp buf cap cp L pp plen c0b payload c0 c1 c2 c3 c4 c5 c6 c7 m ->
  cps bsegs (ASTA RT Σ (PMfd fds0 fs)
               (eq (entry_st (Z_to_bv 64 RET_TR) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 x0 x1
                     (Z_to_bv 64 cp) (Z_to_bv 64 L) (Z_to_bv 64 pp) (Z_to_bv 64 plen) a4 a5 a6 a7 x2 x3 x4 x5 s6 s7 s8 s9 s10 s11
                     t3 t4 t5 t6 F fc e_target_run m)))
    (TLOOP RT OUT_rep ERR_rep XENV XENV_FP LIB fs (map bv_unsigned payload) (tr_calls L c0b) stdout_init usp buf cap
       x0 x1 x2 x3 x4 x5 s6 s7).
Proof using AF AF_DRV MAL MCP OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img XTR.
  intros Σ usp buf cap cp L pp plen c0b payload gp t0 t1 t2 a4 a5 a6 a7 x0 x1 x2 x3 x4 x5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    c0 c1 c2 c3 c4 c5 c6 c7 F fc m HP T c HA Hk.
  destruct HP as (ART0 & MI0 & CLX0 & FR0 & ST0 & B16 & ULO & USP0 & SPW & LV & FRS & CR & CAPB & Hcp1 & Hcp2 & HC0 & HL
                  & Hpp1 & Hpp2 & BP & PL & PB & UT0 & VS0).
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  assert (INB : In (buf, cap) (rt_live RT Σ)) by (rewrite LV; left; reflexivity).
  pose proof (af_live_range RT AF Σ m buf cap ART0 INB) as (PR1 & PR2 & PR3).
  pose proof (AF_DRV Σ m ART0) as (_ & _ & GI & _).
  pose proof CLX0 as (_ & _ & X0 & _).
  pose proof (tr_calls_range L c0b) as TCR.
  pose proof XTR as ((TRI & XATX) & XINCB & XRES & INFP).
  set (lo := rt_sp0 RT Σ - ASTK) in *.
  assert (EU : bv_unsigned (Z_to_bv 64 (usp - 80)) = usp - 80) by (apply unsigned_lit; ul).
  assert (B16' : (usp - 80) mod 16 = 0) by (apply Z.mod_divide; [lia|]; apply Z.mod_divide in B16; [| lia]; destruct B16 as (q & ->); exists (q - 5); lia).
  assert (CSEG : SEGTOP_A <= cp \/ cp + 1 <= 0x10000) by (destruct PR3; [right| left]; lia).
  assert (PLNN : 0 <= plen) by lia.

  pose proof (TRI (usp - 80) lo cp L pp plen (Z_to_bv 64 RET_TR) gp (Z_to_bv 64 TP_A) t0 t1 t2 x0 x1 a4 a5 a6 a7 x2 x3 x4 x5 s6 s7
                s8 s9 s10 s11 t3 t4 t5 t6 F fc m ST0 ltac:(ul) ltac:(ul) B16' ltac:(ul) ltac:(ul) HL ltac:(ul) ltac:(lia) X0 GI MI0) as W0.
  lazymatch type of W0 with evt bsegs _ ?X =>
    assert (W0' : forall ms, eq X ms -> evt bsegs _ ms) by (intros ms <-; exact W0) end.
  clear W0.
  apply (cps_realizes bsegs _ _ _ c (asta_evt RT AF Σ _ fs _ _ W0') HA).
  intros cf0 Hc0.
  destruct (ASTA_unpack RT Σ _ _ cf0 Hc0) as (ms0 & (ra' & a0' & a1' & a2' & a3' & m1 & -> & MU1 & WM1 & MI1 & TF1 & ST1 & X1 & AT1) & Hc0').
  assert (ATC : forall x, in_ranges ATX_FP x -> client_static x) by (intros x Hx; exact (proj1 (XENV_img _ (XATX _ Hx)))).
  assert (ART1 : ART RT Σ m1).
  { apply (af_frame RT AF Σ m m1 (usp - 80 - 128) ART0); [ul| |exact WM1].
    intros a Ha. apply MU1. cbn [outside]. split; [intros Hin; apply Ha; left; ul|].
    apply outside_of_not_in_ranges'. intros Hin. apply Ha. right; left. exact (proj1 (XENV_img _ Hin)). }
  assert (CLX1 : CLX OUT_rep ERR_rep XENV LIB stdout_init m1)
    by exact (CLX_xcall OUT_rep ERR_rep IO_FP XENV XENV_FP LIB OUT_loc ERR_loc LIB_loc IO_img XENV_img stdout_init m m1 _ _ CLX0 MU1 WM1 ltac:(ul) X1).
  assert (AGM1 : agree_on (fun x => usp - 80 <= x < USTACK_TOP) m m1).
  { apply (agree_of_munch _ _ _ _ MU1). intros x Hx. cbn [outside]. split; [lia|].
    apply outside_of_not_in_ranges'. intros Hin. pose proof (client_static_range _ (proj1 (XENV_img _ Hin))). ul. }
  assert (FR1 : main_frame m1 usp c0 c1 c2 c3 c4 c5 c6 c7).
  { apply (main_frame_agree m m1 usp _ _ _ _ _ _ _ _ FR0); [| exact WM1]. eapply agree_sub; [exact AGM1|]. intros x Hx; cbv beta in *; ul. }
  assert (AGC : forall x, buf <= x < buf + cap -> outside ((usp - 80 - 128, usp - 80) :: XENV_FP) x).
  { intros x Hx. cbn [outside]. split; [ul|]. apply outside_of_not_in_ranges'. intros Hin.
    pose proof (client_static_range _ (proj1 (XENV_img _ Hin))). destruct PR3; ul. }
  assert (HC1 : 0 < L -> bytes_at bsegs m1 cp [c0b]).
  { intros HLp. apply (bytes_at_agree bsegs m m1 _ _ (HC0 HLp)). apply (agree_of_munch _ _ _ _ MU1). intros x Hx. apply AGC. cbn [length] in Hx. lia. }
  assert (BP1 : bytes_at bsegs m1 pp payload).
  { apply (bytes_at_agree bsegs m m1 _ _ BP). apply (agree_of_munch _ _ _ _ MU1). intros x Hx. apply AGC. rewrite <- PL in Hx. lia. }
  replace (usp - 80 - 80) with (usp - 160) in Hc0', ST1 by lia.
  destruct (Z.eq_dec plen 0) as [Z0|NZ].
  -
    destruct payload as [|b payload]; [| cbn in PL; lia]. cbn in PL. clear PL BP BP1. subst plen.
    pose proof (tr_pro_empty (usp - 160) cp L pp c0b ra' gp (Z_to_bv 64 TP_A) t0 t1 t2 a0' a1' a2' a3' a4 a5 a6 a7 x5 s6 s7 s8 s9
                  s10 s11 t3 t4 t5 t6 F fc m1 ltac:(ul) HL CSEG HC1 MI1) as W1.
    lazymatch type of W1 with evt bsegs _ ?X =>
      assert (W1' : forall ms, eq X ms -> evt bsegs _ ms) by (intros ms <-; exact W1) end.
    clear W1.
    apply (cps_realizes bsegs _ _ _ cf0 (asta_evt RT AF Σ _ fs _ _ W1') Hc0').
    intros cf1 Hc1.
    destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & (a0x & ->) & Hc1').
    eapply (tr_enter_loop RT OUT_rep ERR_rep IO_FP XENV XENV_FP LIB fs AF OUT_loc ERR_loc LIB_loc IO_img XENV_img XTR _ (tr_calls L c0b) stdout_init Σ usp buf cap 0 TR_EMPTY 0 []); [| exact TCR
      | destruct (drv_credit_calls cap (rt_credit RT Σ) 0 (tr_calls L c0b)) as (_ & _ & G); [lia|lia|lia|lia|exact G]
      | rewrite LV; unfold FUZZ_LEAK; cbn [length]; lia| reflexivity| exact AT1| exact Hc1'| exact Hk].
    split; [exact ART1|]. split; [exact MI1|]. split; [exact CLX1|]. split; [exact FR1|]. split; [exact TF1|]. split; [exact ST1|].
    split; [exact B16|]. split; [exact ULO|]. split; [exact USP0|]. split; [exact SPW|].
    split; [exists []; split; [rewrite LV; reflexivity| intros p0 n0 []]|]. split; [exact FRS|]. split; [reflexivity|]. split; [lia|].
    split; [apply bytes_at_nil; unfold TR_EMPTY; lia|]. split; [intros _; split; reflexivity|]. split; [intros Hp; lia|]. split; [lia| split; [exact UT0| exact VS0]].
  -
    pose proof (tr_pro_copy (usp - 160) cp L pp plen c0b ra' gp (Z_to_bv 64 TP_A) t0 t1 t2 a0' a1' a2' a3' a4 a5 a6 a7 x5 s6 s7 s8 s9
                  s10 s11 t3 t4 t5 t6 F fc m1 ltac:(ul) HL ltac:(lia) CSEG HC1 MI1) as W1.
    lazymatch type of W1 with evt bsegs _ ?X =>
      assert (W1' : forall ms, eq X ms -> evt bsegs _ ms) by (intros ms <-; exact W1) end.
    clear W1.
    apply (cps_realizes bsegs _ _ _ cf0 (asta_evt RT AF Σ _ fs _ _ W1') Hc0').
    intros cf1 Hc1.
    destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & -> & Hc1').
    assert (EU2 : bv_unsigned (Z_to_bv 64 (usp - 160)) = usp - 160) by (apply unsigned_lit; ul).
    apply (MAL Σ (PMfd fds0 fs) (Z_to_bv 64 RET_MALLOC) (Z_to_bv 64 (usp - 160)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 plen)
             (Z_to_bv 64 pp) (Z_to_bv 64 plen) a1' a2' a3' a4 a5 a6 a7 (Z_to_bv 64 L) (Z_to_bv 64 cp) (Z_to_bv 64 TR_LATCH)
             (Z_to_bv 64 (tr_calls L c0b)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 plen lo); try reflexivity; try assumption.
    + apply PMfd_fdfs_only.
    + apply PMfd_mat_stable.
    + lia.
    + rewrite LV. reflexivity.
    + destruct (drv_credit_calls cap (rt_credit RT Σ) plen (tr_calls L c0b)) as (G & _ & _); [lia|lia|lia|lia|exact G].
    + unfold call_ok. rewrite EU2. split; [exact ST1|]. ul.
    + unfold unwind_ok. rewrite EU2, !unsigned_lit by ul. split; [cbn; tauto|]. left. ul.
    + intros cf2 (Σ1 & owned & Hc2 & LV1 & FRS1 & SP1 & VS1 & CR1 & Pow & Pal & Ptop).
      destruct (ASTA_unpack RT Σ1 _ _ cf2 Hc2) as (ms2 & (m2 & RS2 & (ART2 & MI2 & WM2 & ST2) & PRES2 & WR2 & ACC2) & Hc2').
      destruct RS2 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & ->).
      rewrite EU2 in ST2, PRES2.
      rewrite (ret_pc_even RET_MALLOC) in Hc2' by lia.
      assert (INO : In (owned, plen) (rt_live RT Σ1)) by (rewrite LV1; left; reflexivity).
      assert (INB1 : In (buf, cap) (rt_live RT Σ1)) by (rewrite LV1, LV; right; left; reflexivity).
      assert (DISJ : owned + plen <= buf \/ buf + cap <= owned).
      { apply (af_live_disj RT AF Σ1 m2 owned plen buf cap [] [(buf, cap)] ART2); [rewrite LV1, LV; reflexivity| left; reflexivity]. }
      pose proof (af_live_range RT AF Σ1 m2 owned plen ART2 INO) as (OR1 & OR2 & OR3).
      assert (CLX2 : CLX OUT_rep ERR_rep XENV LIB stdout_init m2) by exact (CLX_pres OUT_rep ERR_rep IO_FP XENV XENV_FP LIB OUT_loc ERR_loc
                                                                              XENV_loc LIB_loc IO_img XENV_img _ m1 m2 _ _ _ CLX1 PRES2 WM2).
      pose proof (agree_stack_pres _ _ _ _ _ PRES2) as AG2.
      assert (BP2 : bytes_at bsegs m2 pp payload).
      { apply (bytes_at_agree bsegs m1 m2 _ _ BP1). apply (agree_of_pres _ _ _ _ _ _ PRES2). intros x Hx.
        rewrite <- PL in Hx. right; right; left. exists buf, cap. split; [exact INB| lia]. }

      pose proof (tr_copy_walk (usp - 160) owned gp (Z_to_bv 64 TP_A) u0 u1 u2 (Z_to_bv 64 plen) (Z_to_bv 64 pp) b1 b2 b3 b4 b5 b6 b7
                    (Z_to_bv 64 L) (Z_to_bv 64 cp) (Z_to_bv 64 TR_LATCH) (Z_to_bv 64 (tr_calls L c0b)) s6 s7 s8 s9 s10 s11
                    u3 u4 u5 u6 F2 fc m2 ltac:(ul) MI2) as W2.
      lazymatch type of W2 with evt bsegs _ ?X =>
        assert (W2' : forall ms, eq X ms -> evt bsegs _ ms) by (intros ms <-; exact W2) end.
      clear W2.
      apply (cps_realizes bsegs _ _ _ _ (asta_evt RT AF Σ1 _ fs _ _ W2') Hc2').
      intros cf3 Hc3.
      destruct (ASTA_unpack RT Σ1 _ _ cf3 Hc3) as (ms3 & <- & Hc3').
      apply (MCP Σ1 (PMfd fds0 fs) (Z_to_bv 64 RET_MEMCPY) (Z_to_bv 64 (usp - 160)) gp (Z_to_bv 64 TP_A) u0 u1 u2 (Z_to_bv 64 plen)
               (Z_to_bv 64 pp) (Z_to_bv 64 owned) (Z_to_bv 64 pp) (Z_to_bv 64 plen) b3 b4 b5 b6 b7 (Z_to_bv 64 owned) (Z_to_bv 64 cp)
               (Z_to_bv 64 TR_LATCH) (Z_to_bv 64 (tr_calls L c0b)) s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 F2 fc m2 owned pp payload lo);
        try reflexivity; try assumption.
      * apply PMfd_fdfs_only.
      * apply PMfd_mat_stable.
      * rewrite <- PL. reflexivity.
      * ul.
      * ul.
      * lia.
      * rewrite <- PL. exact (checked_src_live RT AF Σ1 m2 _ lo buf cap pp plen ART2 INB1 ltac:(lia) ltac:(lia) ltac:(rewrite SP1; unfold lo, ASTK, STACK_WIN; lia)).
      * rewrite <- PL. exact (checked_dst_live RT AF Σ1 m2 _ owned plen owned plen ART2 INO ltac:(lia) ltac:(lia) ltac:(lia)).
      * rewrite <- PL. lia.
      * unfold call_ok. rewrite EU2, SP1. split; [exact ST2|]. ul.
      * intros cf4 Hc4.
        destruct (ASTA_unpack RT Σ1 _ _ cf4 Hc4) as (ms4 & (m3 & RS3 & (ART3 & MI3 & WM3 & ST3) & PRES3 & BS3) & Hc4').
        destruct RS3 as (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & F3 & ->).
        rewrite EU2 in ST3, PRES3. rewrite <- PL in PRES3.
        rewrite (ret_pc_even RET_MEMCPY) in Hc4' by lia.
        assert (CLX3 : CLX OUT_rep ERR_rep XENV LIB stdout_init m3)
          by exact (CLX_pres_ex OUT_rep ERR_rep IO_FP XENV XENV_FP LIB OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img
                      _ m2 m3 _ _ _ _ _ CLX2 PRES3 WM3 ltac:(intros x Hx; unfold SEGTOP_A in *; lia)).
        pose proof (agree_stack_pres_ex _ _ _ _ _ _ _ PRES3 ltac:(ul)) as AG3.

        pose proof (tr_copy_ret_walk (usp - 160) owned gp (Z_to_bv 64 TP_A) w0 w1 w2 (Z_to_bv 64 plen) (Z_to_bv 64 pp) (Z_to_bv 64 owned)
                      d1 d2 d3 d4 d5 d6 d7 (Z_to_bv 64 cp) (Z_to_bv 64 TR_LATCH) (Z_to_bv 64 (tr_calls L c0b)) s6 s7 s8 s9 s10 s11
                      w3 w4 w5 w6 F3 fc m3 MI3) as W3.
        lazymatch type of W3 with evt bsegs _ ?X =>
          assert (W3' : forall ms, eq X ms -> evt bsegs _ ms) by (intros ms <-; exact W3) end.
        clear W3.
        apply (cps_realizes bsegs _ _ _ _ (asta_evt RT AF Σ1 _ fs _ _ W3') Hc4').
        intros cf5 Hc5.
        destruct (ASTA_unpack RT Σ1 _ _ cf5 Hc5) as (ms5 & <- & Hc5').
        pose proof (wmono_trans bsegs m1 m2 m3 WM2 WM3) as WM13.
        assert (AG13 : agree_on (fun x => usp - 160 <= x < USTACK_TOP) m1 m3).
        { apply (agree_trans _ m1 m2 m3); [eapply agree_sub; [exact AG2|]; intros x Hx; cbv beta in *; lia|].
          eapply agree_sub; [exact AG3|]. intros x Hx; cbv beta in *; lia. }
        assert (AT3 : atx2 m3).
        { apply (atx2_agree m1 m3 AT1). apply (agree_trans _ m1 m2 m3).
          - apply (agree_of_pres _ _ _ _ _ _ PRES2). intros x Hx. right; left. exact (ATC _ Hx).
          - apply (agree_of_pres_ex _ _ _ _ _ _ _ _ PRES3). intros x Hx. split; [right; left; exact (ATC _ Hx)|].
            pose proof (client_static_range _ (ATC _ Hx)). unfold SEGTOP_A in *. lia. }
        eapply (tr_enter_loop RT OUT_rep ERR_rep IO_FP XENV XENV_FP LIB fs AF OUT_loc ERR_loc LIB_loc IO_img XENV_img XTR _ (tr_calls L c0b) stdout_init Σ1 usp buf cap plen owned owned payload); [| exact TCR
          | rewrite CR1; destruct (drv_credit_calls cap (rt_credit RT Σ) plen (tr_calls L c0b)) as (_ & G & _); [lia|lia|lia|lia|exact G]
          | rewrite LV1, LV; unfold FUZZ_LEAK; cbn [length]; lia| reflexivity| exact AT3| exact Hc5'| exact Hk].
        split; [exact ART3|]. split; [exact MI3|]. split; [exact CLX3|].
        split; [apply (main_frame_agree m1 m3 usp _ _ _ _ _ _ _ _ FR1); [eapply agree_sub; [exact AG13|]; intros x Hx; cbv beta in *; ul| exact WM13]|].
        split; [apply (tr_frame_agree m1 m3 _ _ _ _ _ _ _ _ _ _ TF1); [eapply agree_sub; [exact AG13|]; intros x Hx; cbv beta in *; lia| exact WM13]|].
        rewrite SP1. split; [exact ST3|].
        split; [exact B16|]. split; [exact ULO|]. split; [exact USP0|]. split; [exact SPW|].
        split; [exists []; split; [rewrite LV1, LV; unfold tr_live; rewrite (proj2 (Z.eqb_neq plen 0) NZ); reflexivity| intros p0 n0 []]|].
        split; [rewrite FRS1; exact FRS|]. split; [exact PL|]. split; [lia|]. split; [exact BS3|].
        split; [intros Hp; lia|]. split; [intros _; reflexivity|]. split; [lia| split; [exact UT0| rewrite VS1; exact VS0]].
Qed.

End Tr1.
