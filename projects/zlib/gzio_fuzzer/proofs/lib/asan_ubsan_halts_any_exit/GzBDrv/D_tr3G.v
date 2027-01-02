(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the stack floor raised to the 0x5D0000 bytes below sp that the launch guarantees ([STACK_GAP])). *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_atpointer/proofs/lib/B/D_tr3.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and addresses changed; 119 of its 202 lines of code are new or changed and 88 lines of the source are left out. *)
(** * GzBDrv.D_tr3G — target_run over gzio's harness: all of its calls

    A/D_tr3's [tr_later], [tr_end] and [target_run_cpsE] for gzio's harness:
    - the first call prints its line at once, the later ones only fill stdout's buffer ([tr_later_g]);
    - the file system after [n] calls is [fs_iter n fs], stdout's buffer holds [gz_lines] of the later calls;
    - the payload copy is freed as in compress ([tr_end_g], its disjointness from the input buffer now carried by
      [TCTXg]). compress's [target_run_exit_cpsE] has no counterpart: gzio's harness never exits. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Uapi.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA Nodes RzCPS NodesA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Prelim Canon Stdio Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface D_iface D_defs D_kit D_libiface D_clx D_rlkit D_trpro D_trwalk D_trdefs D_tr1 D_tr2 D_tr3.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import SoLines.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBH Require Import HarnessB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzH Require Import GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBDrv Require Import DrvT DrvDefs D_trwalkG D_tr2G.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section Tr3G.
Variable RT : rt_sig.
Variable OUT_rep : stdout_st -> mem -> Prop.
Variable ERR_rep : mem -> Prop.
Variable IO_FP : list (Z * Z).
Variable XENV : mem -> Prop.
Variable XENV_FP : list (Z * Z).
Variable LIB : mem -> Prop.
Variable rc_of : list Z -> Fs -> Z.
Variable fs_of : Fs -> Fs.
Variable FSOK : Fs -> Prop.
Hypothesis AF : art_facts RT.
Hypothesis AF_DRV : forall Σ m, ART RT Σ m -> drv_consts m.
Hypothesis MAL : malloc_contract_ok RT.
Hypothesis FRE : free_contract_ok RT.
Hypothesis FRN : free_null_contract_ok RT.
Hypothesis MCP : memcpy_icontract RT e_memcpy.
Hypothesis FUZZ : fuzz_one_g RT OUT_rep ERR_rep IO_FP LIB rc_of fs_of FSOK.
Hypothesis VPRL : vprintf_line_icontract RT OUT_rep ERR_rep IO_FP.
Hypothesis RC01 : forall d FS, rc_of d FS = 0 \/ rc_of d FS = -1.
Hypothesis FSOK_of : forall FS, FSOK FS -> FSOK (fs_of FS).
Hypothesis OUT_loc : forall so, fp_local IO_FP (OUT_rep so).
Hypothesis ERR_loc : fp_local IO_FP ERR_rep.
Hypothesis XENV_loc : fp_local XENV_FP XENV.
Hypothesis LIB_loc : fp_local LIB_FP LIB.
Hypothesis IO_img : forall x, in_ranges IO_FP x -> client_static x /\ ~ drv_cell x /\ outside LIB_FP x.
Hypothesis XENV_img : forall x, in_ranges XENV_FP x -> client_static x /\ ~ drv_cell x /\ outside IO_FP x /\ outside LIB_FP x.
Hypothesis XTR : tr_xenv XENV XENV_FP.

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, ASTK, USTACK_TOP, RT_STACK, FUZZ_STACK, FUZZ_COST, CREDIT_DRV, g_read_stage in *; lia.

Local Notation TLOOPg' := (TLOOPg RT OUT_rep ERR_rep XENV XENV_FP LIB).
Local Notation TFREEg' := (TFREEg RT OUT_rep ERR_rep XENV LIB).

(** The calls after the first: no event (each line only fills the buffer). *)
Lemma tr_later_g : forall pl n k fs L usp buf cap x0 x1 x2 x3 x4 x5 x6 x7, FSOK fs ->
  Z.to_nat k = n -> 1 <= k <= 4 -> zlength L + 3 * k <= 1000 ->
  cpsE bsegs (TLOOPg' fs pl k (so_lines_l L) usp buf cap x0 x1 x2 x3 x4 x5 x6 x7) []
    (TFREEg' (fs_iter fs_of n fs) (so_lines_l (L ++ gz_lines rc_of fs_of pl n fs)) usp buf cap x0 x1 x2 x3 x4 x5 x6 x7).
Proof using AF AF_DRV FUZZ VPRL RC01 FSOK_of OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img XTR.
  intros pl. induction n as [|n IH]; intros k fs L usp buf cap x0 x1 x2 x3 x4 x5 x6 x7 HFS Hn Hk HL; [lia|].
  set (line := dec_line (rc_of pl fs)).
  change (@nil event) with (evw 1 (emit_out (so_lines_l L) line) ++ []).
  eapply cpsE_seq;
    [apply (tr_iter_g RT OUT_rep ERR_rep IO_FP XENV XENV_FP LIB rc_of fs_of FSOK AF AF_DRV FUZZ VPRL RC01 OUT_loc ERR_loc XENV_loc
              LIB_loc IO_img XENV_img XTR fs pl k (so_lines_l L) usp buf cap x0 x1 x2 x3 x4 x5 x6 x7 HFS);
     right; exists L; split; [exact HL| reflexivity]|].
  change (emit_next (so_lines_l L) line) with (so_lines_l (L ++ line)).
  cbn [fs_iter gz_lines]. fold line.
  intros T c [(K1 & HLp)|(K1 & HF)] Hk'.
  - rewrite app_assoc in Hk'.
    apply (IH (k - 1) (fs_of fs) (L ++ line) usp buf cap x0 x1 x2 x3 x4 x5 x6 x7 (FSOK_of fs HFS) ltac:(lia) ltac:(lia));
      [| exact HLp| exact Hk'].
    pose proof (dec_line_len (rc_of pl fs) (RC01 pl fs)) as LL. fold line in LL.
    unfold zlength in *. rewrite length_app, Nat2Z.inj_add. lia.
  - assert (n = 0%nat) by lia. subst n. cbn [fs_iter gz_lines] in Hk'. rewrite app_nil_r in Hk'.
    exact (cpsE_nil bsegs _ _ (cps_refl bsegs _) T c HF Hk').
Qed.

(** D_tr3's [tr_end]: the payload copy freed, back to target_run's frame. *)
Lemma tr_end_g : forall fs so usp buf cap x0 x1 x2 x3 x4 x5 x6 x7,
  cps bsegs (TFREEg' fs so usp buf cap x0 x1 x2 x3 x4 x5 x6 x7)
            (TRET RT OUT_rep ERR_rep XENV LIB fs so usp buf cap x0 x1 x2 x3 x4 x5).
Proof using AF FRE FRN OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img.
  intros fs so usp buf cap x0 x1 x2 x3 x4 x5 x6 x7 T c HF Hk.
  destruct HF as (Σ & plen & d & owned & payload & gp & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s3 & s8 & s9 & s10 & s11
                  & t3 & t4 & t5 & t6 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & F & fc & m & HA & HT).
  pose proof HT as (ART0 & MI0 & CLX0 & FR0 & TF0 & ST0 & B16 & ULO & USP0 & SPW & LVI & LVP & DISJ & FRS & PL & PB & BD & P0 & P1
                    & CAP0 & UT0 & VS0).
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  set (lo := rt_sp0 RT Σ - ASTK) in *.
  assert (EU : bv_unsigned (Z_to_bv 64 (usp - 160)) = usp - 160) by (apply unsigned_lit; ul).
  assert (B16' : (usp - 80) mod 16 = 0)
    by (apply Z.mod_divide; [lia|]; apply Z.mod_divide in B16; [| lia]; destruct B16 as (q & ->); exists (q - 5); lia).

  assert (TAIL : forall (Σ' : rts RT) (m' : mem) (v : word) (t0' t1' t2' b1 b2 b3 b4 b5 b6 b7 t3' t4' t5' t6' : word) F'
                   (fc' : fcsr0) cf,
            ASTA RT Σ' (PMfd fds0 fs)
              (eq (MS (mkR (Z_to_bv 64 RET_FREE) (Z_to_bv 64 (usp - 160)) gp (Z_to_bv 64 TP_A) t0' t1' t2' (Z_to_bv 64 plen)
                           (Z_to_bv 64 d) v b1 b2 b3 b4 b5 b6 b7 (Z_to_bv 64 owned) s3 (Z_to_bv 64 TR_LATCH) (Z_to_bv 64 0)
                           (Z_to_bv 64 0) (Z_to_bv 64 W_M2) s8 s9 s10 s11 t3' t4' t5' t6') F' (ret_pc (Z_to_bv 64 RET_FREE)) fc' None m'
                      (seg_rom bsegs))) cf ->
            ART RT Σ' m' -> mem_inv bsegs m' -> stk bsegs m' lo (usp - 160) ->
            rt_sp0 RT Σ' = rt_sp0 RT Σ -> In (buf, cap) (rt_live RT Σ') -> rt_frames RT Σ' = [] ->
            CLX OUT_rep ERR_rep XENV LIB so m' -> agree_on (fun x => usp - 160 <= x < USTACK_TOP) m m' ->
            rz bsegs cf T).
  { intros Σ' m' v t0' t1' t2' b1 b2 b3 b4 b5 b6 b7 t3' t4' t5' t6' F' fc' cf Hc ART1 MI1 ST1 SP1 LV1 FRS1 CLX1 AG1.
    rewrite (ret_pc_even RET_FREE) in Hc by lia.
    assert (TF1 : tr_frame m' (usp - 80) (Z_to_bv 64 RET_TR) x0 x1 x2 x3 x4 x5 x6 x7).
    { apply (tr_frame_agree_nw m m' _ _ _ _ _ _ _ _ _ _ TF0); eapply agree_sub; [exact AG1|]; intros x Hx; cbv beta in *; ul. }
    pose proof (tr_free_ret_walk (usp - 80) gp (Z_to_bv 64 TP_A) t0' t1' t2' (Z_to_bv 64 plen) (Z_to_bv 64 d) v b1 b2 b3 b4 b5 b6 b7
                  (Z_to_bv 64 owned) s3 (Z_to_bv 64 TR_LATCH) (Z_to_bv 64 0) s8 s9 s10 s11 t3' t4' t5' t6' x0 x1 x2 x3 x4 x5 x6 x7 F' fc'
                  m' lo
                  ltac:(replace (usp - 80 - 80) with (usp - 160) by lia; exact ST1) ltac:(ul) ltac:(ul) B16' ltac:(ul) TF1 MI1) as W1.
    replace (usp - 80 - 80) with (usp - 160) in W1 by lia.
    lazymatch type of W1 with evt bsegs _ ?X =>
      assert (W1' : forall ms, eq X ms -> evt bsegs _ ms) by (intros ms <-; exact W1) end.
    clear W1.
    apply (cps_realizes bsegs _ _ _ _ (asta_evt RT AF Σ' _ fs _ _ W1') Hc).
    intros cf2 Hc2. apply Hk.
    destruct (ASTA_unpack RT Σ' _ _ cf2 Hc2) as (ms2 & (-> & ST2) & Hc2').
    exists Σ', gp, t0', t1', t2', b1, b2, b3, b4, b5, b6, b7, x6, x7, s8, s9, s10, s11, t3', t4', t5', t6'.
    exists c0, c1, c2, c3, c4, c5, c6, c7, F', fc', m'.
    split; [exact Hc2'|]. split; [exact ART1|]. split; [exact MI1|]. split; [exact CLX1|].
    split; [apply (main_frame_agree_nw m m' usp _ _ _ _ _ _ _ _ FR0); eapply agree_sub; [exact AG1|]; intros x Hx; cbv beta in *;
            ul|].
    rewrite SP1. split; [exact ST2|]. split; [exact B16|]. split; [exact ULO|]. split; [exact USP0|]. split; [exact SPW|].
    split; [exact LV1|]. split; [exact FRS1| exact UT0]. }
  destruct (Z.eq_dec plen 0) as [Z0|NZ].
  -
    destruct (P0 Z0) as [-> ->].
    apply (FRN Σ (PMfd fds0 fs) (Z_to_bv 64 RET_FREE) (Z_to_bv 64 (usp - 160)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 plen)
             (Z_to_bv 64 TR_EMPTY) (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 0) s3 (Z_to_bv 64 TR_LATCH) (Z_to_bv 64 0)
             (Z_to_bv 64 0) (Z_to_bv 64 W_M2) s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo); try reflexivity; try assumption.
    + apply PMfd_fdfs_only.
    + apply PMfd_mat_stable.
    + unfold call_ok. rewrite EU. split; [exact ST0|]. ul.
    + unfold unwind_ok. rewrite EU, !unsigned_lit by ul. split; [cbn; tauto|]. left. ul.
    + intros cf1 (v & Hc1).
      destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & (m1 & RS1 & (ART1 & MI1 & WM1 & ST1) & PRES1 & _) & Hc1').
      destruct RS1 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F1 & ->).
      rewrite EU in ST1, PRES1.
      apply (TAIL Σ m1 v u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 F1 fc cf1 Hc1' ART1 MI1 ST1 eq_refl); try assumption.
      * eapply TCTXg_in_buf. exact HT.
      * exact (CLX_pres_ex OUT_rep ERR_rep IO_FP XENV XENV_FP LIB OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img
                 _ m m1 _ _ _ _ _ CLX0 PRES1 WM1 ltac:(intros x Hx; lia)).
      * apply (agree_stack_pres_ex _ _ _ _ _ _ _ PRES1). ul.
  -
    pose proof (P1 ltac:(lia)) as ->.
    assert (INO : In (owned, plen) (rt_live RT Σ)) by (eapply TCTXg_in_owned; [exact HT| exact NZ]).
    pose proof (DISJ NZ) as DISJ'.
    apply (FRE Σ (PMfd fds0 fs) (Z_to_bv 64 RET_FREE) (Z_to_bv 64 (usp - 160)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 plen)
             (Z_to_bv 64 owned) (Z_to_bv 64 owned) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 owned) s3 (Z_to_bv 64 TR_LATCH) (Z_to_bv 64 0)
             (Z_to_bv 64 0) (Z_to_bv 64 W_M2) s8 s9 s10 s11 t3 t4 t5 t6 F fc m owned plen lo); try reflexivity; try assumption.
    + apply PMfd_fdfs_only.
    + apply PMfd_mat_stable.
    + unfold call_ok. rewrite EU. split; [exact ST0|]. ul.
    + unfold unwind_ok. rewrite EU, !unsigned_lit by ul. split; [cbn; tauto|]. left. ul.
    + intros cf1 (Σ1 & v & Hc1 & LV1 & FRS1 & SP1 & CR1).
      destruct (ASTA_unpack RT Σ1 _ _ cf1 Hc1) as (ms1 & (m1 & RS1 & (ART1 & MI1 & ST1) & PRES1) & Hc1').
      destruct RS1 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F1 & ->).
      rewrite EU in ST1, PRES1.
      assert (INB1 : In (buf, cap) (rt_live RT Σ1))
        by (rewrite LV1; apply In_live_remove; [eapply TCTXg_in_buf; exact HT| lia]).
      apply (TAIL Σ1 m1 v u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 F1 fc cf1 Hc1' ART1 MI1); try assumption.
      * rewrite FRS1. exact FRS.
      * exact (CLX_pres_nw OUT_rep ERR_rep IO_FP XENV XENV_FP LIB OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img _ m m1 _ _ _ CLX0
                 PRES1).
      * exact (agree_stack_pres _ _ _ _ _ PRES1).
Qed.

(** target_run over gzio's harness: the first call's line, then the others into the buffer, back to its frame at the
    file system the calls leave. *)
Theorem target_run_cpsE_g : forall fs (Σ : rts RT) (usp buf cap cp L pp plen : Z) (c0b : byte) (payload : list byte)
    (gp t0 t1 t2 a4 a5 a6 a7 x0 x1 x2 x3 x4 x5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (c0 c1 c2 c3 c4 c5 c6 c7 : word)
    (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  FSOK fs ->
  TPRE RT OUT_rep ERR_rep XENV LIB Σ usp buf cap cp L pp plen c0b payload c0 c1 c2 c3 c4 c5 c6 c7 m ->
  cpsE bsegs (ASTA RT Σ (PMfd fds0 fs)
               (eq (entry_st (Z_to_bv 64 0x862a4) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 x0 x1
                     (Z_to_bv 64 cp) (Z_to_bv 64 L) (Z_to_bv 64 pp) (Z_to_bv 64 plen) a4 a5 a6 a7 x2 x3 x4 x5 s6 s7 s8 s9 s10 s11
                     t3 t4 t5 t6 F fc e_target_run m)))
    (evw 1 (dec_line (rc_of (map bv_unsigned payload) fs)))
    (TRET RT OUT_rep ERR_rep XENV LIB (fs_iter fs_of (Z.to_nat (tr_calls L c0b)) fs)
       (so_lines_l (gz_lines rc_of fs_of (map bv_unsigned payload) (Z.to_nat (tr_calls L c0b) - 1) (fs_of fs)))
       usp buf cap x0 x1 x2 x3 x4 x5).
Proof using AF AF_DRV MAL FRE FRN MCP FUZZ VPRL RC01 FSOK_of OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img XTR.
  intros fs Σ usp buf cap cp L pp plen c0b payload gp t0 t1 t2 a4 a5 a6 a7 x0 x1 x2 x3 x4 x5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    c0 c1 c2 c3 c4 c5 c6 c7 F fc m HFS HP.
  pose proof (tr_calls_range L c0b) as TCR.
  set (pl := map bv_unsigned payload).
  set (k := tr_calls L c0b) in *.
  eapply cps_cpsE; [exact (tr_start RT OUT_rep ERR_rep IO_FP XENV XENV_FP LIB fs AF AF_DRV MAL MCP OUT_loc ERR_loc XENV_loc LIB_loc
                              IO_img XENV_img XTR Σ usp buf cap cp L pp plen c0b payload gp t0 t1 t2 a4 a5 a6 a7 x0 x1 x2 x3 x4 x5
                              s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 c0 c1 c2 c3 c4 c5 c6 c7 F fc m HP)|].
  intros T c HL0 Hk0.
  pose proof (TLOOPg_of RT OUT_rep ERR_rep XENV XENV_FP LIB AF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HL0) as HL. clear HL0.
  fold pl in HL. fold k in HL.
  set (line := dec_line (rc_of pl fs)) in *.
  replace (evw 1 line) with (evw 1 (emit_out stdout_init line) ++ []) by (rewrite app_nil_r; reflexivity).
  revert T c HL Hk0.
  eapply cpsE_seq;
    [apply (tr_iter_g RT OUT_rep ERR_rep IO_FP XENV XENV_FP LIB rc_of fs_of FSOK AF AF_DRV FUZZ VPRL RC01 OUT_loc ERR_loc XENV_loc
              LIB_loc IO_img XENV_img XTR fs pl k stdout_init usp buf cap x0 x1 x2 x3 x4 x5 s6 s7 HFS); left; reflexivity|].
  change (emit_next stdout_init line) with (so_lines_l []).
  intros T c [(K1 & HL)|(K1 & HF)] Hk.
  - assert (EK : Z.to_nat k = S (Z.to_nat (k - 1))) by lia.
    rewrite EK in Hk. cbn [fs_iter] in Hk. replace (S (Z.to_nat (k - 1)) - 1)%nat with (Z.to_nat (k - 1)) in Hk by lia.
    apply (tr_later_g pl (Z.to_nat (k - 1)) (k - 1) (fs_of fs) [] usp buf cap x0 x1 x2 x3 x4 x5 s6 s7 (FSOK_of fs HFS) eq_refl
             ltac:(lia) ltac:(unfold zlength; cbn [length Z.of_nat]; lia) T c HL).
    intros c' Hc'. cbn [app] in Hc'.
    exact (tr_end_g _ _ usp buf cap x0 x1 x2 x3 x4 x5 s6 s7 T c' Hc' Hk).
  - rewrite K1 in Hk. cbn [Z.to_nat Pos.to_nat fs_iter gz_lines Nat.sub] in Hk.
    exact (cpsE_nil bsegs _ _ (tr_end_g (fs_of fs) (so_lines_l []) usp buf cap x0 x1 x2 x3 x4 x5 s6 s7) T c HF Hk).
Qed.

End Tr3G.
