(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (usp + 16 <= USTACK_TOP is now derived from the 16-byte alignment of usp, since the argument strings may end eight bytes below the stack top; the stack floor lo is rt_sp0 - STACK_WOK, the part of the stack mapping the launch writes, instead of rt_sp0 - STACK_WIN, and the close contract's premise rt_sp0 - STACK_WIN <= lo is proved by win_le_wok). *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/punycode/proofs/lib/B/D_file4.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and addresses changed; 117 of its 261 lines of code are new or changed and 99 lines of the source are left out. *)
(** * GzBDrv.D_file4G — the driver after reading its input, over gzio's harness

    A/D_file4's [done_cpsE] on [gz_file_trace]: the input's close, the header checks (compress's walks: the short and
    overrun messages exit at the initial file system), and for a good header target_run's calls of gzio's harness
    (GzBDrv/D_tr3G), the return through main and the exit flush of the buffered lines at the file system the calls
    leave (GzBDrv/D_file3G). compress's harness-exit branch has no counterpart. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Uapi.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA Nodes RzCPS NodesA Image.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Prelim Canon Stdio Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface D_iface D_defs D_kit D_libiface D_clx D_rlkit D_loopdefs D_hdr D_trpro D_trwalk D_trdefs D_tr1 D_tr3 D_file3 D_file4.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import SoLines.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzH Require Import GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBDrv Require Import DrvT DrvDefs D_tr2G D_tr3G D_file3G.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Open Scope Z_scope.

Section File4G.
Variable RT : rt_sig.
Variable OUT_rep : stdout_st -> mem -> Prop.
Variable ERR_rep : mem -> Prop.
Variable IO_FP : list (Z * Z).
Variable XENV : mem -> Prop.
Variable XENV_FP : list (Z * Z).
Variable LIB : mem -> Prop.
Variable argvb : list (list byte).
Variable fs : Fs.
Variable data : list byte.
Variable rc_of : list Z -> Fs -> Z.
Variable fs_of : Fs -> Fs.
Variable FSOK : Fs -> Prop.
Hypothesis AF : art_facts RT.
Hypothesis AF_DRV : forall Σ m, ART RT Σ m -> drv_consts m.
Hypothesis CLS : close_contract RT.
Hypothesis MAL : malloc_contract_ok RT.
Hypothesis FRE : free_contract_ok RT.
Hypothesis FRN : free_null_contract_ok RT.
Hypothesis MCP : memcpy_icontract RT e_memcpy.
Hypothesis FWR : fwrite_stderr_icontract RT OUT_rep ERR_rep IO_FP.
Hypothesis FUZZ : fuzz_one_g RT OUT_rep ERR_rep IO_FP LIB rc_of fs_of FSOK.
Hypothesis VPRL : vprintf_line_icontract RT OUT_rep ERR_rep IO_FP.
Hypothesis EXC : exit_contract RT XENV OUT_rep ERR_rep.
Hypothesis EXCL : exit_contract_l RT OUT_rep ERR_rep XENV.
Hypothesis RC01 : forall d FS, rc_of d FS = 0 \/ rc_of d FS = -1.
Hypothesis FSOK_of : forall FS, FSOK FS -> FSOK (fs_of FS).
Hypothesis OUT_loc : forall so, fp_local IO_FP (OUT_rep so).
Hypothesis ERR_loc : fp_local IO_FP ERR_rep.
Hypothesis XENV_loc : fp_local XENV_FP XENV.
Hypothesis LIB_loc : fp_local LIB_FP LIB.
Hypothesis IO_img : forall x, in_ranges IO_FP x -> client_static x /\ ~ drv_cell x /\ outside LIB_FP x.
Hypothesis XENV_img : forall x, in_ranges XENV_FP x -> client_static x /\ ~ drv_cell x /\ outside IO_FP x /\ outside LIB_FP x.
Hypothesis XTR : tr_xenv XENV XENV_FP.

Local Notation gft d := (gz_file_trace rc_of fs_of d fs).

Lemma gft_short : forall (dd : list byte), Z.of_nat (length dd) < 6 -> gft (map bv_unsigned dd) = (mkCT 2 msg_short_hdr 2, fs).
Proof.
  intros dd H. unfold gz_file_trace, zlength. rewrite length_map.
  rewrite (proj2 (Z.leb_gt _ _)) by lia. rewrite (proj2 (Z.ltb_lt _ _)) by lia. reflexivity.
Qed.

Lemma gft_over : forall (d0 d1 : byte) (rest : list byte), 6 <= Z.of_nat (length (d0 :: d1 :: rest)) < 67108864 ->
  Z.of_nat (length (d0 :: d1 :: rest)) < 6 + cfgL d0 d1 ->
  gft (map bv_unsigned (d0 :: d1 :: rest)) = (mkCT 2 msg_cfg_overrun 2, fs).
Proof.
  intros d0 d1 rest H1 H2. unfold gz_file_trace, zlength. rewrite length_map, cfg_len_cons.
  rewrite (proj2 (Z.leb_gt _ _)) by lia. rewrite (proj2 (Z.ltb_ge _ _)) by lia. rewrite (proj2 (Z.ltb_lt _ _)) by lia. reflexivity.
Qed.

Lemma gft_good : forall (d0 d1 d2 : byte) (rest : list byte), Z.of_nat (length (d0 :: d1 :: d2 :: rest)) < 67108864 ->
  6 + cfgL d0 d1 <= Z.of_nat (length (d0 :: d1 :: d2 :: rest)) ->
  gft (map bv_unsigned (d0 :: d1 :: d2 :: rest))
  = (mkCTc (gz_call_chunks rc_of fs_of (payload_of (map bv_unsigned (d0 :: d1 :: d2 :: rest))) (Z.to_nat (tr_calls (cfgL d0 d1) d2)) fs)
           0,
     fs_iter fs_of (Z.to_nat (tr_calls (cfgL d0 d1) d2)) fs).
Proof.
  intros d0 d1 d2 rest H1 H2. unfold gz_file_trace, zlength. rewrite length_map, cfg_len_cons.
  rewrite (proj2 (Z.leb_gt _ _)) by lia.
  rewrite (proj2 (Z.ltb_ge _ _)) by (unfold cfgL in *; pose proof (Z.land_nonneg (bv_unsigned d0 + bv_unsigned d1 * 256) 32767); lia).
  rewrite (proj2 (Z.ltb_ge _ _)) by lia.
  replace (cfg_calls (map bv_unsigned (d0 :: d1 :: d2 :: rest))) with (Z.to_nat (tr_calls (cfgL d0 d1) d2)); [reflexivity|].
  unfold cfg_calls, tr_calls. rewrite cfg_len_cons. destruct (Z.eqb_spec (cfgL d0 d1) 0) as [E|E].
  - rewrite E. reflexivity.
  - pose proof (Z.land_nonneg (bv_unsigned d0 + bv_unsigned d1 * 256) 32767). unfold cfgL in E, H.
    rewrite (proj2 (Z.ltb_lt 0 (cfgL d0 d1))) by (unfold cfgL; lia). reflexivity.
Qed.

Lemma gz_lines_len : forall d n FS, zlength (gz_lines rc_of fs_of d n FS) <= 3 * Z.of_nat n.
Proof using RC01.
  intros d n. induction n as [|n IH]; intros FS; [cbn; unfold zlength; cbn; lia|].
  cbn [gz_lines]. pose proof (dec_line_len (rc_of d FS) (RC01 d FS)) as L1. pose proof (IH (fs_of FS)) as L2.
  unfold zlength in *. rewrite length_app, Nat2Z.inj_add, Nat2Z.inj_succ. lia.
Qed.

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, ASTK, USTACK_TOP, RT_STACK, FUZZ_STACK, FUZZ_COST, CREDIT_DRV, g_read_stage, S_SHORT, S_OVER in *;
  lia.

Theorem done_cpsE_g : FSOK fs -> Z.of_nat (length data) < 67108864 ->
  cpsE bsegs (RDONE RT OUT_rep ERR_rep XENV LIB argvb fs data)
    (evws (ct_chunks (fst (gft (map bv_unsigned data)))))
    (EXIT (snd (gft (map bv_unsigned data))) (ct_code (fst (gft (map bv_unsigned data))))).
Proof using AF AF_DRV CLS MAL FRE FRN MCP FWR FUZZ VPRL EXC EXCL RC01 FSOK_of OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img XTR.
  intros HFS Hbig T c HR Hk.
  destruct HR as (Σ & usp & ap & path & buf & cap & gp & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s8 & s9 & s10 & s11
                  & t3 & t4 & t5 & t6 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & F & fc & m & HA & HD & HLS & HBUF & Hdc & HCAP).
  pose proof HD as ((ART0 & MI0 & CLX0 & ARGV0 & FR0 & ST0 & B16 & UA & ULO & USP0) & HB & Hap & Hhi & SPW).
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  pose proof HLS as (LV & FRS & CR & USP0' & VS0).
  pose proof (cap_ok_range cap HCAP) as CAPR.
  assert (INB : In (buf, cap) (rt_live RT Σ)) by (rewrite LV; left; reflexivity).
  pose proof (af_live_range RT AF Σ m buf cap ART0 INB) as (PR1 & PR2 & PR3).
  set (lo := rt_sp0 RT Σ - ASTK) in *.
  set (n := Z.of_nat (length data)) in *.
  assert (EU : bv_unsigned (Z_to_bv 64 (usp - 80)) = usp - 80) by (apply unsigned_lit; ul).
  assert (UTOP : usp + 16 <= USTACK_TOP) by ul.

  apply (CLS Σ (FD argvb n) fs (Z_to_bv 64 0x8622c) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2)
           (Z_to_bv 64 buf) (Z_to_bv 64 3) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 path) (Z_to_bv 64 n) (Z_to_bv 64 3) (Z_to_bv 64 cap)
           (Z_to_bv 64 g_read_stage) (Z_to_bv 64 0) s8 s9 s10 s11 t3 t4 t5 t6 F fc m 3 lo); try reflexivity; try assumption.
  - lia.
  - unfold FD. rewrite fd_lookup_insert_same. discriminate.
  - rewrite EU. exact ST0.
  - rewrite EU. ul.
  - ul.
  - intros cf1 (m1 & Hc1). rewrite fd_remove_FD in Hc1.
    destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & (RS1 & (ART1 & MI1 & WM1 & ST1 & MU1)) & Hc1').
    destruct RS1 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & ->).
    rewrite EU in ST1, MU1.
    rewrite (ret_pc_even 0x8622c) in Hc1' by lia.
    assert (CLX1 : CLX OUT_rep ERR_rep XENV LIB stdout_init m1).
    { apply (CLX_munch OUT_rep ERR_rep IO_FP XENV XENV_FP LIB OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img _ m m1 _ CLX0 MU1 WM1).
      intros x Hx. cbn. split; [ul| exact I]. }
    assert (FR1 : main_frame m1 usp c0 c1 c2 c3 c4 c5 c6 c7).
    { apply (main_frame_agree m m1 usp _ _ _ _ _ _ _ _ FR0); [| exact WM1]. apply (agree_of_munch _ _ _ _ MU1).
      intros x Hx. cbn. split; [lia| exact I]. }
    assert (HBUF1 : bytes_at bsegs m1 buf data).
    { apply (bytes_at_agree bsegs m m1 _ _ HBUF). apply (agree_of_munch _ _ _ _ MU1). intros x Hx. cbn. split; [ul| exact I]. }
    assert (FC1 : FCTX RT OUT_rep ERR_rep XENV LIB Σ stdout_init usp buf cap c0 c1 c2 c3 c4 c5 c6 c7 m1).
    { split; [exact ART1|]. split; [exact MI1|]. split; [exact CLX1|]. split; [exact FR1|]. split; [exact ST1|].
      split; [exact B16|]. split; [exact ULO|]. split; [exact USP0|]. split; [exact SPW|]. split; [rewrite LV; left; reflexivity|].
      split; [exact FRS| exact UTOP]. }
    pose proof (AF_DRV Σ m1 ART1) as (SC1 & _ & _ & ACS & ACO).
    destruct (Z.ltb_spec n 6) as [SHORT|LONG].
    +
      rewrite (gft_short data SHORT) in Hk |- *. unfold mkCT in Hk |- *. cbn [fst snd ct_chunks ct_code evws] in Hk |- *.
      pose proof (hdr_short_walk usp n gp t0' t1' t2' (Z_to_bv 64 0) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 buf) (Z_to_bv 64 path)
                    (Z_to_bv 64 3) (Z_to_bv 64 cap) (Z_to_bv 64 g_read_stage) (Z_to_bv 64 0) s8 s9 s10 s11 t3' t4' t5' t6' F' fc' m1
                    ltac:(lia) SC1 MI1) as W1.
      lazymatch type of W1 with evt bsegs _ ?X =>
        assert (W1' : forall ms, eq X ms -> evt bsegs _ ms) by (intros ms <-; exact W1) end.
      clear W1.
      rewrite <- s_short_msg.
      apply (cps_realizes bsegs _ _ _ _ (asta_evt RT AF Σ fds0 fs _ _ W1') Hc1').
      intros cf2 Hc2.
      destruct (ASTA_unpack RT Σ _ _ cf2 Hc2) as (ms2 & <- & Hc2').
      rewrite <- s_short_len in Hc2'.
      exact (diag_tail_cpsE RT OUT_rep ERR_rep IO_FP XENV XENV_FP LIB fs AF AF_DRV FRE FWR EXC OUT_loc ERR_loc XENV_loc LIB_loc IO_img
               XENV_img Σ usp buf cap S_SHORT s_short gp t0' t1' t2' a4' a5' a6' a7' (Z_to_bv 64 path) (Z_to_bv 64 n) (Z_to_bv 64 3)
               (Z_to_bv 64 cap) (Z_to_bv 64 g_read_stage) (Z_to_bv 64 0) s8 s9 s10 s11 t3' t4' t5' t6' c0 c1 c2 c3 c4 c5 c6 c7 F' fc' m1
               FC1 (s_short_at m1 MI1) ltac:(rewrite s_short_len; exact ACS) ltac:(ul) ltac:(rewrite s_short_len; ul)
               ltac:(rewrite s_short_len; lia) (or_introl eq_refl) T cf2 Hc2' Hk).
    +
      destruct (list3' data ltac:(lia)) as (d0 & d1 & d2 & rest & ED). subst data.
      set (L := cfgL d0 d1) in *.
      assert (LR : 0 <= L < 32768).
      { unfold L, cfgL. change 32767 with (Z.ones 15). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. }
      destruct (Z.ltb_spec n (6 + L)) as [OVER|GOOD].
      *
        rewrite (gft_over d0 d1 (d2 :: rest) ltac:(lia) OVER) in Hk |- *. unfold mkCT in Hk |- *.
        cbn [fst snd ct_chunks ct_code evws] in Hk |- *.
        pose proof (hdr_over_walk usp buf n d0 d1 (d2 :: rest) gp t0' t1' t2' (Z_to_bv 64 0) a1' a2' a3' a4' a5' a6' a7'
                      (Z_to_bv 64 path) (Z_to_bv 64 3) (Z_to_bv 64 cap) (Z_to_bv 64 g_read_stage) (Z_to_bv 64 0) s8 s9 s10 s11
                      t3' t4' t5' t6' F' fc' m1 ltac:(lia) ltac:(lia) ltac:(ul) HBUF1 OVER SC1 MI1) as W1.
        lazymatch type of W1 with evt bsegs _ ?X =>
          assert (W1' : forall ms, eq X ms -> evt bsegs _ ms) by (intros ms <-; exact W1) end.
        clear W1.
        rewrite <- s_over_msg.
        apply (cps_realizes bsegs _ _ _ _ (asta_evt RT AF Σ fds0 fs _ _ W1') Hc1').
        intros cf2 Hc2.
        destruct (ASTA_unpack RT Σ _ _ cf2 Hc2) as (ms2 & (b0 & b1 & ->) & Hc2').
        rewrite <- s_over_len in Hc2'.
        exact (diag_tail_cpsE RT OUT_rep ERR_rep IO_FP XENV XENV_FP LIB fs AF AF_DRV FRE FWR EXC OUT_loc ERR_loc XENV_loc LIB_loc
                 IO_img XENV_img Σ usp buf cap S_OVER s_over gp t0' t1' t2' a4' a5' a6' a7' b0 (Z_to_bv 64 n) (Z_to_bv 64 3) b1
                 (Z_to_bv 64 g_read_stage) (Z_to_bv 64 0) s8 s9 s10 s11 t3' t4' t5' t6' c0 c1 c2 c3 c4 c5 c6 c7 F' fc' m1
                 FC1 (s_over_at m1 MI1) ltac:(rewrite s_over_len; exact ACO) ltac:(ul) ltac:(rewrite s_over_len; ul)
                 ltac:(rewrite s_over_len; lia) (or_intror eq_refl) T cf2 Hc2' Hk).
      *
        rewrite (gft_good d0 d1 d2 rest ltac:(lia) GOOD) in Hk |- *. rewrite payload_of_cons in Hk |- *.
        fold L in Hk |- *. cbn [fst snd ct_chunks ct_code] in Hk |- *.
        set (calls := tr_calls L d2) in *.
        pose proof (tr_calls_range L d2) as TCR. fold calls in TCR.
        pose proof (hdr_good_walk usp buf n d0 d1 (d2 :: rest) gp t0' t1' t2' (Z_to_bv 64 0) a1' a2' a3' a4' a5' a6' a7'
                      (Z_to_bv 64 path) (Z_to_bv 64 3) (Z_to_bv 64 cap) (Z_to_bv 64 g_read_stage) (Z_to_bv 64 0) s8 s9 s10 s11
                      t3' t4' t5' t6' F' fc' m1 ltac:(lia) ltac:(lia) ltac:(ul) HBUF1 eq_refl GOOD MI1) as W1.
        lazymatch type of W1 with evt bsegs _ ?X =>
          assert (W1' : forall ms, eq X ms -> evt bsegs _ ms) by (intros ms <-; exact W1) end.
        clear W1.
        apply (cps_realizes bsegs _ _ _ _ (asta_evt RT AF Σ fds0 fs _ _ W1') Hc1').
        intros cf2 Hc2.
        destruct (ASTA_unpack RT Σ _ _ cf2 Hc2) as (ms2 & (b0 & ->) & Hc2').
        fold L in Hc2'.

        set (payload := skipn (Z.to_nat (6 + L)) (d0 :: d1 :: d2 :: rest)) in *.
        assert (LPL : Z.of_nat (length payload) = n - 6 - L) by (unfold payload; rewrite length_skipn; lia).
        assert (BPL : bytes_at bsegs m1 (buf + 6 + L) payload).
        { pose proof HBUF1 as X. rewrite <- (firstn_skipn (Z.to_nat (6 + L)) (d0 :: d1 :: d2 :: rest)) in X.
          apply bytes_at_app in X. destruct X as [_ X]. rewrite length_firstn in X.
          replace (buf + Z.of_nat (Nat.min (Z.to_nat (6 + L)) (length (d0 :: d1 :: d2 :: rest)))) with (buf + 6 + L) in X by lia.
          exact X. }
        assert (BC : bytes_at bsegs m1 (buf + 2) [d2]).
        { pose proof (bytes_at_nth1 bsegs m1 buf (d0 :: d1 :: d2 :: rest) 2 d2 HBUF1 eq_refl) as X. exact X. }
        assert (HPRE : TPRE RT OUT_rep ERR_rep XENV LIB Σ usp buf cap (buf + 2) L (buf + 6 + L) (n - 6 - L) d2 payload
                         c0 c1 c2 c3 c4 c5 c6 c7 m1).
        { split; [exact ART1|]. split; [exact MI1|]. split; [exact CLX1|]. split; [exact FR1|]. split; [exact ST1|].
          split; [exact B16|]. split; [exact ULO|]. split; [exact USP0|]. split; [exact SPW|]. split; [exact LV|].
          split; [exact FRS|]. split; [exact CR|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [intros _; exact BC|].
          split; [exact LR|]. split; [lia|]. split; [lia|]. split; [exact BPL|]. split; [lia|]. split; [lia|].
          split; [exact UTOP| exact VS0]. }

        set (pl := map bv_unsigned payload) in *.
        assert (EC : gz_call_chunks rc_of fs_of pl (Z.to_nat calls) fs
                     = [(1, dec_line (rc_of pl fs)); (1, gz_lines rc_of fs_of pl (Z.to_nat calls - 1) (fs_of fs))]).
        { destruct (Z.to_nat calls) as [|k] eqn:Ek; [lia|]. cbn [gz_call_chunks]. replace (S k - 1)%nat with k by lia. reflexivity. }
        rewrite EC. cbn [evws fst snd].
        eapply rz_conseq'; [| apply t_eq_sym, t_emit_app].
        eapply (target_run_cpsE_g RT OUT_rep ERR_rep IO_FP XENV XENV_FP LIB rc_of fs_of FSOK AF AF_DRV MAL FRE FRN MCP FUZZ VPRL RC01
                  FSOK_of OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img XTR fs Σ usp buf cap (buf + 2) L (buf + 6 + L) (n - 6 - L) d2
                  payload gp t0' t1' t2' b0 a5' a6' a7' (Z_to_bv 64 (buf + 2)) (Z_to_bv 64 buf) (Z_to_bv 64 L) (Z_to_bv 64 (buf + 6 + L))
                  (Z_to_bv 64 (n - 6 - L)) (sxb d1) (Z_to_bv 64 g_read_stage) (Z_to_bv 64 0) s8 s9 s10 s11 t3' t4' t5' t6'
                  c0 c1 c2 c3 c4 c5 c6 c7 F' fc' m1 HFS HPRE); [exact Hc2'|].
        set (G := gz_lines rc_of fs_of pl (Z.to_nat calls - 1) (fs_of fs)) in *.
        intros cf3 (Σ3 & gp3 & u0 & u1 & u2 & w1 & w2 & w3 & w4 & w5 & w6 & w7 & v6 & v7 & v8 & v9 & v10 & v11 & u3 & u4 & u5 & u6
                    & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & F3 & fc3 & m3 & Hc3 & ART3 & MI3 & CLX3 & FR3 & ST3 & B16' & ULO3 & USP3
                    & SPW3 & LV3 & FRS3 & UT3).
        assert (FC3 : FCTX RT OUT_rep ERR_rep XENV LIB Σ3 (so_lines_l G) usp buf cap e0 e1 e2 e3 e4 e5 e6 e7 m3).
        { split; [exact ART3|]. split; [exact MI3|]. split; [exact CLX3|]. split; [exact FR3|]. split; [exact ST3|].
          split; [exact B16'|]. split; [exact ULO3|]. split; [exact USP3|]. split; [exact SPW3|]. split; [exact LV3|].
          split; [exact FRS3| exact UT3]. }
        assert (SH3 : so_shape_l (so_lines_l G)).
        { right. exists G. split; [| reflexivity]. unfold G. pose proof (gz_lines_len pl (Z.to_nat calls - 1) (fs_of fs)). lia. }
        change (evw 1 G) with (evw 1 (so_buf (so_lines_l G))).
        destruct (Z.ltb_spec (bv_unsigned d1) 128) as [NC|CNT].
        -- pose proof (tr_ret_walk usp d1 gp3 u0 u1 u2 (Z_to_bv 64 (buf + 2)) (Z_to_bv 64 buf) (Z_to_bv 64 0) w1 w2 w3 w4 w5 w6 w7
                         (Z_to_bv 64 L) (Z_to_bv 64 (buf + 6 + L)) (Z_to_bv 64 (n - 6 - L)) v6 v7 v8 v9 v10 v11 u3 u4 u5 u6 F3 fc3 m3
                         NC MI3) as W3.
           lazymatch type of W3 with evt bsegs _ ?X =>
             assert (W3' : forall ms, eq X ms -> evt bsegs _ ms) by (intros ms <-; exact W3) end.
           clear W3.
           apply (cps_realizes bsegs _ _ _ _ (asta_evt RT AF Σ3 fds0 _ _ _ W3') Hc3).
           intros cf4 Hc4.
           destruct (ASTA_unpack RT Σ3 _ _ cf4 Hc4) as (ms4 & <- & Hc4').
           exact (ret_tail_cpsE_g RT OUT_rep ERR_rep IO_FP XENV XENV_FP LIB (fs_iter fs_of (Z.to_nat calls) fs) AF AF_DRV FRE EXCL
                    OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img
                    Σ3 (so_lines_l G) 0 usp buf cap gp3 u0 u1 u2 w1 w2 w3 w4 w5 w6 w7 (Z_to_bv 64 L)
                    (Z_to_bv 64 (buf + 6 + L)) (Z_to_bv 64 (n - 6 - L)) (sxb d1) v6 v7 v8 v9 v10 v11 u3 u4 u5 u6 e0 e1 e2 e3 e4 e5 e6 e7
                    F3 fc3 m3 FC3 ltac:(lia) SH3 T cf4 Hc4' Hk).
        -- pose proof (tr_ret_walk_count usp d1 gp3 u0 u1 u2 (Z_to_bv 64 (buf + 2)) (Z_to_bv 64 buf) (Z_to_bv 64 0) w1 w2 w3 w4 w5 w6 w7
                         (Z_to_bv 64 L) (Z_to_bv 64 (buf + 6 + L)) (Z_to_bv 64 (n - 6 - L)) v6 v7 v8 v9 v10 v11 u3 u4 u5 u6 F3 fc3 m3
                         CNT MI3) as W3.
           lazymatch type of W3 with evt bsegs _ ?X =>
             assert (W3' : forall ms, eq X ms -> evt bsegs _ ms) by (intros ms <-; exact W3) end.
           clear W3.
           apply (cps_realizes bsegs _ _ _ _ (asta_evt RT AF Σ3 fds0 _ _ _ W3') Hc3).
           intros cf4 Hc4.
           destruct (ASTA_unpack RT Σ3 _ _ cf4 Hc4) as (ms4 & <- & Hc4').
           exact (ret_tail_cpsE_g RT OUT_rep ERR_rep IO_FP XENV XENV_FP LIB (fs_iter fs_of (Z.to_nat calls) fs) AF AF_DRV FRE EXCL
                    OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img
                    Σ3 (so_lines_l G) 0 usp buf cap gp3 u0 u1 u2 (Z_to_bv 64 251) w2 w3 w4 w5 w6 w7 (Z_to_bv 64 L)
                    (Z_to_bv 64 (buf + 6 + L)) (Z_to_bv 64 (n - 6 - L)) (sxb d1) v6 v7 v8 v9 v10 v11 u3 u4 u5 u6 e0 e1 e2 e3 e4 e5 e6 e7
                    F3 fc3 m3 FC3 ltac:(lia) SH3 T cf4 Hc4' Hk).
Qed.

End File4G.
