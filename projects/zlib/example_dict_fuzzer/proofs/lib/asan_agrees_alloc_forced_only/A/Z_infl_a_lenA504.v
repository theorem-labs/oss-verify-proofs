(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_infl_arms_have.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 103 of its 130 lines of code are new or changed and 3518 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/example_small_fuzzer/proofs/lib/asan_halts_any_exit/A/Z_infl_a_lenA504.v, with its module paths changed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_irep Z_ikit Z_infl_pure Z_infl_pure2.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_infl_defs Z_infl_defs2 Z_infl_c_pure Z_infl_a_dist.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState InflateArms Inflate RefInflateSafeD RefInflateSafeTY RefInflateArmLib RefInflateOkb RefInflateA_MATCH1 RefInflateA_DISTEXT RefInflateSafeOK2 RefInflateA_DIST1 RefInflateA_DIST2 RefInflateA_DIST RefInflateSafeOK InffastMem RefInflateA_LENEXT RefInflateA_LEN1 RefInflateA_LEN.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift I_lkit X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep ZA_kit Z_dimgA Z_iimgA Z_infl_defsA Z_infl_c_kitA Z_infl_c_tabA Z_infl_a_matchA Z_infl_a_distextA Z_infl_a_dist1A Z_infl_a_distA Z_infl_a_lenextA Z_infl_a_len1A.
Require Import OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A.Z_infl_a_lenA.
Require Import OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A.Zg_infl_hdrJA.
Require Import OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A.Zg_infl_t_kitA.
Require Import OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A.Zg_infl_iface504A.
Require Import OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A.Zg_infl_k504A.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Ltac OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Step.slia ::= islia.
Local Notation wz := (Z_to_bv 64).
Import Z_infl_c_pure Z_infl_c_tab.

Section A_LEN2.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma lenA_tail504 : forall X sb c r0 rt here Σ q ms,
  ILOOPk504 RT X (mkW sb c r0) Σ PC_LEN_T q ms -> len_QT X here rt r0 q -> ix_ok X -> IΣ RT X Σ -> (is_window_blk sb <> None -> ix_hasw X = true) ->
  ir_in rt = ir_in r0 -> ir_out rt = ir_out r0 -> ir_ret rt = ir_ret r0 -> ir_put rt = ir_put r0 -> ir_left rt = ir_left r0 ->
  code_bits here <= ir_bits rt <= 63 -> 0 <= ir_hold rt < 2^64 -> 0 <= ir_have rt < 2^32 -> 0 <= ir_next rt ->
  0 <= ir_put r0 <= Z.of_nat (length (ix_rest0 X)) ->
  evt asegs (fun ms' =>
     if code_op here =? 0
     then IHEAD RT X (mkW (iset_mode (lt_s1 sb here (swrap32 (is_back sb + code_bits here))) LIT) c (ddrop rt (code_bits here))) Σ ms'
     else if negb (Z.land (code_op here) 32 =? 0)
     then IHEAD RT X (mkW (iset_mode (iset_back (lt_s1 sb here (swrap32 (is_back sb + code_bits here))) (-1)) TYPE) c (ddrop rt (code_bits here))) Σ ms'
     else if negb (Z.land (code_op here) 64 =? 0)
     then IHEAD RT X (mkW (iset_mode (lt_s1 sb here (swrap32 (is_back sb + code_bits here))) BAD) (icset_msg c MSG_invalid_literal_length_code) (ddrop rt (code_bits here))) Σ ms'
     else if Z.land (code_op here) 15 =? 0
     then exists q', ILOOPk504 RT X (lt_lx sb c here rt (swrap32 (is_back sb + code_bits here))) Σ PC_LENEXT_OFF q' ms' /\ LXO X (ddrop rt (code_bits here)) q'
     else exists q', ILOOPk504 RT X (lt_lx sb c here rt (swrap32 (is_back sb + code_bits here))) Σ PC_LENEXT_NB q' ms'
                     /\ LXE X (w_s (lt_lx sb c here rt (swrap32 (is_back sb + code_bits here)))) (ddrop rt (code_bits here)) q') ms.
Proof.
  intros X sb c r0 rt here Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms HL HQ XO HS Pwin
         EI EO ER EP EL RB RH RHV RNX RPUT.
  destruct HL as (m & -> & HMEM & HA).
  unfold len_QT in HQ. hred_in HQ. destruct HQ as (E13 & E11 & E1 & E15 & E26 & E27 & E20 & E14 & E22 & E10 & E30 & E31 & E28 & E7 & E29).
  subst x13 x11 x7 x15 x26 x27 x20 x14 x1 x10 x30 x31 x28 x23 x29. hred.
  pose proof HMEM as ((r9 & v504 & j0 & j112 & j512 & j520 & (Fin & Fout & Fput & Fret) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0). clear HMEM.
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r0) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (munch_refl (ix_WfT X) m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ix_WfT X) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_WfT X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_WfT RT X Σ XO HS)]. }
  unfold ix_WfT, ix_WfS, ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  unfold isT in GT. destruct GT as (padT & GT). unfold isT_cells in GT.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  pose proof (code_op_range here) as ROP. pose proof (code_val_range here) as RVAL. pose proof (code_bits_range here) as RBI.
  pose proof (Z_infl_a_dist.land32_cases (code_op here) ROP) as R32. pose proof (Z_infl_a_dist.land64_cases (code_op here) ROP) as R64.
  pose proof (Z_infl_a_dist.land15_range (code_op here)) as R15.
  pose proof (bv_swrap32_range (is_back sb)) as RBK. pose proof (sx32_wz_u (is_back sb)) as EBK. set (bk := bv_swrap 32 (is_back sb)) in *.
  zhide. unfold PC_LEN_T.

  zs. zs. if_true. zs. zs. rewrite EBK. zs.
  pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs.
  zs. zs. zs. zs. if_true. zs. rewrite (land63_small (code_bits here)) by lia. zs. zs. clear XOS XSEP.
  zs. br_cases K0.
  -
    replace (code_op here =? 0) with true by (symmetry; apply Z.eqb_eq; lia).
    zs. zs. zs. zs. if_false. zs. zs.
    pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs. clear XOS XSEP. zs.
    apply evt_done. eapply IHEAD_intro; unfold lt_s1, ddrop; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
    unfold iset_mode; ired. unfold iset_back; ired. unfold iset_length; ired. unfold iset_back; ired. unfold irset_bits; ired. unfold irset_hold; ired.
    rewrite EI, EO, ER, EP. ma_close_imemJ RT AF m c.
    unfold bk; apply le4_back_add.
  - replace (code_op here =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
    zs. zs. zs. br_cases K32.
    +
      replace (Z.land (code_op here) 32 =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [negb].
      zs. zs. if_false. zs. zs. zs.
      pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs.
      zs. zs. if_true. zs. zs. zs. clear XOS XSEP. zs.
      apply evt_done. eapply IHEAD_intro; unfold lt_s1, ddrop; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
      unfold iset_mode; ired. unfold iset_back; ired. unfold iset_length; ired. unfold iset_back; ired. unfold irset_bits; ired. unfold irset_hold; ired.
    rewrite EI, EO, ER, EP. ma_close_imemJ RT AF m c.
    + replace (Z.land (code_op here) 32 =? 0) with true by (symmetry; apply Z.eqb_eq; lia). cbn [negb].
      zs. zs. br_cases K64.
      *
        replace (Z.land (code_op here) 64 =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [negb].
        zs. zs. zs. zs. zs. if_true. zs. zs. zs.
        pose proof (proj2 (ix_strm_apart RT AF X Σ m XO HS HA)) as SEPNO. ix_sepS XO. zs. clear SEPNO XSEP.
        zs. zs. if_false. zs.
        pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs. clear XOS XSEP. zs.
        apply evt_done. eapply IHEAD_intro; unfold lt_s1, ddrop; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
        unfold iset_mode; ired. unfold iset_back; ired. unfold iset_length; ired. unfold iset_back; ired. unfold irset_bits; ired. unfold irset_hold; ired.
    rewrite EI, EO, ER, EP. ma_close_imemJ RT AF m c.
        unfold bk; apply le4_back_add.
      * replace (Z.land (code_op here) 64 =? 0) with true by (symmetry; apply Z.eqb_eq; lia). cbn [negb].

        zs. zs. zs. zs. if_true. zs.
        pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs.
        zs. zs. if_true. zs. zs. zs. clear XOS XSEP. zs.
        zs. br_cases K15.
        -- replace (Z.land (code_op here) 15 =? 0) with true by (symmetry; apply Z.eqb_eq; lia).
           apply evt_done. eexists. split; [eapply ILOOPk504_intro; try reflexivity; [| exact (AM _ MU WM)]|].
           2:{ unfold LXO, hhome, ddrop. hred. ired. repeat split; try reflexivity; ireg. }
           unfold lt_lx, lt_s1, ddrop. unfold iset_mode; ired. unfold iset_extra; ired. unfold iset_length; ired. unfold iset_back; ired. unfold irset_bits; ired. unfold irset_hold; ired.
           rewrite EI, EO, ER, EP. ma_close_imemk504 RT AF m c.
           unfold bk; apply le4_back_add.
        -- replace (Z.land (code_op here) 15 =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
           zs.
           apply evt_done. eexists. split; [eapply ILOOPk504_intro; try reflexivity; [| exact (AM _ MU WM)]|].
           2:{ unfold LXE, hhome, lt_lx, lt_s1, ddrop. hred. ired. repeat split; try reflexivity; ireg. }
           unfold lt_lx, lt_s1, ddrop. unfold iset_mode; ired. unfold iset_extra; ired. unfold iset_length; ired. unfold iset_back; ired. unfold irset_bits; ired. unfold irset_hold; ired.
           rewrite EI, EO, ER, EP. ma_close_imemk504 RT AF m c.
           unfold bk; apply le4_back_add.
Qed.
End A_LEN2.
