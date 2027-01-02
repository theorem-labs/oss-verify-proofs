(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_infl_arms_have.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 112 of its 132 lines of code are new or changed and 3525 lines of the source are left out. *)
(* Modified by Theorem Labs, 2027-01: the faster step tactics of Lib/WalkMem.v are loaded; comments are brought up to
   date. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep Z_irep Z_ikit Z_infl_pure Z_infl_pure2.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Z_infl_defs Z_infl_defs2 Z_infl_c_pure Zg_infl_defs.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZProg ZIface InflateState InflateArms Inflate RefInflateSafeD RefInflateSafeTY RefInflateArmLib RefInflateA_LIT RefInflateSafeH.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift I_lkit X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Z_bkit ZA_kit Z_dimgA Z_iimgA Z_zriA Z_infl_defsA Z_infl_c_kitA Zg_infl_defsA.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib Require Import asan_ubsan_halts_any_exit.Lib.WalkMem.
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
Local Ltac OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib.Step.slia ::= islia.
Local Notation wz := (Z_to_bv 64).
Import Z_infl_c_pure.

Local Ltac ma_close_imeml RT AF m c :=
  lazymatch goal with |- IMEML ?X _ ?m1 =>
  lazymatch goal with HS : IΣ RT X ?Σ, XO : ix_ok X, HA : ART RT _ m, MU : munch _ m m1, WM : wmono bsegs m m1 |- _ =>
  ma_close_common RT AF X Σ m m1 MU WM XO HS HA IMEML_intro
    ltac:(idtac; lazymatch goal with FRM : rw_cells bsegs m1 (ix_spb X) _ |- _ => do 10 eexists; unfold islots; cbv zeta; ired; close_cells FRM end)
  end end.

(* The lemma of P/Z_dview, proved here again. *)
Lemma le1_wz_mod : forall (w : word) v, bv_unsigned w mod 2^8 = v mod 2^8 -> le1 w = le1 (wz v).
Proof.
  intros w v H. unfold le1. rewrite <- (Z_to_le_bytes_mod 1 (bv_unsigned w) 8), <- (Z_to_le_bytes_mod 1 (bv_unsigned (wz v)) 8) by (cbn; lia).
  f_equal. rewrite H. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with (2^8 * 2^56). rewrite Z.rem_mul_r by lia. rewrite Z.mul_comm, Z.mod_add by lia. rewrite Z.mod_mod by lia. reflexivity.
Qed.

Lemma le1_swrap32_wrap8 : forall v, le1 (wz (bv_swrap 32 v)) = [Z_to_bv 8 (wrap8 v)].
Proof.
  intros v. rewrite (le1_wz_mod (wz (bv_swrap 32 v)) (wrap8 v)).
  - apply le1_wz_byte. unfold wrap8. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia.
  - rewrite Z_to_bv_unsigned. unfold wrap8. change 255 with (Z.ones 8). rewrite Z.land_ones by lia.
    unfold bv_wrap, bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
    change (4294967296 / 2) with 2147483648. rewrite Z.mod_mod by lia.
    Z.div_mod_to_equations. lia.
Qed.

Section A_LIT.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma arm_LIT_okG : forall flush, arm_stmtg RT flush LIT PC_LIT arm_LIT.
Proof.
  intros flush X [s c r] Σ x11 x12 ms _ HL XO HS HW HT HP HM. cbn [w_s] in HM. rewrite arm_LIT_eq.
  destruct HW as (HCORE & HREGS & HMF & HWF & HWB). cbn [w_s w_c w_r] in *.
  destruct HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW) & PBK).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  assert (Clen : 0 <= is_length s < 2^32) by (destruct HCORE as (_&_&_&_&_&_&_&_&_&_&_&_&_&H); exact H).
  assert (Pf0 : is_flags s = 0) by (destruct Pfl as [Pf|(Pf & [E|E] & _)]; [exact Pf| |]; rewrite HM in E; discriminate E).
  assert (RMODE : 0 <= is_mode s < 2^31) by (rewrite HM; unfold LIT; lia).
  apply (id : _ -> hide _) in Pisr. apply (id : _ -> hide _) in POW. apply (id : _ -> hide _) in POB.
  clear HCORE HWF HWB Pfl Pgz RH Rin PHW HT.
  iarm_open HL. fold (iin m X) in IN. ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.

  pose proof (munch_refl (ix_Wf X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch (ix_Wf X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_Wf X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_Wf RT X Σ XO HS)]. }
  unfold ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  pose proof (sx32_wz_u (is_length s)) as ESL.
  zhide.
  unfold PC_LIT. zs. zs. br_cases K.
  -
    replace (ir_left r =? 0) with false by (symmetry; apply Z.eqb_neq; exact K).
    assert (PUT : 0 <= ir_put r < Z.of_nat (length (ix_rest0 X))) by lia.

    zs. zs. zs. zs. br_true.

    zs. zs. zs. zs. if_true.

    zs. zs. zs.
    destruct (xo_noch _ XO) as (q & l & INq & Hq1 & Hq2 & _).
    pose proof (proj2 (af_acc_live RT AF Σ m q l HA ltac:(rewrite LV; exact INq))) as ACC.
    destruct (ACC (il_NO (ix_L X) + ir_put r - q) ltac:(lia)) as (b & BY & SHOK). clear ACC.
    replace (q + (il_NO (ix_L X) + ir_put r - q)) with (il_NO (ix_L X) + ir_put r) in BY, SHOK by lia.
    assert (BB : bv_unsigned b < 8) by (destruct SHOK as [H|H]; lia).
    unfold shad in BY.
    pose proof (u8ro_read bsegs m ((il_NO (ix_L X) + ir_put r) / 8 + SHB) [b] 0 b (wz (Z.shiftr (il_NO (ix_L X) + ir_put r) 3 + SHB)) BY eq_refl ltac:(lia)
                  ltac:(unfold wa; f_equal; rewrite Z.shiftr_div_pow2 by lia; unfold SHB; lia)) as RD.
    clear Hq1 Hq2 INq.
    zs. zs. zs. rewrite (sxb_small b) by lia. clear RD BY. rewrite ESL. zs.

    with_regs ltac:(fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 =>
      lazymatch goal with |- evt ?sg ?Q (MS _ ?F _ ?fc ?rv ?mm ?ro) =>
        assert (REST : forall y13 y14 : word,
          evt sg Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 y13 y14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz 0x9eafc) fc rv mm ro)) end).
    { intros y13 y14.
      pose proof (proj2 (ix_strm_apart RT AF X Σ m XO HS HA)) as SEPNO. pose proof (proj2 (ix_zsh_apart RT AF X Σ m XO HS HA)) as ZSHNO.
      pose proof (xo_os _ XO) as XOS. unfold apart in XOS.
      pose proof (u8arr_store_ok bsegs _ _ _ (ir_put r) (wa (il_NO (ix_L X) + ir_put r)) OUT ltac:(lia) eq_refl) as SOK.
      zs. rewrite le1_swrap32_wrap8.
      pose proof (u8arr_write bsegs _ _ _ (ir_put r) (Z_to_bv 8 (wrap8 (is_length s))) OUT ltac:(lia)) as OUT2. clear OUT.
      store_done.
      clear SEPNO ZSHNO XOS.
      rewrite Z_infl_defs.iout_bytes_store in OUT2 by lia.
      pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) (icset_outbuf c (arr_set (ic_outbuf c) (ir_put r) (wrap8 (is_length s)))) (ir_put r + 1) ltac:(lia)) as LOB2.
      apply (f_equal Z.of_nat) in LOB2.

      zs. zs. zs. if_true. zs. zs. zs. zs. zs.
      pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs. clear XOS XSEP.
      zs. zs.
      replace (ir_left r + -1) with (wrap32 (ir_left r - 1)) in FRM by (rewrite wrap32_id by lia; lia).
      apply evt_done. split.
      + cbn [IPOST]. do 5 eexists. eapply ILOOP_intro; unfold iset_mode, icset_outbuf, irset_left, irset_put; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
        ma_close_imem RT AF m c.
      + cbn [wof]. unfold hide in Pisr.
        eapply (PATG_step_put X s c r _ _ _ (wrap8 (is_length s)));
          [exact HP| reflexivity| reflexivity| reflexivity| exact Pf0| ired; unfold LEN, FLAGS, HCRC; lia| reflexivity| reflexivity
          | ired; reflexivity| pose proof (wrap8_range (is_length s)); lia| lia| ired; lia| reflexivity| ired; rewrite wrap32_id by lia; lia| ired; reflexivity| exact Pisr| bk_keep]. }
    zs. destruct SHOK as [H0 | (H1 & H2)].
    + rewrite H0. if_true. apply REST.
    + ifF. zs. zs. zs.
      replace (Z.land (il_NO (ix_L X) + ir_put r) 7) with ((il_NO (ix_L X) + ir_put r) mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
      ifF_s. zs. apply REST.
  -
    assert (Kl : ir_left r = 0) by lia. replace (ir_left r =? 0) with true by (symmetry; apply Z.eqb_eq; exact Kl).
    zs. zs. zs. zs. zs. zs. zs. if_true.
    apply evt_done. split; [| exact HP].
    cbn [IPOST]. eapply ILEAVE_intro; ired; try reflexivity; [| exact (AM _ MU WM)].
    ma_close_imeml RT AF m c.
Qed.
End A_LIT.
