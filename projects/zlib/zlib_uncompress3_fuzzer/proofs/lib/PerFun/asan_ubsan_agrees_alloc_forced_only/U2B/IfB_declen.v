(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/IfB_declen.v, SHA-256
   7250fd4e77cd588ed5ee433a102c2b0f99a5c52c2bb9c56fdea20cdc4a68aad7; loads name the new library's files; tactic settings
   that came from other files are Local lines; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: one item that nothing uses left out; loads and names of other files brought up to
   date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/IfB_declen.v, SHA-256
   397cdeee5574ed50537a40b1476a6f0cfae612462c50c337a48f97bfd307e2db; with the module paths and addresses of this target.
   *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Arr MemAnd3More.
Import Arr MemAnd3More.Bytes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineStepsAndNumberGoals.
Import MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  BImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel Require ZIface
  InflateState Inftrees InflateInvTabAndInflateInv.
Import ZIface InflateState
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.Inftrees
  InflateInvTabAndInflateInv.InflateInv InflateInvTabAndInflateInv.InflateInvTab.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
Import StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require U2AShadow
  U2AArrAnd3More U2AKit.
Import U2AShadow U2AArrAnd3More.U2AArr U2AKit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2A Require Import
  U2AObj.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require ItAKit.
Import ItAKit U2AArrAnd3More.IfAPure.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2B Require U2BObj
  InfBTables IfBTac IfB_baseAndIfB_wdefs IfBKit.
Import U2BObj InfBTables IfBTac IfB_baseAndIfB_wdefs.IfB_base IfBKit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
Import STRW_memsetAndRunDraw.RunDraw.
(* the settings that this file had from the files that it loads *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require LiaTuning
  ZifyLit.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
Local Ltac Lia.lia ::= ZArithSel.gdisp ltac:(LiaTuning.lia_tuned).
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Tac
  MachineStepsAndNumberGoals.
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_FastStepsAndStepDiet MachineStepsAndNumberGoals.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.

Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= StepFAndExecF.StepF.step_core_of_stepf segs RNG
  R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= StepFAndExecF.StepF.zstep_of_stepf.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require ZifyLit.
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_sh0 | solve_load_image ].
Local Ltac acc_hint ::= first [ acc_hint_sh | acc_hint_var ].

Section CANSEC1. Context {rc : runConstT}.
Section P.
  Variables (RNG : footprint) (FR : bvmap 5 word) (fc : bv 32) (gp tp : word).
  Variables (SP lo Zs S D n OB osz Wd wsz whave wnext lb db la na da nd bo : Z) (rdL rdD fw : Z -> Z) (payload : list Z) (m1 : amem).
  Hypothesis CX : if_ctx RNG SP lo Zs S D n OB osz Wd wsz whave wnext lb db la na da nd bo rdL rdD fw payload m1.
  Notation ST := (fms SP Zs S D n OB osz la da gp tp FR fc).

  Definition declen_post (m : amem) (ci co B : Z) : machine_state -> Prop :=
    fun ms' => exists (x6 x10 x14 x15 x24 x28 x29 x30 : word) (k hold' bits' : Z),
      0 <= k < na /\ 0 <= bits' /\ 1 <= B - bits' <= 15 /\ 0 <= hold' < 2 ^ bits' /\
      ((ms' = ST x6 (Z_to_bv 64 (la + 4 * k)) x10 (Z_to_bv 64 0) x14 x15 x24 x28 x29 x30 ci co hold' bits' 0x982f0 m
        /\ code_val (rdL k) < 256)
       \/ (ms' = ST x6 (Z_to_bv 64 (la + 4 * k)) x10 (Z_to_bv 64 (code_op (rdL k))) x14 x15 x24 x28 x29 x30 ci co hold' bits' 0x98338 m
           /\ 16 <= code_op (rdL k) <= 21 /\ 3 <= code_val (rdL k) /\ code_val (rdL k) + 2 ^ (code_op (rdL k) - 16) - 1 <= 258)
       \/ (exists op, ms' = ST x6 (Z_to_bv 64 (la + 4 * k)) x10 (Z_to_bv 64 op) x14 x15 x24 x28 x29 x30 ci co hold' bits' 0x98cf8 m
           /\ 0 <= op < 256)).

  Local Ltac dolen_prefix RCB ROP :=
    zs; zs; zs; zs; zs;
    zs; cbv beta; rewrite (u8_val _ RCB);
    zs; pc_dec_ub;
    zs; zs; zs; zs;
    zs; cbv beta; rewrite (u8_val _ ROP).

  Lemma if_dolen : forall (m : amem) (sd : sdc) (id : idc) (ni ai no ao msg mode hw bw : word) (fo : Z -> Z)
      (x6 x10 x11 x14 x15 x24 x28 x29 x30 : word) (ci co hold bits B k maxb : Z),
    if_inv SP Zs S OB osz bo wsz whave wnext Wd la da lb db m1 m sd id ni ai no ao msg mode hw bw fo ->
    0 <= k < na -> term_ok LENS maxb (rdL k) = true ->
    code_bits (rdL k) <= bits -> bits <= B -> B - bits + maxb <= 15 -> bits <= 40 -> 0 <= hold < 2 ^ bits ->
    evtF bsegs RNG (declen_post m ci co B)
      (ST x6 (Z_to_bv 64 (la + 4 * k)) x10 x11 x14 x15 x24 x28 x29 x30 ci co hold bits 0x9822c m).
  Proof using All.
    intros until maxb. intros INV HK TM CB BB BM B40 HOLD.
    open_fctx CX. open_finv INV. unfold fms, gms, xms, declen_post.
    clear ZSD ZOD SOD WSZ WNX WIN TOKL TOKD SANE FWR WH WN BO0 DB OSZ Z0 ZL S0 SL OB0 OBL D1 DL D8 PAYB PAYR PAYN UNP DJD DJP RD RSD
          TDB TD4 TD0 TDN0 TDHI RTD TDR DJTD SHTD RSTD DJSTD TDS1 TDS2 SHO DJO ROB RSOB FRM STRM SSC OUT FOR SHZ DJZ SHS DJS RZ RSZ RS RSS.
    assert (TLC : bytes_at bsegs m la (u32s (fws rdL (Z.to_nat na)))).
    { eapply bytes_at_transport; [exact TLB| exact MU|]. rewrite u32s_length, fws_length.
      replace (Z.of_nat (4 * Z.to_nat na)) with (4 * na) by lia. exact DJTL. }
    pose proof (TLR k HK) as RK.
    pose proof (code_op_range (rdL k)) as ROP. pose proof (code_bits_range (rdL k)) as RCB. pose proof (code_val_range (rdL k)) as RCV.
    apply term_ok_LENS in TM as (TB & CL).
    pose proof (pow2_40 bits ltac:(lia)) as P40.
    pose proof (code_read_bits bsegs m la (fws rdL (Z.to_nat na)) k (rdL k) TLC (f32arr_nth rdL (Z.to_nat na) k ltac:(lia)) ltac:(lia) RK) as RDB.
    pose proof (code_read_op bsegs m la (fws rdL (Z.to_nat na)) k (rdL k) TLC (f32arr_nth rdL (Z.to_nat na) k ltac:(lia)) ltac:(lia) RK) as RDOP.
    dolen_prefix RCB ROP.
    zs. setreg 25 (Z_to_bv 64 (hold / 2 ^ code_bits (rdL k))) ltac:(rewrite srl_div by lia; reflexivity).
    zs. setreg 26 (Z_to_bv 64 (bits - code_bits (rdL k))) ltac:(rewrite swrap32_small by lia; reflexivity).
    pose proof (drop_bound hold bits (code_bits (rdL k)) ltac:(lia) HOLD) as HB.
    destruct CL as [(Hop0 & Hv) | [(Hop16 & Hv3 & Hv258 & Hop21) | (H64 & H16)]].
    -
      rewrite Hop0. zs.
      apply evtF_done. do 8 eexists. exists k, (hold / 2 ^ code_bits (rdL k)), (bits - code_bits (rdL k)).
      split; [lia|]. split; [lia|]. split; [lia|]. split; [exact HB|]. left. split; [reflexivity| exact Hv].
    -
      pose proof (op_base_tests (code_op (rdL k)) ltac:(lia)) as (T16 & T64 & T32 & T240 & T15 & Tnz).
      rewrite Z.shiftl_1_l in Hv258.
      zs. zbr K0.
      zs. rewrite T16. zs.
      apply evtF_done. do 8 eexists. exists k, (hold / 2 ^ code_bits (rdL k)), (bits - code_bits (rdL k)).
      split; [lia|]. split; [lia|]. split; [lia|]. split; [exact HB|]. right. left. split; [reflexivity| lia].
    -
      assert (Tnz : code_op (rdL k) <> 0) by (intros E; rewrite E in H64; apply H64; reflexivity).
      zs. zbr K0.
      zs. rewrite H16. zs. zs. zs. zbr K1.
      apply evtF_done. do 8 eexists. exists k, (hold / 2 ^ code_bits (rdL k)), (bits - code_bits (rdL k)).
      split; [lia|]. split; [lia|]. split; [lia|]. split; [exact HB|]. right. right. exists (code_op (rdL k)). split; [reflexivity| exact ROP].
  Qed.

  Lemma if_declen : forall (m : amem) (sd : sdc) (id : idc) (ni ai no ao msg mode hw bw : word) (fo : Z -> Z)
      (x6 x7 x10 x11 x14 x15 x24 x28 x29 x30 : word) (ci co hold bits : Z),
    if_inv SP Zs S OB osz bo wsz whave wnext Wd la da lb db m1 m sd id ni ai no ao msg mode hw bw fo ->
    15 <= bits <= 40 -> 0 <= hold < 2 ^ bits ->
    evtF bsegs RNG (declen_post m ci co bits) (ST x6 x7 x10 x11 x14 x15 x24 x28 x29 x30 ci co hold bits 0x981fc m).
  Proof using All.
    intros until bits. intros INV BITS HOLD. pose proof INV as INV0.
    open_fctx CX. open_finv INV. unfold fms, gms, xms.
    clear ZSD ZOD SOD WSZ WNX WIN TOKD SANE FWR WH WN BO0 DB OSZ Z0 ZL S0 SL OB0 OBL D1 DL D8 PAYB PAYR PAYN UNP DJD DJP RD RSD
          TDB TD4 TD0 TDN0 TDHI RTD TDR DJTD SHTD RSTD DJSTD TDS1 TDS2 SHO DJO ROB RSOB STRM SSC OUT FOR SHZ DJZ SHS DJS RZ RSZ RS RSS.
    assert (TLC : bytes_at bsegs m la (u32s (fws rdL (Z.to_nat na)))).
    { eapply bytes_at_transport; [exact TLB| exact MU|]. rewrite u32s_length, fws_length.
      replace (Z.of_nat (4 * Z.to_nat na)) with (4 * na) by lia. exact DJTL. }
    pose proof (pow2_40 bits ltac:(lia)) as P40. pose proof (pow2_15 lb ltac:(lia)) as PLB.
    pose proof (mod_pow2_bound hold lb ltac:(lia)) as RI1.
    remember (hold mod 2 ^ lb) as i1 eqn:EI1.
    pose proof (tab_root_entry LENS rdL lb na i1 TOKL RI1) as (HB1 & _ & HEXT & CASES).
    assert (HK : 0 <= i1 < na) by lia.
    pose proof (TLR i1 HK) as RK.
    pose proof (code_op_range (rdL i1)) as ROP. pose proof (code_bits_range (rdL i1)) as RCB. pose proof (code_val_range (rdL i1)) as RCV.
    zs. zs. setreg 10 (Z_to_bv 64 i1) ltac:(rewrite land_mask_mod by lia; rewrite EI1; reflexivity). clear EI1.
    zs. setreg 10 (Z_to_bv 64 (4 * i1)) ltac:(rewrite shl2; reflexivity).
    zs. setreg 7 (Z_to_bv 64 (la + 4 * i1)) ltac:(f_equal; lia).
    zs. pc_dec_ub. zsb. zs. zs. zs. zs. zs. pc_dec_ub. zs. pc_dec_ub.
    clear FRM.
    destruct CASES as [[NL TM] | (L1 & L2 & L3 & L4 & SUB)].
    -
      eapply (if_dolen m sd id ni ai no ao msg mode hw bw fo _ _ _ _ _ _ _ _ _ ci co hold bits bits i1 lb INV0 HK TM); lia.
    -
      pose proof (op_link_tests (code_op (rdL i1)) ltac:(lia)) as (T16 & T64 & T240 & Tnz).
      pose proof (pow2_15 (code_op (rdL i1)) ltac:(lia)) as HPO.
      pose proof (code_read_bits bsegs m la (fws rdL (Z.to_nat na)) i1 (rdL i1) TLC (f32arr_nth rdL (Z.to_nat na) i1 ltac:(lia)) ltac:(lia) RK) as RDB.
      pose proof (code_read_op bsegs m la (fws rdL (Z.to_nat na)) i1 (rdL i1) TLC (f32arr_nth rdL (Z.to_nat na) i1 ltac:(lia)) ltac:(lia) RK) as RDOP.
      pose proof (code_read_val bsegs m la (fws rdL (Z.to_nat na)) i1 (rdL i1) TLC (f32arr_nth rdL (Z.to_nat na) i1 ltac:(lia)) ltac:(lia) RK) as RDV.
      dolen_prefix RCB ROP.
      pose proof (drop_bound hold bits (code_bits (rdL i1)) ltac:(lia) HOLD) as HB.
      remember (hold / 2 ^ code_bits (rdL i1)) as h1 eqn:EH1.
      zs. setreg 25 (Z_to_bv 64 h1) ltac:(rewrite srl_div by lia; rewrite EH1; reflexivity). clear EH1.
      zs. setreg 26 (Z_to_bv 64 (bits - code_bits (rdL i1))) ltac:(rewrite swrap32_small by lia; reflexivity).
      zs. zbr K0.
      zs. rewrite T16. zs. zs. rewrite T64. zs.
      zs. zs. zs. zs. zs.
      zs. rewrite zx16_small by lia.
      zs. rewrite shl2.
      zs. pc_dec_ub. zs. pc_dec_ub.
      zs.
      zs. zs. rewrite mask_sllw by lia.
      pose proof (mod_pow2_bound h1 (code_op (rdL i1)) ltac:(lia)) as RJ.
      remember (h1 mod 2 ^ code_op (rdL i1)) as j eqn:EJ.
      pose proof (pow2_40 (bits - code_bits (rdL i1)) ltac:(lia)) as P40'.
      zs. setreg 10 (Z_to_bv 64 j) ltac:(rewrite land_mask_mod by lia; rewrite ?(Z.mod_small h1 18446744073709551616) by lia; rewrite EJ; reflexivity). clear EJ.
      zs. rewrite shl2.
      zs. zs. pc_dec_ub.
      zs.
      destruct (SUB j RJ) as [NL2 TM2].
      assert (HK2 : 0 <= code_val (rdL i1) + j < na) by lia.
      remember (code_val (rdL i1) + j) as k2 eqn:EK2.
      setreg 7 (Z_to_bv 64 (la + 4 * k2)) ltac:(f_equal; lia).
      zs. zs. pc_dec_ub.
      pose proof (term_ok_bits _ _ _ TM2) as TB2.
      assert (F1 : code_bits (rdL k2) <= bits - code_bits (rdL i1)) by lia.
      assert (F2 : bits - (bits - code_bits (rdL i1)) + (15 - lb) <= 15) by lia.
      eapply (if_dolen m sd id ni ai no ao msg mode hw bw fo _ _ _ _ _ _ _ _ _ ci co _ _ bits k2 (15 - lb) INV0 HK2 TM2); lia.
  Qed.
End P.
End CANSEC1.
