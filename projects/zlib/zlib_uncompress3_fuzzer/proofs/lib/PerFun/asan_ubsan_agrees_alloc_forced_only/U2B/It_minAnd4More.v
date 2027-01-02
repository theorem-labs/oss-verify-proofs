(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/IfB_head.v, SHA-256
   49d5ce58a967c8acca63f9e99fdec3a4a5e24147b256d11948beab101c4eb611 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/ItB_count.v, SHA-256
   554b16d5996993a6276425fecd6d6a94bd5f2a0d76837123d8dd53628df19476 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/ItB_max.v, SHA-256
   a0792220389ce42ec03a03788e7dfff8c796e071ecad12df710b5cf42b9d4ac1 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/ItB_min.v, SHA-256
   03f6610c532a005d3c06a750641e28989e2d4254ca1a0c02421f000780c3dc31 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/ItB_sort.v, SHA-256
   43fde0e872e62a354ae3f7322aae91dd6dd93ec5cea6c64df664c5fa4bd6be67; 5 files joined in one, each a module with its old
   name; loads name the new library's files; tactic settings that came from other files are Local lines. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/ItB_minAnd4More.v, SHA-256
   e952e793858d52d247262d275ed73b80339d7ad5bd2ba63aa80be860c55d92ea; 5 modules of that file joined in this one; loads
   and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/It_minAnd4More.v, SHA-256
   7163ead8bcaf10804c96ec3ae8bfbbb40c76456ffd46ff5b73f6344a755f8632; with the module paths and addresses of this target.
   *)
(* 5 modules, each named after the file that it was; other files name them It_minAnd4More.<module>: IfB_head,
   ItB_count, ItB_max, ItB_min, ItB_sort. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Arr MemAnd3More
  MachineStepsAndNumberGoals LiaTuning ZifyLit Tac MachineSteps_FastStepsAndStepDiet.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Shadow
  StepFAndExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require BImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel Require ZIface
  InflateState Inftrees InflateInvTabAndInflateInv ItCovMathAnd3More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require U2AShadow
  U2AArrAnd3More U2AKit ItAKit ItAPureAndItBridgeA.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2A Require U2AObj
  UbFit2.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2B Require U2BObj
  IfBTac
  IfB_baseAndIfB_wdefs IfBKit It_baseAndIt_ldefs.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.

Module IfB_head.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import Arr MemAnd3More.Bytes.
Import MachineStepsAndNumberGoals.ZBridge.
Import Shadow.
Import BImg.
Import ZIface InflateState
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.Inftrees
  InflateInvTabAndInflateInv.InflateInv.
Import StepFAndExecF.StepF.
Import U2AShadow U2AArrAnd3More.U2AArr U2AKit.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2A.U2AObj.
Import ItAKit U2AArrAnd3More.IfAPure.
Import U2BObj IfBTac IfB_baseAndIfB_wdefs.IfB_base IfBKit.
Import STRW_memsetAndRunDraw.RunDraw.
(* the settings that this module had from the files that it loads *)
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= ZArithSel.gdisp ltac:(LiaTuning.lia_tuned).
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.
Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= StepFAndExecF.StepF.step_core_of_stepf segs RNG
  R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= StepFAndExecF.StepF.zstep_of_stepf.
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

  Definition head_post (m : amem) (ci co hold bits : Z) : machine_state -> Prop :=
    fun ms' => exists (x6 x7 x10 x11 x14 x15 x24 x28 x29 x30 : word) (ci' hold' bits' : Z),
      ms' = ST x6 x7 x10 x11 x14 x15 x24 x28 x29 x30 ci' co hold' bits' 0x981fc m
      /\ ci <= ci' <= ci + 2 /\ 15 <= bits' <= 40 /\ bits' <= 8 * ci' /\ 0 <= hold' < 2 ^ bits'
      /\ 8 * (n - ci') + bits' = 8 * (n - ci) + bits.

  Lemma if_head : forall (m : amem) (sd : sdc) (id : idc) (ni ai no ao msg mode hw bw : word) (fo : Z -> Z)
      (x6 x7 x10 x11 x14 x15 x24 x28 x29 x30 : word) (ci co hold bits : Z),
    if_inv SP Zs S OB osz bo wsz whave wnext Wd la da lb db m1 m sd id ni ai no ao msg mode hw bw fo ->
    0 <= ci -> ci + 6 <= n -> 0 <= bits <= 40 -> bits <= 8 * ci -> 0 <= hold < 2 ^ bits ->
    evtF bsegs RNG (head_post m ci co hold bits) (ST x6 x7 x10 x11 x14 x15 x24 x28 x29 x30 ci co hold bits 0x981a8 m).
  Proof using All.
    intros until bits. intros INV CI0 CI6 BITS B8 HOLD.
    open_fctx CX. open_finv INV. unfold fms, gms, xms, head_post.
    clear ZSD ZOD SOD WSZ WNX WIN TOKL TOKD SANE FWR WH WN BO0 LB DB OSZ Z0 ZL S0 SL OB0 OBL
          TLB TL4 TL0 TLN0 TLHI RTL DJTL SHTL RSTL DJSTL TLS1 TLS2 TDB TD4 TD0 TDN0 TDHI RTD DJTD SHTD RSTD DJSTD TDS1 TDS2
          SHO DJO ROB RSOB FRM STRM SSC OUT FOR.
    pose proof (pow2_40 bits BITS) as P40.
    zs. zbr0 K.
    -
      apply evtF_done. do 10 eexists. exists ci, hold, bits. split; [unfold fms, gms, xms; reflexivity|]. lia.
    -
      assert (PAYC : bytes_at bsegs m D (map (Z_to_bv 8) payload)).
      { eapply bytes_at_transport; [exact PAYB| exact MU|]. rewrite length_map, PAYN. exact DJD. }
      destruct (unp_check_mu bsegs _ _ _ _ _ (D + ci) 1 UNP MU DJP ltac:(lia) ltac:(lia) ltac:(lia) (mod8_room1 _)) as (b0 & RDB0 & CK0).
      zs. zs. pc_dec_ub. zs. pc_dec_ub.
      zs. zs. zs. rewrite sxb_sval.
      ck_branchJ 14 0x981c8 CK0.
      destruct (unp_check_mu bsegs _ _ _ _ _ (D + ci + 1) 1 UNP MU DJP ltac:(lia) ltac:(lia) ltac:(lia) (mod8_room1 _)) as (b1 & RDB1 & CK1).
      pose proof (pay_read bsegs _ D payload ci PAYC ltac:(lia)) as RDP0. fold (bz payload ci) in RDP0.
      pose proof (bz_range payload ci PAYR) as BZ0.
      zs. zs. zs. rewrite sxb_sval. zs. cbv beta. rewrite (bz_val payload ci PAYR).
      ck_branchJ 15 0x981dc CK1.
      pose proof (pay_read bsegs _ D payload (ci + 1) PAYC ltac:(lia)) as RDP1. fold (bz payload (ci + 1)) in RDP1.
      replace (D + (ci + 1)) with (D + ci + 1) in RDP1 by lia.
      pose proof (bz_range payload (ci + 1) PAYR) as BZ1.
      zs. zs. cbv beta. rewrite (bz_val payload (ci + 1) PAYR).
      zrunb [0x981fc].
      setreg 25 (Z_to_bv 64 (hold + bz payload ci * 2 ^ bits + bz payload (ci + 1) * 2 ^ (bits + 8))) ltac:(rewrite !shl_byte by lia; f_equal; lia).
      setreg 26 (Z_to_bv 64 (bits + 16)) ltac:(rewrite lor_16 by lia; reflexivity).
      setreg 13 (Z_to_bv 64 (D + (ci + 2))) ltac:(f_equal; lia).
      pose proof (pull2_bound hold bits (bz payload ci) (bz payload (ci + 1)) ltac:(lia) HOLD BZ0 BZ1) as PB2.
      apply evtF_done. do 10 eexists. exists (ci + 2), (hold + bz payload ci * 2 ^ bits + bz payload (ci + 1) * 2 ^ (bits + 8)), (bits + 16).
      split; [unfold fms, gms, xms; reflexivity|]. lia.
  Qed.
End P.
End CANSEC1.
End IfB_head.

Module ItB_count.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import Arr MemAnd3More.Bytes.
Import MachineStepsAndNumberGoals.ZBridge.
Import Shadow.
Import BImg.
Import ZIface InflateState
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.Inftrees
  ItCovMathAnd3More.ItableModel.
Import StepFAndExecF.StepF.
Import U2AShadow U2AArrAnd3More.U2AArr U2AKit ItAKit ItAPureAndItBridgeA.ItAPure.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2A.UbFit2.
Import It_baseAndIt_ldefs.ItB_base.
Import STRW_memsetAndRunDraw.RunDraw.
(* the settings that this module had from the files that it loads *)
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.
Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= StepFAndExecF.StepF.step_core_of_stepf segs RNG
  R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= StepFAndExecF.StepF.zstep_of_stepf.
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_sh0 | solve_load_image ].
Local Ltac acc_hint ::= acc_hint_sh.

Section CANSEC1. Context {rc : runConstT}.
Section P.
  Variables (RNG : footprint) (FR : bvmap 5 word) (fc : bv 32) (gp tp : word).
  Variables (SP SPA S F PB top TY : Z) (m1 : amem).
  Variables (lf wf cf : Z -> Z) (lo codes : Z).
  Hypothesis CX : itb_ctx RNG SP SPA S F PB top m1.
  Hypothesis Hlf : forall i, 0 <= i < 320 -> 0 <= lf i < 65536.
  Hypothesis Hlo : 0 <= lo.
  Hypothesis Hlc : lo + codes <= 320.
  Hypothesis Hcodes : 0 <= codes <= 288.
  Hypothesis Hl15 : forall s, 0 <= s < codes -> lf (lo + s) <= 15.

  Notation LP := (S + 168 + 2 * lo).
  Notation ST := (bst SP SPA S F PB LP TY gp tp FR fc).

  Definition cnt_post (v0 v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v88 v96 v104 v112 v120 v128 v136 v144 : word) (offs : Z -> Z) (next bitsw : word)
      (x1 x7 x25 x28 x29 x30 x31 : word) : machine_state -> Prop :=
    fun ms' => exists (m : amem) (q5 q6 q10 q11 q12 q13 q14 q15 q16 q17 : word),
      ms' = ST x1 q5 q6 x7 q10 q11 q12 q13 q14 q15 q16 q17 x25 x28 x29 x30 x31 0x96fc8 m
      /\ itb_inv SPA S F PB m1 m v0 v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v88 v96 v104 v112 v120 v128 v136 v144
                 (arr_get (cntA lf lo codes)) offs lf wf cf next bitsw.

  Lemma it_count_loop : forall (k : nat) (i : Z) (m : amem)
      (v0 v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v88 v96 v104 v112 v120 v128 v136 v144 : word) (offs : Z -> Z) (next bitsw : word)
      (x1 x6 x7 x11 x25 x28 x29 x30 x31 : word),
    Z.of_nat k = codes - i -> 0 <= i < codes ->
    itb_inv SPA S F PB m1 m v0 v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v88 v96 v104 v112 v120 v128 v136 v144
            (arr_get (cntK lf lo i)) offs lf wf cf next bitsw ->
    evtF bsegs RNG (cnt_post v0 v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v88 v96 v104 v112 v120 v128 v136 v144 offs next bitsw
                             x1 x7 x25 x28 x29 x30 x31)
      (ST x1 (Z_to_bv 64 (LP + 2 * i)) x6 x7 (Z_to_bv 64 (LP + 2 * i)) x11 (Z_to_bv 64 (2 * i)) (Z_to_bv 64 (Z.lxor (F + 32) 18446744073709551615))
          (Z_to_bv 64 (Z.land LP 1)) (Z_to_bv 64 (Z.lxor LP 18446744073709551615)) (Z_to_bv 64 (2 * codes)) (Z_to_bv 64 16) x25 x28 x29 x30 x31
          0x96f48 m).
  Proof using All.
    induction k as [|k IH]; intros i m v0 v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v88 v96 v104 v112 v120 v128 v136 v144 offs next bitsw
      x1 x6 x7 x11 x25 x28 x29 x30 x31 Hk Hi INV; [lia|].
    open_ctx CX. open_inv INV. unfold bst.
    pose proof (Hlf (lo + i) ltac:(lia)) as L0. pose proof (Hl15 i Hi) as L15.
    pose proof (cntK_le lf lo i (lf (lo + i)) ltac:(lia) ltac:(lia)) as CK.
    replace (S + 168 + 2 * lo + 2 * i) with (S + 168 + 2 * (lo + i)) by lia.
    zs. ubg. zs. ubg.
    do 4 zs.
    pose proof (f16arr_read bsegs m (S + 168) 320 lf (lo + i) _ LENS ltac:(lia) eq_refl) as RD.
    zs. rewrite (zx16_small (lf (lo + i))) by lia. clear RD.
    zs. ubg.
    zs. setreg 11 (Z_to_bv 64 (2 * lf (lo + i))) ltac:(rewrite shl1_2x; reflexivity).
    zs. ubg.
    zs.
    do 4 zs.
    f16_open_at CNT (lf (lo + i)) C EC CH CC.
    zs. rewrite (sx16_small (arr_get (cntK lf lo i) (lf (lo + i)))) by lia.
    do 4 zs.
    f16_close_at CH CC EC (arr_get (cntK lf lo i) (lf (lo + i)) + 1) CNT; [reflexivity|].
    assert (CNT' : f16arr bsegs m0 (F + 32) 16 (arr_get (cntK lf lo (i + 1)))).
    { eapply f16arr_ext; [exact CNT|]. intros j Hj. rewrite (cntK_step lf lo i) by lia.
      apply fupd_arr_set. rewrite cntK_len. lia. }
    clear CNT. subst C.
    zs. zs. zbr0 K.
    -
      setreg 5 (Z_to_bv 64 (S + 168 + 2 * lo + 2 * (i + 1))) ltac:(f_equal; lia).
      setreg 10 (Z_to_bv 64 (S + 168 + 2 * lo + 2 * (i + 1))) ltac:(f_equal; lia).
      setreg 12 (Z_to_bv 64 (2 * (i + 1))) ltac:(f_equal; lia).
      eapply (IH (i + 1)); [lia | lia |].
      close_inv.
    -
      zs. apply evtF_done. unfold cnt_post. exists m0. do 10 eexists. split; [reflexivity|].
      replace codes with (i + 1) by lia. rewrite cntA_eq.
      close_inv.
  Qed.

  Lemma it_count : forall (m : amem)
      (v0 v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v88 v96 v104 v112 v120 v128 v136 v144 : word) (offs : Z -> Z) (next bitsw : word)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word),
    itb_inv SPA S F PB m1 m v0 v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v88 v96 v104 v112 v120 v128 v136 v144
            (fun _ => 0) offs lf wf cf next bitsw ->
    evtF bsegs RNG (cnt_post v0 v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v88 v96 v104 v112 v120 v128 v136 v144 offs next bitsw
                             x1 x7 (Z_to_bv 64 codes) x28 x29 x30 x31)
      (ST x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 codes) x28 x29 x30 x31 0x96f1c m).
  Proof using All.
    intros. rename H into INV.
    assert (INV0 : itb_inv SPA S F PB m1 m v0 v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v88 v96 v104 v112 v120 v128 v136 v144
                           (arr_get (cntK lf lo 0)) offs lf wf cf next bitsw).
    { destruct INV as (MI & MU & WM & FRM & CNT & REST). split; [exact MI|]. split; [exact MU|]. split; [exact WM|]. split; [exact FRM|].
      split; [| exact REST]. eapply f16arr_ext; [exact CNT|]. intros j Hj. cbv beta.
      unfold cntK. rewrite itm_count_k_0 by lia. rewrite it_zero_count_spec. reflexivity. }
    clear INV. open_ctx CX. unfold bst. zs. zbr0 K.
    -
      apply evtF_done. unfold cnt_post. exists m. do 10 eexists. split; [reflexivity|].
      replace codes with 0 by lia. rewrite cntA_eq. exact INV0.
    - zs. ubg. zs. zs. zs. zs. zs. zs.
      setreg 16 (Z_to_bv 64 (2 * codes)) ltac:(rewrite zext32_shift31 by lia; reflexivity).
      zs. zs. zs.
      pose proof (it_count_loop (Z.to_nat codes) 0 m v0 v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v88 v96 v104 v112 v120 v128 v136 v144 offs next bitsw
                    x1 x6 x7 x11 (Z_to_bv 64 codes) x28 x29 x30 x31 ltac:(lia) ltac:(lia) INV0) as HL.
      rewrite Z.mul_0_r, Z.add_0_r in HL. exact HL.
  Qed.
End P.
End CANSEC1.
End ItB_count.

Module ItB_max.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import Arr MemAnd3More.Bytes.
Import MachineStepsAndNumberGoals.ZBridge.
Import Shadow.
Import BImg.
Import ZIface InflateState
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.Inftrees
  ItCovMathAnd3More.ItableModel.
Import StepFAndExecF.StepF.
Import U2AShadow U2AArrAnd3More.U2AArr U2AKit ItAKit ItAPureAndItBridgeA.ItAPure.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2A.UbFit2.
Import It_baseAndIt_ldefs.ItB_base.
Import STRW_memsetAndRunDraw.RunDraw.
(* the settings that this module had from the files that it loads *)
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= ZArithSel.gdisp ltac:(LiaTuning.lia_tuned).
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.
Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= StepFAndExecF.StepF.step_core_of_stepf segs RNG
  R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= StepFAndExecF.StepF.zstep_of_stepf.
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_sh0 | solve_load_image ].
Local Ltac acc_hint ::= acc_hint_sh.

Section CANSEC1. Context {rc : runConstT}.
Section P.
  Variables (RNG : footprint) (FR : bvmap 5 word) (fc : bv 32) (gp tp : word).
  Variables (SP SPA S F PB top TY : Z) (m1 : amem).
  Variables (lf wf cf : Z -> Z) (lo codes bits : Z).
  Hypothesis CX : itb_ctx RNG SP SPA S F PB top m1.
  Hypothesis Hcodes : 0 <= codes <= 288.
  Hypothesis Hbits : 1 <= bits <= 15.

  Notation LP := (S + 168 + 2 * lo).
  Notation ST := (bst SP SPA S F PB LP TY gp tp FR fc).
  Notation cA := (arr_get (cntA lf lo codes)).
  Notation mx := (mxA lf lo codes).
  Notation SHPB := (Z_to_bv 64 (Z.shiftr PB 3 + 2147450880)).

  Lemma cA_range : forall j, 0 <= cA j <= codes.
  Proof. intros j. rewrite cntA_eq. apply cntK_le; lia. Qed.

  Definition max_post (m : amem) (x1 x5 x6 x7 x11 x12 x16 x17 x25 x28 x29 x30 x31 : word) : machine_state -> Prop :=
    fun ms' => exists (q10 q15 : word),
      (ms' = ST x1 x5 x6 x7 q10 x11 x12 SHPB (Z_to_bv 64 bits) (Z_to_bv 64 mx) x16 x17 x25 x28 x29 x30 x31 0x970c4 m /\ 2 <= mx)
      \/ (ms' = ST x1 x5 x6 x7 q10 x11 x12 SHPB (Z_to_bv 64 bits) q15 x16 x17 x25 x28 x29 x30 x31 0x97bd4 m
          /\ forall j, 2 <= j <= 15 -> cA j = 0).

  Ltac max_found k ZZ NZ :=
    zs; zs; apply evtF_done; unfold max_post; eexists; exists (Z_to_bv 64 0); left;
    assert (MXK : mx = k) by (unfold mxA; apply (mx_found _ k); [lia | exact ZZ | exact NZ]);
    rewrite MXK; split; [reflexivity | lia].
  Ltac max_zero k ZZ K :=
    let ZZ' := fresh "ZZ" in
    assert (ZZ' : forall j, k - 1 < j <= 15 -> cA j = 0)
      by (let j := fresh "j" in let Hj := fresh "Hj" in intros j Hj; destruct (Z.eq_dec j k) as [->|]; [exact K | apply ZZ; lia]);
    clear ZZ K; rename ZZ' into ZZ.
  Ltac max_stage k CR ZZ :=
    let K := fresh "K" in
    zs; rewrite (zx16_small (cA k)) by apply CR;
    zs; zbr K; [ max_zero k ZZ K | max_found k ZZ K ].

  Lemma it_max : forall (m : amem)
      (v0 v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v88 v96 v104 v112 v120 v128 v136 v144 : word) (offs : Z -> Z) (next : word)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x25 x28 x29 x30 x31 : word),
    itb_inv SPA S F PB m1 m v0 v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v88 v96 v104 v112 v120 v128 v136 v144
            cA offs lf wf cf next (Z_to_bv 64 bits) ->
    evtF bsegs RNG (max_post m x1 x5 x6 x7 x11 x12 x16 x17 x25 x28 x29 x30 x31)
      (ST x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x25 x28 x29 x30 x31 0x96fc8 m).
  Proof using All.
    intros. rename H into INV. open_ctx CX. open_inv INV. unfold bst.
    pose proof (f16arr_to_cells bsegs m (F + 32) 16 _ CNT) as CC.
    cbv [fws map seq Z.of_nat Pos.of_succ_nat Pos.succ] in CC.
    assert (CR : forall j, 0 <= cA j < 65536) by (intros j; pose proof (cA_range j); lia).
    pose proof (CR 15) as R15. pose proof (CR 14) as R14. pose proof (CR 13) as R13. pose proof (CR 12) as R12.
    pose proof (CR 11) as R11. pose proof (CR 10) as R10. pose proof (CR 9) as R9. pose proof (CR 8) as R8.
    pose proof (CR 7) as R7. pose proof (CR 6) as R6. pose proof (CR 5) as R5. pose proof (CR 4) as R4.
    pose proof (CR 3) as R3. pose proof (CR 2) as R2.
    zs. ubg. zs. zs. ubg.
    do 4 zs.
    zs. rewrite (zx16_small (cA 15)) by apply CR.
    zs. rewrite (sx32_small bits) by lia.
    assert (ZZ : forall j, 15 < j <= 15 -> cA j = 0) by (intros; lia).
    zs. zbr K15; [ max_zero 15 ZZ K15 | max_found 15 ZZ K15 ].
    max_stage 14 CR ZZ. max_stage 13 CR ZZ. max_stage 12 CR ZZ. max_stage 11 CR ZZ. max_stage 10 CR ZZ.
    max_stage 9 CR ZZ. max_stage 8 CR ZZ. max_stage 7 CR ZZ. max_stage 6 CR ZZ. max_stage 5 CR ZZ.
    max_stage 4 CR ZZ. max_stage 3 CR ZZ.
    zs. rewrite (zx16_small (cA 2)) by apply CR. zs. zbr0 K2.
    2:{ zs. apply evtF_done. unfold max_post. eexists. exists (Z_to_bv 64 0). left.
        assert (MXK : mx = 2) by (unfold mxA; apply (mx_found _ 2); [lia | exact ZZ | exact K2]).
        rewrite MXK. split; [reflexivity | lia]. }
    max_zero 2 ZZ K2.
    apply evtF_done. unfold max_post. do 2 eexists. right. split; [reflexivity|]. intros j Hj. apply ZZ. lia.
  Qed.
End P.
End CANSEC1.
End ItB_max.

Module ItB_min.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import Arr MemAnd3More.Bytes.
Import MachineStepsAndNumberGoals.ZBridge.
Import Shadow.
Import BImg.
Import ZIface InflateState
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.Inftrees
  ItCovMathAnd3More.ItableModel.
Import StepFAndExecF.StepF.
Import U2AShadow U2AArrAnd3More.U2AArr U2AKit ItAKit ItAPureAndItBridgeA.ItAPure.
Import It_baseAndIt_ldefs.ItB_base.
Import STRW_memsetAndRunDraw.RunDraw.
(* the settings that this module had from the files that it loads *)
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.
Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= StepFAndExecF.StepF.step_core_of_stepf segs RNG
  R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= StepFAndExecF.StepF.zstep_of_stepf.
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_sh0 | solve_load_image ].
Local Ltac acc_hint ::= acc_hint_sh.

Section CANSEC1. Context {rc : runConstT}.
Section P.
  Variables (RNG : footprint) (FR : bvmap 5 word) (fc : bv 32) (gp tp : word).
  Variables (SP SPA S F PB top TY : Z) (m1 : amem).
  Variables (lf wf cf : Z -> Z) (lo codes bits : Z).
  Hypothesis CX : itb_ctx RNG SP SPA S F PB top m1.
  Hypothesis Hcodes : 0 <= codes <= 288.
  Hypothesis Hbits : 1 <= bits <= 15.

  Notation LP := (S + 168 + 2 * lo).
  Notation ST := (bst SP SPA S F PB LP TY gp tp FR fc).
  Notation cA := (arr_get (cntA lf lo codes)).
  Notation mx := (mxA lf lo codes).
  Notation mn := (mnA lf lo codes).
  Notation rt := (rootA lf lo codes bits).
  Notation SHPB := (Z_to_bv 64 (Z.shiftr PB 3 + 2147450880)).

  Lemma cA_range' : forall j, 0 <= cA j <= codes.
  Proof. intros j. rewrite cntA_eq. apply cntK_le; lia. Qed.

  Lemma mxmn_facts : 1 <= mx -> 1 <= mn <= mx /\ mx <= 15 /\ 1 <= rt <= 15 /\ mn <= rt /\
    rt = (let r := (if bits <? mx then bits else mx) in if mn <? r then r else mn).
  Proof.
    intros H1. pose proof (mx_range (cntA lf lo codes)) as MR.
    pose proof (mn_range (cntA lf lo codes) mx ltac:(unfold mxA in *; lia)) as NR.
    unfold rootA, itm_root. unfold mnA in *. unfold mxA in *.
    set (mxv := itm_max (cntA lf lo codes)) in *. set (mnv := itm_min (cntA lf lo codes) mxv) in *.
    destruct (Z.ltb_spec mxv bits); destruct (Z.ltb_spec bits mxv); try lia;
      destruct (Z.ltb_spec mxv mnv); destruct (Z.ltb_spec bits mnv); destruct (Z.ltb_spec mnv mxv); destruct (Z.ltb_spec mnv bits); cbv zeta; lia.
  Qed.

  Definition left_pre (m : amem) (x1 x5 x6 x7 x17 x25 x28 x29 x30 x31 : word) : machine_state -> Prop :=
    fun ms' => exists (q10 q16 : word),
      ms' = ST x1 x5 x6 x7 q10 (Z_to_bv 64 (if mx =? 1 then 1 else 0)) (Z_to_bv 64 mn) SHPB (Z_to_bv 64 rt) (Z_to_bv 64 mx)
               q16 x17 x25 x28 x29 x30 x31 0x97108 m
      /\ 1 <= mx.

  Lemma it_min_loop : forall (k : nat) (i r7 : Z) (m : amem)
      (v0 v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v88 v96 v104 v112 v120 v128 v136 v144 : word) (offs : Z -> Z) (next bitsw : word)
      (x1 x5 x6 x7 x16 x17 x25 x28 x29 x30 x31 : word),
    Z.of_nat k = mx - i -> 1 <= i < mx -> 2 <= mx <= 15 -> r7 = (if bits <? mx then bits else mx) ->
    (forall j, 1 <= j < i -> cA j = 0) ->
    itb_inv SPA S F PB m1 m v0 v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v88 v96 v104 v112 v120 v128 v136 v144 cA offs lf wf cf next bitsw ->
    evtF bsegs RNG (left_pre m x1 x5 x6 x7 x17 x25 x28 x29 x30 x31)
      (ST x1 x5 x6 x7 (Z_to_bv 64 (F + 32 + 2 * i)) (Z_to_bv 64 (mx - i)) (Z_to_bv 64 i) SHPB (Z_to_bv 64 r7) (Z_to_bv 64 mx)
          x16 x17 x25 x28 x29 x30 x31 0x970d8 m).
  Proof using All.
    induction k as [|k IH]; intros i r7 m v0 v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v88 v96 v104 v112 v120 v128 v136 v144 offs next bitsw
      x1 x5 x6 x7 x16 x17 x25 x28 x29 x30 x31 Hk Hi Hmx Hr7 HZ INV; [lia|].
    pose proof INV as INV0. open_ctx CX. open_inv INV. unfold bst.
    pose proof (cA_range' i) as RCI.
    pose proof (mxmn_facts ltac:(lia)) as (MN1 & MX15 & RT & MNRT & RTEQ). cbv zeta in RTEQ.
    assert (R7 : 1 <= r7 <= 15 /\ r7 <= mx) by (subst r7; destruct (Z.ltb_spec bits mx); lia).
    pose proof (f16arr_read bsegs m (F + 32) 16 _ i _ CNT ltac:(lia) eq_refl) as RD.
    zs. rewrite (zx16_small (cA i)) by lia. clear RD.
    zs. zbr0 K.
    -
      assert (MNI : mn = i) by (unfold mnA; apply mn_found; [lia | lia | exact HZ | exact K]).
      zs. zs. zbr0 K2.
      + apply evtF_done. unfold left_pre. do 2 eexists. split; [|lia].
        replace (mx =? 1) with false by (symmetry; apply Z.eqb_neq; lia).
        replace rt with r7 by (rewrite RTEQ, <- Hr7, MNI; destruct (Z.ltb_spec i r7); lia).
        rewrite MNI. reflexivity.
      + zs. apply evtF_done. unfold left_pre. do 2 eexists. split; [|lia].
        replace (mx =? 1) with false by (symmetry; apply Z.eqb_neq; lia).
        replace rt with i by (rewrite RTEQ, <- Hr7, MNI; destruct (Z.ltb_spec i r7); lia).
        rewrite MNI. reflexivity.
    -
      zs. setreg 12 (Z_to_bv 64 (i + 1)) ltac:(rewrite swrap32_small by lia; reflexivity).
      zs. zs. zs. zbr0 K2.
      +
        setreg 10 (Z_to_bv 64 (F + 32 + 2 * (i + 1))) ltac:(f_equal; lia).
        setreg 11 (Z_to_bv 64 (mx - (i + 1))) ltac:(f_equal; lia).
        eapply (IH (i + 1) r7); [lia | lia | lia | exact Hr7 | | exact INV0].
        intros j Hj. destruct (Z.eq_dec j i) as [->|]; [exact K | apply HZ; lia].
      +
        assert (MNI : mn = mx).
        { unfold mnA. apply mn_all; [lia|]. intros j Hj. destruct (Z.eq_dec j i) as [->|]; [exact K | apply HZ; lia]. }
        zs. zs. zbr K3.
        zs. apply evtF_done. unfold left_pre. do 2 eexists. split; [|lia].
        replace (mx =? 1) with false by (symmetry; apply Z.eqb_neq; lia).
        replace rt with mx by (rewrite RTEQ, <- Hr7, MNI; destruct (Z.ltb_spec mx r7); lia).
        rewrite MNI. replace (mx - i + -1) with 0 by lia. reflexivity.
  Qed.

  Lemma it_rootmin : forall (m : amem)
      (v0 v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v88 v96 v104 v112 v120 v128 v136 v144 : word) (offs : Z -> Z) (next bitsw : word)
      (x1 x5 x6 x7 x10 x11 x12 x16 x17 x25 x28 x29 x30 x31 : word),
    2 <= mx ->
    itb_inv SPA S F PB m1 m v0 v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v88 v96 v104 v112 v120 v128 v136 v144 cA offs lf wf cf next bitsw ->
    evtF bsegs RNG (left_pre m x1 x5 x6 x7 x17 x25 x28 x29 x30 x31)
      (ST x1 x5 x6 x7 x10 x11 x12 SHPB (Z_to_bv 64 bits) (Z_to_bv 64 mx) x16 x17 x25 x28 x29 x30 x31 0x970c4 m).
  Proof using All.
    intros until x31. intros Hmx INV.
    pose proof (mxmn_facts ltac:(lia)) as (MN1 & MX15 & RT & MNRT & RTEQ).
    unfold bst. zs. zbr0 K.
    -
      zs. zs. zs.
      pose proof (it_min_loop (Z.to_nat (mx - 1)) 1 bits m v0 v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v88 v96 v104 v112 v120 v128 v136 v144 offs next bitsw
                    x1 x5 x6 x7 x16 x17 x25 x28 x29 x30 x31 ltac:(lia) ltac:(lia) ltac:(lia)
                    ltac:(destruct (Z.ltb_spec bits mx); lia) ltac:(intros; lia) INV) as HL.
      replace (F + 32 + 2 * 1) with (F + 34) in HL by lia.
      replace (mx - 1) with (mx + -1) in HL by lia. exact HL.
    - zs. zs. zs. zs.
      pose proof (it_min_loop (Z.to_nat (mx - 1)) 1 mx m v0 v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v88 v96 v104 v112 v120 v128 v136 v144 offs next bitsw
                    x1 x5 x6 x7 x16 x17 x25 x28 x29 x30 x31 ltac:(lia) ltac:(lia) ltac:(lia)
                    ltac:(destruct (Z.ltb_spec bits mx); lia) ltac:(intros; lia) INV) as HL.
      replace (F + 32 + 2 * 1) with (F + 34) in HL by lia.
      replace (mx - 1) with (mx + -1) in HL by lia. exact HL.
  Qed.

  Definition low_post (m : amem) (x1 x5 x6 x7 x11 x12 x15 x16 x17 x25 x28 x29 x30 x31 : word) : machine_state -> Prop :=
    fun ms' => left_pre m x1 x5 x6 x7 x17 x25 x28 x29 x30 x31 ms'
      \/ (exists q10 : word, ms' = ST x1 x5 x6 x7 q10 x11 x12 SHPB (Z_to_bv 64 bits) x15 x16 x17 x25 x28 x29 x30 x31 0x97c08 m /\ mx = 0).

  Lemma it_low : forall (m : amem)
      (v0 v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v88 v96 v104 v112 v120 v128 v136 v144 : word) (offs : Z -> Z) (next bitsw : word)
      (x1 x5 x6 x7 x10 x11 x12 x15 x16 x17 x25 x28 x29 x30 x31 : word),
    (forall j, 2 <= j <= 15 -> cA j = 0) ->
    itb_inv SPA S F PB m1 m v0 v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v88 v96 v104 v112 v120 v128 v136 v144 cA offs lf wf cf next bitsw ->
    evtF bsegs RNG (low_post m x1 x5 x6 x7 x11 x12 x15 x16 x17 x25 x28 x29 x30 x31)
      (ST x1 x5 x6 x7 x10 x11 x12 SHPB (Z_to_bv 64 bits) x15 x16 x17 x25 x28 x29 x30 x31 0x97bd4 m).
  Proof using All.
    intros until x31. intros HZ INV. open_ctx CX. open_inv INV. unfold bst.
    pose proof (cA_range' 1) as R1.
    pose proof (f16arr_read bsegs m (F + 32) 16 _ 1 _ CNT ltac:(lia) eq_refl) as RD.
    zs. rewrite (zx16_small (cA 1)) by lia. clear RD.
    zs. zbr0 K.
    -
      apply evtF_done. unfold low_post. right. eexists. split; [reflexivity|].
      unfold mxA. apply mx_zero. intros j Hj. destruct (Z.eq_dec j 1) as [->|]; [exact K | apply HZ; lia].
    -
      assert (MX1 : mx = 1) by (unfold mxA; apply (mx_found _ 1); [lia | intros j Hj; apply HZ; lia | exact K]).
      pose proof (mxmn_facts ltac:(lia)) as (MN1 & MX15 & RT & MNRT & RTEQ). cbv zeta in RTEQ.
      zs. setreg 14 (Z_to_bv 64 1) ltac:(replace (0 <? bits) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).
      zs. zs. zs. zs. zs.
      apply evtF_done. unfold low_post. left. unfold left_pre. do 2 eexists. split; [|lia].
      assert (MN : mn = 1) by lia.
      replace rt with 1 by (rewrite RTEQ, MX1, MN; destruct (Z.ltb_spec bits 1); destruct (Z.ltb_spec 1 bits); try lia; destruct (Z.ltb_spec 1 1); lia).
      rewrite MX1, MN. reflexivity.
  Qed.
End P.
End CANSEC1.
End ItB_min.

Module ItB_sort.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import Arr MemAnd3More.Bytes.
Import MachineStepsAndNumberGoals.ZBridge.
Import Shadow.
Import BImg.
Import ZIface InflateState
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.Inftrees
  ItCovMathAnd3More.ItableModel.
Import StepFAndExecF.StepF.
Import U2AShadow U2AArrAnd3More.U2AArr U2AKit ItAKit ItAPureAndItBridgeA.ItAPure.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2A.UbFit2.
Import It_baseAndIt_ldefs.ItB_base.
Import STRW_memsetAndRunDraw.RunDraw.
(* the settings that this module had from the files that it loads *)
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= ZArithSel.gdisp ltac:(LiaTuning.lia_tuned).
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.
Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= StepFAndExecF.StepF.step_core_of_stepf segs RNG
  R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= StepFAndExecF.StepF.zstep_of_stepf.
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_sh0 | solve_load_image ].
Local Ltac acc_hint ::= acc_hint_sh.

Section CANSEC1. Context {rc : runConstT}.
Section P.
  Variables (RNG : footprint) (FR : bvmap 5 word) (fc : bv 32) (gp tp : word).
  Variables (SP SPA S F PB top TY : Z) (m1 : amem).
  Variables (lf wf cf : Z -> Z) (lo codes : Z).
  Hypothesis CX : itb_ctx RNG SP SPA S F PB top m1.
  Hypothesis Hlf : forall i, 0 <= i < 320 -> 0 <= lf i < 65536.
  Hypothesis Hlo : 0 <= lo.
  Hypothesis Hlc : lo + codes <= 320.
  Hypothesis Hcodes : 0 <= codes <= 288.
  Hypothesis Hl15 : forall s, 0 <= s < codes -> lf (lo + s) <= 15.
  Hypothesis SOK : it_sort_ok (lensA lf) lo codes (offsA lf lo codes) 288 = true.

  Notation LP := (S + 168 + 2 * lo).
  Notation ST := (bst SP SPA S F PB LP TY gp tp FR fc).
  Notation cA := (arr_get (cntA lf lo codes)).
  Notation SKo i := (fst (itm_sort_k (lensA lf) lo i (offsA lf lo codes) (workA wf))).
  Notation SKw i := (snd (itm_sort_k (lensA lf) lo i (offsA lf lo codes) (workA wf))).

  Definition sort_post (v0 v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v88 v96 v104 v112 v120 v128 v136 v144 : word) (next bitsw : word)
      (x1 x12 x13 x14 x15 : word) : machine_state -> Prop :=
    fun ms' => exists (m : amem) (q5 q6 q7 q10 q11 q17 q25 q28 q29 q30 q31 : word) (of : Z -> Z),
      ms' = ST x1 q5 q6 q7 q10 q11 x12 x13 x14 x15 (Z_to_bv 64 (F + 96)) q17 q25 q28 q29 q30 q31 0x973b8 m
      /\ itb_inv SPA S F PB m1 m v0 v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v88 v96 v104 v112 v120 v128 v136 v144 cA of lf
                 (arr_get (work1A lf lo codes wf)) cf next bitsw.

  Lemma it_sort_loop : forall (k : nat) (i : Z) (m : amem)
      (v0 v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v88 v96 v104 v112 v120 v128 v136 v144 : word) (of wfi : Z -> Z) (next bitsw : word)
      (x1 x10 x11 x12 x13 x14 x15 x31 : word),
    Z.of_nat k = codes - i -> 0 <= i < codes ->
    (forall j, 1 <= j <= 15 -> of j = arr_get (SKo i) j) ->
    (forall j, 0 <= j < 288 -> wfi j = arr_get (SKw i) j) ->
    itb_inv SPA S F PB m1 m v0 v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v88 v96 v104 v112 v120 v128 v136 v144 cA of lf wfi cf next bitsw ->
    evtF bsegs RNG (sort_post v0 v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v88 v96 v104 v112 v120 v128 v136 v144 next bitsw x1 x12 x13 x14 x15)
      (ST x1 (Z_to_bv 64 (Z.lxor (F + 96) 18446744073709551615)) (Z_to_bv 64 (Z.land LP 1)) (Z_to_bv 64 (Z.lxor LP 18446744073709551615))
          x10 x11 x12 x13 x14 x15 (Z_to_bv 64 (F + 96)) (Z_to_bv 64 i)
          (Z_to_bv 64 (Z.shiftl codes 32)) (Z_to_bv 64 16) (Z_to_bv 64 codes) (Z_to_bv 64 1) x31 0x972fc m).
  Proof using All.
    induction k as [|k IH]; intros i m v0 v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v88 v96 v104 v112 v120 v128 v136 v144 of wfi next bitsw
      x1 x10 x11 x12 x13 x14 x15 x31 Hk Hi HOF HWF INV; [lia|].
    open_ctx CX. open_inv INV. unfold bst.
    pose proof (Hlf (lo + i) ltac:(lia)) as L0. pose proof (Hl15 i Hi) as L15.
    assert (HOr : forall j, 0 <= arr_get (SKo i) j < 65536) by (intros j; unfold offsA; apply itm_sort_k_offs_range).
    assert (J : forall (mj : amem) (ofj wfj : Z -> Z) (y10 y11 y31 : word),
      (forall j, 1 <= j <= 15 -> ofj j = arr_get (SKo (i + 1)) j) ->
      (forall j, 0 <= j < 288 -> wfj j = arr_get (SKw (i + 1)) j) ->
      itb_inv SPA S F PB m1 mj v0 v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v88 v96 v104 v112 v120 v128 v136 v144 cA ofj lf wfj cf next bitsw ->
      evtF bsegs RNG (sort_post v0 v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v88 v96 v104 v112 v120 v128 v136 v144 next bitsw x1 x12 x13 x14 x15)
        (ST x1 (Z_to_bv 64 (Z.lxor (F + 96) 18446744073709551615)) (Z_to_bv 64 (Z.land LP 1)) (Z_to_bv 64 (Z.lxor LP 18446744073709551615))
            y10 y11 x12 x13 x14 x15 (Z_to_bv 64 (F + 96)) (Z_to_bv 64 i)
            (Z_to_bv 64 (Z.shiftl codes 32)) (Z_to_bv 64 16) (Z_to_bv 64 codes) (Z_to_bv 64 1) y31 0x972f4 mj)).
    { intros mj ofj wfj y10 y11 y31 HOFj HWFj INVj. unfold bst.
      zs. zs. zbr0 KJ.
      -
        apply evtF_done. unfold sort_post. exists mj. do 11 eexists. exists ofj. split; [reflexivity|].
        destruct INVj as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9). split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
        split; [exact A4|]. split; [exact A5|]. split; [exact A6|]. split; [exact A7|]. split; [| exact A9].
        eapply f16arr_ext; [exact A8|]. intros j Hj. rewrite (HWFj j) by lia.
        unfold work1A. rewrite itm_work_eq. replace codes with (i + 1) by lia. reflexivity.
      - eapply (IH (i + 1)); [lia | lia | exact HOFj | exact HWFj | exact INVj]. }
    zs. setreg 10 (Z_to_bv 64 (2 * i)) ltac:(rewrite shl1_2x; reflexivity).
    zs. ubg. zs. ubg.
    zs. replace (S + 168 + 2 * lo + 2 * i) with (S + 168 + 2 * (lo + i)) by lia.
    do 4 zs.
    pose proof (f16arr_read bsegs m (S + 168) 320 lf (lo + i) _ LENS ltac:(lia) eq_refl) as RD.
    zs. rewrite (zx16_small (lf (lo + i))) by lia. clear RD.
    zs. zbr0 KZ.
    -
      eapply (J m of wfi); [| | close_inv].
      + intros j Hj. rewrite sort_k_skip; [apply HOF; exact Hj | lia | rewrite lensA_get; exact KZ].
      + intros j Hj. rewrite sort_k_skip; [apply HWF; exact Hj | lia | rewrite lensA_get; exact KZ].
    - pose proof (sort_ok_at (lensA lf) lo codes (offsA lf lo codes) (workA wf) 288 i SOK ltac:(lia) ltac:(rewrite lensA_get; exact KZ)) as HO.
      rewrite lensA_get in HO.
      assert (EO : of (lf (lo + i)) = arr_get (SKo i) (lf (lo + i))) by (apply HOF; lia).
      zs. ubg.
      zs. setreg 10 (Z_to_bv 64 (2 * lf (lo + i))) ltac:(rewrite shl1_2x; reflexivity).
      zs. ubg.
      zs.
      do 4 zs.
      f16_open_at OFFS (lf (lo + i)) C EC CH CC. rewrite EO in CC.
      zs. rewrite (zx16_small (arr_get (SKo i) (lf (lo + i)))) by lia.
      zs. zs. setreg 10 (Z_to_bv 64 (2 * arr_get (SKo i) (lf (lo + i)))) ltac:(rewrite shl1_2x; reflexivity).
      zs. zs.
      f16_close_at CH CC EC (arr_get (SKo i) (lf (lo + i)) + 1) OFFS; [reflexivity|]. subst C.
      zs. ubg.
      zs. setreg 11 (Z_to_bv 64 0) ltac:(replace (S + 808 + 2 * arr_get (SKo i) (lf (lo + i)) <? 1) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
      zs. zs.
      zs. ubg.
      zs. zs. ubg.
      do 4 zs.
      f16_open_at WORK (arr_get (SKo i) (lf (lo + i))) D ED WH WC.
      zs.
      f16_close_at WH WC ED i WORK; [reflexivity|]. subst D.
      eapply (J _ (fupd of (lf (lo + i)) (arr_get (SKo i) (lf (lo + i)) + 1)) (fupd wfi (arr_get (SKo i) (lf (lo + i))) i)); [| | close_inv].
      + intros j Hj. rewrite sort_k_take by (try lia; rewrite lensA_get; exact KZ). cbv zeta. rewrite lensA_get. cbn [fst].
        rewrite arr_get_set. unfold arr_inb. rewrite (proj1 (sort_k_len _ _ _ _ _)), offsA_len.
        rewrite wrap16_small by lia. unfold fupd.
        destruct (Z.eqb_spec j (lf (lo + i))) as [->|NE].
        * rewrite Z.eqb_refl. replace ((0 <=? lf (lo + i)) && (lf (lo + i) <? 16)) with true by (symmetry; apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
          reflexivity.
        * replace (lf (lo + i) =? j) with false by (symmetry; apply Z.eqb_neq; lia). cbn [andb]. apply HOF. exact Hj.
      + intros j Hj. rewrite sort_k_take by (try lia; rewrite lensA_get; exact KZ). cbv zeta. rewrite lensA_get. cbn [snd].
        rewrite (wrap16_small i) by lia. rewrite <- fupd_arr_set by (rewrite (proj2 (sort_k_len _ _ _ _ _)), workA_len; lia).
        unfold fupd. destruct (j =? arr_get (SKo i) (lf (lo + i))); [reflexivity | apply HWF; exact Hj].
  Qed.
  Lemma it_sort : forall (m : amem)
      (v0 v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v88 v96 v104 v112 v120 v128 v136 v144 : word) (of : Z -> Z) (next bitsw : word)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x17 x28 x29 x30 x31 : word),
    (forall k, 1 <= k <= 15 -> of k = arr_get (offsA lf lo codes) k) ->
    itb_inv SPA S F PB m1 m v0 v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v88 v96 v104 v112 v120 v128 v136 v144 cA of lf wf cf next bitsw ->
    evtF bsegs RNG (sort_post v0 v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v88 v96 v104 v112 v120 v128 v136 v144 next bitsw x1 x12 x13 x14 x15)
      (ST x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 (Z_to_bv 64 (F + 96)) x17 (Z_to_bv 64 codes) x28 x29 x30 x31 0x972c4 m).
  Proof using All.
    intros until x31. intros HOF INV. open_ctx CX. unfold bst. zs. zbr0 K.
    -
      apply evtF_done. unfold sort_post. exists m. do 11 eexists. exists of. split; [reflexivity|].
      destruct INV as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9). split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
      split; [exact A4|]. split; [exact A5|]. split; [exact A6|]. split; [exact A7|]. split; [| exact A9].
      eapply f16arr_ext; [exact A8|]. intros j Hj. unfold work1A. rewrite itm_work_eq, itm_sort_k_0 by lia. cbn [snd].
      symmetry. apply workA_get.
    - zs. ubg. zs. zs. zs. zs. zs. zs. zs.
      setreg 29 (Z_to_bv 64 codes) ltac:(rewrite Z.mod_small by lia; reflexivity).
      zs. setreg 30 (Z_to_bv 64 1) ltac:(replace (0 <? S + 808) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).
      zs.
      pose proof (it_sort_loop (Z.to_nat codes) 0 m v0 v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v88 v96 v104 v112 v120 v128 v136 v144 of wf next bitsw
                    x1 x10 x11 x12 x13 x14 x15 x31 ltac:(lia) ltac:(lia)) as HL.
      apply HL; [| | exact INV].
      + intros j Hj. rewrite itm_sort_k_0 by lia. cbn [fst]. apply HOF. exact Hj.
      + intros j Hj. rewrite itm_sort_k_0 by lia. cbn [snd]. symmetry. apply workA_get.
  Qed.
End P.
End CANSEC1.
End ItB_sort.
