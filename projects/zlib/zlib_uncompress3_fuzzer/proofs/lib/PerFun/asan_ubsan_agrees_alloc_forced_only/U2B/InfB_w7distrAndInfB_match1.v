(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/InfB_dist2.v, SHA-256
   e37a4d07ea97684f965b31f8a643f3e9a25bbed897c26bdfdebe5538ef9c0052 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/InfB_w7distr.v, SHA-256
   752bfe1c27e7a57bbb3b5b7b5ea4f95fa1268edfb35046c4486ec6a10445ea33 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/InfB_w7lenr.v, SHA-256
   fb66df9cb1811e61c6b4115af107efd856f1da040ce8fe153e2c47190af01072 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/InfB_len_.v, SHA-256
   359166de2b240d3fdff1c1d9e8ba835570f4041c9edf14acd68ef1d9cab0dd93 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/InfB_match1.v, SHA-256
   2ca30592ec8789c746ef07116ee2342b332e8e260acc740310290f292abb4e0a; 5 files joined in one, each a module with its old
   name; loads name the new library's files; tactic settings that came from other files are Local lines; names the
   joined files without a walk for the modules that stand there now. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/InfB_w7distrAnd4More.v,
   SHA-256 d694987c95cd3cba8815effcf4c66a854c35c4fc3ca30cfd728800fffc102df5; 2 modules of that file joined in this one;
   one lemma that nothing uses left out; loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/InfB_w7distrAndInfB_match1.v,
   SHA-256 eb6cc64458036d6ea4e726511c8f915b6e4ddff555059777ade1518e15b5278e; with the module paths, addresses and sizes
   of this target; the room for the output may be 0 bytes, since this harness can pass that length. *)
(* 2 modules, each named after the file that it was; other files name them InfB_w7distrAndInfB_match1.<module>:
   InfB_w7distr, InfB_match1. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From stdpp Require gmap.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Arr MemAnd3More
  MachineStepsAndNumberGoals Tac InitMem StoreFast LiaTuning ZifyLit MachineSteps_FastStepsAndStepDiet.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Shadow
  StepFAndExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require BImg
  Stdio_kitAndRtCells ABase ABytes BothStatementsAndWalkKit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require C8_Iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require KitCore_general.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel Require ZIface
  InflateState InflateInvTabAndInflateInv.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK Require IDefs.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require U2AShadow U2AKit
  U2AArrAnd3More U2ABlobAndU2AStore InfAGlue InfPure_entryAnd3More InfPure_w7 InfAGlue_w7b InfPure_w7e InfPure_w7f.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2A Require U2AObj
  InfPure_w7hAndUbFit2_data.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2B Require U2BObj
  U2GlueAndU2Client U2IfaceAnd2More InfBBase InfBKit InfBTables Inf_uwAnd6More InfB_w7tabAnd3More U2BKit U2BKit_p04
  InfBTraps InfB_w7pull InfGlueEAnd3More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.

Module InfB_w7distr.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import Arr MemAnd3More.Bytes.
Import MachineStepsAndNumberGoals.ZBridge.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac InitMem
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.StoreFast.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.AsanCtrl.
Import Shadow.
Import BImg Stdio_kitAndRtCells.RtCells.
Import C8_Iface.RtCells.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.ABase.

Import C8_Iface.ABase.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.ABytes.
Import KitCore_general.ABase BothStatementsAndWalkKit.AMalloc_iface.
Import BothStatementsAndWalkKit.AUri_kit.
Import ZIface InflateState InflateInvTabAndInflateInv.InflateInv.
Import IDefs.
Import U2AShadow U2AKit U2AArrAnd3More.U2AArr.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2A.U2AObj.
Import U2ABlobAndU2AStore.U2AStore
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.InfAGlue
  InfPure_entryAnd3More.InfPure InfPure_w7 U2AArrAnd3More.InfAGlue_w7.
Import InfPure_entryAnd3More.InfPure_w7d.
Import InfPure_w7hAndUbFit2_data.InfPure_w7h.
Import InfAGlue_w7b.
Import U2BObj U2GlueAndU2Client.U2BClient U2IfaceAnd2More.U2BIface InfBBase InfBKit InfBTables
  Inf_uwAnd6More.InfB_w7base InfB_w7tabAnd3More.InfB_w7tab InfB_w7tabAnd3More.InfB_w7tab16.
Import StepFAndExecF.StepF.
Import U2BKit U2BKit_p04 InfBTraps.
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
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs ::= Tac.transport_chunks_of_tac segs m a bs.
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
Local Ltac solve_load ::= first [ solve_load_sh0 | solve_load_shlit | solve_load_base | solve_load_image ].
Local Ltac acc_hint ::= acc_hint_sh.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= farr_store_extra m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= farr_call_extra segs W m m' MU WM.
Local Ltac ub_is_trap pc ::= ub_in_traps inf_traps pc.


Lemma swrap32_submod_d : forall a b, -2147483648 <= a - b < 2147483648 ->
  bv_swrap 32 (a mod 18446744073709551616 - b mod 18446744073709551616) = a - b.
Proof.
  intros a b Hab. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (4294967296 / 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.

Lemma cw_land15_op : forall c, 0 <= code_op c <= 15 -> Z.land c 15 = code_op c.
Proof.
  intros c H. unfold code_op in *. replace (Z.land c 15) with (Z.land (Z.land c 255) 15) by (rewrite <- Z.land_assoc; reflexivity).
  exact (small_land_lo (Z.land c 255) 4 H ltac:(lia)).
Qed.

Lemma shl32_shr29 : forall x, 0 <= x < 4294967296 -> Z.shiftr (Z.shiftl x 32 mod 18446744073709551616) 29 = 8 * x.
Proof.
  intros x Hx. rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 32) with 4294967296. rewrite Z.mod_small by lia.
  rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 29) with 536870912. Z.div_mod_to_equations. lia.
Qed.

Section CANSEC1. Context {rc : runConstT}.
Section S.
  Variables (RNG : footprint) (POST : machine_state -> Prop).

  Lemma dist_drop2 : forall (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x13 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x29 x30 : word) (FR : bvmap 5 word) (fc : bv 32) (m : amem) (c1 c2 A4 T6 H : Z),
    0 <= H < 18446744073709551616 -> 0 <= c1 < 4294967296 -> 0 <= c2 < 4294967296 -> 0 <= code_bits c1 <= 15 -> 0 <= A4 - T6 <= 64 ->
    evtF bsegs RNG POST (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (code_bits c1)) x11 (Z_to_bv 64 c2) (Z_to_bv 64 (code_op c2)) (Z_to_bv 64 (A4 - T6)) x15 x16 x17 x18 x19 x21 x25 x22 (Z_to_bv 64 (H / 2 ^ code_bits c1)) x20 x23 x26 x27 (Z_to_bv 64 (Z.shiftr c1 8)) x29 x30 (Z_to_bv 64 T6)) FR (Z_to_bv 64 0x92114) fc None m (seg_rom bsegs)) ->
    evtF bsegs RNG POST (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 (Z_to_bv 64 c2) x13 (Z_to_bv 64 A4) x15 x16 x17 x18 x19 x21 x25 x22 (Z_to_bv 64 H) x20 x23 x26 x27 (Z_to_bv 64 (Z.shiftr c1 8)) x29 x30 (Z_to_bv 64 T6)) FR (Z_to_bv 64 0x92104) fc None m (seg_rom bsegs)).
  Proof.
    intros until H. intros HH C1R C2R RB AS K.
    pose proof (cw_land31 c1 RB) as L31. pose proof (cw_shr8_range c1 C1R) as S8R.
    zs. rewrite (swrap32_submod_d A4 T6) by lia.
    zs. rewrite ?(Z.mod_small (Z.shiftr c1 8)) by lia. rewrite L31.
    zs. rewrite ?(Z.mod_small c2 18446744073709551616) by lia. change (Z.land c2 255) with (code_op c2).
    zs. rewrite (srl_div H (code_bits c1)) by lia.
    exact K.
  Qed.

  Lemma dist_join1 : forall (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32) (m : amem) (c : Z),
    0 <= c < 4294967296 ->
    evtF bsegs RNG POST (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (Z.shiftl (code_val c) 16)) x11 (Z_to_bv 64 c) x13 x14 x15 x16 x17 x18 x19 x21 x25 x22 x24 x20 x23 x26 x27 (Z_to_bv 64 (Z.shiftr c 8)) (Z_to_bv 64 (code_bits c)) x30 x31) FR (Z_to_bv 64 0x91e80) fc None m (seg_rom bsegs)) ->
    evtF bsegs RNG POST (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (code_val c)) x11 (Z_to_bv 64 (Z.land c 65535)) x13 x14 x15 x16 x17 x18 x19 x21 x25 x22 x24 x20 x23 x26 x27 x28 x29 x30 x31) FR (Z_to_bv 64 0x91e70) fc None m (seg_rom bsegs)).
  Proof.
    intros until c. intros CR K.
    pose proof (code_val_range c) as VALR. pose proof (cw_shr8_range c CR) as S8R.
    assert (LO : 0 <= Z.land c 65535 < 65536) by (change 65535 with (Z.ones 16); rewrite Z.land_ones by lia; apply Z.mod_pos_bound; lia).
    assert (SH : 0 <= Z.shiftl (code_val c) 16 < 4294967296) by (rewrite Z.shiftl_mul_pow2 by lia; change (2 ^ 16) with 65536; lia).
    zs. zs. rewrite ?(Z.mod_small (Z.shiftl (code_val c) 16)) by lia.
    rewrite (code_word_join c CR).
    zs. zs. change (Z.land (Z.shiftr c 8) 255) with (code_bits c).
    exact K.
  Qed.

  Lemma dist_join2 : forall (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32) (m : amem) (c rb : Z),
    0 <= c < 4294967296 -> 1 <= rb <= 15 ->
    evtF bsegs RNG POST (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (code_bits c + rb)) x11 (Z_to_bv 64 c) x13 x14 x15 x16 x17 x18 x19 x21 x25 x22 x24 x20 (Z_to_bv 64 (code_bits c)) (Z_to_bv 64 (Z.shiftr c 8)) x27 x28 (Z_to_bv 64 rb) x30 x31) FR (Z_to_bv 64 0x91ff8) fc None m (seg_rom bsegs)) ->
    evtF bsegs RNG POST (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (code_val c)) x11 (Z_to_bv 64 (Z.land c 65535)) x13 x14 x15 x16 x17 x18 x19 x21 x25 x22 x24 x20 x23 x26 x27 x28 (Z_to_bv 64 rb) x30 x31) FR (Z_to_bv 64 0x91fe4) fc None m (seg_rom bsegs)).
  Proof.
    intros until rb. intros CR RB K.
    pose proof (code_val_range c) as VALR. pose proof (cw_shr8_range c CR) as S8R.
    assert (LO : 0 <= Z.land c 65535 < 65536) by (change 65535 with (Z.ones 16); rewrite Z.land_ones by lia; apply Z.mod_pos_bound; lia).
    assert (SH : 0 <= Z.shiftl (code_val c) 16 < 4294967296) by (rewrite Z.shiftl_mul_pow2 by lia; change (2 ^ 16) with 65536; lia).
    zs. zs. rewrite ?(Z.mod_small (Z.shiftl (code_val c) 16)) by lia.
    rewrite (code_word_join c CR).
    zs. zs. zs. change (Z.land (Z.shiftr c 8) 255) with (code_bits c).
    exact K.
  Qed.

  Lemma dist_six_b1 : forall (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x23 x25 x26 x27 x28 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32) (m : amem) (rb op H B bz : Z),
    0 <= B <= 40 -> 0 <= H < 2 ^ B -> 0 <= bz < 256 -> 1 <= rb <= 15 -> 1 <= op -> rb + op <= 15 ->
    evtF bsegs RNG POST (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 ((H + bz * 2 ^ B) mod 2 ^ (rb + op) / 2 ^ rb)) x11 x12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 (2 ^ (rb + op) - 1)) x25 (Z_to_bv 64 B) (Z_to_bv 64 (H + bz * 2 ^ B)) x20 x23 x26 x27 x28 (Z_to_bv 64 rb) x30 x31) FR (Z_to_bv 64 0x92048) fc None m (seg_rom bsegs)) ->
    evtF bsegs RNG POST (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 bz) x11 x12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 (2 ^ (rb + op) - 1)) x25 (Z_to_bv 64 B) (Z_to_bv 64 H) x20 x23 x26 x27 x28 (Z_to_bv 64 rb) x30 x31) FR (Z_to_bv 64 0x92038) fc None m (seg_rom bsegs)).
  Proof.
    intros until bz. intros BR HH BZ RB OP1 OP15 K.
    pose proof (pow2_le_40 B ltac:(lia)) as P40.
    pose proof (pull_bound H B bz ltac:(lia) ltac:(lia) BZ) as PB.
    pose proof (Z.pow_le_mono_r 2 (B + 8) 48 ltac:(lia) ltac:(lia)) as P48. change (2 ^ 48) with 281474976710656 in P48.
    zs. zs.
    rewrite (pull_hold H bz B) by lia.
    remember (H + bz * 2 ^ B) as H1 eqn:EH1.
    pose proof (pow2_le_15 (rb + op) ltac:(lia)) as P15. pose proof (pow2_le_15 rb ltac:(lia)) as PRB. pose proof (pow2_le_15 op ltac:(lia)) as POP.
    pose proof (mod_pow2_bound H1 (rb + op) ltac:(lia)) as MR. pose proof (sidx_range rb op H1 ltac:(lia) ltac:(lia)) as JR.
    zs. rewrite (U2AArrAnd3More.InfAGlue_w7.land_mask_mod H1 (rb + op)) by lia.
    zs. rewrite (srlw_wrap_small (H1 mod 2 ^ (rb + op)) rb) by lia.
    exact K.
  Qed.

  Lemma dist_six_b2 : forall (x1 x2 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32) (m : amem) (TA J val : Z),
    0 <= J < 65536 -> 0 <= val < 65536 -> 0 < TA < 140737488355328 ->
    evtF bsegs RNG POST (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (J + val)) (Z_to_bv 64 (4 * (J + val) + TA)) x12 (Z_to_bv 64 (Z.shiftl (J + val) 32)) x14 (Z_to_bv 64 TA) x16 x17 x18 x19 x21 x25 x22 x24 x20 x23 x26 x27 x28 x29 x30 x31) FR (Z_to_bv 64 0x92064) fc None m (seg_rom bsegs)) ->
    evtF bsegs RNG POST (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 J) (Z_to_bv 64 val) x12 x13 x14 (Z_to_bv 64 TA) x16 x17 x18 x19 x21 x25 x22 x24 x20 x23 x26 x27 x28 x29 x30 x31) FR (Z_to_bv 64 0x9204c) fc None m (seg_rom bsegs)).
  Proof.
    intros until val. intros JR VAL TAR K.
    zs. zs. zs. rewrite (zext32_shift30 (J + val)) by lia.
    zrung [0x92064].
    exact K.
  Qed.

  Lemma dist_six_c : forall (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x14 x15 x17 x18 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 : word) (FR : bvmap 5 word) (fc : bv 32) (m : amem) (TA idx B T6 HV NX1 : Z),
    0 <= B <= 64 -> 0 <= idx < 4294967296 -> 0 < TA < 140737488355328 -> 1 <= HV < 67108864 -> 0 < NX1 < 140737488355328 -> -64 <= T6 <= 64 ->
    evtF bsegs RNG POST (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 1) (Z_to_bv 64 NX1) (Z_to_bv 64 NX1) (Z_to_bv 64 idx) x14 x15 (Z_to_bv 64 1) x17 x18 (Z_to_bv 64 (HV + -1)) x21 x25 (Z_to_bv 64 (B + 8)) x24 x20 x23 x26 x27 x28 x29 x30 (Z_to_bv 64 (T6 + -8))) FR (Z_to_bv 64 0x91fb0) fc None m (seg_rom bsegs)) ->
    evtF bsegs RNG POST (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (Z_to_bv 64 (4 * idx + TA)) (Z_to_bv 64 NX1) (Z_to_bv 64 (Z.shiftl idx 32)) x14 x15 (Z_to_bv 64 1) x17 x18 (Z_to_bv 64 HV) x21 x25 (Z_to_bv 64 B) x24 x20 x23 x26 x27 x28 x29 x30 (Z_to_bv 64 T6)) FR (Z_to_bv 64 0x92070) fc None m (seg_rom bsegs)).
  Proof.
    intros until NX1. intros BR IR TAR HVR NXR T6R K.
    zrung [0x91fb0].
    rewrite ?(Z.mod_small idx) by lia.
    exact K.
  Qed.

  Lemma dist_ck2 : forall (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x12 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32) (m : amem) (A sb : Z),
    0 <= A < 140737488355328 -> (sb = 0 \/ (0 < sb <= 7 /\ A mod 8 + 1 - 1 < sb)) ->
    (forall y : word, evtF bsegs RNG POST (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y (Z_to_bv 64 A) x12 (Z_to_bv 64 sb) x14 x15 x16 x17 x18 x19 x21 x25 x22 x24 x20 x23 x26 x27 x28 x29 x30 x31) FR (Z_to_bv 64 0x92030) fc None m (seg_rom bsegs))) ->
    evtF bsegs RNG POST (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (Z_to_bv 64 A) x12 (Z_to_bv 64 sb) x14 x15 x16 x17 x18 x19 x21 x25 x22 x24 x20 x23 x26 x27 x28 x29 x30 x31) FR (Z_to_bv 64 0x9202c) fc None m (seg_rom bsegs)).
  Proof.
    intros until sb. intros AR CK K.
    ck_branchJ 10 0x92030 CK.
    apply K.
  Qed.

  Lemma dist_six_a1 : forall (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32) (m : amem) (c1 H : Z),
    0 <= H < 18446744073709551616 -> 0 <= c1 < 4294967296 -> 1 <= code_bits c1 <= 15 -> 1 <= code_op c1 -> code_bits c1 + code_op c1 <= 15 ->
    evtF bsegs RNG POST (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (H mod 2 ^ (code_bits c1 + code_op c1) / 2 ^ code_bits c1)) x11 (Z_to_bv 64 (code_val c1)) (Z_to_bv 64 (code_bits c1 + code_op c1)) x14 x15 x16 x17 x18 x19 (Z_to_bv 64 (2 ^ (code_bits c1 + code_op c1) - 1)) x25 x22 (Z_to_bv 64 H) x20 x23 x26 x27 x28 (Z_to_bv 64 (code_bits c1)) x30 x31) FR (Z_to_bv 64 0x91f70) fc None m (seg_rom bsegs)) ->
    evtF bsegs RNG POST (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 (Z_to_bv 64 c1) x13 x14 x15 x16 x17 x18 x19 x21 x25 x22 (Z_to_bv 64 H) x20 x23 x26 x27 x28 (Z_to_bv 64 (code_bits c1)) x30 x31) FR (Z_to_bv 64 0x91f34) fc None m (seg_rom bsegs)).
  Proof.
    intros until H. intros HH C1R RB OP1 OP15 K.
    pose proof (cw_landE000 c1 ltac:(lia)) as LE0. pose proof (code_val_range c1) as VALR.
    pose proof (cw_land15_op c1 ltac:(lia)) as L15.
    set (rb := code_bits c1) in *. set (op := code_op c1) in *.
    pose proof (pow2_le_15 (rb + op) ltac:(lia)) as P15. pose proof (pow2_le_15 rb ltac:(lia)) as PRB. pose proof (pow2_le_15 op ltac:(lia)) as POP.
    pose proof (mod_pow2_bound H (rb + op) ltac:(lia)) as MR. pose proof (sidx_range rb op H ltac:(lia) ltac:(lia)) as JR.
    zs. zs. rewrite ?(Z.mod_small c1 18446744073709551616) by lia. rewrite LE0.
    zrung [0x91f44].
    zs. rewrite ?(Z.mod_small c1 18446744073709551616) by lia. rewrite L15.
    zrung [0x91f58].
    zs. rewrite (code_word_val c1 C1R). set (val := code_val c1) in *.
    zs. zs. zs.
    rewrite (mask_sllw (rb + op)) by lia.
    zs. rewrite (U2AArrAnd3More.InfAGlue_w7.land_mask_mod H (rb + op)) by lia.
    zs. rewrite (srlw_wrap_small (H mod 2 ^ (rb + op)) rb) by lia.
    exact K.
  Qed.

  Lemma dist_six_a2 : forall (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x13 x14 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32) (m : amem) (TA J val rb B : Z),
    0 <= J < 65536 -> 0 <= val < 65536 -> 0 < TA < 140737488355328 ->
    evtF bsegs RNG POST (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 1) x11 (Z_to_bv 64 (4 * (J + val) + TA)) (Z_to_bv 64 (J + val)) x14 (Z_to_bv 64 TA) (Z_to_bv 64 1) (Z_to_bv 64 B) x18 x19 x21 x25 (Z_to_bv 64 B) x24 x20 x23 x26 x27 x28 (Z_to_bv 64 rb) x30 (Z_to_bv 64 rb)) FR (Z_to_bv 64 0x91fa8) fc None m (seg_rom bsegs)) ->
    evtF bsegs RNG POST (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 J) x11 (Z_to_bv 64 val) x13 x14 (Z_to_bv 64 TA) (Z_to_bv 64 1) (Z_to_bv 64 B) x18 x19 x21 x25 x22 x24 x20 x23 x26 x27 x28 (Z_to_bv 64 rb) x30 x31) FR (Z_to_bv 64 0x91f74) fc None m (seg_rom bsegs)).
  Proof.
    intros until B. intros JR VAL TAR K.
    zs. zs. zs. rewrite (zext32_shift30 (J + val)) by lia.
    zrung [0x91fa8].
    rewrite ?(Z.mod_small (J + val)) by lia.
    exact K.
  Qed.

  Lemma dist_root_a : forall (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x12 x13 x14 x16 x17 x18 x19 x20 x23 x25 x26 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32) (m : amem) (TA db H B0 HV0 : Z),
    0 <= H < 18446744073709551616 -> 1 <= db <= 15 -> 0 < TA < 140737488355328 -> 0 <= B0 <= 40 -> 0 <= HV0 < 67108864 ->
    evtF bsegs RNG POST (MS (mkR x1 x2 x3 x4 (Z_to_bv 64 HV0) (Z_to_bv 64 (8 * HV0)) x7 x8 x9 (Z_to_bv 64 (Z.shiftl B0 32)) (Z_to_bv 64 (4 * (H mod 2 ^ db) + TA)) (Z_to_bv 64 (H mod 2 ^ db)) x13 (Z_to_bv 64 B0) (Z_to_bv 64 TA) (Z_to_bv 64 1) (Z_to_bv 64 B0) x18 (Z_to_bv 64 (Z.shiftl HV0 32)) (Z_to_bv 64 HV0) x25 (Z_to_bv 64 B0) (Z_to_bv 64 H) x20 x23 x26 x27 x28 x29 (Z_to_bv 64 HV0) (Z_to_bv 64 (2 ^ db - 1))) FR (Z_to_bv 64 0x91e34) fc None m (seg_rom bsegs)) ->
    evtF bsegs RNG POST (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (Z_to_bv 64 db) x12 x13 x14 (Z_to_bv 64 TA) x16 x17 x18 x19 (Z_to_bv 64 HV0) x25 (Z_to_bv 64 B0) (Z_to_bv 64 H) x20 x23 x26 x27 x28 x29 x30 x31) FR (Z_to_bv 64 0x91dd8) fc None m (seg_rom bsegs)).
  Proof.
    intros until HV0. intros HH DB TAR B0R HVR K.
    pose proof (pow2_le_15 db ltac:(lia)) as P15. pose proof (mod_pow2_bound H db ltac:(lia)) as MR.
    zs. zrung [0x91de4].
    zs. zs. zs.
    rewrite (mask_sllw db) by lia.
    zs. rewrite (root_idx H db) by lia.
    zs. rewrite shl2.
    zs.
    zrung [0x91e18].
    zs. zs. zs. zs. zs. zs. zs.
    rewrite (Z.mod_small HV0 4294967296) by lia. rewrite (Z.mod_small B0 4294967296) by lia. rewrite (shl32_shr29 HV0) by lia.
    exact K.
  Qed.

  Lemma dist_root_b : forall (x1 x2 x3 x4 x8 x9 x11 x12 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 : word) (FR : bvmap 5 word) (fc : bv 32) (m : amem) (TA db H B bz NX A4 T1 T0 HV : Z),
    0 <= B <= 40 -> 0 <= H < 2 ^ B -> 0 <= bz < 256 -> 1 <= db <= 15 -> 0 < TA < 140737488355328 -> 0 < NX < 140737488355328 -> 0 <= A4 <= 40 -> 1 <= HV < 67108864 -> 1 <= T0 < 67108864 -> 8 <= T1 < 536870912 ->
    evtF bsegs RNG POST (MS (mkR x1 x2 x3 x4 (Z_to_bv 64 (T0 + -1)) (Z_to_bv 64 (T1 + -8)) (Z_to_bv 64 (NX + 1)) x8 x9 (Z_to_bv 64 1) (Z_to_bv 64 (NX + 1)) (Z_to_bv 64 ((H + bz * 2 ^ B) mod 2 ^ db)) (Z_to_bv 64 (NX + 1)) (Z_to_bv 64 (A4 + 8)) (Z_to_bv 64 TA) (Z_to_bv 64 1) (Z_to_bv 64 (B + 8)) x18 x19 x21 x25 x22 (Z_to_bv 64 (H + bz * 2 ^ B)) x20 x23 x26 x27 x28 x29 (Z_to_bv 64 (HV + -1)) (Z_to_bv 64 (2 ^ db - 1))) FR (Z_to_bv 64 0x91e3c) fc None m (seg_rom bsegs)) ->
    evtF bsegs RNG POST (MS (mkR x1 x2 x3 x4 (Z_to_bv 64 T0) (Z_to_bv 64 T1) (Z_to_bv 64 NX) x8 x9 (Z_to_bv 64 bz) x11 x12 (Z_to_bv 64 (NX + 1)) (Z_to_bv 64 A4) (Z_to_bv 64 TA) (Z_to_bv 64 1) (Z_to_bv 64 B) x18 x19 x21 x25 x22 (Z_to_bv 64 H) x20 x23 x26 x27 x28 x29 (Z_to_bv 64 HV) (Z_to_bv 64 (2 ^ db - 1))) FR (Z_to_bv 64 0x91ebc) fc None m (seg_rom bsegs)).
  Proof.
    intros until HV. intros BR HH BZ DB TAR NXR A4R HVR T0R T1R K.
    pose proof (pow2_le_40 B ltac:(lia)) as P40.
    pose proof (pull_bound H B bz ltac:(lia) ltac:(lia) BZ) as PB.
    pose proof (Z.pow_le_mono_r 2 (B + 8) 48 ltac:(lia) ltac:(lia)) as P48. change (2 ^ 48) with 281474976710656 in P48.
    pose proof (pow2_le_15 db ltac:(lia)) as P15.
    zs. zs.
    rewrite (pull_hold H bz B) by lia.
    remember (H + bz * 2 ^ B) as H1 eqn:EH1.
    pose proof (mod_pow2_bound H1 db ltac:(lia)) as MR.
    zs. rewrite (root_idx H1 db) by lia.
    zs. rewrite shl2.
    zs.
    zrung [0x91e3c].
    exact K.
  Qed.

  Lemma dist_ck1 : forall (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32) (m : amem) (A sb : Z),
    0 <= A < 140737488355328 -> (sb = 0 \/ (0 < sb <= 7 /\ A mod 8 + 1 - 1 < sb)) ->
    (forall y : word, evtF bsegs RNG POST (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y (Z_to_bv 64 A) (Z_to_bv 64 sb) x13 x14 x15 x16 x17 x18 x19 x21 x25 x22 x24 x20 x23 x26 x27 x28 x29 x30 x31) FR (Z_to_bv 64 0x91eb8) fc None m (seg_rom bsegs))) ->
    evtF bsegs RNG POST (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (Z_to_bv 64 A) (Z_to_bv 64 sb) x13 x14 x15 x16 x17 x18 x19 x21 x25 x22 x24 x20 x23 x26 x27 x28 x29 x30 x31) FR (Z_to_bv 64 0x91eb4) fc None m (seg_rom bsegs)).
  Proof.
    intros until sb. intros AR CK K.
    ck_branchJ 10 0x91eb8 CK.
    apply K.
  Qed.
End S.
End CANSEC1.
End InfB_w7distr.

Module InfB_match1.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import Arr MemAnd3More.Bytes.
Import MachineStepsAndNumberGoals.ZBridge.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac InitMem
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.StoreFast.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.AsanCtrl.
Import Shadow.
Import BImg Stdio_kitAndRtCells.RtCells.
Import C8_Iface.RtCells.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.ABase.

Import C8_Iface.ABase.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.ABytes.
Import KitCore_general.ABase BothStatementsAndWalkKit.AMalloc_iface.
Import BothStatementsAndWalkKit.AUri_kit.
Import ZIface InflateState InflateInvTabAndInflateInv.InflateInv.
Import IDefs.
Import U2AShadow U2AKit U2AArrAnd3More.U2AArr.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2A.U2AObj.
Import U2ABlobAndU2AStore.U2AStore
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.InfAGlue
  InfPure_entryAnd3More.InfPure InfPure_w7 InfPure_entryAnd3More.InfPure_w7d InfPure_w7e InfPure_w7f
  U2AArrAnd3More.InfAGlue_w7 InfAGlue_w7b.
Import U2BObj U2GlueAndU2Client.U2BClient U2IfaceAnd2More.U2BIface InfBBase InfBKit InfBTables
  Inf_uwAnd6More.InfB_w7base InfB_w7tabAnd3More.InfB_w7tab InfB_w7pull.
Import InfGlueEAnd3More.InfBGlue_p04.
Import StepFAndExecF.StepF.
Import U2BKit U2BKit_p04 InfBTraps.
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
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs ::= Tac.transport_chunks_of_tac segs m a bs.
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
Local Ltac solve_load_hyp :=
  match goal with
  | |- context [ov_read_bytes ?segs ?m ?a ?n] => match goal with HR : ov_read_bytes segs m a n = Some _ |- _ => rewrite HR end
  end; load_post.
Local Ltac solve_load ::= first [ solve_load_hyp | solve_load_sh0 | solve_load_shlit | solve_load_base | solve_load_image ].
Local Ltac acc_hint_hyp := lazymatch goal with |- acc_in ?R ?x => match goal with HA : acc_in R x |- _ => exact HA end end.
Local Ltac acc_hint ::= first [ acc_hint_hyp | acc_hint_sh ].
Local Ltac ub_is_trap pc ::= ub_in_traps inf_traps pc.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= farr_store_extra m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= farr_call_extra segs W m m' MU WM.

Section CANSEC1. Context {rc : runConstT}.
Section S.
  Variables (RNG : footprint) (FR : bvmap 5 word) (fc : bv 32).

  Definition ml_post (r1 r2 r3 r4 r7 r8 r9 r15 r18 r19 r20 r21 r22 r23 r24 r26 r27 r28 r29 r30 r31 : word) (osz cout c : Z) (me : amem) : machine_state -> Prop :=
    fun ms' => exists (fo' : Z -> Z) (m' : amem) (y5 y6 y11 y12 y13 y14 y16 y17 : word),
      ms' = MS (mkR r1 r2 r3 r4 y5 y6 r7 r8 r9 (Z_to_bv 64 (6341952 + cout + c)) y11 y12 y13 y14 r15 y16 y17
                    r18 r19 r20 (Z_to_bv 64 2147450880) r22 r23 r24 r21 r26 r27 r28 r29 r30 r31)
               FR (Z_to_bv 64 0x92630) fc None m' (seg_rom bsegs)
      /\ munch [(6341952, 6341952 + osz)] me m' /\ wmono bsegs me m' /\ mem_inv bsegs m'
      /\ f8arr bsegs m' 6341952 (Z.to_nat osz) fo' /\ (forall i, 0 <= fo' i < 256).
  Lemma m_loop_o : forall (N : nat) (r1 r2 r3 r4 r7 r8 r9 r15 r18 r19 r20 r21 r22 r23 r24 r26 r27 r28 r29 r30 r31 x5 x6 x10 x17 : word)
      (me mc : amem) (osz cout fi c k : Z) (fo : Z -> Z),
    munch [(6341952, 6341952 + osz)] me mc -> wmono bsegs me mc -> mem_inv bsegs mc ->
    f8arr bsegs mc 6341952 (Z.to_nat osz) fo ->
    shadow_bytes me 2148243624 (2148243624 + 32768) (fun _ => 0) ->
    rng RNG 6341952 262144 -> rng RNG 2148243624 32768 ->
    0 <= osz <= 262144 -> 0 <= cout -> 0 <= fi <= cout -> cout + c <= osz -> c < 2147483648 ->
    0 <= k < c -> c - k < Z.of_nat N ->
    evtF bsegs RNG (ml_post r1 r2 r3 r4 r7 r8 r9 r15 r18 r19 r20 r21 r22 r23 r24 r26 r27 r28 r29 r30 r31 osz cout c me)
      (MS (mkR r1 r2 r3 r4 x5 x6 r7 r8 r9 x10 (Z_to_bv 64 (6341952 + cout + k)) (Z_to_bv 64 (6341952 + fi + k)) (Z_to_bv 64 (c - k)) (Z_to_bv 64 (6341952 + fi + k)) r15
               (Z_to_bv 64 (6341952 + cout + k)) x17
               r18 r19 r20 (Z_to_bv 64 2147450880) r22 r23 r24 r21 r26 r27 r28 r29 r30 r31)
          FR (Z_to_bv 64 0x925b4) fc None mc (seg_rom bsegs)).
  Proof.
    induction N as [|N IH]; intros until fo; intros MU WM MI OUT SHO ROB ROBS OSZ COUT0 HFI HCO HC31 HK HN; [lia|].
    assert (DJO : disjoint_from [(6341952, 6341952 + osz)] 2148243624 (2148243624 + 32768 - 2148243624)) by (cbn [disjoint_from]; lia).
    pose proof (sh0_mu _ _ _ _ _ SHO MU DJO) as SHOk.
    pose proof (tab_sh0 mc 6341952 32768 (6341952 + fi + k) SHOk eq_refl ltac:(lia) ltac:(lia)) as RSH1.
    pose proof (tab_sh_acc RNG 6341952 32768 (6341952 + fi + k) ROBS eq_refl ltac:(lia) ltac:(lia)) as ASH1.
    pose proof (tab_sh0 mc 6341952 32768 (6341952 + cout + k) SHOk eq_refl ltac:(lia) ltac:(lia)) as RSH2.
    pose proof (tab_sh_acc RNG 6341952 32768 (6341952 + cout + k) ROBS eq_refl ltac:(lia) ltac:(lia)) as ASH2.
    assert (RDS : ov_read_bytes bsegs mc (Z_to_bv 64 (6341952 + fi + k)) 1 = Some [Z_to_bv 8 (fo (fi + k))])
      by (eapply (f8arr_read bsegs mc 6341952 (Z.to_nat osz) fo (fi + k)); [exact OUT| lia| unfold wa; f_equal; lia]).
    assert (ADS : acc_in RNG (Z_to_bv 64 (6341952 + fi + k), 1%nat))
      by (apply (rng_acc_litZ RNG 6341952 262144 _ 1%nat 1 ROB eq_refl); lia).
    zrung [0x92600].
    replace (6341952 + cout + k) with (6341952 + (cout + k)) by lia.
    assert (SOK : store_ok bsegs mc (Z_to_bv 64 (6341952 + (cout + k))) 1 = true)
      by (eapply (f8arr_store_ok bsegs mc 6341952 (Z.to_nat osz) fo (cout + k)); [exact OUT| lia| reflexivity]).
    zstep.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem _ _ ?bs) _) =>
      destruct (out_write bsegs mc 6341952 (Z.to_nat osz) fo (cout + k) bs OUT ltac:(lia) (length_le1 _)) as (fo' & OUT' & FOR') end.
    store_done.
    zrung [0x92610].
    zs. zbr0 KL.
    -
      replace (6341952 + fi + k + 1) with (6341952 + fi + (k + 1)) by lia.
      replace (6341952 + (cout + k) + 1) with (6341952 + cout + (k + 1)) by lia.
      replace (c - k + -1) with (c - (k + 1)) by lia.
      eapply (IH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ me _ osz cout fi c (k + 1) fo');
        [exact MU| exact WM| eassumption| exact OUT'| exact SHO| exact ROB| exact ROBS| exact OSZ| exact COUT0| exact HFI| exact HCO| exact HC31| lia| lia].
    -
      zs.
      replace (6341952 + (cout + k) + 1) with (6341952 + cout + c) by lia.
      apply evtF_done. unfold ml_post. eexists fo', _, _, _, _, _, _, _, _, _. split; [reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact OUT'| exact FOR'].
  Qed.

  Lemma m_loop_w : forall (N : nat) (r1 r2 r3 r4 r7 r8 r9 r15 r18 r19 r20 r21 r22 r23 r24 r26 r27 r28 r29 r30 r31 x5 x6 x10 x17 : word)
      (me mc : amem) (osz cout Wd wi c k : Z) (fo fw : Z -> Z),
    munch [(6341952, 6341952 + osz)] me mc -> wmono bsegs me mc -> mem_inv bsegs mc ->
    f8arr bsegs mc 6341952 (Z.to_nat osz) fo ->
    shadow_bytes me 2148243624 (2148243624 + 32768) (fun _ => 0) ->
    rng RNG 6341952 262144 -> rng RNG 2148243624 32768 ->
    f8arr bsegs me Wd (Z.to_nat 32768) fw ->
    shadow_bytes me (Z.shiftr Wd 3 + 2147450880) (Z.shiftr Wd 3 + 2147450880 + 4096) (fun _ => 0) ->
    rng RNG Wd 32768 -> rng RNG (Z.shiftr Wd 3 + 2147450880) 4096 -> Wd mod 8 = 0 -> 6675648 <= Wd -> Wd + 32768 <= 140737488355328 ->
    0 <= osz <= 262144 -> 0 <= cout -> 0 <= wi -> wi + c <= 32768 -> cout + c <= osz -> c < 2147483648 ->
    0 <= k < c -> c - k < Z.of_nat N ->
    evtF bsegs RNG (ml_post r1 r2 r3 r4 r7 r8 r9 r15 r18 r19 r20 r21 r22 r23 r24 r26 r27 r28 r29 r30 r31 osz cout c me)
      (MS (mkR r1 r2 r3 r4 x5 x6 r7 r8 r9 x10 (Z_to_bv 64 (6341952 + cout + k)) (Z_to_bv 64 (Wd + wi + k)) (Z_to_bv 64 (c - k)) (Z_to_bv 64 (Wd + wi + k)) r15
               (Z_to_bv 64 (6341952 + cout + k)) x17
               r18 r19 r20 (Z_to_bv 64 2147450880) r22 r23 r24 r21 r26 r27 r28 r29 r30 r31)
          FR (Z_to_bv 64 0x925b4) fc None mc (seg_rom bsegs)).
  Proof.
    induction N as [|N IH]; intros until fw; intros MU WM MI OUT SHO ROB ROBS FW SHW RW RWS W8 WLO WHI OSZ COUT0 HWI0 HWI1 HCO HC31 HK HN; [lia|].
    assert (DJO : disjoint_from [(6341952, 6341952 + osz)] 2148243624 (2148243624 + 32768 - 2148243624)) by (cbn [disjoint_from]; lia).
    assert (DJW : disjoint_from [(6341952, 6341952 + osz)] (Z.shiftr Wd 3 + 2147450880) (Z.shiftr Wd 3 + 2147450880 + 4096 - (Z.shiftr Wd 3 + 2147450880)))
      by (cbn [disjoint_from]; pose proof (Z.shiftr_nonneg Wd 3); lia).
    assert (DJF : disjoint_from [(6341952, 6341952 + osz)] Wd (Z.of_nat (Z.to_nat 32768))) by (cbn [disjoint_from]; lia).
    pose proof (sh0_mu _ _ _ _ _ SHO MU DJO) as SHOk.
    pose proof (sh0_mu _ _ _ _ _ SHW MU DJW) as SHWk.
    assert (FWk : f8arr bsegs mc Wd (Z.to_nat 32768) fw).
    { unfold f8arr in *. eapply u8arr_transport; [exact FW| exact MU| exact WM|]. rewrite map_length, seq_length. exact DJF. }
    pose proof (tab_sh0 mc Wd 4096 (Wd + wi + k) SHWk W8 ltac:(lia) ltac:(lia)) as RSH1.
    pose proof (tab_sh_acc RNG Wd 4096 (Wd + wi + k) RWS W8 ltac:(lia) ltac:(lia)) as ASH1.
    pose proof (tab_sh0 mc 6341952 32768 (6341952 + cout + k) SHOk eq_refl ltac:(lia) ltac:(lia)) as RSH2.
    pose proof (tab_sh_acc RNG 6341952 32768 (6341952 + cout + k) ROBS eq_refl ltac:(lia) ltac:(lia)) as ASH2.
    assert (RDS : ov_read_bytes bsegs mc (Z_to_bv 64 (Wd + wi + k)) 1 = Some [Z_to_bv 8 (fw (wi + k))])
      by (eapply (f8arr_read bsegs mc Wd (Z.to_nat 32768) fw (wi + k)); [exact FWk| lia| unfold wa; f_equal; lia]).
    assert (ADS : acc_in RNG (Z_to_bv 64 (Wd + wi + k), 1%nat))
      by (apply (rng_acc_litZ RNG Wd 32768 _ 1%nat 1 RW eq_refl); lia).
    clear FWk SHWk.
    zrung [0x92600].
    replace (6341952 + cout + k) with (6341952 + (cout + k)) by lia.
    assert (SOK : store_ok bsegs mc (Z_to_bv 64 (6341952 + (cout + k))) 1 = true)
      by (eapply (f8arr_store_ok bsegs mc 6341952 (Z.to_nat osz) fo (cout + k)); [exact OUT| lia| reflexivity]).
    zstep.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem _ _ ?bs) _) =>
      destruct (out_write bsegs mc 6341952 (Z.to_nat osz) fo (cout + k) bs OUT ltac:(lia) (length_le1 _)) as (fo' & OUT' & FOR') end.
    store_done.
    zrung [0x92610].
    zs. zbr0 KL.
    -
      replace (Wd + wi + k + 1) with (Wd + wi + (k + 1)) by lia.
      replace (6341952 + (cout + k) + 1) with (6341952 + cout + (k + 1)) by lia.
      replace (c - k + -1) with (c - (k + 1)) by lia.
      eapply (IH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ me _ osz cout Wd wi c (k + 1) fo' fw);
        [exact MU| exact WM| eassumption| exact OUT'| exact SHO| exact ROB| exact ROBS| exact FW| exact SHW| exact RW| exact RWS| exact W8| exact WLO| exact WHI
        | exact OSZ| exact COUT0| exact HWI0| exact HWI1| exact HCO| exact HC31| lia| lia].
    -
      zs.
      replace (6341952 + (cout + k) + 1) with (6341952 + cout + c) by lia.
      apply evtF_done. unfold ml_post. eexists fo', _, _, _, _, _, _, _, _, _. split; [reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact OUT'| exact FOR'].
  Qed.
End S.
End CANSEC1.
End InfB_match1.
