(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: region moved to lib/A/Prog/ATypes.v; its Require lines and full module paths that
   named this library's files that are the ASan library's (asan_agrees_alloc_forced_only) word for word now name the
   ASan library's file of the same path; a Require sentence that named both kinds is split in two; lia's entry points
   first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); tlia likewise; Proof using lines
   that clear unused section variables on 18 section lemmas. Addresses of this build written as names of its symbol
   module, Symbols.AsanUbsan, with offsets; 2 definitions and lemmas that only the ck/ copies used moved to ck/C8.v. *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and from
   asan_agrees_alloc_forced_only's Lib/ZifyLit.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: 1 comment is removed. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/Stdio_kit.v, SHA-256
   9151a9674ed59722f32cdd3353f89e4261787dd0b28445d2eda0a7febfbffef6; the region round the output buffer: the place of
   the lock differs here; addresses, sizes and names are this target's; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/Stdio_kit.v, SHA-256
   5bf6652439651dbfae25f5ab6d57fe74e4ca449e1a36162a1f9d9a9b2c996d44 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/RtCells.v, SHA-256
   7f2559c44e2627966bb7d4807653ad2916b375937b62cbe8aa3ae2596903c9b0; 2 modules of those files joined in this one; loads
   and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/Stdio_kitAndRtCells.v,
   SHA-256 eb562e15df89b7a61f9923a20533ae2ae539f99953b182650c9962d5d9ca23db; with the module paths and addresses of this
   target. *)
(* 2 modules, each named after the file that it was; other files name them Stdio_kitAndRtCells.<module>: RtCells,
   Stdio_kit. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec MemAnd3More Cells MachineStepsAndNumberGoals ITree Nodes Decode SysStepAndMonadX.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Shadow
  StepFAndExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require BImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw Stdio_pureAndMM_syscalls.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Symbols ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require ATypes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require C8_Iface_general2And3More
  BothRuntimeState_general2And3More.

Module RtCells.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState MemAnd3More.Mem Cells
  MachineStepsAndNumberGoals.Step.
Import Shadow.
Import BImg.
Import STRW_memsetAndRunDraw.RunDraw.
Local Ltac zify_pre_extra ::= atop_facts.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Section CANSEC1. Context {rc : runConstT}.
Lemma no_image_asan : forall s1 s2, 0x67f000 <= s1 -> no_image bsegs s1 s2.
Proof using . ltac2:(PinC.pin_clear []). intros s1 s2 H z Hz. apply ref_find_segment_none; lia. Qed.

End CANSEC1.
Notation rt_got m :=
  (rw_cells bsegs m 0xd16a8 [C8 (Z_to_bv 64 Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE); C8 (Z_to_bv
    64 Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE); C8 (Z_to_bv 64
    Symbols.AsanUbsan.s___asan_shadow_memory_dynamic_address);
                              C8 (Z_to_bv 64 Symbols.AsanUbsan.s__ZN6__asan10kMidMemBegE); C8 (Z_to_bv 64
                                Symbols.AsanUbsan.s__ZN6__asan10kMidMemEndE); C8 (Z_to_bv 64
                                Symbols.AsanUbsan.s__ZN6__asan11kHighMemEndE)]).
Notation rt_got_ric m := (rw_cells bsegs m 0xd2220 [C8 (Z_to_bv 64
  Symbols.AsanUbsan.s__ZN6__asan21replace_intrin_cachedE)]).
Notation rt_shbase m := (rw_cells bsegs m Symbols.AsanUbsan.s___asan_shadow_memory_dynamic_address [C8 (Z_to_bv 64
  0x7fff8000)]).
Notation rt_inited m := (rw_cells bsegs m Symbols.AsanUbsan.s__ZN6__asanL11asan_initedE [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8
  1)]).
Notation rt_layout m := (rw_cells bsegs m Symbols.AsanUbsan.s__ZN6__asan11kHighMemEndE [C8 (Z_to_bv 64 0x7fffffffffff);
  C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]).
Notation rt_real_mem m := (rw_cells bsegs m Symbols.AsanUbsan.s__ZN14__interception11real_memcpyE [C8 (Z_to_bv 64
  Symbols.AsanUbsan.s_memcpy); C8 (Z_to_bv 64 Symbols.AsanUbsan.s_memset)]).
Notation rt_real_wcslen m := (rw_cells bsegs m Symbols.AsanUbsan.s__ZN14__interception11real_memchrE [C8 (Z_to_bv 64
  Symbols.AsanUbsan.s_memchr)]).
Notation rt_real_read m := (rw_cells bsegs m Symbols.AsanUbsan.s__ZN14__interception9real_readE [C8 (Z_to_bv 64
  Symbols.AsanUbsan.s_read)]).
Notation rt_real_printf m := (rw_cells bsegs m Symbols.AsanUbsan.s__ZN14__interception12real_vprintfE [C8 (Z_to_bv 64
  Symbols.AsanUbsan.s_vprintf); C8 (Z_to_bv 64 Symbols.AsanUbsan.s_vfprintf)]).
End RtCells.

Module Stdio_kit.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode
    SysStepAndMonadX.SysStep.
Export Stdio_pureAndMM_syscalls.Stdio_pure.
Import Shadow.
Import BImg Stdio_kitAndRtCells.RtCells.
Import StepFAndExecF.StepF.
Import STRW_memsetAndRunDraw.RunDraw.
Export ATypes.
Local Ltac zify_pre_extra ::= atop_facts.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Import BothRuntimeState_general2And3More.Stdio_kit_general.Stdio_kit.
Section CANSEC1. Context {rc : runConstT}.
Definition FMT_FP_DEPTH : Z := 4640.
Definition ICPT_DEPTH : Z := 2240.



Definition ashenv (m : word -> option byte) : Prop :=
  rt_got m /\ rt_got_ric m /\ rt_shbase m /\ rt_inited m /\ rt_layout m /\ rt_real_mem m
  /\ rt_real_printf m /\ rt_real_wcslen m /\ rt_real_read m
  /\ rw_cells bsegs m Symbols.AsanUbsan.s__ZN14__interception11real_fwriteE [C8 (Z_to_bv 64 Symbols.AsanUbsan.s_fwrite)]
  /\ rw_cells bsegs m Symbols.AsanUbsan.s__ZN14__interception12real_strnlenE [C8 (Z_to_bv 64
    Symbols.AsanUbsan.s_strnlen)]
  /\ rw_cells bsegs m Symbols.AsanUbsan.s__ZN14__interception11real_memchrE [C8 (Z_to_bv 64 Symbols.AsanUbsan.s_memchr)]
  /\ rw_cells bsegs m Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p50 [C8 (Z_to_bv 64 4294967296)]
  /\ rw_cells bsegs m Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_pf8 [C8 (Z_to_bv 64
    0x101010101010101)].

Definition ashsafe (W : list (Z * Z)) : Prop :=
  disjoint_from W 0xd16a8 48 /\ disjoint_from W 0xd2220 8 /\ disjoint_from W
    Symbols.AsanUbsan.s__ZN14__interception11real_memcpyE 16
  /\ disjoint_from W Symbols.AsanUbsan.s___asan_shadow_memory_dynamic_address 8 /\ disjoint_from W
    Symbols.AsanUbsan.s__ZN6__asanL11asan_initedE 2 /\ disjoint_from W Symbols.AsanUbsan.s__ZN6__asan11kHighMemEndE 24
  /\ disjoint_from W Symbols.AsanUbsan.s__ZN14__interception12real_vprintfE 16 /\ disjoint_from W
    Symbols.AsanUbsan.s__ZN14__interception11real_memchrE 8 /\ disjoint_from W
    Symbols.AsanUbsan.s__ZN14__interception9real_readE 8
  /\ disjoint_from W Symbols.AsanUbsan.s__ZN14__interception11real_fwriteE 8 /\ disjoint_from W
    Symbols.AsanUbsan.s__ZN14__interception12real_strnlenE 8 /\ disjoint_from W
    Symbols.AsanUbsan.s__ZN14__interception11real_memchrE 8
  /\ disjoint_from W Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p50 8 /\ disjoint_from W
    Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_pf8 8.

Lemma ashenv_transport : forall W m m', ashenv m -> munch W m m' -> wmono bsegs m m' -> ashsafe W -> ashenv m'.
Proof using . ltac2:(PinC.pin_clear []).
  intros W m m' (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14) MU WM
         (D1 & D2 & D3 & D4 & D5 & D6 & D7 & D8 & D9 & D10 & D11 & D12 & D13 & D14).
  unfold ashenv. repeat lazymatch goal with |- _ /\ _ => split; [eapply rw_cells_transport; [eassumption| exact MU| exact WM| cbn [cells_size csize Nat.add]; assumption] |] end.
  eapply rw_cells_transport; [eassumption| exact MU| exact WM| cbn [cells_size csize Nat.add]; assumption].
Qed.

Lemma ashenv_core : forall m, ashenv m -> rt_got m /\ rt_got_ric m /\ rt_shbase m /\ rt_inited m /\ rt_layout m /\ rt_real_mem m.
Proof using . ltac2:(PinC.pin_clear []). intros m (A1 & A2 & A3 & A4 & A5 & A6 & _). exact (conj A1 (conj A2 (conj A3
  (conj A4 (conj A5 A6))))). Qed.

Lemma ashsafe_cons_high : forall lo hi W, Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p100 <= lo ->
  ashsafe W -> ashsafe ((lo, hi) :: W).
Proof using . ltac2:(PinC.pin_clear []). intros lo hi W H D. unfold ashsafe in *; cbn [disjoint_from]. repeat split; try
  apply D; lia. Qed.
Lemma ashsafe_cons_file : forall lo hi W, Symbols.AsanUbsan.s__ZN6__asanL17kSuppressionTypesE <= lo -> hi <=
  Symbols.AsanUbsan.s___asan_shadow_memory_dynamic_address -> ashsafe W -> ashsafe ((lo, hi) :: W).
Proof using . ltac2:(PinC.pin_clear []). intros lo hi W H1 H2 D. unfold ashsafe in *; cbn [disjoint_from]. repeat split;
  try apply D; lia. Qed.
Lemma ashsafe_nil : ashsafe [].
Proof using . ltac2:(PinC.pin_clear []). repeat split. Qed.


Definition shclean (m : word -> option byte) (lo hi RLO RHI : Z) : Prop :=
  unpoisoned m lo hi /\ hull64 lo hi RLO RHI /\ wr_at bsegs m (shad RLO) (shad RHI - shad RLO) /\ app_blk lo hi.

Lemma shclean_sub : forall m lo hi RLO RHI lo' hi',
  shclean m lo hi RLO RHI -> lo <= lo' -> lo' <= hi' -> hi' <= hi -> shclean m lo' hi' RLO RHI.
Proof using . ltac2:(PinC.pin_clear []).
  intros m lo hi RLO RHI lo' hi' (U & (H1 & H2 & H3) & W & AB) Hlo Hm Hhi. split; [| split; [| split; [exact W|]]].
  - eapply unpoisoned_sub; [exact U| lia| lia].
  - unfold hull64 in *. lia.
  - eapply app_blk_sub; eauto.
Qed.

Lemma shclean_hull : forall m lo hi RLO RHI, shclean m lo hi RLO RHI ->
  RLO <= lo /\ hi <= RHI /\ RLO mod 64 = 0 /\ RHI mod 64 = 0 /\ 0 <= RLO /\ RHI <= KEND.
Proof using . ltac2:(PinC.pin_clear []). intros m lo hi RLO RHI (_ & H & _). exact H. Qed.
Lemma shclean_app_blk : forall m lo hi RLO RHI, shclean m lo hi RLO RHI -> app_blk lo hi.
Proof using . ltac2:(PinC.pin_clear []). intros m lo hi RLO RHI (_ & _ & _ & H). exact H. Qed.

Lemma shclean_transport : forall W m m' lo hi RLO RHI,
  shclean m lo hi RLO RHI -> munch W m m' -> wmono bsegs m m' ->
  disjoint_from W (shad RLO) (shad RHI - shad RLO) -> lo < hi ->
  shclean m' lo hi RLO RHI.
Proof using . ltac2:(PinC.pin_clear []).
  intros W m m' lo hi RLO RHI (U & H & WR & AB) MU WM D LT. split; [| split; [exact H| split; [eapply wr_at_transport; eauto| exact AB]]].
  eapply unpoisoned_munch; [exact U| exact MU|].
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6).
  assert (S1 : shad RLO <= shad lo) by (apply shad_mono; lia).
  assert (S2 : shad (hi - 1) + 1 <= shad RHI).
  { rewrite !shad_div. unfold ASHOFF. Z.div_mod_to_equations. lia. }
  revert D. clear - S1 S2. induction W as [|[a b] W IH]; cbn [disjoint_from]; [auto|].
  intros [D1 D2]. split; [lia| apply IH; exact D2].
Qed.



Lemma shclean_transport_app : forall W m m' lo hi RLO RHI,
  shclean m lo hi RLO RHI -> munch W m m' -> wmono bsegs m m' -> appW W -> lo < hi -> shclean m' lo hi RLO RHI.
Proof using . ltac2:(PinC.pin_clear []).
  intros W m m' lo hi RLO RHI SH MU WM HW LT. pose proof (shclean_hull _ _ _ _ _ SH) as (_ & _ & _ & _ & H0 & H1).
  eapply shclean_transport; eauto. apply appW_shadow_disjoint; auto.
Qed.



Definition rclean (m : word -> option byte) (r : region) : Prop :=
  shclean m (r_lo r) (r_hi r) (r_rlo r) (r_rhi r) /\ r_lo r < r_hi r.

Lemma rclean_transport : forall W m m' r,
  rclean m r -> munch W m m' -> wmono bsegs m m' -> appW W -> rclean m' r.
Proof using . ltac2:(PinC.pin_clear []). intros W m m' r [SH LT] MU WM HW. split; [| exact LT]. eapply
  shclean_transport_app; eauto. Qed.

Lemma rclean_shclean : forall m r, rclean m r -> shclean m (r_lo r) (r_hi r) (r_rlo r) (r_rhi r).
Proof using . ltac2:(PinC.pin_clear []). intros m r [H _]; exact H. Qed.
Lemma rclean_lt : forall m r, rclean m r -> r_lo r < r_hi r.
Proof using . ltac2:(PinC.pin_clear []). intros m r [_ H]; exact H. Qed.

Definition RBstdout : region := mkRegion 0x67d788 0x67db88 0x67d780 0x67dbc0.


End CANSEC1.
Ltac solve_ashsafe :=
  repeat first [ apply ashsafe_nil
               | apply ashsafe_cons_high; [unfold KHIGH in *; lia|]
               | apply ashsafe_cons_file; [lia| lia|]
               |
                 unfold ashsafe; cbn [disjoint_from]; unfold KHIGH in *; repeat split; lia ].
Import C8_Iface_general2And3More.C8_Iface_general2.Stdio_kit.

Tactic Notation "xport_env" constr(ENV) constr(MU) constr(WM) "as" ident(X) :=
  pose proof (ashenv_transport _ _ _ ENV MU WM ltac:(solve_ashsafe)) as X.
Tactic Notation "xport_reg" constr(RC) constr(MU) constr(WM) "as" ident(X) :=
  pose proof (rclean_transport _ _ _ _ RC MU WM ltac:(solve_appW)) as X.
End Stdio_kit.
