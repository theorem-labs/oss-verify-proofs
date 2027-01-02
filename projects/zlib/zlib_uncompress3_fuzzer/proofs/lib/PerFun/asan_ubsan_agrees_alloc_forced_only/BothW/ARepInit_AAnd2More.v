(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/ARepInit_D.v, SHA-256
   ef10f617de99dc36fad37a7588ff60f60d62ddcbafb2ab2736e1e728a4943170 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/ARepInit_E.v, SHA-256
   f858b1aec328cfe37e5fa230586a50f24c852d41e981e7d316c88517c6d8a45d; 2 files joined in one, each a module with its old
   name; loads name the new library's files; tactic settings that came from other files are Local lines; names the
   joined files without a walk for the modules that stand there now. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/ARepInit_EAndARepInit_D.v,
   SHA-256 5655c82a6c45afc662869664ffeb2ab6e343549e756ea648c64ee6780e270f16,
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/ARepInit_BAndARepInit_A.v,
   SHA-256 091812bca02a8c4d02308e95f946d9c764f8ecf7030e368a837d91e1eeca50ba, and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/AD_main_C_generalAnd6More.v, SHA-256
   5a32886059414263d6edf098db0ee4900c3335fe660c1727bac29b8f74d39c56; 3 modules of those files joined in this one;
   lemmas, definitions and tactics that nothing uses left out; loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/ARepInit_AAnd2More.v,
   SHA-256 5f9f8695833820b9aefc42b7076fdf93e8b9786d44699767e35edbec654a4fec; with the module paths of this target. *)
(* 3 modules, each named after the file that it was; other files name them ARepInit_AAnd2More.<module>: ARepInit_A,
   ARepInit_D, ARepInit_E. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From stdpp Require gmap.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require LiaTuning
  MachineSteps_MStateAndPropExec MemAnd3More Cells MachineStepsAndNumberGoals RegsEquivAnd2More Arr ZifyLit Tac
  MachineSteps_FastStepsAndStepDiet InitMem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF
  Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require STree AsanCtrl
  AsanEmbed AsanCtrl_data.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require AsanHandoff_general
  BothRuntimeState_general2And3More KitCore_general KitCore BothRuntimeState_general C8_Iface_general.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.Spec Require
  AsanHandoffBoth.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require AsanMainEntry.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.AS Require
  MainFactsBoth
  MainEntryBoth.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require BImg
  ABase
  BothRuntimeState ABytes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require C8_Iface C8_IfaceHeap.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require KitCore.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.

Module ARepInit_A.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.LiaTuning.
Import MachineSteps_MStateAndPropExec.PropExec.
Import MachineSteps_MStateAndPropExec.MState.
Import MemAnd3More.Mem Cells.
Import MachineStepsAndNumberGoals.ZBridge.
Import MachineStepsAndNumberGoals.Step.
Import RegsEquivAnd2More.Frame Arr.
Import StepFAndExecF.ExecF.
Import STree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.AsanCtrl
  AsanEmbed.
Import AsanHandoff_general.AsanHandoff.
Import AsanHandoffBoth.
Import AsanMainEntry.MainExport.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.AS.MainFactsBoth.
Import KitCore_general.ABase BothRuntimeState_general2And3More.ABase_general.ABase.
Import BImg OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.ABase.
Import C8_Iface.ABase.
Import BothRuntimeState_general.ALayout BothRuntimeState.ALayout.
Import AsanW.KitCore.ARep.
Import BothRuntimeState_general2And3More.BothRuntimeState_general2.ARep BothRuntimeState.ARep.
Import BothRuntimeState.AHeapP.
Import C8_Iface.AHeapP.
Import C8_Iface.AQConst.
Import BothRuntimeState.ARepQ.
Import C8_Iface_general.ARepQ C8_Iface.ARepQ.

Import C8_IfaceHeap.ARepInit_kit.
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
Local Ltac ZifyLit.zify_pre_extra ::= RunDraw.atop_facts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section CANSEC1. Context {rc : runConstT}.
Definition X0 : aconc := mkAConc (fun _ => mkXClass [] []) [].
Definition ST0 (V : nat -> Z) : astate := ainit (a_space_beg0 V) (a_ptr_array0 V).

Lemma get_cls_ST0 : forall V c, get_cls (ST0 V) c = aclass0.
Proof. intros. apply get_cls_ainit. Qed.
Lemma max_count_ST0 : forall V c, max_count (ST0 V) c = 0.
Proof. intros. reflexivity. Qed.
Lemma ndist_ST0 : forall V c, ndist (ST0 V) c = 0.
Proof. intros. unfold ndist. rewrite get_cls_ST0. cbn. apply Zdiv_0_l. Qed.
Lemma busy_slots_X0 : forall c, busy_slots X0 c = [].
Proof. intros. reflexivity. Qed.

Lemma page_round_up_Z_bounds : forall x, x <= page_round_up_Z x < x + 4096 /\ page_round_up_Z x mod 4096 = 0.
Proof.
  intros x. unfold page_round_up_Z, page_size. split; [| apply Z_mod_mult]. Z.div_mod_to_equations. lia.
Qed.

Local Ltac aobj_close :=
  unfold aobj, sclr, iclr, KLS, AIMG_LO, AIMG_HI;
  split; [rewrite Z.mul_comm; apply Z_mod_mult|]; split; [lia|]; split; [lia|]; split; lia.

Theorem alayout_ok_init : forall (V : nat -> Z) (w : bool) (U : list (list Z)),
  Forall (pfact_ok V) both_pure_facts -> (length U <= Z.to_nat AUMAX)%nat ->
  32768 * V 0%nat + 4096 * V 10%nat + 16 * V 6%nat - 8388608 = ATOP ->
  alayout_ok (mkALayout (LV V) w U).
Proof.
  intros V w U HP HU HAT.
  pf V HP (PVar 0 4294901760 4294967295) Q0. pf V HP (PVar 6 0 255) Q6. pf V HP (PVar 10 0 7) Q10.
  constructor; rewrite ?LV_t, ?LV_ctx, ?LV_nodes, ?LV_store, ?LV_fake, ?LV_ptr_array, ?LV_space_beg; unfold al_res, al_dtls; cbv [al_V LV Nat.eqb].
  -
    pf V HP (PVar 227 1 34359736319) P.
    pf V HP (PDisj (ZMul (ZLit 4096) (ZV 227)) 4096 (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZMul (ZLit 4096) (ZV 10))) (ZLit (-8388608))) 140737496743936) DW.
    pf V HP (PDisj (ZMul (ZLit 4096) (ZV 227)) 4096 (ZLit 2147446784) 17592186048512) DB.
    pf V HP (PDisj (ZMul (ZLit 4096) (ZV 227)) 4096 (ZLit 65536) 6746112) DI.
    aobj_close.
  -
    pf V HP (PVar 228 1663 34359736304) P.
    pf V HP (PDisj (ZMul (ZLit 4096) (ZV 228)) 65536 (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZMul (ZLit 4096) (ZV 10))) (ZLit (-8388608))) 140737496743936) DW.
    pf V HP (PDisj (ZMul (ZLit 4096) (ZV 228)) 65536 (ZLit 2147446784) 17592186048512) DB.
    aobj_close.
  -
    pf V HP (PVar 453 1663 34359736064) P.
    pf V HP (PDisj (ZMul (ZLit 4096) (ZV 453)) 1048576 (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZMul (ZLit 4096) (ZV 10))) (ZLit (-8388608))) 140737496743936) DW.
    pf V HP (PDisj (ZMul (ZLit 4096) (ZV 453)) 1048576 (ZLit 2147446784) 17592186048512) DB.
    aobj_close.
  -
    pf V HP (PVar 454 1663 34359734272) P.
    pf V HP (PDisj (ZMul (ZLit 4096) (ZV 454)) 8388608 (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZMul (ZLit 4096) (ZV 10))) (ZLit (-8388608))) 140737496743936) DW.
    pf V HP (PDisj (ZMul (ZLit 4096) (ZV 454)) 8388608 (ZLit 2147446784) 17592186048512) DB.
    aobj_close.
  -
    pf V HP (PVar 377 1663 34359733495) P.
    pf V HP (PDisj (ZMul (ZLit 4096) (ZV 377)) 11571200 (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZMul (ZLit 4096) (ZV 10))) (ZLit (-8388608))) 140737496743936) DW.
    pf V HP (PDisj (ZMul (ZLit 4096) (ZV 377)) 11571200 (ZLit 2147446784) 17592186048512) DB.
    aobj_close.
  -
    pf V HP (PVar 208 4295491576 34326181871) P.
    pf V HP (PDisj (ZMul (ZLit 4096) (ZV 208)) 137439023104 (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZMul (ZLit 4096) (ZV 10))) (ZLit (-8388608))) 140737496743936) DW.
    pf V HP (PDisj (ZMul (ZLit 4096) (ZV 208)) 137439023104 (ZLit 2147446784) 17592186048512) DB.
    aobj_close.
  -
    pf V HP (PVar 226 1663 34359734272) P.
    pf V HP (PDisj (ZMul (ZLit 4096) (ZV 226)) 8388608 (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZMul (ZLit 4096) (ZV 10))) (ZLit (-8388608))) 140737496743936) DW.
    pf V HP (PDisj (ZMul (ZLit 4096) (ZV 226)) 8388608 (ZLit 2147446784) 17592186048512) DB.
    aobj_close.
  -
    pf V HP (PVar 310 1 34359736319) P.
    pf V HP (PDisj (ZMul (ZLit 4096) (ZV 310)) 4096 (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZMul (ZLit 4096) (ZV 10))) (ZLit (-8388608))) 140737496743936) DW.
    pf V HP (PDisj (ZMul (ZLit 4096) (ZV 310)) 4096 (ZLit 2147446784) 17592186048512) DB.
    pf V HP (PDisj (ZMul (ZLit 4096) (ZV 310)) 4096 (ZLit 65536) 6746112) DI.
    aobj_close.
  - pf V HP (PVar 208 4295491576 34326181871) P. lia.
  - pf V HP (PVar 209 0 15) P. lia.
  -
    pf V HP (PRange (ZAdd (ZMul (ZLit (-4096)) (ZV 209)) (ZAnd (ZMul (ZLit 4096) (ZV 208)) (ZLit 65535))) 0 0) H4.
    pf V HP (PVar 209 0 15) P.
    change 65535 with (Z.ones 16) in H4. rewrite Z.land_ones in H4 by lia. change (2^16) with 65536 in H4.
    pose proof (Z.mod_pos_bound (4096 * V 208%nat) 65536 ltac:(lia)) as B.
    set (u := (4096 * V 208%nat) mod 65536) in *.
    assert (Hv : (-4096 * V 209%nat + u) mod AsanMainEntry.MainExport.two64 = 0) by lia.
    apply Z.mod_divide in Hv; [| unfold AsanMainEntry.MainExport.two64; lia]. destruct Hv as [q Hq]. unfold
      AsanMainEntry.MainExport.two64 in Hq.
    replace (4096 * (V 208%nat - V 209%nat) + 65536) with ((4096 * V 208%nat / 65536 + 1) * 65536); [apply Z_mod_mult|].
    pose proof (Z.div_mod (4096 * V 208%nat) 65536 ltac:(lia)). lia.
  - pf V HP (PDisj (ZMul (ZLit 4096) (ZV 208)) 137439023104 (ZMul (ZLit 4096) (ZV 227)) 4096) D. unfold adisj. lia.
  - pf V HP (PDisj (ZMul (ZLit 4096) (ZV 208)) 137439023104 (ZMul (ZLit 4096) (ZV 228)) 65536) D. unfold adisj. lia.
  - pf V HP (PDisj (ZMul (ZLit 4096) (ZV 208)) 137439023104 (ZMul (ZLit 4096) (ZV 453)) 1048576) D. unfold adisj. lia.
  - pf V HP (PDisj (ZMul (ZLit 4096) (ZV 208)) 137439023104 (ZMul (ZLit 4096) (ZV 454)) 8388608) D. unfold adisj. lia.
  - pf V HP (PDisj (ZMul (ZLit 4096) (ZV 208)) 137439023104 (ZMul (ZLit 4096) (ZV 377)) 11571200) D. unfold adisj. lia.
  - pf V HP (PDisj (ZMul (ZLit 4096) (ZV 208)) 137439023104 (ZMul (ZLit 4096) (ZV 226)) 8388608) D. unfold adisj. lia.
  - pf V HP (PDisj (ZMul (ZLit 4096) (ZV 227)) 4096 (ZMul (ZLit 4096) (ZV 228)) 65536) D. unfold adisj. lia.
  - pf V HP (PDisj (ZMul (ZLit 4096) (ZV 227)) 4096 (ZMul (ZLit 4096) (ZV 453)) 1048576) D. unfold adisj. lia.
  - pf V HP (PDisj (ZMul (ZLit 4096) (ZV 227)) 4096 (ZMul (ZLit 4096) (ZV 454)) 8388608) D. unfold adisj. lia.
  - pf V HP (PDisj (ZMul (ZLit 4096) (ZV 227)) 4096 (ZMul (ZLit 4096) (ZV 377)) 11571200) D. unfold adisj. lia.
  - pf V HP (PDisj (ZMul (ZLit 4096) (ZV 226)) 8388608 (ZMul (ZLit 4096) (ZV 227)) 4096) D. unfold adisj. lia.
  - pf V HP (PDisj (ZMul (ZLit 4096) (ZV 228)) 65536 (ZMul (ZLit 4096) (ZV 453)) 1048576) D. unfold adisj. lia.
  - pf V HP (PDisj (ZMul (ZLit 4096) (ZV 228)) 65536 (ZMul (ZLit 4096) (ZV 454)) 8388608) D. unfold adisj. lia.
  - pf V HP (PDisj (ZMul (ZLit 4096) (ZV 228)) 65536 (ZMul (ZLit 4096) (ZV 377)) 11571200) D. unfold adisj. lia.
  - pf V HP (PDisj (ZMul (ZLit 4096) (ZV 226)) 8388608 (ZMul (ZLit 4096) (ZV 228)) 65536) D. unfold adisj. lia.
  - pf V HP (PDisj (ZMul (ZLit 4096) (ZV 453)) 1048576 (ZMul (ZLit 4096) (ZV 454)) 8388608) D. unfold adisj. lia.
  - pf V HP (PDisj (ZMul (ZLit 4096) (ZV 377)) 11571200 (ZMul (ZLit 4096) (ZV 453)) 1048576) D. unfold adisj. lia.
  - pf V HP (PDisj (ZMul (ZLit 4096) (ZV 226)) 8388608 (ZMul (ZLit 4096) (ZV 453)) 1048576) D. unfold adisj. lia.
  - pf V HP (PDisj (ZMul (ZLit 4096) (ZV 377)) 11571200 (ZMul (ZLit 4096) (ZV 454)) 8388608) D. unfold adisj. lia.
  - pf V HP (PDisj (ZMul (ZLit 4096) (ZV 226)) 8388608 (ZMul (ZLit 4096) (ZV 454)) 8388608) D. unfold adisj. lia.
  - pf V HP (PDisj (ZMul (ZLit 4096) (ZV 226)) 8388608 (ZMul (ZLit 4096) (ZV 377)) 11571200) D. unfold adisj. lia.
  - pf V HP (PDisj (ZMul (ZLit 4096) (ZV 208)) 137439023104 (ZMul (ZLit 4096) (ZV 310)) 4096) D. unfold adisj. lia.
  - pf V HP (PDisj (ZMul (ZLit 4096) (ZV 227)) 4096 (ZMul (ZLit 4096) (ZV 310)) 4096) D. unfold adisj. lia.
  - pf V HP (PDisj (ZMul (ZLit 4096) (ZV 228)) 65536 (ZMul (ZLit 4096) (ZV 310)) 4096) D. unfold adisj. lia.
  - pf V HP (PDisj (ZMul (ZLit 4096) (ZV 310)) 4096 (ZMul (ZLit 4096) (ZV 453)) 1048576) D. unfold adisj. lia.
  - pf V HP (PDisj (ZMul (ZLit 4096) (ZV 310)) 4096 (ZMul (ZLit 4096) (ZV 454)) 8388608) D. unfold adisj. lia.
  - pf V HP (PDisj (ZMul (ZLit 4096) (ZV 310)) 4096 (ZMul (ZLit 4096) (ZV 377)) 11571200) D. unfold adisj. lia.
  - pf V HP (PDisj (ZMul (ZLit 4096) (ZV 226)) 8388608 (ZMul (ZLit 4096) (ZV 310)) 4096) D. unfold adisj. lia.
  -
    clear Q0 Q6 Q10. pf V HP (PVar 0 4294901760 4294967295) P0. pf V HP (PVar 6 0 255) P6. pf V HP (PVar 10 0 7) P10.
    unfold al_bot, al_top. rewrite LV_sp0.
    pose proof (page_round_up_Z_bounds (32768 * V 0%nat + 4096 * V 10%nat + 16 * V 6%nat - 0xa0)) as [T1 T2].
    set (T := page_round_up_Z _) in *. clearbody T.
    apply Z.mod_divide in T2 as [q ->]; [| lia]. change (2^47) with (34359738368 * 4096).
    split; [lia|]. split; [apply Z_mod_mult|]. split; lia.
  - exact HU.
Qed.

Theorem awf_init : forall (V : nat -> Z) (w : bool) (U : list (list Z)),
  Forall (pfact_ok V) both_pure_facts -> (length U <= Z.to_nat AUMAX)%nat ->
  32768 * V 0%nat + 4096 * V 10%nat + 16 * V 6%nat - 8388608 = ATOP ->
  awf (mkALayout (LV V) w U) (ST0 V) X0.
Proof.
  intros V w U HP HU HAT. pose proof (alayout_space _ (alayout_ok_init V w U HP HU HAT)) as (S1 & S2 & S3 & S4).
  unfold awf. repeat match goal with |- _ /\ _ => split end.
  - unfold ST0, ainit, a_space_beg0, al_space_beg. cbn [a_space_beg al_V LV Nat.eqb]. lia.
  - reflexivity.
  - exact S3. - exact S1. - exact S2.
  - intros c Hc. rewrite get_cls_ST0, max_count_ST0, busy_slots_X0, ndist_ST0. cbn.
    unfold K_FREEARR_OFF, K_FREEARR_MAX, K_USER_MAP, K_FREEARR_MAP, UWIN.
    repeat match goal with |- _ /\ _ => split end; try lia; try reflexivity;
      first [ apply Zmod_0_l | constructor | intros k [] ].
  - intros c _. apply get_cls_ST0.
  - intros b [].
  - intros p c n H. cbn in H. rewrite lookup_empty in H. discriminate.
  - intros p ch H. cbn in H. rewrite lookup_empty in H. discriminate.
  - intros b1 b2 [].
Qed.

Theorem ablocks_init : forall L st, ablocks L st X0 [].
Proof.
  intros L st. split; [intros p A n []|]. split; [intros cls A n []|]. split; constructor.
Qed.

Theorem qcoupled_init : forall L V, qcoupled L (ST0 V) X0 qconc0.
Proof.
  intros L V. unfold qcoupled. cbn.
  split; [reflexivity|]. split; [reflexivity|]. split; [constructor|]. split; [constructor|]. split; [constructor|].
  split; [intros k; split; [intros []| intros (b & [] & _)]|].
  split; [intros c k; split; [intros []| intros (b & [] & _)]|]. constructor.
Qed.

Theorem qnum_init : forall V, qnum (ST0 V).
Proof.
  intros V. unfold qnum. cbn. unfold Q_CACHE, Q_MAX. repeat split; try lia. constructor.
Qed.
End CANSEC1.
End ARepInit_A.

Module ARepInit_D.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.LiaTuning.
Import MachineSteps_MStateAndPropExec.PropExec.
Import MachineSteps_MStateAndPropExec.MState.
Import MemAnd3More.Mem Cells.
Import MachineStepsAndNumberGoals.ZBridge.
Import MachineStepsAndNumberGoals.Step.
Import RegsEquivAnd2More.Frame Arr InitMem.
Import StepFAndExecF.ExecF.
Import AsanCtrl_data.AsanCtrl.
Import STree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.AsanCtrl
  AsanEmbed.
Import AsanHandoffBoth.
Import AsanMainEntry.MainExport.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.AS.MainFactsBoth
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.AS.MainEntryBoth.
Import C8_IfaceHeap.PrimaryShadow0.
Import BothRuntimeState_general2And3More.ABase_general.ABase.
Import BImg OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.ABase.

Import C8_Iface.ABase.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.ABytes.
Import BothRuntimeState.ALayout.
Import AsanW.KitCore.ARep.
Import BothRuntimeState_general2And3More.BothRuntimeState_general2.ARep BothRuntimeState.ARep.
Import BothRuntimeState.AHeapP.
Import C8_Iface.AHeapP.

Import C8_IfaceHeap.ARepInit_kit.
Import ARepInit_AAnd2More.ARepInit_A.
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
Local Ltac ZifyLit.zify_pre_extra ::= RunDraw.atop_facts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section CANSEC1. Context {rc : runConstT}.
Section D.
  Variables (V : nat -> Z) (w : bool) (U : list (list Z)) (m : amem).
  Hypothesis HM : Forall (mfact_ok bsegs V m) both_mem_facts.
  Hypothesis HP : Forall (pfact_ok V) both_pure_facts.
  Hypothesis HU : (length U <= Z.to_nat AUMAX)%nat.
  Hypothesis HAT : 32768 * V 0%nat + 4096 * V 10%nat + 16 * V 6%nat - 8388608 = ATOP.
  Hypothesis SH0 : bshadow0 V m.
  Let L := mkALayout (LV V) w U.

  Lemma sb_eq : al_space_beg L = 4096 * V 208%nat + -4096 * V 209%nat + 65536.
  Proof. unfold al_space_beg. cbn [al_V L LV Nat.eqb]. lia. Qed.
  Lemma sb_eq' : aspace_beg V = al_space_beg L.
  Proof. unfold aspace_beg. rewrite sb_eq. lia. Qed.
  Lemma sb_facts : 0x10007fff8000 <= al_space_beg L /\ al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= ATOP /\ al_space_beg L mod K_ALIGN = 0
                   /\ 0 <= al_space_beg L < 2^47.
  Proof. exact (alayout_space _ (alayout_ok_init V w U HP HU HAT)). Qed.

  Lemma ri_zero : forall i, 0 <= i < 4096 -> m (wa (al_space_beg L + K_SPACE_SIZE + i)) = Some (Z_to_bv 8 0).
  Proof.
    intros i Hi. mf V m HM (MZero (ZAdd (ZAdd (ZMul (ZLit 4096) (ZV 208)) (ZMul (ZLit (-4096)) (ZV 209))) (ZLit 137439019008)) 4096) ZR.
    rewrite sb_eq. unfold K_SPACE_SIZE. replace (4096 * V 208%nat + -4096 * V 209%nat + 65536 + 2 ^ 37 + i)
      with (4096 * V 208%nat + -4096 * V 209%nat + 137439019008 + i) by lia. apply ZR. lia.
  Qed.
  Lemma ri_wr : wr_at bsegs m (al_space_beg L + K_SPACE_SIZE) 4096.
  Proof.
    mwr V m HM (ZAdd (ZAdd (ZMul (ZLit 4096) (ZV 208)) (ZMul (ZLit (-4096)) (ZV 209))) (ZLit 137439019008)) 4096 W.
    rewrite sb_eq. unfold K_SPACE_SIZE. replace (4096 * V 208%nat + -4096 * V 209%nat + 65536 + 2 ^ 37)
      with (4096 * V 208%nat + -4096 * V 209%nat + 137439019008) by lia. exact W.
  Qed.

  Ltac ri_cells c Hc :=
    apply zcells; [reflexivity
      | cbn [cells_size csize Nat.add]; intros i Hi; unfold aregion_info, ARI_STRIDE;
        match goal with |- m (wa ?x) = _ => replace x with (al_space_beg L + K_SPACE_SIZE + (x - (al_space_beg L + K_SPACE_SIZE))) by lia end;
        apply ri_zero; lia
      | unfold aregion_info, ARI_STRIDE; eapply wr_at_sub; [exact ri_wr| unfold K_SPACE_SIZE; lia| lia| cbn; lia] ].

  Theorem aregion_cells_init : forall c, 1 <= c < K_NUM_CLASSES -> aregion_cells L (ST0 V) m c.
  Proof.
    intros c Hc. unfold K_NUM_CLASSES in Hc. pose proof sb_facts as (S1 & S2 & S3 & S4). unfold K_SPACE_SIZE, K_SPACE_EXTRA, K_ALIGN in S1, S2, S3, S4.
    unfold aregion_cells. rewrite get_cls_ST0. cbn [c_num_freed c_mapped_free_array c_allocated_user c_mapped_user aclass0].
    split; [ri_cells c Hc|]. split; [ri_cells c Hc|].
    split; [exists (repeat (Z_to_bv 8 0) 4); ri_cells c Hc|].
    split; [ri_cells c Hc|]. exists (repeat (Z_to_bv 8 0) 56); ri_cells c Hc.
  Qed.

  Lemma shlen_eq : forall n, shlen n = n / 8.
  Proof. intros n. unfold shlen. rewrite Z.shiftr_div_pow2 by lia. reflexivity. Qed.

  Theorem afreearray_init : forall c, 1 <= c < K_NUM_CLASSES -> afreearray L (ST0 V) X0 m c.
  Proof.
    intros c Hc. unfold K_NUM_CLASSES in Hc. pose proof sb_facts as (S1 & S2 & S3 & S4). unfold K_SPACE_SIZE, K_SPACE_EXTRA, K_ALIGN in S1, S2, S3, S4.
    unfold afreearray. rewrite get_cls_ST0. cbn [c_num_freed c_mapped_free_array aclass0 x_cls X0 xc_free map].
    unfold afreearr, aregion, K_REGION, K_FREEARR_OFF. change (2^32) with 4294967296.
    split; [apply u32arr_nil; lia|]. split.
    - exists []. rewrite Z.add_0_r. change (Z.to_nat (0 - 4 * 0)) with 0%nat. apply rw_cells_CB0; lia.
    - exists []. change (Z.to_nat (shlen 0)) with 0%nat. apply rw_cells_CB0; unfold shad, AsanEmbed.ASHOFF; rewrite Z.shiftr_div_pow2 by lia; change (2^3) with 8; Z.div_mod_to_equations; lia.
  Qed.

  Theorem aslots_init : forall c, 1 <= c < K_NUM_CLASSES -> aslots L (ST0 V) X0 m c.
  Proof.
    intros c Hc. unfold K_NUM_CLASSES in Hc. pose proof sb_facts as (S1 & S2 & S3 & S4). unfold K_SPACE_SIZE, K_SPACE_EXTRA, K_ALIGN in S1, S2, S3, S4.
    unfold aslots. rewrite get_cls_ST0, ndist_ST0. cbn [c_allocated_user c_mapped_user aclass0]. split; [intros k Hk; lia|].
    exists []. unfold aregion, K_REGION. change (2^32) with 4294967296. rewrite Z.add_0_r. change (Z.to_nat (0 - 0)) with 0%nat. apply rw_cells_CB0; lia.
  Qed.

  Theorem aslot_shadow_init : forall c, 1 <= c < K_NUM_CLASSES -> aslot_shadow L (ST0 V) X0 m c.
  Proof.
    intros c Hc. unfold K_NUM_CLASSES in Hc. pose proof sb_facts as (S1 & S2 & S3 & S4). unfold K_SPACE_SIZE, K_SPACE_EXTRA, K_ALIGN in S1, S2, S3, S4.
    unfold aslot_shadow. rewrite get_cls_ST0, ndist_ST0. cbn [c_allocated_user c_mapped_user aclass0]. split; [intros k Hk; lia|].
    unfold fill_at, aregion, K_REGION. change (2^32) with 4294967296. rewrite Z.add_0_r. change (Z.to_nat (shlen (0 - 0))) with 0%nat. cbn [repeat].
    apply rw_cells_CB0; unfold shad, AsanEmbed.ASHOFF; rewrite Z.shiftr_div_pow2 by lia; change (2^3) with 8; Z.div_mod_to_equations; lia.
  Qed.

  Theorem ashadow_avail_init : forall c, 1 <= c < K_NUM_CLASSES -> ashadow_avail L (ST0 V) m c.
  Proof.
    intros c Hc. unfold K_NUM_CLASSES in Hc. pose proof sb_facts as (S1 & S2 & S3 & S4). unfold K_SPACE_SIZE, K_SPACE_EXTRA, K_ALIGN in S1, S2, S3, S4.
    destruct (primary_shadow0 V m SH0 HP) as [Z0' W0]. rewrite sb_eq' in Z0', W0.
    assert (A8 : al_space_beg L mod 8 = 0) by (clear - S3; Z.div_mod_to_equations; lia).
    unfold ashadow_avail. rewrite get_cls_ST0. cbn [c_mapped_user c_mapped_free_array aclass0]. rewrite !Z.add_0_r, !Z.sub_0_r.
    unfold afreearr, aregion, K_REGION, K_FREEARR_OFF, K_FREEARR_MAX. change (2^32) with 4294967296.
    replace (shad (al_space_beg L + c * 4294967296 + 3758096384)) with (shad (al_space_beg L) + (c * 536870912 + 469762048))
      by (unfold shad; rewrite !Z.shiftr_div_pow2 by lia; change (2^3) with 8; clear - A8; Z.div_mod_to_equations; lia).
    replace (shad (al_space_beg L + c * 4294967296)) with (shad (al_space_beg L) + c * 536870912)
      by (unfold shad; rewrite !Z.shiftr_div_pow2 by lia; change (2^3) with 8; clear - A8; Z.div_mod_to_equations; lia).
    rewrite !shlen_eq. change (3758096384 / 8) with 469762048. change (536870912 / 8) with 67108864.
    split; split.
    - intros i Hi. replace (shad (al_space_beg L) + c * 536870912 + i) with (shad (al_space_beg L) + (c * 536870912 + i)) by lia. apply Z0'. lia.
    - eapply wr_at_sub; [exact W0| unfold shad, AsanEmbed.ASHOFF; rewrite Z.shiftr_div_pow2 by lia; change (2^3) with 8; Z.div_mod_to_equations; lia| lia| lia].
    - intros i Hi. replace (shad (al_space_beg L) + (c * 536870912 + 469762048) + i) with (shad (al_space_beg L) + (c * 536870912 + 469762048 + i)) by lia. apply Z0'. lia.
    - eapply wr_at_sub; [exact W0| unfold shad, AsanEmbed.ASHOFF; rewrite Z.shiftr_div_pow2 by lia; change (2^3) with 8; Z.div_mod_to_equations; lia| lia| lia].
  Qed.
End D.
End CANSEC1.
End ARepInit_D.

Module ARepInit_E.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.LiaTuning.
Import MachineSteps_MStateAndPropExec.PropExec.
Import MachineSteps_MStateAndPropExec.MState.
Import MemAnd3More.Mem Cells.
Import MachineStepsAndNumberGoals.ZBridge.
Import MachineStepsAndNumberGoals.Step.
Import RegsEquivAnd2More.Frame Arr InitMem.
Import StepFAndExecF.ExecF Shadow.
Import AsanCtrl_data.AsanCtrl.
Import STree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.AsanCtrl
  AsanEmbed.
Import AsanHandoffBoth.
Import AsanMainEntry.MainExport.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.AS.MainFactsBoth.
Import BothRuntimeState_general2And3More.ABase_general.ABase.
Import BImg OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.ABase.
Import C8_Iface.ABase.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.ABytes.
Import BothRuntimeState_general.ALayout BothRuntimeState.ALayout.
Import AsanW.KitCore.ARep.
Import BothRuntimeState_general2And3More.BothRuntimeState_general2.ARep BothRuntimeState.ARep.
Import BothRuntimeState_general2And3More.BothRuntimeState_general2.AHeapP BothRuntimeState.AHeapP.
Import C8_Iface_general.AHeapP C8_Iface.AHeapP.

Import C8_IfaceHeap.ARepInit_kit.
Import ARepInit_AAnd2More.ARepInit_A.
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
Local Ltac ZifyLit.zify_pre_extra ::= RunDraw.atop_facts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section CANSEC1. Context {rc : runConstT}.
Section E.
  Variables (lz : list (word * word)) (AL : word -> Prop) (V : nat -> Z) (w : bool) (U : list (list Z)).
  Hypothesis A0I : forall p : word, bv_unsigned p mod 4096 = 0 -> aallowed (allow_of 2147450880 V both_vis) p -> AL p.
  Hypothesis HP : Forall (pfact_ok V) both_pure_facts.
  Hypothesis HU : (length U <= Z.to_nat AUMAX)%nat.
  Hypothesis HAT : 32768 * V 0%nat + 4096 * V 10%nat + 16 * V 6%nat - 8388608 = ATOP.
  Let L := mkALayout (LV V) w U.
  Let RNG := fp_ok lz AL.
  Hypothesis ASH0 : forall c (p : word), bv_unsigned p mod 4096 = 0 -> 1 <= c < K_NUM_CLASSES ->
    shad (aregion L c) - 4096 <= bv_unsigned p < shad (aregion L c) + shlen UWIN -> AL p.

  Lemma page_base_of_val : forall z, 0 <= z < 2^64 -> bv_unsigned (page_base_of z) = z / 4096 * 4096.
  Proof.
    intros z Hz. unfold page_base_of, page_size. rewrite Z_to_bv_unsigned, bv_wrap_small; [reflexivity|].
    unfold bv_modulus. change (2 ^ Z.of_N 64) with (2^64). Z.div_mod_to_equations. lia.
  Qed.

  Lemma vis_rng_gen : forall b n lo len,
    In (pagedown b, pageup (b + n)) (allow_of 2147450880 V both_vis) ->
    b <= lo -> lo + len <= b + n -> 0 <= lo -> lo + len <= 2^64 ->
    rng RNG lo len.
  Proof.
    intros b n lo len HIN H1 H2 H3 H4. apply rng_fp_ok_allowed; [lia| lia|].
    intros p (z & Hz & ->). pose proof (page_base_of_val z ltac:(lia)) as PV.
    apply A0I; [rewrite PV; Z.div_mod_to_equations; lia|].
    exists (pagedown b, pageup (b + n)). split; [exact HIN|]. cbn [fst snd]. rewrite PV. unfold pagedown, pageup.
    Z.div_mod_to_equations. nia.
  Qed.

  Lemma allow_in_app : forall k bn, nth_error both_vis k = Some bn ->
    In (pagedown (zv V (fst bn)), pageup (zv V (fst bn) + zv V (snd bn))) (allow_of 2147450880 V both_vis)
    /\ In (pagedown (2147450880 + zv V (fst bn) / 8), pageup (2147450880 + (zv V (fst bn) + zv V (snd bn)) / 8)) (allow_of 2147450880 V both_vis).
  Proof.
    intros k bn Hk. unfold allow_of. split; apply in_flat_map; exists bn; split; try (eapply nth_error_In; exact Hk); cbn; tauto.
  Qed.

  Lemma vis_rng : forall k bn lo len, nth_error both_vis k = Some bn ->
    zv V (fst bn) <= lo -> lo + len <= zv V (fst bn) + zv V (snd bn) -> 0 <= lo -> lo + len <= 2^64 -> rng RNG lo len.
  Proof. intros k bn lo len Hk H1 H2 H3 H4. eapply vis_rng_gen; [exact (proj1 (allow_in_app k bn Hk))| lia| lia| lia| lia]. Qed.

  Lemma vis_rng_sh : forall k bn lo len, nth_error both_vis k = Some bn ->
    2147450880 + zv V (fst bn) / 8 <= lo -> lo + len <= 2147450880 + (zv V (fst bn) + zv V (snd bn)) / 8 -> 0 <= lo -> lo + len <= 2^64 ->
    rng RNG lo len.
  Proof.
    intros k bn lo len Hk H1 H2 H3 H4.
    eapply (vis_rng_gen (2147450880 + zv V (fst bn) / 8) ((zv V (fst bn) + zv V (snd bn)) / 8 - zv V (fst bn) / 8)); [| lia| lia| lia| lia].
    replace (2147450880 + zv V (fst bn) / 8 + ((zv V (fst bn) + zv V (snd bn)) / 8 - zv V (fst bn) / 8)) with (2147450880 + (zv V (fst bn) + zv V (snd bn)) / 8) by lia.
    exact (proj2 (allow_in_app k bn Hk)).
  Qed.

  Lemma rng_empty : forall b, 0 <= b <= 2^64 -> rng RNG b 0.
  Proof. intros b Hb. apply rng_fp_ok; [lia| lia|]. intros z Hz. lia. Qed.

  Lemma obj_rng : forall k a n, nth_error both_vis k = Some (ZMul (ZLit 4096) (ZV a), ZLit n) ->
    4096 <= 4096 * V a -> 4096 * V a + n <= ATOP -> rng RNG (4096 * V a) n.
  Proof. intros k a n Hk H1 H2. atop_facts. eapply (vis_rng k); [exact Hk| cbn; lia| cbn; lia| lia| lia]. Qed.

  Theorem arng_init : arng L RNG (ST0 V).
  Proof.
    pose proof (alayout_ok_init V w U HP HU HAT) as ALO.
    pose proof (ao_t _ ALO) as (_ & T1 & T2 & _). pose proof (ao_ctx _ ALO) as (_ & C1 & C2 & _). pose proof (ao_nodes _ ALO) as (_ & N1 & N2 & _).
    pose proof (ao_store _ ALO) as (_ & S1 & S2 & _). pose proof (ao_fake _ ALO) as (_ & F1 & F2 & _). pose proof (ao_dtls _ ALO) as (_ & D1 & D2 & _).
    pose proof (alayout_space _ ALO) as (B1 & B2 & B3 & B4). pose proof (ao_ptr _ ALO) as (_ & P1 & P2 & _).
    revert T1 T2 C1 C2 N1 N2 S1 S2 F1 F2 D1 D2 B1 B2 B3 B4 P1 P2.
    unfold al_t, al_ctx, al_nodes, al_store, al_fake, al_dtls, al_ptr_array, K_SPACE_SIZE, K_SPACE_EXTRA. cbv [al_V LV Nat.eqb].
    intros T1 T2 C1 C2 N1 N2 S1 S2 F1 F2 D1 D2 B1 B2 B3 B4 P1 P2.
    unfold L in *.
    assert (ESB : al_space_beg (mkALayout (LV V) w U) = 4096 * V 208%nat + -4096 * V 209%nat + 65536) by (rewrite LV_space_beg; lia).
    rewrite ?ESB in B1, B2, B3, B4.
    unfold arng, al_t, al_ctx, al_nodes, al_store, al_fake, al_dtls, al_ptr_array. cbn [al_V LV Nat.eqb]. rewrite ESB.
    split; [eapply (vis_rng 11); [reflexivity| cbn; lia| cbn; lia| lia| lia]|].
    split; [eapply (obj_rng 7); [reflexivity| lia| atop_facts; lia]|].
    split; [eapply (obj_rng 6); [reflexivity| lia| atop_facts; lia]|].
    split; [eapply (obj_rng 2); [reflexivity| lia| atop_facts; lia]|].
    split; [eapply (obj_rng 1); [reflexivity| lia| atop_facts; lia]|].
    split.
    { unfold K_SPACE_SIZE, K_SPACE_EXTRA. eapply (vis_rng 8); [reflexivity| | | lia| lia];
        cbn [fst snd zv nth_error both_vis both_vis_app app]; lia. }
    split; [eapply (obj_rng 3); [reflexivity| lia| atop_facts; lia]|].
    split.
    { rewrite shad_div. unfold shlen, AsanEmbed.ASHOFF. rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8.
      eapply (vis_rng_sh 3); [reflexivity| | | |]; cbn -[Z.div Z.mul]; Z.div_mod_to_equations; lia. }
    split; [eapply (obj_rng 4); [reflexivity| lia| atop_facts; lia]|].
    split.
    { intros c Hc. rewrite get_cls_ST0. cbn [c_mapped_user c_mapped_free_array aclass0]. change (shlen 0) with 0.
      unfold afreearr, aregion, K_REGION, K_FREEARR_OFF, K_NUM_CLASSES in *. change (2^32) with 4294967296.
      repeat split; apply rng_empty; rewrite ?shad_div; unfold AsanEmbed.ASHOFF; try (Z.div_mod_to_equations; lia); lia. }
    split.
    { cbn [a_nres ST0 ainit]. change (8 * 0) with 0. apply rng_empty. change (al_V L 239%nat) with (V 226%nat). atop_facts. lia. }
    split. { unfold RSEC, sec_chunks_of, achunks. cbn [a_live a_qloc a_qglob ST0 ainit app flat_map]. rewrite map_to_list_empty. constructor. }
    intros c Hc.
    assert (SBA : shad (aregion L c) mod 4096 = 0 /\ 4096 <= shad (aregion L c) /\ shad (aregion L c) + shlen UWIN <= 2^64 /\ 0 <= shlen UWIN).
    { unfold L, aregion, K_REGION, UWIN, K_NUM_CLASSES in *. change (shlen 1073741824) with 134217728. rewrite shad_div, ESB. unfold AsanEmbed.ASHOFF in *. clear -B1 B2 B3 B4 Hc. unfold K_ALIGN in B3. change (2^32) with 4294967296. Z.div_mod_to_equations. lia. }
    unfold L in SBA. destruct SBA as (SBA & SB0 & SB1 & SB2).
    apply rng_fp_ok_allowed; [clear -SB0; lia| clear -SB1; lia|].
    intros p (z & Hz & ->). pose proof (page_base_of_val z ltac:(clear -Hz SB0 SB1; lia)) as PV. apply (ASH0 c); [rewrite PV; clear; Z.div_mod_to_equations; lia| exact Hc|].
    rewrite PV. clear -Hz SBA. Z.div_mod_to_equations. lia.
  Qed.
End E.
End CANSEC1.
End ARepInit_E.
