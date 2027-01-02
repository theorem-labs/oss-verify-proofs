(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/U1BGlue.v, SHA-256
   a7ca3c728aba1797703275a058029dbb418cd814341020c0149e4da8380be978 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/InfB_w6base.v, SHA-256
   c7185b24670382bd9cb9430724a12e6046454869366d448d659be47349b7f219 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/InfB_w7base.v, SHA-256
   2f80b787ab7008b8821cc9d84266730825e7fac7743e405f277a19fa8b9e930c and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/InfB_w6garm.v, SHA-256
   561d3c62af3cdbbe76690e28f1a4c842b160f8b7ac592864e65222b482807c34 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/InfBEpiK.v, SHA-256
   057a02077fb5b5c9a6a5d59e794c8d8241a1b29583e22aa1260f57fc79fa08f6 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/InfBGlueU.v, SHA-256
   d31a73166ea8084f7b9474d836987bdaf9aa30763af70fce767f6c10ffa18ae0 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/InfPureB_leave.v, SHA-256
   6cc5a0cc722f1f2d678bfd71bd62c133f1016fa2b6e75044f85a62f0ea79d7ba and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/InfB_uw.v, SHA-256
   bbed8a3e91ef1f6107121d17c1b15a469b7f879fca17faf3095edefc02b4451b; 8 files joined in one, each a module with its old
   name; loads name the new library's files; tactic settings that came from other files are Local lines; names the
   joined files without a walk for the modules that stand there now. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/InfB_uwAnd7More.v, SHA-256
   812d4647b2cc53f358a75923d342a527a48c5393ff62b7d4660bcd7363838dfb; 7 modules of that file joined in this one; lemmas,
   definitions and tactics that nothing uses left out; loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/Inf_uwAnd6More.v, SHA-256
   41d678e17cc2b3ac1431d382f1147035dcc71f89a9452f1489638754a2cc13c6; with the module paths and addresses of this target.
   *)
(* 7 modules, each named after the file that it was; other files name them Inf_uwAnd6More.<module>: U1BGlue,
   InfB_w6base, InfB_w7base, InfBEpiK, InfBGlueU, InfPureB_leave, InfB_uw. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From stdpp Require gmap.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Fpu Riscv.Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Tac
  RegsEquivAnd2More
  MachineStepsAndNumberGoals SysStepAndMonadX ITree Nodes Decode Arr MemAnd3More LiaTuning ZifyLit
  MachineSteps_FastStepsAndStepDiet InitMem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Prelim
  StdioAnd5More
  STree AsanCtrl AsanEmbed AsanProgDepsAnd2More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF
  ITreeA
  NodesAAndSysStepF Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require BImg
  Stdio_kitAndRtCells AProtoAnd2More ABase BothStatementsAndWalkKit ABytes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require C8_Iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2B Require
  U2IfaceAnd2More
  U2GlueAndU2Client U2BObj InfBBase InfBKit InfGlueEAnd3More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  SFW1_lemmasAnd2More STRW_memsetAndRunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.Kept Require
  AMalloc_iface
  ABase.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel Require ZIface
  InflateState InflateInvTabAndInflateInv.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK Require IDefs.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require U2AShadow
  U2AArrAnd3More InfPure_entryAnd3More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2A Require U2AObj.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require KitCore_general
  BothRuntimeState_general2And3More AsanStatementsAndWalkKit_general C8_Iface_general.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.

Module U1BGlue.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Fpu LinuxProcessSemantics.Riscv.Sem.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac
  RegsEquivAnd2More.Image.
Import MachineStepsAndNumberGoals.ZBridge.
Import SysStepAndMonadX.SysStep ITree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode Arr MemAnd3More.FP.
Import Prelim StdioAnd5More.Monad STree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.AsanCtrl AsanEmbed
  AsanProgDepsAnd2More.AsanProgDeps.
Import StepFAndExecF.ExecF ITreeA NodesAAndSysStepF.SysStepF Shadow.
Import BImg Stdio_kitAndRtCells.RtCells.
Import C8_Iface.RtCells.
Import AProtoAnd2More.AProto.

Import C8_Iface.AProto.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.ABase.
Import C8_Iface.ABase.
Import BothStatementsAndWalkKit.AMalloc_iface.
Import BothStatementsAndWalkKit.AUri_kit.
Import U2IfaceAnd2More.U2BIface U2GlueAndU2Client.U2BGlue.
Import SFW1_lemmasAnd2More.DrvAgree STRW_memsetAndRunDraw.RunDraw.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.Kept.AMalloc_iface.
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

Section CANSEC1. Context {rc : runConstT}.
Section AI.
Variable AI : AMallocIface.
Notation CI := (aci AI).

Lemma stk_sh_pres : forall LB SP m m' X N f,
  aheap_pres CI LB SP m m' ->
  X mod 8 = 0 -> ATOP <= X -> X + 8 * N <= 2^47 ->
  shadow_bytes m (Z.shiftr X 3 + 2147450880) (Z.shiftr X 3 + 2147450880 + N) f ->
  shadow_bytes m' (Z.shiftr X 3 + 2147450880) (Z.shiftr X 3 + 2147450880 + N) f.
Proof.
  intros LB SP m m' X N f HP X8 XA X47 (A & B & H). split; [exact A|]. split; [exact B|].
  intros s Hs. rewrite <- (H s Hs). atop_facts.
  rewrite Z.shiftr_div_pow2 in Hs by lia. change (2^3) with 8 in Hs.
  set (a' := 8 * (s - 2147450880)).
  assert (E : s = shad a') by (subst a'; rewrite shad_div; unfold ASHOFF; Z.div_mod_to_equations; lia).
  rewrite E. apply (aheap_pres_shadow CI LB SP m m' a' HP).
  - left. subst a'. Z.div_mod_to_equations. lia.
  - rewrite <- E. lia.
Qed.
End AI.
End CANSEC1.
End U1BGlue.

Module InfB_w6base.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Fpu LinuxProcessSemantics.Riscv.Sem.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac
  RegsEquivAnd2More.Image.
Import MachineStepsAndNumberGoals.ZBridge.
Import SysStepAndMonadX.SysStep ITree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode Arr MemAnd3More.FP
  MemAnd3More.Bytes.
Import Prelim StdioAnd5More.Monad STree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.AsanCtrl AsanEmbed
  AsanProgDepsAnd2More.AsanProgDeps.
Import StepFAndExecF.ExecF ITreeA NodesAAndSysStepF.SysStepF Shadow.
Import BImg Stdio_kitAndRtCells.RtCells.
Import C8_Iface.RtCells.
Import AProtoAnd2More.AProto.

Import C8_Iface.AProto.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.ABase.
Import C8_Iface.ABase.
Import BothStatementsAndWalkKit.AMalloc_iface.
Import BothStatementsAndWalkKit.AUri_kit.
Import ZIface InflateState InflateInvTabAndInflateInv.InflateInv.
Import IDefs.
Import U2AShadow U2AArrAnd3More.U2AArr.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2A.U2AObj.
Import U2BObj U2GlueAndU2Client.U2BClient U2IfaceAnd2More.U2BIface U2GlueAndU2Client.U2BGlue InfBBase InfBKit.
Import SFW1_lemmasAnd2More.DrvAgree STRW_memsetAndRunDraw.RunDraw.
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

Definition st_cin (st : ist) (c : Z) : ist :=
  IST (t_mode st) (t_last st) (t_flags st) c (t_cout st) (t_hold st) (t_bits st) (t_out st) (t_ret st) (t_length st) (t_offset st) (t_extra st)
      (t_lc st) (t_dc st) (t_lb st) (t_db st) (t_ncode st) (t_nlen st) (t_ndist st) (t_shave st) (t_nx st) (t_whave st) (t_wnext st).

Ltac inf_arm_open_sn :=
  lazymatch goal with
  | CTX : inf_ctx ?cx ?ly ?AI ?RNG ?LB, HID : inf_hid ?cx ?ly ?AI ?L ?RNG ?stA ?LB _ _ _ _ _ _ ?m,
    VIS : inf_vis ?cx ?ly (st_cin ?st ?cs) _ _ _ _ ?payload _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?m,
    RNH : IDefs.RNG ?cx ?st _ _, PLEN : Z.of_nat (length ?payload) = _ |- _ =>
      pose proof CTX as CTX0;
      let AH := fresh "AH" in
      pose proof HID as (AH & SHZ & SHS & SHO & _ & UNP & _ & _ & _ & _ & _ & _ & _ & _ & SHLF & SHDF & SHOR & SHO6 & _);
      pose proof (inf_facts AI L RNG stA LB cx ly m AH CTX) as LIN0;
      pose proof (inf_dj AI RNG LB cx ly CTX LIN0) as (DJZ & DJS & DJO & DJP & DJLF & DJDF & DJOR & DJO6 & DJIT);
      let LIN := fresh "LIN" in
      pose proof LIN0 as LIN;
      destruct LIN as (Fu & ZSE & FU256 & HFU & (S1 & S2 & bS & BS0 & BS1 & BS2) & (U1 & U2 & bU & BU0 & BU1 & BU2) & (F1 & F2 & bF & BF0 & BF1 & BF2)
                       & DL1 & DL2 & (bD & BD0 & BD1 & BD2) & (cSU & CSU0 & CSU1 & CSU2) & (cSF & CSF0 & CSF1 & CSF2) & (cUF & CUF0 & CUF1 & CUF2)
                       & (cSD & CSD0 & CSD1 & CSD2) & (cUD & CUD0 & CUD1 & CUD2) & (cFD & CFD0 & CFD1 & CFD2));
      destruct CTX as (S16 & SB & _ & _ & RZ & RSZ & HF0 & F064 & F0B & RS & RSS & OBE & OSZ & OCI & ROB & ROBS & WDC
                       & D1 & NR & D16 & RD & RSD & LOC & LOS & SPAR & SPA32 & SP16 & SPT & RSTK & RI & RISH & RSFU & TABC1 & TABC2 & LBABLK);
      let VF := fresh "VISf" in pose proof VIS as VF;
      destruct VIS as (FRM & STRM & SSC & LENS & WORK & CODES & TAIL & OUT & PAYB & STK & MI & MNE & BKOK);
      destruct cx as [u S D n OB osz Wd cin0 cout0 W0 K0 zc]; destruct ly as [SP SPA Zs F0 lo];
      destruct st as [mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext];
      unfold st_cin in *;
      cbn [c_u c_p c_q c_n c_ob c_osz c_w c_cin0 c_cout0 c_W0 c_K c_zc
           t_mode t_last t_flags t_cin t_cout t_hold t_bits t_out t_ret t_length t_offset t_extra
           t_lc t_dc t_lb t_db t_ncode t_nlen t_ndist t_shave t_nx t_whave t_wnext l_SP l_SPA l_Zs l_F0 l_lo] in *;
      let RN := fresh "RN" in
      pose proof RNH as RN; unfold IDefs.RNG in RN;
      cbn [c_u c_p c_q c_n c_ob c_osz c_w c_cin0 c_cout0 c_W0 c_K c_zc
           t_mode t_last t_flags t_cin t_cout t_hold t_bits t_out t_ret t_length t_offset t_extra
           t_lc t_dc t_lb t_db t_ncode t_nlen t_ndist t_shave t_nx t_whave t_wnext] in RN;
      repeat (let F := fresh "R" in destruct RN as [F RN]);
      unfold inf_locals, strm_cells, istate_cells, itail_cells, inf_W in *;
      cbn [c_u c_p c_q c_n c_ob c_osz c_w c_cin0 c_cout0 c_W0 c_K c_zc l_SP l_SPA l_Zs l_F0 l_lo] in *;
      atop_facts; unfold KEND in SPT; subst OB; unfold A_OUTBUF in *;
      assert (Z8 : Zs mod 8 = 0) by (clear - ZSE FU256; Z.div_mod_to_equations; lia);
      assert (S8 : S mod 8 = 0) by (clear - S16; Z.div_mod_to_equations; lia);
      assert (PL : Z.of_nat (length (map (Z_to_bv 8) payload)) = n) by (rewrite length_map; exact PLEN);
      assert (RFRM : rng RNG SPA 568) by (eapply rng_sub'; [exact RSTK| lia]);
      pose proof (munch_refl [(lo, SPA + 568); (Zs, Zs + 112); (S, S + 7176); (6341952, 6341952 + osz)] m) as MU;
      pose proof (wmono_refl bsegs m) as WM;
      hide_or WDC;
      try (match goal with HF : _ = 0 \/ _ = -1 |- _ => hide_or HF end)
  end.

Ltac inf_arm_open_s :=
  lazymatch goal with
  | VIS : inf_vis ?cx _ (st_cin ?st _) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, SI : sinv ?cx ?st _ _ |- _ =>
      let RN0 := fresh "RN0" in
      pose proof (proj1 SI) as RN0; inf_arm_open_sn; clear RN0
  end.
Ltac inf_vis_close_sn := unfold st_cin; inf_vis_close.
End InfB_w6base.

Module InfB_w7base.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import Arr MemAnd3More.Bytes.
Import MachineStepsAndNumberGoals.ZBridge.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.AsanCtrl.
Import StepFAndExecF.ExecF Shadow.
Import BImg Stdio_kitAndRtCells.RtCells.
Import C8_Iface.RtCells.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.ABase.

Import C8_Iface.ABase.
Import KitCore_general.ABase BothStatementsAndWalkKit.AMalloc_iface.
Import BothStatementsAndWalkKit.AUri_kit.
Import ZIface InflateState InflateInvTabAndInflateInv.InflateInv.
Import IDefs.
Import U2AArrAnd3More.U2AArr.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2A.U2AObj.
Import U2BObj U2IfaceAnd2More.U2BIface InfBBase.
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

Section CANSEC1. Context {rc : runConstT}.
Definition GARM_MS (cx : ictx) (ly : ilay) (gp tp : word) (FR : bvmap 5 word) (fc : bv 32) (pc : Z) (st : ist)
    (x6 x7 x10 x11 x12 x13 x14 x16 x19 x20 x22 x25 x26 x28 x29 x30 x31 : word) (m : amem) : machine_state :=
  (MS (mkR (Z_to_bv 64 (l_F0 ly)) (Z_to_bv 64 (l_SPA ly)) gp tp (Z_to_bv 64 (t_bits st)) x6 x7 (Z_to_bv 64 (l_SP ly)) (Z_to_bv 64 (l_SPA ly)) x10 x11 x12 x13 x14
             (Z_to_bv 64 (c_p cx + 8)) x16 (Z_to_bv 64 (c_n cx - t_cin st))
             (Z_to_bv 64 (l_Zs ly)) x19 x20 (Z_to_bv 64 2147450880) x22 (Z_to_bv 64 (t_hold st)) (Z_to_bv 64 (Z.shiftr (l_F0 ly) 3 + 2147450880)) x25 x26
             (Z_to_bv 64 (l_F0 ly)) x28 x29 x30 x31)
        FR (Z_to_bv 64 pc) fc None m (seg_rom bsegs)).

Section K.
Variables (cx : ictx) (ly : ilay).
Variable AI : AMallocIface.
Variables (L : alayout) (RNG : footprint) (stA : astate) (LB : list ablock).
Variables (gp tp : word) (FR : bvmap 5 word) (fc : bv 32) (POST : machine_state -> Prop).
Variables (LBc : list ablock) (m0 : amem) (payload : list Z) (fw : Z -> Z) (saved fk fksh : list cell).

Definition garm_stmtA (Lb X : Z) : Prop :=
  forall (st : ist) (lf cf wf fo : Z -> Z) (v0 v8 v16 v24 v240 v328 j544 j552 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad : word)
         (x6 x7 x10 x11 x12 x13 x14 x16 x19 x20 x22 x25 x26 x28 x29 x30 x31 : word) (m : amem),
    inf_ctx cx ly AI RNG LB ->
    Forall (fun c => 0 <= c < 256) payload -> Z.of_nat (length payload) = c_n cx ->
    t_mode st = X -> sinv cx st lf cf -> inf_arr_ok cx wf fo ->
    inf_vis cx ly st lf cf wf fo payload v0 v8 v16 v24 v240 v328 (Z_to_bv 64 (Z.shiftr (c_p cx + 108) 3)) j544 j552 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad m ->
    inf_hid cx ly AI L RNG stA LB LBc m0 fw saved fk fksh m ->
    KALL cx ly AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh (meas cx st) ->
    evtF bsegs RNG POST (GARM_MS cx ly gp tp FR fc Lb st x6 x7 x10 x11 x12 x13 x14 x16 x19 x20 x22 x25 x26 x28 x29 x30 x31 m).

Lemma garm_arm : forall Lb X, garm_stmtA Lb X -> arm_stmtA cx ly AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh Lb X.
Proof.
  intros Lb X H. unfold arm_stmtA, ARM_MS. intros until m. intros CTX PAYR PLEN MODE SI ARR VIS HID KA.
  exact (H st lf cf wf fo v0 v8 v16 v24 v240 v328 j544 j552 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad
           x6 x7 x10 x11 x12 x13 x14 x16 x19 x20 x22 x25 _ x28 _ x30 x31 m CTX PAYR PLEN MODE SI ARR VIS HID KA).
Qed.
End K.
End CANSEC1.
End InfB_w7base.

Module InfBEpiK.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Fpu LinuxProcessSemantics.Riscv.Sem.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac
  RegsEquivAnd2More.Image.
Import MachineStepsAndNumberGoals.ZBridge.
Import SysStepAndMonadX.SysStep ITree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode Arr MemAnd3More.FP
  MemAnd3More.Bytes.
Import Prelim StdioAnd5More.Monad STree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.AsanCtrl AsanEmbed
  AsanProgDepsAnd2More.AsanProgDeps.
Import StepFAndExecF.ExecF ITreeA NodesAAndSysStepF.SysStepF Shadow.
Import BImg Stdio_kitAndRtCells.RtCells.
Import C8_Iface.RtCells.
Import AProtoAnd2More.AProto.

Import C8_Iface.AProto.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.ABase.
Import C8_Iface.ABase.
Import KitCore_general.ABase BothStatementsAndWalkKit.AMalloc_iface.
Import BothStatementsAndWalkKit.AUri_kit.
Import ZIface InflateState InflateInvTabAndInflateInv.InflateInv.
Import IDefs.
Import U2AArrAnd3More.U2AArr.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2A.U2AObj.
Import U2BObj U2IfaceAnd2More.U2BIface InfBBase.
Import SFW1_lemmasAnd2More.DrvAgree STRW_memsetAndRunDraw.RunDraw.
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

Section CANSEC1. Context {rc : runConstT}.
Section K.
  Variable AI : AMallocIface.
  Variables (L : alayout) (RNG : footprint) (stA : astate) (LB : list ablock).
  Variables (gp tp : word) (FR : bvmap 5 word) (fc : bv 32) (POST : machine_state -> Prop).
  Variables (LBc : list ablock) (m0 : amem) (payload : list Z) (fw : Z -> Z) (saved fk fksh : list cell).

  Definition LV_KEPI (cx : ictx) (ly : ilay) : Prop :=
    forall (st : ist) (rv : Z) (lf cf wf fo : Z -> Z)
           (v0 v8 v16 v24 v240 v328 v512 j544 j552 zti zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total back was pad : word)
           (y2 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y25 y28 y29 y30 y31 : word) (m1 : amem),
      sinv cx st lf cf -> inf_arr_ok cx wf fo -> 0 < rv < 18446744073709551616 ->
      inf_vis cx ly st lf cf wf fo payload v0 v8 v16 v24 v240 v328 v512 j544 j552
              (Z_to_bv 64 (c_q cx + t_cin st)) (Z_to_bv 64 (c_n cx - t_cin st)) zti (Z_to_bv 64 (c_ob cx + t_cout st)) (Z_to_bv 64 (c_osz cx - t_cout st))
              zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total (Z_to_bv 64 (t_hold st)) (Z_to_bv 64 (t_bits st)) back was pad m1 ->
      inf_hid cx ly AI L RNG stA LB LBc m0 fw saved fk fksh m1 ->
      evtF bsegs RNG POST
        (MS (mkR (Z_to_bv 64 (l_F0 ly)) y2 gp tp y5 y6 y7 (Z_to_bv 64 (l_SP ly)) y9 y10
                 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23
                 (Z_to_bv 64 (Z.shiftr (l_F0 ly) 3 + 2147450880)) y25 (Z_to_bv 64 rv) (Z_to_bv 64 (l_F0 ly)) y28 y29 y30 y31)
            FR (Z_to_bv 64 L_EPI) fc None m1 (seg_rom bsegs)).
End K.
End CANSEC1.
End InfBEpiK.

Module InfBGlueU.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac Arr
  MemAnd3More.Bytes
  InitMem.
Import BImg OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.ABase.
Import C8_Iface.ABase.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.ABytes.
Import U2AArrAnd3More.U2AArr.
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
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section CANSEC1. Context {rc : runConstT}.

Lemma f8arr_blob : forall m A n f,
  f8arr bsegs m A n f -> rw_cells bsegs m A [CB n (map (fun i => Z_to_bv 8 (f (Z.of_nat i))) (seq 0 n))].
Proof.
  intros m A n f [HB HW]. rewrite length_map, length_seq in HW.
  split; [split|].
  - cbn. split; [rewrite length_map, length_seq; reflexivity| exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact HB.
  - cbn [cells_size csize]. rewrite Nat.add_0_r. exact HW.
Qed.

Lemma blob_f8arr : forall m A n bs,
  rw_cells bsegs m A [CB n bs] -> f8arr bsegs m A n (fun i => bv_unsigned (nth (Z.to_nat i) bs (Z_to_bv 8 0))).
Proof.
  intros m A n bs [[[WF _] HB] HW]. cbn in WF. cbn [cells_bytes cbytes] in HB. rewrite app_nil_r in HB.
  cbn [cells_size csize] in HW. rewrite Nat.add_0_r in HW.
  assert (E : map (fun i => Z_to_bv 8 (bv_unsigned (nth (Z.to_nat (Z.of_nat i)) bs (Z_to_bv 8 0)))) (seq 0 n) = bs).
  { subst n. apply nth_ext with (d := Z_to_bv 8 0) (d' := Z_to_bv 8 0); [rewrite length_map, length_seq; reflexivity|].
    intros i Hi. rewrite length_map, length_seq in Hi.
    rewrite (nth_indep _ _ (Z_to_bv 8 (bv_unsigned (nth (Z.to_nat (Z.of_nat 0)) bs (Z_to_bv 8 0))))) by (rewrite length_map, length_seq; exact Hi).
    rewrite (map_nth (fun i => Z_to_bv 8 (bv_unsigned (nth (Z.to_nat (Z.of_nat i)) bs (Z_to_bv 8 0)))) (seq 0 (length bs)) 0%nat i).
    rewrite seq_nth by exact Hi. rewrite Nat.add_0_l, Nat2Z.id. apply (@definitions.Z_to_bv_bv_unsigned 8). }
  unfold f8arr. rewrite E. split; [exact HB| subst n; exact HW].
Qed.

Lemma blob_join2 : forall m A (a b : nat) b1 b2,
  rw_cells bsegs m A [CB a b1] -> rw_cells bsegs m (A + Z.of_nat a) [CB b b2] -> rw_cells bsegs m A [CB (a + b) (b1 ++ b2)].
Proof.
  intros m A a b b1 b2 H1 H2.
  pose proof H1 as [[[WF1 _] _] _]. pose proof H2 as [[[WF2 _] _] _]. cbn in WF1, WF2.
  assert (H : rw_cells bsegs m A ([CB a b1] ++ [CB b b2])).
  { apply rw_cells_app. split; [exact H1|]. cbn [cells_size csize]. rewrite Nat.add_0_r. exact H2. }
  eapply rw_cells_recast; [exact H| | |].
  - cbn. split; [rewrite length_app; lia| exact I].
  - cbn [app cells_bytes cbytes]. rewrite !app_nil_r. reflexivity.
  - cbn [app cells_size csize]. lia.
Qed.
End CANSEC1.
End InfBGlueU.

Module InfPureB_leave.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import ZIface InflateState InflateInvTabAndInflateInv.InflateInv.
Import IDefs.
Import InfPure_entryAnd3More.InfPure.
Import U2IfaceAnd2More.U2BIfaceS.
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
Open Scope Z_scope.

Lemma uw_next_win : forall wsize wn wh copy, 0 <= copy ->
  (wsize = 0 \/ (0 <= wn < 32768 /\ 0 <= wh <= 32768 /\ (wh < 32768 -> wn = wh))) ->
  0 <= snd (uw_next wsize wn wh copy) <= 32768 /\ 0 <= fst (uw_next wsize wn wh copy) < 32768
  /\ (snd (uw_next wsize wn wh copy) < 32768 -> fst (uw_next wsize wn wh copy) = snd (uw_next wsize wn wh copy)).
Proof.
  intros wsize wn wh copy HC HW. unfold uw_next.
  set (wn0 := if wsize =? 0 then 0 else wn). set (wh0 := if wsize =? 0 then 0 else wh).
  assert (INV : 0 <= wn0 < 32768 /\ 0 <= wh0 <= 32768 /\ (wh0 < 32768 -> wn0 = wh0)).
  { subst wn0 wh0. destruct (Z.eqb_spec wsize 0) as [E|E]; [lia|]. destruct HW as [X|X]; [contradiction| exact X]. }
  clearbody wn0 wh0. clear HW.
  destruct (Z.leb_spec 32768 copy) as [F|F]; [cbn [fst snd]; lia|].
  destruct (Z.eqb_spec (copy - Z.min (32768 - wn0) copy) 0) as [E|E]; cbn [fst snd].
  - destruct (Z.eqb_spec (wn0 + Z.min (32768 - wn0) copy) 32768); destruct (Z.ltb_spec wh0 32768); lia.
  - lia.
Qed.

Definition set_win (st : ist) (wh wn : Z) : ist :=
  IST (t_mode st) (t_last st) (t_flags st) (t_cin st) (t_cout st) (t_hold st) (t_bits st) (t_out st) (t_ret st)
      (t_length st) (t_offset st) (t_extra st) (t_lc st) (t_dc st) (t_lb st) (t_db st)
      (t_ncode st) (t_nlen st) (t_ndist st) (t_shave st) (t_nx st) wh wn.

Lemma sinv_with_win : forall cx st lf cf W' wh wn,
  sinv cx st lf cf -> W' <> 0 ->
  0 <= wh <= 32768 -> 0 <= wn < 32768 -> (wh < 32768 -> wn = wh) ->
  sinv (with_win cx W') (set_win st wh wn) lf cf.
Proof.
  intros cx st lf cf W' wh wn (R & W & P & Mo) Hw H1 H2 H3.
  destruct cx as [u p q n ob osz w cin0 cout0 W0 K0 zc].
  destruct st as [mode last flags cin cout hold bits out ret length offset extra lc dc lb db ncode nlen ndist shave nx whave wnext].
  unfold with_win, set_win. icx_cbn.
  split; [| split; [| split; [exact P | exact Mo]]].
  - unfold IDefs.RNG in *. cbv zeta in *. icx_cbn. destr_conj R. split_conj; try assumption; lia.
  - unfold WIN, WIN_SIZE. icx_cbn. split; [intros E; exfalso; exact (Hw E) | intros _; split_conj; lia].
Qed.

Lemma rng_win : forall cx st lf cf, IDefs.RNG cx st lf cf -> 0 <= t_whave st /\ 0 <= t_wnext st.
Proof.
  intros cx st lf cf H. unfold IDefs.RNG in H. cbv zeta in H.
  repeat match type of H with _ /\ _ => let X := fresh "X" in destruct H as [X H] end.
  split; assumption.
Qed.
End InfPureB_leave.

Module InfB_uw.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Fpu LinuxProcessSemantics.Riscv.Sem.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac
  RegsEquivAnd2More.Image.
Import MachineStepsAndNumberGoals.ZBridge.
Import SysStepAndMonadX.SysStep ITree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode Arr MemAnd3More.FP
  MemAnd3More.Bytes.
Import Prelim StdioAnd5More.Monad STree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.AsanCtrl AsanEmbed
  AsanProgDepsAnd2More.AsanProgDeps.
Import StepFAndExecF.ExecF ITreeA NodesAAndSysStepF.SysStepF Shadow.
Import BImg Stdio_kitAndRtCells.RtCells.
Import C8_Iface.RtCells.
Import AProtoAnd2More.AProto.

Import C8_Iface.AProto.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.ABase.
Import C8_Iface.ABase.
Import BothRuntimeState_general2And3More.ABase_general.ABase AsanStatementsAndWalkKit_general.AMalloc_iface
  C8_Iface_general.ABase
  KitCore_general.ABase
  BothStatementsAndWalkKit.AMalloc_iface.
Import AsanStatementsAndWalkKit_general.AUri_kit BothStatementsAndWalkKit.AUri_kit.
Import ZIface InflateState InflateInvTabAndInflateInv.InflateInv.
Import IDefs.
Import U2AShadow U2AArrAnd3More.U2AArr.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2A.U2AObj.
Import InfPure_entryAnd3More.InfPure.
Import U2BObj U2IfaceAnd2More.U2BIface U2GlueAndU2Client.U2BGlue InfBBase InfGlueEAnd3More.InfBIface
  InfGlueEAnd3More.InfBGlueE InfBGlueU InfPureB_leave.
Import SFW1_lemmasAnd2More.DrvAgree STRW_memsetAndRunDraw.RunDraw.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.Kept.ABase.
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
Local Notation in_ranges := NodesAAndSysStepF.NodesA.in_ranges.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition hidP (P : Prop) : Prop := P.

Section CANSEC1. Context {rc : runConstT}.
Section T.
  Variable AI : AMallocIface.
  Notation CI := (aci AI).
  Notation FB0 F := (mkABlock (ABFake 0) F 64).

  Lemma uw_rebuild : forall (L : alayout) (RNG RNG' : footprint) (stA stA' : astate) (LBr LBr' : list ablock) (m0 : amem) (payload : list Z)
      (cx : ictx) (SP SPA Zs F0 lo Fu : Z) (st : ist) (lf cf wf fo fw : Z -> Z)
      (v0 v8 v16 v24 v240 v328 v512 j544 j552 zti zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total back was pad : word)
      (saved fk fksh : list cell) (m2 m' : amem) (W' wn' wh' : Z) (wbytes' : list byte),
    inf_ctx cx (ILAY SP SPA Zs F0 lo) AI RNG (FB0 F0 :: LBr) -> sinv cx st lf cf ->
    inf_vis cx (ILAY SP SPA Zs F0 lo) st lf cf wf fo payload v0 v8 v16 v24 v240 v328 v512 j544 j552
            (Z_to_bv 64 (c_q cx + t_cin st)) (Z_to_bv 64 (c_n cx - t_cin st)) zti (Z_to_bv 64 (c_ob cx + t_cout st)) (Z_to_bv 64 (c_osz cx - t_cout st))
            zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total (Z_to_bv 64 (t_hold st)) (Z_to_bv 64 (t_bits st)) back was pad m2 ->
    inf_hid cx (ILAY SP SPA Zs F0 lo) AI L RNG stA (FB0 F0 :: LBr) LBr m0 fw saved fk fksh m2 ->
    strm_home LBr Fu Zs -> Z.of_nat (length payload) = c_n cx ->
    fp_le RNG RNG' -> W' <> 0 -> (c_w cx = W' \/ c_w cx = 0) ->
    (exists pw, In (HB pw W' 32768) LBr') -> (forall b, In b LBr -> In b LBr') ->
    (forall b, In b LBr' -> In b LBr \/ exists pw, b = HB pw W' 32768) ->
    0 <= wh' <= 32768 -> 0 <= wn' < 32768 -> (wh' < 32768 -> wn' = wh') ->
    (c_q cx + c_n cx <= W' \/ W' + 32768 <= c_q cx) ->
    mem_inv bsegs m' -> stk bsegs m' lo SPA ->
    client_agree AI (FB0 F0 :: LBr) SPA [(c_p cx + 68, c_p cx + 96); (W', W' + 32768)] m2 m' ->
    AHEAP AI L RNG' stA' (FB0 F0 :: LBr') m' ->
    rw_cells bsegs m' (c_p cx) (istate_cells (Z_to_bv 64 Zs) (Z_to_bv 64 (t_mode st)) (Z_to_bv 64 (t_last st)) (Z_to_bv 64 5) havedict
                                       (Z_to_bv 64 (t_flags st)) dmax check total (Z_to_bv 64 0) (Z_to_bv 64 15) (Z_to_bv 64 32768)
                                       (Z_to_bv 64 wh') (Z_to_bv 64 wn') (Z_to_bv 64 W') (Z_to_bv 64 (t_hold st)) (Z_to_bv 64 (t_bits st))
                                       (Z_to_bv 64 (t_length st)) (Z_to_bv 64 (t_offset st)) (Z_to_bv 64 (t_extra st))
                                       (Z_to_bv 64 (cp_addrA (c_p cx) (t_lc st))) (Z_to_bv 64 (cp_addrA (c_p cx) (t_dc st)))
                                       (Z_to_bv 64 (t_lb st)) (Z_to_bv 64 (t_db st)) (Z_to_bv 64 (t_ncode st)) (Z_to_bv 64 (t_nlen st))
                                       (Z_to_bv 64 (t_ndist st)) (Z_to_bv 64 (t_shave st)) (Z_to_bv 64 (c_p cx + 1384 + 4 * t_nx st))) ->
    rw_cells bsegs m' W' [CB (Z.to_nat 32768) wbytes'] ->
    inf_ctx (with_win cx W') (ILAY SP SPA Zs F0 lo) AI RNG' (FB0 F0 :: LBr')
    /\ sinv (with_win cx W') (set_win st wh' wn') lf cf
    /\ inf_vis (with_win cx W') (ILAY SP SPA Zs F0 lo) (set_win st wh' wn') lf cf wf fo payload v0 v8 v16 v24 v240 v328 v512 j544 j552
            (Z_to_bv 64 (c_q cx + t_cin st)) (Z_to_bv 64 (c_n cx - t_cin st)) zti (Z_to_bv 64 (c_ob cx + t_cout st)) (Z_to_bv 64 (c_osz cx - t_cout st))
            zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total (Z_to_bv 64 (t_hold st)) (Z_to_bv 64 (t_bits st)) back was pad m'
    /\ inf_hid (with_win cx W') (ILAY SP SPA Zs F0 lo) AI L RNG' stA' (FB0 F0 :: LBr') LBr' m0
               (fun i => bv_unsigned (nth (Z.to_nat i) wbytes' (Z_to_bv 8 0))) saved fk fksh m'.
  Proof.
    intros until wbytes'. intros CTX SI VIS HID SHOME PLEN FPLE WN WOLD (pw & HPW) SUBR NEWR WH1 WN1 WHN DWP MI' STK' CAGU AH' SSC' WBLOB.
    destruct CTX as (S16 & SB & (ps & HPS & PAYH) & _ & RZ & RSZ & HF0 & F064 & F0B & RS & RSS & OBE & OSZ & OCI & ROB & ROBS & WDC
                     & D1 & NR & D16 & RD & RSD & LOC & LOS & SPAR & SPA32 & SP16 & SPT & RSTK & RI & RISH & RSFU & TABC1 & TABC2 & LBABLK).
    cbn [l_SP l_SPA l_Zs l_F0 l_lo] in *.
    destruct VIS as (FRM & STRM & SSC & LENS & WORK & CODES & TAIL & OUT & PAYB & STK & MI & MNE & BKOK). cbn [l_SP l_SPA l_Zs l_F0 l_lo] in *.
    destruct HID as (AH & SHZ & SHS & SHO & WIN & UNP & SAVED & SZ1 & FK & SZ2 & FKSH & SZ3 & SUBL & CAG & SHLF & SHDF & SHOR & SHO6
                     & IT1 & IT2 & IT3 & IT4 & IT5 & IT6 & GAP & (obr & OBR) & WFU).
    cbn [l_SP l_SPA l_Zs l_F0 l_lo] in *.
    destruct SHOME as (HFUr & ZSE & FU256 & FUB).
    atop_facts. unfold KEND in SPT. unfold A_OUTBUF in OBE.
    assert (SUB' : forall b, In b (FB0 F0 :: LBr) -> In b (FB0 F0 :: LBr')) by (intros b [E|Hb]; [left; exact E| right; apply SUBR; exact Hb]).
    assert (HPW' : In (HB pw W' 32768) (FB0 F0 :: LBr')) by (right; exact HPW).
    assert (HPS' : In (HB ps (c_p cx) 7176) (FB0 F0 :: LBr')) by (apply SUB'; exact HPS).
    assert (HFU : In (mkABlock (ABFake 2) Fu 256) (FB0 F0 :: LBr)) by (right; exact HFUr).
    assert (HFU' : In (mkABlock (ABFake 2) Fu 256) (FB0 F0 :: LBr')) by (apply SUB'; exact HFU).
    assert (HF0' : In (FB0 F0) (FB0 F0 :: LBr')) by (left; reflexivity).
    pose proof (AI_block AI _ _ _ _ _ pw W' 32768 AH' HPW') as (_ & (WB & _ & WB3 & W16) & RW & RSW0 & BSHW & _).
    pose proof (ablk_lin _ _ WB) as (WB1 & WB2 & _ & WB4). unfold AIMG_HI in WB1.
    pose proof (AI_block AI _ _ _ _ _ ps (c_p cx) 7176 AH' HPS') as (_ & _ & _ & _ & BSHS & _).
    pose proof (ablk_lin _ _ SB) as (SB1 & SB2 & SB3 & SB4). unfold AIMG_HI in SB1.
    pose proof (ablk_lin _ _ FUB) as (FUB1 & FUB2 & FUB3 & FUB4). unfold AIMG_HI in FUB1.
    pose proof (ablk_lin _ _ F0B) as (F0B1 & F0B2 & F0B3 & F0B4). unfold AIMG_HI in F0B1.
    assert (DISW : forall b, In b (FB0 F0 :: LBr') -> b <> HB pw W' 32768 -> ab_addr b + ab_size b <= W' \/ W' + 32768 <= ab_addr b).
    { intros b Hb NE. pose proof (AI_blocks_disjoint AI _ _ _ _ _ b (HB pw W' 32768) AH' Hb HPW' NE) as X. cbn [ab_addr ab_size] in X. lia. }
    pose proof (DISW _ HFU' ltac:(discriminate)) as DWU. pose proof (DISW _ HF0' ltac:(discriminate)) as DWF. cbn [ab_addr ab_size] in DWU, DWF.
    assert (DWS : c_p cx + 7176 <= W' \/ W' + 32768 <= c_p cx).
    { destruct (N.eq_dec ps pw) as [E|NE].
      - subst ps. pose proof (hb_same_id _ pw (c_p cx) 7176 W' 32768 (AI_hb_ids AI _ _ _ _ _ AH') HPS' HPW') as Q. inversion Q.
      - pose proof (DISW _ HPS' ltac:(intros Q; inversion Q; contradiction)) as X. cbn [ab_addr ab_size] in X. exact X. }
    pose proof (ablk_disj_band _ _ WB) as BW. pose proof (ablk_disj_band _ _ SB) as BS. unfold KLS in BW, BS.
    assert (DISS : forall b, In b (FB0 F0 :: LBr) -> b <> HB ps (c_p cx) 7176 -> ab_addr b + ab_size b <= c_p cx \/ c_p cx + 7176 <= ab_addr b).
    { intros b Hb NE. pose proof (AI_blocks_disjoint AI _ _ _ _ _ b (HB ps (c_p cx) 7176) AH Hb HPS NE) as X. cbn [ab_addr ab_size] in X. lia. }
    pose proof (DISS _ HFU ltac:(discriminate)) as DSU. pose proof (DISS _ HF0 ltac:(discriminate)) as DSF. cbn [ab_addr ab_size] in DSU, DSF.
    assert (DSD : c_q cx + c_n cx <= c_p cx \/ c_p cx + 7176 <= c_q cx).
    { destruct PAYH as [(pd & HPD & NP & PNE)|(N0 & DE)]; [| lia].
      pose proof (DISS _ HPD ltac:(intros E; inversion E; contradiction)) as X. cbn [ab_addr ab_size] in X. exact X. }
    destruct OCI as (ivO & OCI1 & OCI2 & OCI3). destruct TABC1 as (ivT1 & T11 & T12 & T13). destruct TABC2 as (ivT2 & T21 & T22 & T23).
    set (PU := fun a : Z => aclient_addr CI (FB0 F0 :: LBr) SPA a /\ ~ in_ranges [(c_p cx + 68, c_p cx + 96); (W', W' + 32768)] a).
    assert (NWR : forall a, (a < c_p cx + 68 \/ c_p cx + 96 <= a) -> (a < W' \/ W' + 32768 <= a) ->
                            ~ in_ranges [(c_p cx + 68, c_p cx + 96); (W', W' + 32768)] a).
    { intros a H1 H2 (iv & [E|[E|[]]] & Hr); subst iv; cbn [fst snd] in Hr; lia. }
    assert (PK : forall a, SPA <= a < SP -> PU a).
    { intros a Ha. split; [left; clear - Ha SPT; lia| apply NWR; [clear - Ha SB3 H LOC LOS; lia| clear - Ha WB3 H LOC LOS; lia]]. }
    assert (PZ : forall a, Fu <= a < Fu + 256 -> PU a).
    { intros a Ha. split; [right; right; left; exists (mkABlock (ABFake 2) Fu 256); split; [exact HFU| cbn [ab_addr ab_size]; exact Ha]|].
      apply NWR; [clear - Ha DSU; lia| clear - Ha DWU; lia]. }
    assert (PS : forall a, c_p cx + 96 <= a < c_p cx + 7176 -> PU a).
    { intros a Ha. split; [right; right; left; exists (HB ps (c_p cx) 7176); split; [exact HPS| cbn [ab_addr ab_size]; clear - Ha; lia]|].
      apply NWR; [clear - Ha; lia| clear - Ha DWS; lia]. }
    assert (PO : forall a, c_ob cx <= a < c_ob cx + 262144 -> PU a).
    { intros a Ha. split; [right; left; exists ivO; split; [exact OCI1| clear - Ha OCI2 OCI3; lia]|].
      apply NWR; [clear - Ha OBE SB1; lia| clear - Ha OBE WB1; lia]. }
    assert (PF : forall a, F0 <= a < F0 + 64 -> PU a).
    { intros a Ha. split; [right; right; left; exists (FB0 F0); split; [exact HF0| cbn [ab_addr ab_size]; exact Ha]|].
      apply NWR; [clear - Ha DSF; lia| clear - Ha DWF; lia]. }
    assert (PSHX : forall a' a, 0 <= a' < 2 ^ 47 -> a = shad a' ->
                   ((ATOP <= a' < 2 ^ 47) \/ in_ranges CI a' \/ in_fake (FB0 F0 :: LBr) a') -> PU a).
    { intros a' a R47 -> HC. split; [right; right; right; exists a'; split; [exact HC| reflexivity]|].
      pose proof (shad_in_band a' R47) as SBD. unfold KLS in SBD. apply NWR; [clear - SBD BS; lia| clear - SBD BW; lia]. }
    assert (PSHF : forall c F n s1 s2, In (mkABlock (ABFake c) F n) (FB0 F0 :: LBr) -> F <= 8 * (s1 - 2147450880) -> 8 * (s2 - 2147450880) <= F + n ->
                   forall a, s1 <= a < s2 -> PU a).
    { intros c F n s1 s2 Hb H1 H2 a Ha.
      pose proof (AI_block_bounds AI _ _ _ _ _ _ AH Hb) as (B1 & B2 & B3). cbn [ab_addr ab_size] in B1, B2, B3. unfold AIMG_HI in B1.
      apply (PSHX (8 * (a - ASHOFF)) a); [unfold ASHOFF; clear - Ha H1 H2 B1 B3 H; lia| symmetry; apply shad_unshad|].
      right. right. exists c, F, n. split; [exact Hb| unfold ASHOFF; clear - Ha H1 H2; lia]. }
    assert (PSHC : forall iv s1 s2, In iv CI -> fst iv <= 8 * (s1 - 2147450880) -> 8 * (s2 - 2147450880) <= snd iv ->
                   forall a, s1 <= a < s2 -> PU a).
    { intros iv s1 s2 Hiv H1 H2 a Ha. pose proof (AI_aci_img AI iv Hiv) as I1. pose proof (AI_aci_lo AI iv Hiv) as I2. unfold AIMG_HI in I1.
      apply (PSHX (8 * (a - ASHOFF)) a); [unfold ASHOFF; clear - Ha H1 H2 I1 I2; lia| symmetry; apply shad_unshad|].
      right. left. exists iv. split; [exact Hiv| unfold ASHOFF; clear - Ha H1 H2; lia]. }
    unfold client_agree in CAGU. fold PU in CAGU.
    clear DWU DWF DWS DSU DSF BW BS DISW DISS.
    change (hidP (c_q cx + c_n cx <= c_p cx \/ c_p cx + 7176 <= c_q cx)) in DSD. change (hidP (c_q cx + c_n cx <= W' \/ W' + 32768 <= c_q cx)) in DWP.
    change (hidP (c_w cx = W' \/ c_w cx = 0)) in WOLD. change (hidP (wh' < 32768 -> wn' = wh')) in WHN.
    assert (Z8 : Zs mod 8 = 0) by (clear - ZSE FU256; Z.div_mod_to_equations; lia).
    assert (F8 : F0 mod 8 = 0) by (clear - F064; Z.div_mod_to_equations; lia).
    assert (S8 : c_p cx mod 8 = 0) by (clear - S16; Z.div_mod_to_equations; lia).
    assert (W8 : W' mod 8 = 0) by (clear - W16; Z.div_mod_to_equations; lia).
    assert (O8 : c_ob cx mod 8 = 0) by (rewrite OBE; reflexivity).
    destruct (shr3_lin8 Zs ltac:(lia) Z8) as (qZ & EQZ & QZ). destruct (shr3_lin8 F0 ltac:(lia) F8) as (qF & EQF & QF).
    destruct (shr3_lin8 (c_ob cx) ltac:(lia) O8) as (qO & EQO & QO).
    assert (FRM' := rw_cells_magree bsegs PU m2 m' SPA _ CAGU FRM).
    assert (STRM' := rw_cells_magree bsegs PU m2 m' Zs _ CAGU STRM).
    assert (TAIL' := rw_cells_magree bsegs PU m2 m' (c_p cx + 7160) _ CAGU TAIL).
    assert (SAVED' := rw_cells_magree bsegs PU m2 m' (SP + -104) _ CAGU SAVED).
    assert (FK' := rw_cells_magree bsegs PU m2 m' F0 _ CAGU FK).
    assert (FKSH' := rw_cells_magree bsegs PU m2 m' (Z.shiftr F0 3 + 2147450880) _ CAGU FKSH).
    assert (OBR' := rw_cells_magree bsegs PU m2 m' (c_ob cx + c_osz cx) _ CAGU OBR).
    unfold inf_locals in FRM'. unfold strm_cells in STRM'. unfold itail_cells in TAIL'. rewrite SZ1 in SAVED'. rewrite SZ2 in FK'. rewrite SZ3 in FKSH'.
    cbn [cells_size csize Nat.add] in FRM', STRM', TAIL', OBR'. rewrite Nat.add_0_r, Z2Nat.id in OBR' by (clear - OSZ; lia).
    specialize (FRM' ltac:(intros a Ha; apply PK; clear - Ha SPAR; lia)).
    specialize (STRM' ltac:(intros a Ha; apply PZ; clear - Ha ZSE; lia)).
    specialize (TAIL' ltac:(intros a Ha; apply PS; clear - Ha; lia)).
    specialize (SAVED' ltac:(intros a Ha; apply PK; clear - Ha SPAR; lia)).
    specialize (FK' ltac:(intros a Ha; apply PF; clear - Ha; lia)).
    specialize (FKSH' ltac:(intros a Ha; rewrite EQF in Ha; apply (PSHF 0 F0 64 (qF + 2147450880) (qF + 2147450880 + 8) HF0); [clear - QF; lia| clear - QF; lia| exact Ha])).
    specialize (OBR' ltac:(intros a Ha; apply PO; clear - Ha OSZ; lia)).
    assert (LENS' : f16arr bsegs m' (c_p cx + 168) 320 lf).
    { destruct LENS as [HB HW]. split; [eapply bytes_at_magree; [exact CAGU| exact HB|]| eapply wr_at_magree; [exact CAGU| exact HW|]];
        rewrite ?u16s_length, ?fws_length; intros a Ha; apply PS; clear - Ha; lia. }
    assert (WORK' : f16arr bsegs m' (c_p cx + 808) 288 wf).
    { destruct WORK as [HB HW]. split; [eapply bytes_at_magree; [exact CAGU| exact HB|]| eapply wr_at_magree; [exact CAGU| exact HW|]];
        rewrite ?u16s_length, ?fws_length; intros a Ha; apply PS; clear - Ha; lia. }
    assert (CODES' : f32arr bsegs m' (c_p cx + 1384) 1444 cf).
    { destruct CODES as [HB HW]. split; [eapply bytes_at_magree; [exact CAGU| exact HB|]| eapply wr_at_magree; [exact CAGU| exact HW|]];
        rewrite ?u32s_length, ?fws_length; intros a Ha; apply PS; clear - Ha; lia. }
    assert (OUT' : f8arr bsegs m' (c_ob cx) (Z.to_nat (c_osz cx)) fo).
    { destruct OUT as [HB HW]. split; [eapply bytes_at_magree; [exact CAGU| exact HB|]| eapply wr_at_magree; [exact CAGU| exact HW|]];
        rewrite ?length_map, ?length_seq; intros a Ha; apply PO; clear - Ha OSZ; lia. }
    assert (PAYB' : bytes_at bsegs m' (c_q cx) (map (Z_to_bv 8) payload)).
    { destruct PAYH as [(pd & HPD & NP & PNE)|(N0 & DE)].
      - eapply bytes_at_magree; [exact CAGU| exact PAYB|]. rewrite length_map, PLEN. intros a Ha.
        split; [right; right; left; exists (HB pd (c_q cx) (c_n cx)); split; [exact HPD| cbn [ab_addr ab_size]; exact Ha]|].
        apply NWR; [unfold hidP in DSD; clear - Ha DSD; lia| unfold hidP in DWP; clear - Ha DWP; lia].
      - destruct payload as [|c pl]; [| cbn [length] in PLEN; lia]. cbn [map]. split; [lia|]. split; [cbn [length]; lia|]. intros i Hi. cbn [length] in Hi. lia. }
    assert (GAP' : stk bsegs m' (SPA + 568) (SP + -104)) by (eapply stk_magree; [exact CAGU| exact GAP|]; intros a Ha; apply PK; clear - Ha SPAR; lia).
    assert (WFU' : wr_at bsegs m' (Z.shiftr Zs 3 + 2147450880 - 4) 32).
    { eapply wr_at_magree; [exact CAGU| exact WFU|]. rewrite EQZ. intros a Ha.
      apply (PSHF 2 Fu 256 (qZ + 2147450880 - 4) (qZ + 2147450880 - 4 + 32) HFU); [clear - QZ ZSE; lia| clear - QZ ZSE; lia| exact Ha]. }
    assert (SHZ' : shadow_bytes m' (Z.shiftr Zs 3 + 2147450880) (Z.shiftr Zs 3 + 2147450880 + 14) (fun _ => 0)).
    { eapply shadow_bytes_magree; [exact CAGU| exact SHZ|]. rewrite EQZ. intros a Ha.
      apply (PSHF 2 Fu 256 (qZ + 2147450880) (qZ + 2147450880 + 14) HFU); [clear - QZ ZSE; lia| clear - QZ ZSE; lia| exact Ha]. }
    assert (SHO' : shadow_bytes m' (Z.shiftr (c_ob cx) 3 + 2147450880) (Z.shiftr (c_ob cx) 3 + 2147450880 + 32768) (fun _ => 0)).
    { eapply shadow_bytes_magree; [exact CAGU| exact SHO|]. rewrite EQO. intros a Ha.
      apply (PSHC ivO (qO + 2147450880) (qO + 2147450880 + 32768) OCI1); [clear - QO OCI2; lia| clear - QO OCI3; lia| exact Ha]. }
    assert (TABX : forall q1 q2 f, ((2147468552 <= q1 /\ q2 <= 2147469916) \/ (2147469532 <= q1 /\ q2 <= 2147469576)) ->
                   shadow_bytes m2 q1 q2 f -> shadow_bytes m' q1 q2 f).
    { intros q1 q2 f HR SB0. eapply shadow_bytes_magree; [exact CAGU| exact SB0|]. intros a Ha.
      destruct HR as [HR|HR]; [apply (PSHC ivT1 q1 q2 T11); [clear - HR T12; lia| clear - HR T13; lia| exact Ha]
                              | apply (PSHC ivT2 q1 q2 T21); [clear - HR T22; lia| clear - HR T23; lia| exact Ha]]. }
    assert (SHS' : shadow_bytes m' (Z.shiftr (c_p cx) 3 + 2147450880) (Z.shiftr (c_p cx) 3 + 2147450880 + 897) (fun _ => 0)).
    { change 897 with (7176 / 8). apply ablock_sh0; [exact BSHS| reflexivity| lia| lia| lia]. }
    assert (SHW' : shadow_bytes m' (Z.shiftr W' 3 + 2147450880) (Z.shiftr W' 3 + 2147450880 + 4096) (fun _ => 0)).
    { change 4096 with (32768 / 8). apply ablock_sh0; [exact BSHW| reflexivity| lia| lia| lia]. }
    assert (UNP' : unpoisoned m' (c_q cx) (c_q cx + c_n cx)).
    { destruct PAYH as [(pd & HPD & NP & PNE)|(N0 & DE)].
      - pose proof (AI_block AI _ _ _ _ _ pd (c_q cx) (c_n cx) AH' (SUB' _ HPD)) as (_ & _ & _ & _ & BSHD & _).
        pose proof (AI_block_bounds AI _ _ _ _ _ _ AH HPD) as (B1 & B2 & B3). cbn [ab_addr ab_size] in B1, B2, B3.
        apply ablock_unpoisoned; [exact BSHD| clear - D16; Z.div_mod_to_equations; lia| clear - D1; lia| clear - NR; lia| clear - B3 H; lia].
      - destruct UNP as (U1 & U2 & _). split; [exact U1|]. split; [exact U2|]. intros G HG. exfalso. clear - HG N0. lia. }
    assert (WSZ' : wsz (with_win cx W') = 32768).
    { unfold wsz, with_win. cbn [c_w]. destruct (Z.eqb_spec W' 0); [contradiction| reflexivity]. }
    split.
    {
      unfold inf_ctx, with_win. cbn [c_u c_p c_q c_n c_ob c_osz c_w c_cin0 c_cout0 c_W0 c_K c_zc l_SP l_SPA l_Zs l_F0 l_lo].
      split; [exact S16|]. split; [exact SB|].
      split. { exists ps. split; [exact HPS'|]. destruct PAYH as [(pd & HPD & NP & PNE)|ND]; [left; exists pd; split; [apply SUB'; exact HPD| split; assumption]| right; exact ND]. }
      split; [exists Fu; split; [exact HFU'| split; [exact ZSE| split; [exact FU256| exact FUB]]]|].
      split; [eapply rng_fp_le; [exact FPLE| exact RZ]|]. split; [eapply rng_fp_le; [exact FPLE| exact RSZ]|].
      split; [exact HF0'|]. split; [exact F064|]. split; [exact F0B|].
      split; [eapply rng_fp_le; [exact FPLE| exact RS]|]. split; [eapply rng_fp_le; [exact FPLE| exact RSS]|].
      split; [exact OBE|]. split; [exact OSZ|]. split; [exists ivO; split; [exact OCI1| split; [exact OCI2| exact OCI3]]|].
      split; [eapply rng_fp_le; [exact FPLE| exact ROB]|]. split; [eapply rng_fp_le; [exact FPLE| exact ROBS]|].
      split. { right. split; [exact W16|]. split; [exact WB|]. split; [exists pw; exact HPW'|]. split; [exact RW|].
               eapply rng_sub'; [exact RSW0|]. rewrite shadE. change (shlen (32768 + 7)) with 4096. lia. }
      split; [exact D1|]. split; [exact NR|]. split; [exact D16|].
      split; [eapply rng_fp_le; [exact FPLE| exact RD]|]. split; [eapply rng_fp_le; [exact FPLE| exact RSD]|].
      split; [exact LOC|]. split; [exact LOS|]. split; [exact SPAR|]. split; [exact SPA32|]. split; [exact SP16|]. split; [unfold KEND; exact SPT|].
      split; [eapply rng_fp_le; [exact FPLE| exact RSTK]|]. split; [eapply rng_fp_le; [exact FPLE| exact RI]|]. split; [eapply rng_fp_le; [exact FPLE| exact RISH]|].
      split; [eapply rng_fp_le; [exact FPLE| exact RSFU]|].
      split; [exists ivT1; split; [exact T11| split; [exact T12| exact T13]]|]. split; [exists ivT2; split; [exact T21| split; [exact T22| exact T23]]|].
      intros b [<-|Hb]; [cbn [ab_addr ab_size]; exact F0B|].
      destruct (NEWR b Hb) as [X|(pw' & ->)]; [apply LBABLK; right; exact X| cbn [ab_addr ab_size]; exact WB]. }
    split; [unfold hidP in WHN; apply sinv_with_win; assumption|].
    split.
    {
      unfold inf_vis, with_win, set_win. cbn [c_u c_p c_q c_n c_ob c_osz c_w c_cin0 c_cout0 c_W0 c_K c_zc l_SP l_SPA l_Zs l_F0 l_lo
        t_mode t_last t_flags t_cin t_cout t_hold t_bits t_out t_ret t_length t_offset t_extra t_lc t_dc t_lb t_db t_ncode t_nlen t_ndist t_shave t_nx t_whave t_wnext].
      fold (with_win cx W'). rewrite WSZ'.
      split; [exact FRM'|]. split; [exact STRM'|]. split; [exact SSC'|]. split; [exact LENS'|]. split; [exact WORK'|]. split; [exact CODES'|].
      split; [exact TAIL'|]. split; [exact OUT'|]. split; [exact PAYB'|]. split; [exact STK'|]. split; [exact MI'|]. split; [exact MNE| exact BKOK]. }
    unfold inf_hid, with_win. cbn [c_u c_p c_q c_n c_ob c_osz c_w c_cin0 c_cout0 c_W0 c_K c_zc l_SP l_SPA l_Zs l_F0 l_lo].
    split; [exact AH'|]. split; [exact SHZ'|]. split; [exact SHS'|]. split; [exact SHO'|].
    split; [intros _; split; [exact SHW'| apply blob_f8arr; exact WBLOB]|].
    split; [exact UNP'|]. split; [exact SAVED'|]. split; [exact SZ1|]. split; [exact FK'|]. split; [exact SZ2|]. split; [exact FKSH'|]. split; [exact SZ3|].
    split; [intros b Hb; right; exact Hb|].
    split.
    {
      unfold client_agree in CAG |- *. unfold inf_WR in CAG |- *.
      cbn [c_u c_p c_q c_n c_ob c_osz c_w c_cin0 c_cout0 c_W0 c_K c_zc l_SP l_SPA l_Zs l_F0 l_lo] in CAG |- *.
      assert (NOTW : forall a, ~ in_ranges [(Zs, Zs + 112); (c_p cx, c_p cx + 7176); (c_ob cx, c_ob cx + c_osz cx); (W', W' + 32768); (0, 32768)] a ->
                     forall b, In b LBr' -> ab_addr b <= a < ab_addr b + ab_size b -> In b LBr).
      { intros a HN b Hb Hr. destruct (NEWR b Hb) as [X|(pw' & ->)]; [exact X|]. exfalso. apply HN.
        exists (W', W' + 32768). split; [right; right; right; left; reflexivity| exact Hr]. }
      assert (CLI : forall a, aclient_addr CI LBr' SP a ->
                     ~ in_ranges [(Zs, Zs + 112); (c_p cx, c_p cx + 7176); (c_ob cx, c_ob cx + c_osz cx); (W', W' + 32768); (0, 32768)] a ->
                     aclient_addr CI LBr SP a).
      { intros a HC HN. destruct HC as [X|[X|[(b & Hb & Hr)|(a' & Ha' & ->)]]].
        - left; exact X.
        - right; left; exact X.
        - right; right; left. exists b. split; [exact (NOTW a HN b Hb Hr)| exact Hr].
        - right; right; right. exists a'. split; [| reflexivity].
          destruct Ha' as [X|[X|(c & A & k & Hb & Hr)]]; [left; exact X| right; left; exact X| right; right].
          exists c, A, k. split; [| exact Hr]. destruct (NEWR _ Hb) as [X|(pw' & E)]; [exact X| discriminate E]. }
      eapply magree_trans.
      - eapply magree_mono; [exact CAG|]. intros a (HC & HN). split; [exact (CLI a HC HN)|].
        intros (iv & Hiv & Hr). apply HN. unfold hidP in WOLD.
        destruct Hiv as [<-|[<-|[<-|[<-|[<-|[]]]]]].
        + exists (Zs, Zs + 112). split; [left; reflexivity| exact Hr].
        + exists (c_p cx, c_p cx + 7176). split; [right; left; reflexivity| exact Hr].
        + exists (c_ob cx, c_ob cx + c_osz cx). split; [right; right; left; reflexivity| exact Hr].
        + destruct WOLD as [E|E]; rewrite E in Hr.
          * exists (W', W' + 32768). split; [right; right; right; left; reflexivity| exact Hr].
          * exists (0, 32768). split; [right; right; right; right; left; reflexivity| exact Hr].
        + exists (0, 32768). split; [right; right; right; right; left; reflexivity| exact Hr].
      - eapply magree_mono; [exact CAGU|]. intros a (HC & HN). unfold PU. split.
        + pose proof (CLI a HC HN) as HC'. destruct HC' as [X|[X|[(b & Hb & Hr)|(a' & Ha' & ->)]]].
          * left. clear - X SPAR. lia.
          * right; left; exact X.
          * right; right; left. exists b. split; [right; exact Hb| exact Hr].
          * right; right; right. exists a'. split; [| reflexivity].
            destruct Ha' as [X|[X|(c & A & k & Hb & Hr)]]; [left; exact X| right; left; exact X| right; right]. exists c, A, k. split; [right; exact Hb| exact Hr].
        + intros (iv & [<-|[<-|[]]] & Hr); apply HN; cbn [fst snd] in Hr.
          * exists (c_p cx, c_p cx + 7176). split; [right; left; reflexivity| cbn [fst snd]; clear - Hr; lia].
          * exists (W', W' + 32768). split; [right; right; right; left; reflexivity| exact Hr]. }
    split; [apply TABX; [left; lia| exact SHLF]|]. split; [apply TABX; [left; lia| exact SHDF]|].
    split; [apply TABX; [left; lia| exact SHOR]|]. split; [apply TABX; [left; lia| exact SHO6]|].
    split; [apply TABX; [right; lia| exact IT1]|]. split; [apply TABX; [right; lia| exact IT2]|].
    split; [apply TABX; [right; lia| exact IT3]|]. split; [apply TABX; [right; lia| exact IT4]|].
    split; [apply TABX; [right; lia| exact IT5]|]. split; [apply TABX; [right; lia| exact IT6]|].
    split; [exact GAP'|]. split; [exists obr; exact OBR'| exact WFU'].
  Qed.
End T.
End CANSEC1.
End InfB_uw.
