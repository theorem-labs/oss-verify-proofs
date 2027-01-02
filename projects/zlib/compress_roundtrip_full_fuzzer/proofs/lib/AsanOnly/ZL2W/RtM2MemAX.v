(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* unit-d            a14 (IJ set's reverse closure; g-residue's text, for its word): ISR_INITA in RtRunInitKA 1.4's form, word for word (RtIinitJ14_cells.iar_repR14 at IAR_ZALLOC / IAR_ZFREE / 0, no kept bytes; 7176), ISR_ENDA in RtRunEndKA 1.4's (window pointer at state + 88); source md5                                  *)
(** * ZL2W.RtM2MemAX — MMK: U6's m2_memJK at the AX instance over RT := RTBA (g-residue,           ;           s2,
      text 4 of        's M3-at-AX plan).  NEW.
    [m2_memAX]: RtM3DefsJK.m2_mem_stmtJK at RtLawsRtbaX's instance (env := envAX at (slot5_B, rt_cstatic, flag5_B,
    allowBA), frameAX / clientAX / ffrAX / ffrelAX / ffcellsAX / ffheldAX, glk := RtEnvAXLawsJK2.glk2), e := RtMSpecA.reffA,
    z := RtMSpecA.rzc_specA cu u2win, the stacks at W5D.RtStkA (hstk := hstkA, fsstk := fsstkA; deflate_step's
    zstk := zstkA, icstk := icstkA;        's        export spec), mscost :=        's
    mscost_tab at ri_b := RtCostSitesAX.ri_bAX, hneed := hneed_tab, cin := RtDeflInpAX.cinpAX.
    It is        's F4 U6 RtM2MemJK.m2_memJK (         ) with its Section discharged:
    - the laws: ZL2W/RtLawsRtbaX at rt_cstatic; MON / LFC / LFREL / ARTM_ms: ZL2W/RtLawsRtba (they read no env);
      LSFREE / L_cown / LSO / LSOWN (ff) at rt_cstatic:        's shared ZL2W/RtLawsRtbaX2 (LSFREE_X2 / L_cown_X2 /
      LSO_X2 / LSOWN_ff_X2); RCX / RCE / ROE: RtLawsRtba.RCX_A /
      RCE_A / ROE_A at the bridges' run core (rcore_cA at RtM0DRepA.dsrA and the inflate rep isr);
    - the K bridges: RUNINITK := RtRunInitKA.rta_run_init_KA (cost cost_riAX, need need_riAX, chkm chkmAX);
      SDONEK := RtStreamDoneKA.rta_stream_done_KA (cost 0); RUNENDK := RtRunEndKA.rta_run_end_KA (cost cost_reAX);
      FSFREEK := RtFsfreeKAX.rta_fsfree_AXJKe (cost 0); SHCLRK := RtShclrKAX.rta_shclr_AXJKe (cost 0);
      DEFSTEPK := RtM2DStepJK.rta_deflate_step_cJK (F4 d2b) at rt_cstatic:              /               's
      RtDStepAXJK proof, which states it at client_static only, re-stated here at rt_cstatic with the X laws;
    - the costs: MSITE := RtCostSitesAX.MSITE_of (       ) at those costs (HRI_AX, HRE_AX, 0 for the rest);
      rpb = rps = 0, nmd = rpmax = CT_CALL; rpot = dpot + ipot (RtDStepAXJK's RPOT); the need: need_ds := the room
      left by the run's owned blocks, so MNEED holds by arithmetic and DStep's NPOT is [NPOT54] below.
    NAMED hypotheses (the hand-back lists each with its source):
    - MR_mat, MR_clV, MALLC / MALLCH, FREEC / FREECH: closed at A5InstA's instance (RtRunInitKA / RtRunEndKA's);
    - KCS (the client statics, CstaticNeA in KFIX);
    - isr / isown with ISR_INITA / ISOWN_A / ISR_K / ISOWN_LEN (RtRunInitKA's, word for word) and ISR_ENDA
      (RtRunEndKA's, word for word);
    - CHKM_MOVE (RtRunInitKA's) and CHKM_R (U6's) at chkmAX;
    - DEFSTEPK's callees and rows, as RtDStepAXJK names them, at RtStkA's stacks (HDS := RtStkA.HDS_A): DEFLATEK
      (RtDeflAXJK's rta_deflate_AXJK at this instance), ICK (the IcW instance at AX), cost_deflate / cneed_deflate /
      dpot / need_icw / ipot / nmw / nmx with HNW / HND / IP0 / DP0; and three cost-table rows: HNMX (nmx <= CT_CALL),
      HPOT (dpot + ipot <= CT_CALL), NPOT54 (IcW's owned blocks plus its need fit hneed_tab). *)

From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.MState
  ubsan_halts.Lib.Mem ubsan_halts.Lib.Frame ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Exec Asan.Lib.ImageA Asan.Lib.RzCPS ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes ubsan_halts.Lib.Tac ubsan_halts.Lib.Bytes ubsan_halts.Lib.FP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzP.GzCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AB.RT_B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AB.RTB_rec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AB.RTB_flag.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMSpec Asan.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.ZL2W.RtImageA Asan.ZL2W.RtKitA
  AsanOnly.ZL2W.RtM2ShA AsanOnly.ZL2W.RtM2FsA AsanOnly.ZL2W.RtEnvA0 AsanOnly.ZL2W.RtEnvA5 AsanOnly.ZL2W.RtEnvAX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtEnvAXLaws
  AsanOnly.ZL2W.RtEnvAXLawsJK2 AsanOnly.ZL2W.RtM2FileA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.RtbArA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.RtbaSlotsA AsanOnly.W5D.RtbaLawsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.RtcGlueA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.R_cache_defs
  AsanOnly.W5A.A.RT_freelift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_fs_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5AB.RTB_frame AsanOnly.W5AB.RTB_write.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtEnvLawsJ2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2W.RtM2Defs Core.ZL2W.RtM2MemDefs
  Core.ZL2W.RtM2Run Core.ZL2W.RtM2ZDefs AsanOnly.ZL2W.RtM2MemDefsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtM2CoreA AsanOnly.ZL2W.RtM2KitA2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.ImplJAProofs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtM2DefsJK
  AsanOnly.ZL2W.RtM2ZDefsJK AsanOnly.ZL2W.RtM2IcWDefsJK AsanOnly.ZL2W.RtM2MemDefsJK AsanOnly.ZL2W.RtM2FsEJK
  AsanOnly.ZL2W.RtM2FsFF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtM2DStepJK
  AsanOnly.ZL2W.RtM2MemJK AsanOnly.ZL2W.RtM3DefsJK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtLawsRtba
  AsanOnly.ZL2W.RtLawsRtbaX AsanOnly.ZL2W.RtLawsRtbaX2 AsanOnly.ZL2W.RtM0DRepA AsanOnly.ZL2W.RtDsrKeepA
  AsanOnly.ZL2W.RtDeflInpAX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtRunInitKA
  AsanOnly.ZL2W.RtRunEndKA AsanOnly.ZL2W.RtStreamDoneKA AsanOnly.ZL2W.RtFsfreeKAX AsanOnly.ZL2W.RtShclrKAX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtMemsetAXJK
  AsanOnly.ZL2W.RtIinitJ AsanOnly.ZL2W.RtCostTabAX AsanOnly.ZL2W.RtCostSitesAX AsanOnly.ZL2W.RtIinitJ14_cells.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.MallocCoreJ
  AsanOnly.W5D.MallocCoreJch.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.FreeCoreJch.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.RtStkA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.I3Init.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Monad.
(* ISR_INITA's modules (RtRunInitKA r3's) *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.GzIA.IA_InitR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.W5A.A.ZG_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5AC.AI.Z_iimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_drep Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.ZIface ubsan_halts.Z.ZApiInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZG.ZTaintI.
(* ISR_ENDA's modules (RtRunEndKA r2's) *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.GzIA.IA_EndR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.GzI.IRealS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtJMcpsP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Z_infl_defs_tac.
#[local] Existing Instance harness_allocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Z_infl_defs_tac.slia_W5N_P_Z_infl_defs. (* slia
  pin (        applier): winner W5N/P/Z_infl_defs.v *)
Import ListNotations.
Local Open Scope Z_scope.

Module RMS. Notation gaddr := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr (only
  parsing). Notation gptr := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr (only
  parsing). End RMS.
Module RMSA. Notation AsanRes := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.AsanRes
  (only parsing). Notation a_free_k :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.a_free_k (only parsing). Notation
  a_malloc_k := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.a_malloc_k (only parsing).
  Notation bA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.bA (only parsing). Notation
  reffA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.reffA (only parsing). Notation
  rzc_specA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.rzc_specA (only parsing). End
  RMSA.
Module RMP. Notation zIS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMProg.zIS (only
  parsing). End RMP.
Module PRG. Notation PState := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Prog.PState
  (only parsing). Notation ps_so := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Prog.ps_so
  (only parsing). End PRG.
Module L. Notation AXL_client_frame :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtEnvAXLaws.AXL_client_frame (only parsing).
  Notation AXL_client_keep :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtEnvAXLaws.AXL_client_keep (only parsing).
  Notation AXL_cmono := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtEnvAXLaws.AXL_cmono
  (only parsing). Notation AXL_cstate :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtEnvAXLaws.AXL_cstate (only parsing). Notation
  AXL_csub := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtEnvAXLaws.AXL_csub (only
  parsing). Notation AXL_cwl :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtEnvAXLaws.AXL_cwl (only parsing). Notation
  AXL_fdrop2 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtEnvAXLaws.AXL_fdrop2 (only
  parsing). Notation AXL_ff_client :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtEnvAXLaws.AXL_ff_client (only parsing).
  Notation AXL_ff_frame :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtEnvAXLaws.AXL_ff_frame (only parsing).
  Notation AXL_sha_frame :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtEnvAXLaws.AXL_sha_frame (only parsing). End
  L.
Module J. Notation glk2 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtEnvAXLawsJK2.glk2
  (only parsing). End J.
Module RSA. Notation ART_flag_place_RTBA :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtbaSlotsA.ART_flag_place_RTBA (only parsing).
  Notation allowBA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtbaSlotsA.allowBA (only
  parsing). End RSA.
Module RLA. Notation ART_live_ff_apart_RTBA :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtbaLawsA.ART_live_ff_apart_RTBA (only parsing).
  Notation ART_live_place_RTBA :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtbaLawsA.ART_live_place_RTBA (only parsing).
  End RLA.
Module LR. Notation ARTM_ms_RTBA :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtba.ARTM_ms_RTBA (only parsing).
  Notation ART_live_disj_RTBA :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtba.ART_live_disj_RTBA (only parsing).
  Notation ART_user_write_RTBA :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtba.ART_user_write_RTBA (only parsing).
  Notation LFREL_RTBA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtba.LFREL_RTBA
  (only parsing). Notation MON_RTBA :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtba.MON_RTBA (only parsing). Notation
  RCX_A := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtba.RCX_A (only parsing). End
  LR.
Module LX. Notation CLAWS_X :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX.CLAWS_X (only parsing). Notation
  GLK_MONO_X := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX.GLK_MONO_X (only
  parsing). Notation JLAWS_X :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX.JLAWS_X (only parsing). Notation
  LAWS_X := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX.LAWS_X (only parsing).
  Notation LF8_X := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX.LF8_X (only
  parsing). Notation LF9_X := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX.LF9_X
  (only parsing). Notation LFP_X :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX.LFP_X (only parsing). Notation
  LSA_X := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX.LSA_X (only parsing).
  Notation LSE_X := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX.LSE_X (only
  parsing). Notation LSP_X := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX.LSP_X
  (only parsing). End LX.
Module X2. Notation LSFREE_X2 :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX2.LSFREE_X2 (only parsing). Notation
  LSOWN_ff_X2 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX2.LSOWN_ff_X2 (only
  parsing). Notation LSO_X2 :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX2.LSO_X2 (only parsing). Notation
  L_cown_X2 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX2.L_cown_X2 (only
  parsing). End X2.
Module RDA. Notation dsownA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM0DRepA.dsownA
  (only parsing). Notation dsrA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM0DRepA.dsrA
  (only parsing). End RDA.
Module DSK. Notation dsrA_keep :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtDsrKeepA.dsrA_keep (only parsing). End DSK.
Module DSJ. Notation rta_deflate_step_cJK :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM2DStepJK.rta_deflate_step_cJK (only
  parsing). End DSJ.
Module MJK. Notation m2_memJK :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM2MemJK.m2_memJK (only parsing). End MJK.
Module M3D. Notation m2_mem_stmtJK :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM3DefsJK.m2_mem_stmtJK (only parsing). End
  M3D.
Module MDJ. Notation rta_deflate_step_specJK :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM2MemDefsJK.rta_deflate_step_specJK (only
  parsing). Notation rta_run_end_specJK :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM2MemDefsJK.rta_run_end_specJK (only
  parsing). Notation rta_run_init_specJK :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM2MemDefsJK.rta_run_init_specJK (only
  parsing). Notation rta_stream_done_specJK :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM2MemDefsJK.rta_stream_done_specJK (only
  parsing). End MDJ.
Module ZDJ. Notation rta_deflate_specJK :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM2ZDefsJK.rta_deflate_specJK (only parsing).
  End ZDJ.
Module IWJ. Notation ic_whole_spec_genJK :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM2IcWDefsJK.ic_whole_spec_genJK (only
  parsing). End IWJ.
Module FEJ. Notation rta_fsfree_specJKe :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM2FsEJK.rta_fsfree_specJKe (only parsing).
  Notation rta_shclr_specJKe :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM2FsEJK.rta_shclr_specJKe (only parsing). End
  FEJ.
Module FFF. Notation law_sha_own_ff :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM2FsFF.law_sha_own_ff (only parsing). End
  FFF.
Module RIK. Notation cost_riAX :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtRunInitKA.cost_riAX (only parsing). Notation
  need_riAX := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtRunInitKA.need_riAX (only
  parsing). Notation rta_run_init_KA :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtRunInitKA.rta_run_init_KA (only parsing). End
  RIK.
Module REK. Notation cost_reAX :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtRunEndKA.cost_reAX (only parsing). Notation
  rta_run_end_KA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtRunEndKA.rta_run_end_KA
  (only parsing). End REK.
Module SDK. Notation rta_stream_done_KA :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtStreamDoneKA.rta_stream_done_KA (only
  parsing). End SDK.
Module FFK. Notation rta_fsfree_AXJKe :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtFsfreeKAX.rta_fsfree_AXJKe (only parsing).
  End FFK.
Module SCK. Notation rta_shclr_AXJKe :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtShclrKAX.rta_shclr_AXJKe (only parsing). End
  SCK.
Module MSX. Notation chkmAX :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtMemsetAXJK.chkmAX (only parsing). End MSX.
Module IJ. Notation iar_repR14 :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIinitJ14_cells.iar_repR14 (only parsing).
  Notation IAR_ZALLOC := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.GzIA.IA_InitR.IAR_ZALLOC
  (only parsing). Notation IAR_ZFREE :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.GzIA.IA_InitR.IAR_ZFREE (only parsing). End IJ.
Module CT. Notation CT_CALL :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtCostTabAX.CT_CALL (only parsing). Notation
  hneed_tab := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtCostTabAX.hneed_tab (only
  parsing). Notation mscost_tab :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtCostTabAX.mscost_tab (only parsing). End CT.
Module CS. Notation HRE_AX :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtCostSitesAX.HRE_AX (only parsing). Notation
  HRI_AX := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtCostSitesAX.HRI_AX (only parsing).
  Notation MSITE_of := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtCostSitesAX.MSITE_of
  (only parsing). Notation ri_bAX :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtCostSitesAX.ri_bAX (only parsing). End CS.
Module RIA. Notation cinpAX := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtDeflInpAX.cinpAX
  (only parsing). Notation cinpAX_sub :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtDeflInpAX.cinpAX_sub (only parsing). End RIA.
Module MCJ. Notation free_coreJ :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.MallocCoreJ.free_coreJ (only parsing). Notation
  malloc_coreJ := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.MallocCoreJ.malloc_coreJ (only
  parsing). End MCJ.
Module MCH. Notation malloc_coreJch :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.MallocCoreJch.malloc_coreJch (only parsing). End
  MCH.
Module FCH. Notation free_coreJch :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.FreeCoreJch.free_coreJch (only parsing). End
  FCH.
Module STK. Notation HDS_A := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtStkA.HDS_A (only
  parsing). Notation fsstkA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtStkA.fsstkA (only
  parsing). Notation hstkA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtStkA.hstkA (only
  parsing). Notation icstkA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtStkA.icstkA (only
  parsing). Notation zstkA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtStkA.zstkA (only
  parsing). End STK.
Module RVG. Notation vmgrow_stable :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_vmgrow.vmgrow_stable (only parsing). End
  RVG.
Module AAc. Notation same_but_materialized :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.AS.AsanAcct.same_but_materialized (only parsing). End
  AAc.
Module IJP. Notation JM_evt := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.ImplJAProofs.JM_evt
  (only parsing). End IJP.
Module I3I. Notation iW := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.I3Init.iW (only parsing).
  End I3I.
Module SM. Notation fit := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.fit (only
  parsing). End SM.
Module IIR. Notation iar_wb_ok :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.GzIA.IA_InitR.iar_wb_ok (only parsing). Notation
  iar_wrap := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.GzIA.IA_InitR.iar_wrap (only
  parsing). End IIR.
Module ZGI. Notation ichunk_ok := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.W5A.A.ZG_irep.ichunk_ok
  (only parsing). Notation istrm_ok :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.W5A.A.ZG_irep.istrm_ok (only parsing). End ZGI.
Module ZIA. Notation haII := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Z_iimgA.haII
  (only parsing). End ZIA.
Module ZDR. Notation apart := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart (only
  parsing). End ZDR.
Module ZGD. Notation sh_apart := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.A.ZG_drep.sh_apart (only
  parsing). End ZGD.
Module ZIF. Notation zs_adler := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.ZIface.zs_adler
  (only parsing). End ZIF.
Module ZAI. Notation iz_z := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.ZApiInst.iz_z (only
  parsing). End ZAI.
Module ZTI. Notation zi_init_wb :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.ZG.ZTaintI.zi_init_wb (only parsing). End ZTI.
Module IER. Notation iar_strmF :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.GzIA.IA_EndR.iar_strmF (only parsing). End IER.
Module ZI. Notation zs_pub := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.Zlib_iface.zs_pub
  (only parsing). End ZI.
Module GR. Notation ii_s := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.GzI.IRealS.ii_s (only
  parsing). Notation ii_w := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.GzI.IRealS.ii_w (only
  parsing). End GR.
Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageA.rta_psegs.

Section MemAX.
Context {CE__ : Ceiling} {AR__ : RMSA.AsanRes} {LAY : layoutA}.
Local Notation RTBA := (@RtbArA.RTBA CE__ AR__ LAY).
Local Notation St := PRG.PState.
Variable rt_cstatic : Z -> Prop.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> AAc.same_but_materialized mo mo' -> MR mm mo'.
(** the malloc / free cores (RtRunInitKA / RtRunEndKA's; closed at A5InstA's instance) *)
Hypothesis MR_P : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtJMcpsP.mr_pcl
  RVG.vmgrow_stable MR RTBA.
Hypothesis MALLC : MCJ.malloc_coreJ step nexit silent MR RTBA PRG.ps_so RMSA.a_malloc_k.
Hypothesis MALLCH : MCH.malloc_coreJch step nexit silent MR RTBA PRG.ps_so RMSA.a_malloc_k.
Hypothesis FREEC : MCJ.free_coreJ step nexit silent MR RTBA PRG.ps_so RMSA.a_free_k.
Hypothesis FREECH : FCH.free_coreJch step nexit silent MR RTBA PRG.ps_so RMSA.a_free_k.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Local Notation zA := (RMSA.rzc_specA cu u2win).
(** the client statics the runtime keeps (CstaticNeA.client_static_ne in KFIX) *)
Hypothesis KCS : forall a, rt_cstatic a -> client_static a.
(** the inflate stream rep, abstract: RtRunInitKA's ISR_INITA / ISOWN_A / ISR_K / ISOWN_LEN and RtRunEndKA's
    ISR_ENDA, word for word *)
Variable isr : RMP.zIS zA -> mem -> Z -> Prop.
Variable isown : RMP.zIS zA -> list (RMS.gptr * Z).
Hypothesis ISR_INITA : forall (m : mem) (S A wb : Z) (junk : list byte),
  IIR.iar_wb_ok wb ->
  IJ.iar_repR14 m S A wb IJ.IAR_ZALLOC IJ.IAR_ZFREE 0 ->
  (* [A14] no kept bytes at 1.4 *)
  Z.of_nat (length junk) = 7176 ->
  (IIR.iar_wrap wb = 0 -> rw_cells psegs m (S + 96) [C8 (Z_to_bv 64 (ZIF.zs_adler (ZAI.iz_z (ZTI.zi_init_wb wb))))]) ->
  ZGI.ichunk_ok ZIA.haII A 7176 -> ZGI.istrm_ok ZIA.haII S -> ZDR.apart S 112 A 7176 -> ZGD.sh_apart S A 7176 ->
  ZGD.sh_apart S S 112 ->
  isr (I3I.iW (SM.fit 7176 (map bv_unsigned junk)) (RMSA.bA A, A) wb) m S.
Hypothesis ISOWN_A : forall (j : list Z) (A wb : Z), isown (I3I.iW j (RMSA.bA A, A) wb) = [((RMSA.bA A, A), 7176)].
Hypothesis ISR_K : forall (is : RMP.zIS zA) (m m' : mem) S, isr is m S ->
  keeps psegs ((S + 48, S + 112) :: fp_of RMS.gaddr (isown is)) m m' -> isr is m' S.
Hypothesis ISOWN_LEN : forall is : RMP.zIS zA, (length (isown is) <= 2)%nat.
Hypothesis ISR_ENDA : forall (is : RMP.zIS zA) (m : mem) (S ni ai ti no ao to : Z) (p1 p2 : list byte), isr is m S ->
  rw_cells psegs m S (ZI.zs_pub ni ai ti no ao to p1 p2) ->
  exists (msgp adl md : Z) (jdt jrs : list byte) (ps : RMS.gptr),
    GR.ii_s is = ps
    /\ rw_cells psegs m S (IER.iar_strmF ni ai ti no ao to p1 p2 msgp (RMS.gaddr ps) jdt adl jrs)
    /\ rw_cells psegs m (RMS.gaddr ps) [C8 (Z_to_bv 64 S); C4 (Z_to_bv 64 md)] /\ 16180 <= md <= 16211
    /\ RMS.gaddr ps mod 8 = 0
    /\ ((exists (pw : RMS.gptr) (nw : Z), GR.ii_w is = Some pw
           /\ rw_cells psegs m (RMS.gaddr ps + 88) [C8 (Z_to_bv 64 (RMS.gaddr pw))] /\ 0 <= nw
           /\ Permutation (map (oblk RMS.gaddr) (isown is)) [(RMS.gaddr pw, nw); (RMS.gaddr ps, 7176)])
        \/ (GR.ii_w is = None /\ rw_cells psegs m (RMS.gaddr ps + 88) [C8 (Z_to_bv 64 0)]
           /\ Permutation (map (oblk RMS.gaddr) (isown is)) [(RMS.gaddr ps, 7176)])).

Local Notation envR := (envAX (St := St) RMS.gaddr (rts RTBA) (ART RTBA) (rt_live RTBA) (rt_frames RTBA) (rt_sp0 RTBA)
                         (rt_ceil RTBA) slot5_B rt_cstatic flag5_B RSA.allowBA).
Local Notation frameR := (frameAX (St := St)).
Local Notation clientR := (clientAX (St := St)).
Local Notation ffrR := (ffrAX (St := St)).
Local Notation ffrelR := (@ffrelAX St (rts RTBA) (ART RTBA) (rt_frames RTBA)).
Local Notation ffheldR := (ffheldAX (St := St) (rts RTBA) (ART RTBA) (rt_frames RTBA) flag5_B).
Local Notation glkR := (J.glk2 (St := St) RTBA RMS.gaddr (ART RTBA) (rt_live RTBA) (rt_frames RTBA) (rt_sp0 RTBA)
                         (rt_ceil RTBA) slot5_B rt_cstatic flag5_B RSA.allowBA).
Local Notation dsrR := (RDA.dsrA RMS.gptr RMS.gaddr).
Local Notation dsownR := (RDA.dsownA RMS.gptr).
Local Notation rcoreR := (RtM2CoreA.rcore_cA zA RMS.gaddr dsrR isr).
Local Notation rownR := (rown_c zA dsownR isown).
Local Notation chkmR := (MSX.chkmAX RTBA (St := St)).

(** run_init's checked range: memset's move down a frame push (RtRunInitKA's) and the arm's range (U6's) *)
Hypothesis CHKM_MOVE : forall c s m m' O (sp sp' tp : word) lo A n A' n', envR c s m O sp tp lo ->
  lo <= bv_unsigned sp' -> chkmR c s m sp A n ->
  bv_unsigned sp' <= bv_unsigned sp -> A <= A' -> A' + n' <= A + n -> 0 <= n' ->
  munch [(bv_unsigned sp', bv_unsigned sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> chkmR c s m' sp' A' n'.
Hypothesis CHKM_R : forall c s m (sp : word) A n FRx, 0 <= n <= 2 ^ 40 ->
  ((bv_unsigned sp <= A /\ A + n + 16 <= UTOP)
   \/ (ffrR c s FRx /\ ffheldR c s m FRx /\ FRx <= A /\ A + n <= FRx + rta_ff_size - 8)) ->
  chkmR c s m sp A n.
(** deflate_step's callees and rows (RtDStepAXJK F4 r5's, at RtStkA's stacks) *)
Variable cost_deflate : list (RMS.gptr * Z) -> list (RMS.gptr * Z) -> RMS.gptr -> Z -> zDS zA -> Z -> Z -> Z -> Z -> Z ->
  list Z -> list byte -> list byte -> Z * zDS zA * Z * list Z -> Z.
Variable cneed_deflate : list (RMS.gptr * Z) -> list (RMS.gptr * Z) -> RMS.gptr -> Z -> zDS zA -> Z -> Z -> Z -> Z -> Z ->
  list Z -> list byte -> list byte -> Z.
Variable dpot : zDS zA -> Z.
Variable need_icw : list (RMS.gptr * Z) -> rt_plan -> nat -> mrun zA -> Z -> Z -> Z -> Z -> list Z -> Z.
Variable ipot : zIS zA -> Z.
Variable nmw : Z.
Hypothesis DEFLATEK : ZDJ.rta_deflate_specJK step nexit silent MR RTBA zA RMS.gaddr envR frameR clientR STK.zstkA dsrR dsownR
  glkR cost_deflate cneed_deflate ffrR ffheldR RIA.cinpAX dpot.
Hypothesis ICK : IWJ.ic_whole_spec_genJK step nexit silent MR RTBA RMSA.reffA zA RMS.gaddr envR frameR clientR dsrR isr
  dsownR isown STK.icstkA glkR need_icw ffrR ffheldR ipot nmw (fun _ => True).
Variable nmx : Z.
Hypothesis HNW : nmw <= nmx.
Hypothesis HND : forall O1 O2 pq kq ds S0 P Q room fl din p1 p2,
  cneed_deflate O1 O2 pq kq ds S0 P Q room fl din p1 p2 <= nmx.
Hypothesis IP0 : forall is, 0 <= ipot is.
Hypothesis DP0 : forall ds, 0 <= dpot ds.
(** the cost table's rows at AX: deflate_step's reserve and potential within one call budget; IcW's room *)
Hypothesis HNMX : nmx <= CT.CT_CALL.
Hypothesis HPOT : forall r : mrun zA, dpot (m_ds zA r) + ipot (m_is zA r) <= CT.CT_CALL.
Hypothesis NPOT54 : forall Ob pl fuel2 (r2 : mrun zA) R PL PE MV2 exp2,
  Z.of_nat (length (rown_c zA dsownR isown r2)) + need_icw Ob pl fuel2 r2 R PL PE MV2 exp2 <= CT.hneed_tab.

(** ** 1. The instance's costs, needs and potential *)
Definition cost_sd0 (Ob : list (RMS.gptr * Z)) (r : mrun zA) (R PL total : Z) : Z := 0.
Definition cost_ff0 (c : rcX) (O : list (RMS.gptr * Z)) (FF : Z) : Z := 0.
Definition cost_sc0 (O : list (RMS.gptr * Z)) (A : Z) : Z := 0.
Definition rpotM (r : mrun zA) : Z := dpot (m_ds zA r) + ipot (m_is zA r).
Definition need_dsM (Ob : list (RMS.gptr * Z)) (pl : rt_plan) (fuel : nat) (r : mrun zA) (R PL PE Q : Z)
  (exp p : list Z) (fl room : Z) : Z := CT.hneed_tab - Z.of_nat (length (rown_c zA dsownR isown r)).

(** ** 2. The laws at rt_cstatic *)
Lemma LAWS_M : env_laws psegs RMS.gaddr envR frameR clientR.
Proof. exact (LX.LAWS_X rt_cstatic). Qed.
Lemma CLAWS_M : client_laws envR frameR clientR.
Proof. exact (LX.CLAWS_X rt_cstatic). Qed.
Lemma L_cmono_M : forall c s (sp sp' : word) a n,
  clientR c s sp a n -> bv_unsigned sp' <= bv_unsigned sp -> clientR c s sp' a n.
Proof. exact (@L.AXL_cmono St). Qed.
Lemma L_cown_M : forall c s0 s m O (sp : word) tp lo (fp : word) A n,
  envR c s0 m O sp tp lo -> bv_unsigned fp <= A -> A + n <= bv_unsigned sp -> clientR c s fp A n.
Proof. exact (X2.L_cown_X2 rt_cstatic). Qed.
Lemma LSP_M : law_sha_place envR clientR.
Proof. exact (LX.LSP_X rt_cstatic). Qed.
Lemma LSA_M : law_sha_apart envR clientR.
Proof. exact (LX.LSA_X rt_cstatic). Qed.
Lemma LSE_M : law_sha_env envR.
Proof. exact (LX.LSE_X rt_cstatic). Qed.
Lemma LSF_M : law_sha_frame frameR clientR.
Proof. exact (@L.AXL_sha_frame St). Qed.
Lemma LSO_M : law_sha_owned RMS.gaddr envR.
Proof. exact (X2.LSO_X2 rt_cstatic). Qed.
Lemma LSFREE_M : law_sha_free envR frameR.
Proof. exact (X2.LSFREE_X2 rt_cstatic). Qed.
Lemma LFP_M : law_ff_place envR ffrR.
Proof. exact (LX.LFP_X rt_cstatic). Qed.
Lemma LFC_M : law_ff_client clientR ffrR.
Proof. exact (@L.AXL_ff_client St). Qed.
Lemma LFF_M : law_ff_frame frameR ffrR.
Proof. exact (@L.AXL_ff_frame St). Qed.
Lemma LF8_M : law_ffheld_frame envR frameR ffcellsAX ffheldR.
Proof. exact (LX.LF8_X rt_cstatic). Qed.
Lemma LF9_M : law_ffcells_apart envR clientR ffrR ffcellsAX.
Proof. exact (LX.LF9_X rt_cstatic). Qed.
Lemma JLAWS_M : forall k R, RtEnvLawsJ2.env_lawsJ2 RTBA RMS.gaddr envR clientR ffrR (glkR k R).
Proof. exact (LX.JLAWS_X rt_cstatic). Qed.
Lemma GLKM_M : forall k k' R Σ c s m O sp tp lo, k' <= k -> glkR k R Σ c s m O sp tp lo -> glkR k' R Σ c s m O sp tp lo.
Proof. exact (LX.GLK_MONO_X rt_cstatic). Qed.

(** LSOWN (slot branch, law_sha_own_ff) at rt_cstatic: RtLawsRtbaX2.LSOWN_ff_X2 *)
Lemma LSOWN_M : FFF.law_sha_own_ff envR frameR ffrR.
Proof. unfold FFF.law_sha_own_ff. exact (X2.LSOWN_ff_X2 rt_cstatic). Qed.

(** the run core (RtLawsRtba's RunCoreA at dsrA / isr) *)
Lemma RCX_M : rcore_xportA zA RMS.gaddr rcoreR rownR.
Proof. exact (LR.RCX_A cu u2win dsrR isr dsownR isown (DSK.dsrA_keep RMS.gptr RMS.gaddr) ISR_K). Qed.
Lemma RCE_M : rcore_es zA rcoreR.
Proof. intros r es s m R PL H. exact H. Qed.
Lemma ROE_M : rown_es zA rownR.
Proof. intros r es. reflexivity. Qed.

(** L_fclient at AX (RtDStepAXJK's) *)
Lemma L_fclient_M : forall c s s' (m m' : mem) sp X a n,
  frameR c s s' m m' sp X -> clientR c s sp a n -> (forall x, a <= x < a + n -> outside X x) ->
  agree_on m m' a n /\ clientR c s' sp a n.
Proof.
  intros c s s' m m' sp X a n FR CL OUT. split.
  - intros x Hx. exact (L.AXL_client_keep c s s' m m' sp X a n x FR CL Hx (OUT _ Hx)).
  - exact (L.AXL_client_frame c s s' m m' sp X a n FR CL).
Qed.

(** ** 3. The K bridges at the instance *)
Lemma RUNINITK_M : MDJ.rta_run_init_specJK step nexit silent MR RTBA RMSA.reffA zA RMS.gaddr envR frameR clientR
  STK.hstkA rcoreR rownR glkR RIK.cost_riAX RIK.need_riAX chkmR ffrR ffheldR.
Proof. eapply RIK.rta_run_init_KA; first [assumption| exact (DSK.dsrA_keep RMS.gptr RMS.gaddr)]. Qed.

Lemma SDONEK_M : MDJ.rta_stream_done_specJK step nexit silent MR RTBA RMSA.reffA zA RMS.gaddr envR frameR clientR
  STK.hstkA rcoreR rownR glkR cost_sd0 ffrR ffheldR.
Proof.
  eapply SDK.rta_stream_done_KA;
    first [assumption| exact (DSK.dsrA_keep RMS.gptr RMS.gaddr)| (intros; unfold cost_sd0; lia)].
Qed.

Lemma RUNENDK_M : MDJ.rta_run_end_specJK step nexit silent MR RTBA RMSA.reffA zA envR frameR clientR
  STK.hstkA rcoreR rownR glkR (REK.cost_reAX cu u2win isown) ffrR ffheldR.
Proof. eapply REK.rta_run_end_KA; first [assumption| exact (DSK.dsrA_keep RMS.gptr RMS.gaddr)]. Qed.

Lemma FSFREEK_M : FEJ.rta_fsfree_specJKe RTBA envR frameR ffrR STK.fsstkA ffrelR ffcellsAX ffheldR glkR cost_ff0.
Proof.
  eapply FFK.rta_fsfree_AXJKe;
    first [assumption| (intros; unfold cost_ff0; lia)| (unfold STK.fsstkA, RT_STACK; lia)].
Qed.

Lemma SHCLRK_M : FEJ.rta_shclr_specJKe RTBA envR frameR clientR STK.fsstkA glkR cost_sc0.
Proof. eapply SCK.rta_shclr_AXJKe; intros; unfold cost_sc0; lia. Qed.

(** DEFSTEPK at rt_cstatic: RtDStepAXJK's proof with the X laws *)
Lemma NPOT_M : forall Ob pl fuel r R PL PE Q exp p fl room fuel2 r2 MV2 exp2,
  Z.of_nat (length (rown_c zA dsownR isown r2)) + need_icw Ob pl fuel2 r2 R PL PE MV2 exp2
  <= Z.of_nat (length (rown_c zA dsownR isown r)) + need_dsM Ob pl fuel r R PL PE Q exp p fl room.
Proof. intros. unfold need_dsM. pose proof (NPOT54 Ob pl fuel2 r2 R PL PE MV2 exp2). lia. Qed.

Lemma DEFSTEPK_M : MDJ.rta_deflate_step_specJK step nexit silent MR RTBA RMSA.reffA zA RMS.gaddr envR frameR clientR
  STK.hstkA rcoreR rownR glkR need_dsM ffrR ffheldR RIA.cinpAX rpotM 0 0 CT.CT_CALL.
Proof.
  exact (@DSJ.rta_deflate_step_cJK step nexit silent MR RTBA St RMS.gptr rcX
           (@IJP.JM_evt step nexit silent MR RTBA St LR.ARTM_ms_RTBA MR_mat)
           RMSA.reffA zA RMS.gaddr envR frameR clientR STK.zstkA STK.hstkA dsrR isr dsownR isown STK.icstkA
           LAWS_M LR.MON_RTBA (DSK.dsrA_keep RMS.gptr RMS.gaddr) ISR_K
           L_cmono_M (@L.AXL_cstate St) (@L.AXL_csub St) L_fclient_M
           (L.AXL_cwl _ _ _ _ _ _ _ _ _ _ _ RLA.ART_live_place_RTBA LR.ART_live_disj_RTBA RSA.ART_flag_place_RTBA
              RLA.ART_live_ff_apart_RTBA LR.ART_user_write_RTBA)
           L_cown_M
           (L.AXL_fdrop2 _ _ _ _ _ _ _ _ _ _ _ RSA.ART_flag_place_RTBA)
           LSE_M LSF_M LSO_M LSP_M LSA_M CLAWS_M STK.HDS_A
           glkR ffrR ffheldR ffcellsAX LFF_M LF8_M LF9_M JLAWS_M GLKM_M
           RIA.cinpAX RIA.cinpAX_sub cost_deflate cneed_deflate dpot need_icw ipot nmw DEFLATEK ICK nmx HNW HND IP0 DP0
           rpotM 0 0 CT.CT_CALL (fun r => eq_refl) (Z.le_refl 0) (Z.le_refl 0) HNMX need_dsM NPOT_M).
Qed.

(** ** 4. The costs: MSITE at        , MNEED by arithmetic, the potential's bound *)
Lemma MSITE_M : forall (pl : rt_plan) (fuel : nat) (data : list Z),
  exists wI wSD wE wRel : Z,
    0 <= wI /\ 0 <= wSD /\ 0 <= wE /\ 0 <= wRel
    /\ wI + (CT.CT_CALL + (0 + 0) * rlen data + 0 + CT.CT_CALL) + wSD + wE + wRel <= CT.mscost_tab CS.ri_bAX pl fuel data
    /\ (forall R PL, RIK.cost_riAX [] pl R PL <= wI)
    /\ (forall r R PL total, cost_sd0 [] r R PL total <= wSD)
    /\ (forall r R PL fin, REK.cost_reAX cu u2win isown [] r R PL fin <= wE)
    /\ (forall c0 FF, cost_ff0 c0 [] FF <= wRel)
    /\ (forall A, cost_sc0 [] A <= wRel).
Proof.
  intros pl fuel data.
  eapply CS.MSITE_of.
  all: first
    [ reflexivity| (unfold CT.CT_CALL; lia)| exact CS.HRI_AX| (intros; apply CS.HRE_AX)
    | (intros; unfold cost_sd0, cost_ff0, cost_sc0, CT.CT_CALL; lia)].
Qed.

Lemma MNEED_M : forall (pl : rt_plan) (fuel : nat),
  (forall R PL, RIK.need_riAX [] pl R PL <= CT.hneed_tab)
  /\ (forall fuel' r R PL PE Q exp p fl room, (fuel' <= fuel)%nat ->
        Z.of_nat (length (rownR r)) + need_dsM [] pl fuel' r R PL PE Q exp p fl room <= CT.hneed_tab).
Proof. intros pl fuel. split; intros; unfold RIK.need_riAX, need_dsM, CT.hneed_tab; lia. Qed.

Lemma HRPOT_M : forall r, 0 <= rpotM r <= CT.CT_CALL.
Proof. intros r. unfold rpotM. pose proof (DP0 (m_ds zA r)). pose proof (IP0 (m_is zA r)). pose proof (HPOT r). lia. Qed.

(** ** 5. MMK *)
Theorem m2_memAX : M3D.m2_mem_stmtJK step nexit silent MR RTBA RMSA.reffA zA envR frameR clientR STK.hstkA STK.fsstkA
  ffrR ffrelR ffcellsAX ffheldR glkR (CT.mscost_tab CS.ri_bAX) CT.hneed_tab RIA.cinpAX.
Proof using CE__ AR__ LAY rt_cstatic step nexit silent MR MR_mat MR_P MALLC MALLCH FREEC FREECH cu u2win KCS isr isown ISR_INITA ISOWN_A ISR_K ISOWN_LEN ISR_ENDA CHKM_MOVE CHKM_R cost_deflate cneed_deflate dpot need_icw ipot nmw DEFLATEK ICK nmx HNW HND IP0 DP0 HNMX HPOT NPOT54.
  eapply MJK.m2_memJK with (rcore := rcoreR) (rown := rownR) (cost_rta_run_init_spec := RIK.cost_riAX)
    (need_rta_run_init_spec := RIK.need_riAX) (need_rta_deflate_step_spec := need_dsM)
    (cost_rta_stream_done_spec := cost_sd0) (cost_rta_run_end_spec := REK.cost_reAX cu u2win isown)
    (cost_rta_fsfree_spec := cost_ff0) (cost_rta_shclr_spec := cost_sc0) (chkm := chkmR)
    (rpot := rpotM) (rpb := 0) (rps := 0) (nmd := CT.CT_CALL) (rpmax := CT.CT_CALL).
  all: first
    [ exact LF8_M| exact LF9_M| exact LAWS_M| exact LR.MON_RTBA| exact CLAWS_M| exact L_cmono_M| exact L_cown_M
    | exact LSP_M| exact LSA_M| exact LSOWN_M| exact LFP_M| exact LFC_M| exact LSF_M| exact LSFREE_M| exact LFF_M
    | exact RCX_M| exact RCE_M| exact ROE_M| exact JLAWS_M| exact LR.LFREL_RTBA| exact LR.ARTM_ms_RTBA| exact MR_mat
    | exact GLKM_M| exact HRPOT_M| exact MSITE_M| exact MNEED_M| exact CHKM_R| exact RUNINITK_M| exact DEFSTEPK_M
    | exact SDONEK_M| exact RUNENDK_M| exact FSFREEK_M| exact SHCLRK_M| (unfold CT.CT_CALL; lia)| lia ].
Qed.

End MemAX.
