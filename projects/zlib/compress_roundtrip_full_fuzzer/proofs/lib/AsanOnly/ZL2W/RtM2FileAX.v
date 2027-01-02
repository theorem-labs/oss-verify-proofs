(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*            (          , group JK2, v6, items 2 / 3): m2_fileJK from the v6 split JK (RtM2FileFrontJK); FSITE_F at
   (2 * fuel + 25) * wC with fstat / getcwd / errno / memcmp bounded at wC (          RULED       ; their costs 0);
   OPNJ := the stream open at J (DiagIoIfaceJF.open_implJF); MEMCMPK := RtBcmpFAXJK.rta_memcmp_fAXJK (the file
   mode's bcmp); EA := D_defs.ERRNO_A; LLIT := RtM2FileLlitA.llit_env.  NAMED (no AX instance yet, declared last):
   FSTATKX / GETCWDKX / ERRNOKX, the v6 front's fstat, getcwd and __errno_location at K. *)
(* [A14] g-residue            DEV draft (ASan 1.4 edition), from the LIVE text (       's light module form;           's d12 copy is the pre-unal text): ISR_INITA at 1.4 (iar_repR14 at IAR_ZALLOC / IAR_ZFREE / 0, 7176), by RtIInitRepAX 1.4's isrA_init14. Not built. *)
(*                           r2 (          s2): DSTEPFK is discharged here, from              's
   RtDStepFAXJK.rta_deflate_step_file_AXJK_fcmp at rt_cstatic, as g-residue's text 4 (        ) discharges
   DEFSTEPK: DEFLATEK is closed by RtcaDeflTop's file top via RTCA (A5EndA section 6's closing, at rt_cstatic);
   the IcF instance ICKF and its rows are named (need_icf, ipot, nmw; HNW, IP0, IPB, NPOT52); need_dsF is the room
   the run's owned blocks leave, so FNEED holds by arithmetic; rpot := dpot + ipot.  r1's DSTEPFK / need_dsf /
   rpot / HRPOT / FNDS are gone. *)
(** * ZL2W.RtM2FileAX — text 5 of        's M3-at-AX assembly (              ,           ;           s2 /       ,
              plan               ).  NEW.
    [m2_fileAX]:        's MFK, RtM3DefsJK.m2_file_stmtJK at RT := RTBA, e := RMSA.reffA, z := RMSA.rzc_specA cu u2win,
    env := envAX at (slot5_B, rt_cstatic, flag5_B, allowBA), frameAX / clientAX / ffrAX / ffrelAX / ffcellsAX /
    ffheldAX, glk := RtEnvAXLawsJK2.glk2, the RtStkA stacks (cstkA / hstkA / fcstkA / fsstkA), fscost :=        's
    fscost_tab at ri_bAX, hneed := hneed_tab.
    Proof: unit-d's U7 RtM2FileJK.m2_fileJK (u7-r3 5df12a7e) with its Section discharged by name:
    - the laws:       's RtLawsRtbaX and        's RtLawsRtbaX2 (L_cown / LSO / LSFREE / LA7 / LOU / LSOWN) at
      rt_cstatic; MON / LFC / LFREL / ARTM_ms / RCX / RCE / ROE / RCC from RtLawsRtba (their statements name no env);
    - the run core: rcore_cA at RtM0DRepA.dsrA (keep law RtDsrKeepA.dsrA_keep) and RtIRepAX.isrA (isrA_keep /
      isownA_len / isownA_iW, RtIEndRepAX.isrA_end, RtIInitRepAX.isrA_init14 for RtRunInitKA's ISR_INITA);
    - the K bridges (KFIX), each at its least cost: MALLOCK RtMallocKAX (mcost n, need 1), FREEK RtFreeKAX (0), MEMCHRK
      RtMemchrAXJK, MEMCPYK RtMemcpyKAX, OPENK RtOpenAXJK, READK RtReadAXJK, CLOSEK RtCloseAXJK (0 each), RUNINITK
      RtRunInitKA (cost_riAX, need_riAX, chkm := chkmAX), SDONEK RtStreamDoneKA (0), RUNENDK RtRunEndKA (cost_reAX),
      FSFREEK RtFsfreeKAX, SHCLRK RtShclrKAX (0 each);
    - the cost side: FSITE :=        's FSITE_of (rpb = rps = 0, rpmax = nmd = CT_CALL), its site bounds by the bridges'
      costs (HMA_AX / HRI_AX / HRE_AX); FNEED by the need table (hneed_tab = 54); CHKM_R at chkmAX here.
    NAMED Section hypotheses (each listed in the hand-back with its owner):
    - KCS / ERRNS: the client statics are client statics and miss the errno cell (CstaticNeA.KCS_ne / ERRNS_ne);
    - MR_mat, MR_clV, MALLC / MALLCH, FREEC / FREECH: the runtime cores (A5InstA's instance);
    - OPNJ / READJH / CLSJ: the open / read / close implementations (mmap-port);
    - CHKOK: memcpy's checked-range fact at RTBA;
    - CHKM_MOVE: chkmAX down a frame push (RtRunInitKA's own named premise);
    - r2: DSTEPFK's IcF instance ICKF (RtIcFAXJK.ic_file_AXJK in               at rt_cstatic, with the inflate K top),
      its need need_icf, the inflate potential ipot and the walk's reserve nmw, with HNW (nmw <= CT_CALL), IP0 / IPB
      (0 <= ipot <= CT_CALL) and NPOT52 (IcF's owned blocks plus its need fit hneed_tab - 2): text 4's ICK / HNW / IP0 /
      HPOT / NPOT54 for the file walk. *)

From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes ubsan_halts.Lib.FP ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Frame
  ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Exec Asan.Lib.ImageA Asan.Lib.RzCPS
  ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2W.RtM2Defs Core.ZL2W.RtM2MemDefs
  Core.ZL2W.RtM2Run AsanOnly.ZL2W.RtM2DefsA AsanOnly.ZL2W.RtM2MemDefsA Core.ZL2W.RtM2FileDefs
  AsanOnly.ZL2W.RtM2FileDefsA AsanOnly.ZL2W.RtM2DStepFileDefsA AsanOnly.ZL2W.RtM3DefsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtM2CoreA AsanOnly.ZL2W.RtM2FsFF
  AsanOnly.ZL2W.RtM2FileA AsanOnly.ZL2W.RtEnvLawsJ2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtEnvAXLaws
  AsanOnly.ZL2W.RtEnvAXLawsJK2 AsanOnly.ZL2W.RtM3DefsJK AsanOnly.ZL2W.RtM2FileJK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtM2DefsJK
  AsanOnly.ZL2W.RtM2FileDefsJK AsanOnly.ZL2W.RtM2MemDefsJK AsanOnly.ZL2W.RtM2DStepFileDefsJK AsanOnly.ZL2W.RtM2FsEJK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtLawsRtba
  AsanOnly.ZL2W.RtLawsRtbaX AsanOnly.ZL2W.RtLawsRtbaX2 AsanOnly.ZL2W.RtCostTabAX AsanOnly.ZL2W.RtCostSitesAX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtMallocKAX
  AsanOnly.ZL2W.RtFreeKAX AsanOnly.ZL2W.RtMemchrAXJK AsanOnly.ZL2W.RtMemcpyKAX AsanOnly.ZL2W.RtOpenAXJK
  AsanOnly.ZL2W.RtReadAXJK AsanOnly.ZL2W.RtCloseAXJK AsanOnly.ZL2W.RtRunInitKA AsanOnly.ZL2W.RtStreamDoneKA
  AsanOnly.ZL2W.RtRunEndKA AsanOnly.ZL2W.RtFsfreeKAX AsanOnly.ZL2W.RtShclrKAX AsanOnly.ZL2W.RtMemsetAXJK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtM0DRepA AsanOnly.ZL2W.RtDsrKeepA
  AsanOnly.ZL2W.RtIRepAX AsanOnly.ZL2W.RtIInitRepAX AsanOnly.ZL2W.RtIEndRepAX AsanOnly.ZL2W.RtIinitJ
  AsanOnly.ZL2W.RtIinitJ14_cells.
(*            (v6): the split JK's second half, the stream open, the file mode's bcmp, the literals' instance line *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtM2FileFrontJK
  AsanOnly.ZL2W.DiagIoIfaceJF AsanOnly.ZL2W.RtBcmpFAXJK AsanOnly.ZL2W.RtM2FileLlitA AsanOnly.ZL2W.UA_rt_entry_file.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtErrnoAXJK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.RtbaCmpA.
(* r2: DSTEPFK from               *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtDStepFAXJK
  AsanOnly.ZL2W.RtDeflAXJK AsanOnly.ZL2W.RtM2ICGenDefsJK AsanOnly.ZL2W.RtM2ZDefsJK AsanOnly.ZL2W.RtDeflInpAX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.RtcaDeflTop AsanOnly.W5D.RtcArtA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5AC.G.DAA_DPathG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.RtbArA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.RtbaSlotsA AsanOnly.W5D.RtbaLawsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.RtcGlueA AsanOnly.W5D.RtbaLiftV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.RtStkA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.MallocCoreJ
  AsanOnly.W5D.MallocCoreJch.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.FreeCoreJch.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtJMcpsP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.RtcArA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Z_infl_defs_tac.
#[local] Existing Instance harness_allocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Z_infl_defs_tac.slia_W5N_P_Z_infl_defs. (* slia
  pin (        applier): winner W5N/P/Z_infl_defs.v *)
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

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
Module PRG. Notation PState := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Prog.PState
  (only parsing). Notation ps_so := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Prog.ps_so
  (only parsing). End PRG.
(* g-residue unalias: Module L := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtEnvAXLaws.
  had no use in this file *)
Module J. Notation glk2 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtEnvAXLawsJK2.glk2
  (only parsing). End J.
Module RSA. Notation AF_RTBA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtbaSlotsA.AF_RTBA
  (only parsing). Notation ART_flag_place_RTBA :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtbaSlotsA.ART_flag_place_RTBA (only parsing).
  Notation allowBA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtbaSlotsA.allowBA (only
  parsing). End RSA.
Module RLA. Notation ART_live_ff_apart_RTBA :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtbaLawsA.ART_live_ff_apart_RTBA (only parsing).
  Notation ART_live_place_RTBA :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtbaLawsA.ART_live_place_RTBA (only parsing).
  End RLA.
Module RGA. Notation ART_fr_det_RTBA :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcGlueA.ART_fr_det_RTBA (only parsing).
  Notation ART_fr_held_RTCA :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcGlueA.ART_fr_held_RTCA (only parsing).
  Notation AXF_RTBA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcGlueA.AXF_RTBA (only
  parsing). Notation K5_RTBA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcGlueA.K5_RTBA
  (only parsing). Notation K5_RTCA :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcGlueA.K5_RTCA (only parsing). Notation
  KC_RTBA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcGlueA.KC_RTBA (only parsing).
  Notation KC_RTCA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcGlueA.KC_RTCA (only
  parsing). Notation KSH_RTBA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcGlueA.KSH_RTBA
  (only parsing). Notation KSH_RTCA :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcGlueA.KSH_RTCA (only parsing). Notation
  KS_RTBA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcGlueA.KS_RTBA (only parsing).
  Notation KS_RTCA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcGlueA.KS_RTCA (only
  parsing). End RGA.
Module RLV. Notation rtba_ic := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtbaLiftV.rtba_ic
  (only parsing). Notation rtba_shw :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtbaLiftV.rtba_shw (only parsing). End RLV.
Module LR. Notation ARTM_ms_RTBA :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtba.ARTM_ms_RTBA (only parsing).
  Notation ART_live_disj_RTBA :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtba.ART_live_disj_RTBA (only parsing).
  Notation ART_user_write_RTBA :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtba.ART_user_write_RTBA (only parsing).
  Notation LFC_RTBA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtba.LFC_RTBA (only
  parsing). Notation LFREL_RTBA :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtba.LFREL_RTBA (only parsing). Notation
  MON_RTBA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtba.MON_RTBA (only parsing).
  Notation RCC_AX := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtba.RCC_AX (only
  parsing). Notation RCE_A := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtba.RCE_A
  (only parsing). Notation RCX_A :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtba.RCX_A (only parsing). Notation ROE_A
  := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtba.ROE_A (only parsing). End LR.
Module LX. Notation CLAWS_X :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX.CLAWS_X (only parsing). Notation
  GLK_MONO_X := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX.GLK_MONO_X (only
  parsing). Notation JLAWS_X :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX.JLAWS_X (only parsing). Notation
  LAWS_X := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX.LAWS_X (only parsing).
  Notation LF8_X := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX.LF8_X (only
  parsing). Notation LF9_X := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX.LF9_X
  (only parsing). Notation LFF_X :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX.LFF_X (only parsing). Notation
  LFP_X := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX.LFP_X (only parsing).
  Notation LSA_X := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX.LSA_X (only
  parsing). Notation LSF_X := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX.LSF_X
  (only parsing). Notation LSP_X :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX.LSP_X (only parsing). Notation
  L_cmono_X := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX.L_cmono_X (only
  parsing). End LX.
Module X2. Notation LA7_X2 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX2.LA7_X2
  (only parsing). Notation LOU_X2 :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX2.LOU_X2 (only parsing). Notation
  LSFREE_X2 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX2.LSFREE_X2 (only
  parsing). Notation LSOWN_ff_X2 :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX2.LSOWN_ff_X2 (only parsing).
  Notation LSO_X2 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX2.LSO_X2 (only
  parsing). Notation L_cown_X2 :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX2.L_cown_X2 (only parsing). End X2.
Module CT. Notation CT_CALL :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtCostTabAX.CT_CALL (only parsing). Notation
  fscost_tab := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtCostTabAX.fscost_tab (only
  parsing). Notation hneed_tab :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtCostTabAX.hneed_tab (only parsing). End CT.
Module CS. Notation FSITE_of :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtCostSitesAX.FSITE_of (only parsing). Notation
  HMA_AX := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtCostSitesAX.HMA_AX (only parsing).
  Notation HRE_AX := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtCostSitesAX.HRE_AX (only
  parsing). Notation HRI_AX :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtCostSitesAX.HRI_AX (only parsing). Notation
  ri_bAX := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtCostSitesAX.ri_bAX (only parsing).
  End CS.
Module M3D. Notation m2_file_stmtJK :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM3DefsJK.m2_file_stmtJK (only parsing). End
  M3D.
Module FJK. Notation m2_fileJK :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM2FileFrontJK.m2_fileJK (only parsing). End
  FJK.
(* g-residue unalias: Module FFF := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM2FsFF. had
  no use in this file *)
(* g-residue unalias: Module RFA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM2FileA.
  had no use in this file *)
Module MKX. Notation rta_malloc_AXJK :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtMallocKAX.rta_malloc_AXJK (only parsing). End
  MKX.
Module FKX. Notation rta_free_AXJK :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtFreeKAX.rta_free_AXJK (only parsing). End
  FKX.
Module MCX. Notation rta_memchr_AXJK :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtMemchrAXJK.rta_memchr_AXJK (only parsing).
  End MCX.
Module MPX. Notation rta_memcpy_AXJK :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtMemcpyKAX.rta_memcpy_AXJK (only parsing).
  Module IQK. Notation chk_ok := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.I_qck.chk_ok
  (only parsing). End IQK. End MPX.
Module OPX. Notation rta_open_AXJK :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtOpenAXJK.rta_open_AXJK (only parsing). Module
  DIJ. Notation open_implJ :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.DiagIoIfaceJ.open_implJ (only parsing). End
  DIJ. End OPX.
Module RDX. Notation rta_read_AXJK :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtReadAXJK.rta_read_AXJK (only parsing). Module
  DXJ. Notation read_implJH :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.DiagIoJH.read_implJH (only parsing). End DXJ.
  End RDX.
Module CLX. Notation rta_close_AXJK :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtCloseAXJK.rta_close_AXJK (only parsing).
  Module DIJ. Notation close_implJ :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.DiagIoIfaceJ.close_implJ (only parsing). End
  DIJ. End CLX.
Module RIK. Notation cost_maAX :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtRunInitKA.cost_maAX (only parsing). Notation
  cost_riAX := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtRunInitKA.cost_riAX (only
  parsing). Notation need_maAX :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtRunInitKA.need_maAX (only parsing). Notation
  need_riAX := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtRunInitKA.need_riAX (only
  parsing). Notation rta_run_init_KA :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtRunInitKA.rta_run_init_KA (only parsing).
  Module I3I. Notation iW := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.I3Init.iW (only parsing).
  End I3I. Module IIR. Notation iar_wb_ok :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.GzIA.IA_InitR.iar_wb_ok (only parsing). Notation
  iar_wrap := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.GzIA.IA_InitR.iar_wrap (only
  parsing). End IIR. Module SM. Notation fit :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.fit (only parsing). End SM. Module
  ZAI. Notation iz_z := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.ZApiInst.iz_z (only
  parsing). End ZAI. Module ZDR. Notation apart :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart (only parsing). End ZDR. Module ZGD.
  Notation sh_apart := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.A.ZG_drep.sh_apart (only parsing).
  End ZGD. Module ZGI. Notation ichunk_ok :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.W5A.A.ZG_irep.ichunk_ok (only parsing). Notation
  istrm_ok := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.W5A.A.ZG_irep.istrm_ok (only parsing). End
  ZGI. Module ZIA. Notation haII :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Z_iimgA.haII (only parsing). End ZIA. Module
  ZIF. Notation zs_adler := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.ZIface.zs_adler (only
  parsing). End ZIF. Module ZTI. Notation zi_init_wb :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.ZG.ZTaintI.zi_init_wb (only parsing). End ZTI.
  End RIK.
Module SDK. Notation rta_stream_done_KA :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtStreamDoneKA.rta_stream_done_KA (only
  parsing). End SDK.
Module REK. Notation cost_frAX :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtRunEndKA.cost_frAX (only parsing). Notation
  cost_reAX := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtRunEndKA.cost_reAX (only
  parsing). Notation rta_run_end_KA :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtRunEndKA.rta_run_end_KA (only parsing). End
  REK.
Module FFX. Notation rta_fsfree_AXJKe :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtFsfreeKAX.rta_fsfree_AXJKe (only parsing).
  End FFX.
Module SCX. Notation rta_shclr_AXJKe :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtShclrKAX.rta_shclr_AXJKe (only parsing). End
  SCX.
Module MSX. Notation chkmAX :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtMemsetAXJK.chkmAX (only parsing). End MSX.
Module RDA. Notation dsownA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM0DRepA.dsownA
  (only parsing). Notation dsrA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM0DRepA.dsrA
  (only parsing). End RDA.
Module DSK. Notation dsrA_keep :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtDsrKeepA.dsrA_keep (only parsing). End DSK.
Module IRA. Notation isownA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIRepAX.isownA
  (only parsing). Notation isownA_iW :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIRepAX.isownA_iW (only parsing). Notation
  isownA_len := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIRepAX.isownA_len (only
  parsing). Notation isrA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIRepAX.isrA (only
  parsing). Notation isrA_keep :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIRepAX.isrA_keep (only parsing). End IRA.
Module IIR. Notation isrA_init14 :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIInitRepAX.isrA_init14 (only parsing). End
  IIR.
Module IER. Notation isrA_end :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIEndRepAX.isrA_end (only parsing). End IER.
Module STK. Notation HDS_A := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtStkA.HDS_A (only
  parsing). Notation ZSTK_deflA :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtStkA.ZSTK_deflA (only parsing). Notation cstkA
  := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtStkA.cstkA (only parsing). Notation fcstkA
  := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtStkA.fcstkA (only parsing). Notation fsstkA
  := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtStkA.fsstkA (only parsing). Notation hstkA
  := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtStkA.hstkA (only parsing). Notation icstkA
  := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtStkA.icstkA (only parsing). Notation zstkA
  := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtStkA.zstkA (only parsing). End STK.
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
(* g-residue unalias: Module IJA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.ImplJA. had no
  use in this file *)
Module RVG. Notation vmgrow_stable :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_vmgrow.vmgrow_stable (only parsing). End
  RVG.
Module AAc. Notation same_but_materialized :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.AS.AsanAcct.same_but_materialized (only parsing). End
  AAc.
Module DDF. Notation ERRNO_A := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.D_defs.ERRNO_A
  (only parsing). End DDF.
Module DSFA. Notation rta_deflate_step_file_AXJK_fcmp :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtDStepFAXJK.rta_deflate_step_file_AXJK_fcmp
  (only parsing). End DSFA.
Module DAX. Notation costF := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtDeflAXJK.costF
  (only parsing). Notation dpotF :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtDeflAXJK.dpotF (only parsing). Notation needF
  := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtDeflAXJK.needF (only parsing). End DAX.
Module ICG. Notation ic_gen_specJK :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM2ICGenDefsJK.ic_gen_specJK (only parsing).
  End ICG.
Module ZDJ. Notation rta_deflate_spec_fileJK :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM2ZDefsJK.rta_deflate_spec_fileJK (only
  parsing). End ZDJ.
Module RIA. Notation cinpAX := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtDeflInpAX.cinpAX
  (only parsing). End RIA.
Module TOPC. Notation rtba_deflate_file_AXJK_viaC :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcaDeflTop.rtba_deflate_file_AXJK_viaC (only
  parsing). End TOPC.
Module RCA. Notation rtca_art_facts :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcArtA.rtca_art_facts (only parsing). End RCA.
Module DPG. Notation defl_pathgA4_dinvq6G :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.G.DAA_DPathG.defl_pathgA4_dinvq6G (only
  parsing). End DPG.
Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageA.rta_psegs.

(** ** the callee costs at the instance (each the least its bridge allows) *)
Definition cost_mchF (O : list (RMS.gptr * Z)) (A c0 : Z) (xs : list Z) : Z := 0.
Definition cost_mcpF (O1 O2 : list (RMS.gptr * Z)) (p : RMS.gptr) (k off S : Z) (xs : list Z) : Z := 0.
Definition cost_opF (O : list (RMS.gptr * Z)) (p : RMS.gptr) (k : Z) (xs : list Z) : Z := 0.
Definition cost_rdF (O1 O2 : list (RMS.gptr * Z)) (b : RMS.gptr) (k fd want : Z) : Z := 0.
Definition cost_clF (O : list (RMS.gptr * Z)) (fd : Z) : Z := 0.
Definition cost_ffF (c : rcX) (O : list (RMS.gptr * Z)) (FF : Z) : Z := 0.
Definition cost_scF (O : list (RMS.gptr * Z)) (A : Z) : Z := 0.
Definition cost_sdF {Rn : Type} (O : list (RMS.gptr * Z)) (r : Rn) (R PL total : Z) : Z := 0.
(*            (v6): the front's fstat / getcwd / errno / memcmp *)
Definition cost_fsF (O : list (RMS.gptr * Z)) (fd ST : Z) : Z := 0.
Definition cost_gcF (O : list (RMS.gptr * Z)) (B : Z) : Z := 0.
Definition cost_erF (O : list (RMS.gptr * Z)) (x : word) : Z := 0.
Definition cost_mcmpF (O : list (RMS.gptr * Z)) (A B : Z) (xs ys : list Z) : Z := 0.

Section M2FileAX.
Context {CE__ : Ceiling} {AR__ : RMSA.AsanRes} {LAY : layoutA}.
Local Notation RTBA := (@RtbArA.RTBA CE__ AR__ LAY).
Local Notation St := PRG.PState.

(**        's export header (RtM3AXJK's Section, word for word up to cu / u2win) *)
Variable rt_cstatic : Z -> Prop.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> AAc.same_but_materialized mo mo' -> MR mm mo'.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Local Notation zA := (RMSA.rzc_specA cu u2win).

(** NAMED: the client statics are client statics and miss the errno cell (CstaticNeA.KCS_ne / ERRNS_ne) *)
Hypothesis KCS : forall a, rt_cstatic a -> client_static a.
Hypothesis ERRNS : forall a, rt_cstatic a -> ~ (DDF.ERRNO_A <= a < DDF.ERRNO_A + 4).
Hypothesis MR_P : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtJMcpsP.mr_pcl
  RVG.vmgrow_stable MR RTBA.
Hypothesis MR_PC : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtJMcpsP.mr_pcl
  RVG.vmgrow_stable MR (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcArA.RTCA CE__ AR__
  LAY).
(** the runtime's malloc / free cores, plain and chain forms (RtRunInitKA / RtRunEndKA / RtMallocKAX / RtFreeKAX) *)
Hypothesis MALLC : MCJ.malloc_coreJ step nexit silent MR RTBA PRG.ps_so RMSA.a_malloc_k.
Hypothesis MALLCH : MCH.malloc_coreJch step nexit silent MR RTBA PRG.ps_so RMSA.a_malloc_k.
Hypothesis FREEC : MCJ.free_coreJ step nexit silent MR RTBA PRG.ps_so RMSA.a_free_k.
Hypothesis FREECH : FCH.free_coreJch step nexit silent MR RTBA PRG.ps_so RMSA.a_free_k.
(** the open / read / close implementations (RtOpenAXJK / RtReadAXJK / RtCloseAXJK) *)
(*            (item 3): the harness's STREAM open at J (RtOpenAXJK bdafecc0's OPNJ) *)
Hypothesis OPNJ : @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.DiagIoIfaceJF.open_implJF step
  nexit silent MR RTBA St.
Hypothesis READJH : @RDX.DXJ.read_implJH step nexit silent MR RTBA St.
Hypothesis CLSJ : @CLX.DIJ.close_implJ step nexit silent MR RTBA St.

(** the instance *)
Local Notation envR := (envAX (St := St) RMS.gaddr (rts RTBA) (ART RTBA) (rt_live RTBA) (rt_frames RTBA) (rt_sp0 RTBA)
                         (rt_ceil RTBA) slot5_B rt_cstatic flag5_B RSA.allowBA).
Local Notation frameR := (frameAX (St := St)).
Local Notation clientR := (clientAX (St := St)).
Local Notation ffrR := (ffrAX (St := St)).
Local Notation ffrelR := (@ffrelAX St (rts RTBA) (ART RTBA) (rt_frames RTBA)).
Local Notation ffheldR := (ffheldAX (St := St) (rts RTBA) (ART RTBA) (rt_frames RTBA) flag5_B).
Local Notation glkR := (J.glk2 (St := St) RTBA RMS.gaddr (ART RTBA) (rt_live RTBA) (rt_frames RTBA) (rt_sp0 RTBA)
                         (rt_ceil RTBA) slot5_B rt_cstatic flag5_B RSA.allowBA).
Local Notation rcoreR := (RtM2CoreA.rcore_cA zA RMS.gaddr (RDA.dsrA RMS.gptr RMS.gaddr) IRA.isrA).
Local Notation rownR := (rown_c zA (RDA.dsownA RMS.gptr) IRA.isownA).
Local Notation chkmR := (MSX.chkmAX RTBA (St := St)).

(** memcpy's checked range at RTBA (RtMemcpyKAX's CHKOK) *)
Hypothesis CHKOK : forall Σ m p n, ART RTBA Σ m -> 0 <= n <= 2^40 -> (0 < n -> acc psegs m p n /\ rng_class RTBA Σ p n) ->
  MPX.IQK.chk_ok m p n.
(** memset's checked range moves down a frame push (RtRunInitKA's CHKM_MOVE) *)
Hypothesis CHKM_MOVE : forall c s m m' O (sp sp' tp : word) lo A n A' n', envR c s m O sp tp lo ->
  lo <= bv_unsigned sp' -> chkmR c s m sp A n ->
  bv_unsigned sp' <= bv_unsigned sp -> A <= A' -> A' + n' <= A + n -> 0 <= n' ->
  munch [(bv_unsigned sp', bv_unsigned sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> chkmR c s m' sp' A' n'.
(** RtRunInitKA's inflate-init form at isrA: g-residue's RtIInitRepAX.isrA_init14 *)
Lemma ISR_INITA : forall (m : mem) (S A wb : Z) (junk : list byte),
  RIK.IIR.iar_wb_ok wb ->
  RtIinitJ14_cells.iar_repR14 m S A wb
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.GzIA.IA_InitR.IAR_ZALLOC
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.GzIA.IA_InitR.IAR_ZFREE 0 ->
  (* [A14] no kept bytes at 1.4 *)
  Z.of_nat (length junk) = 7176 ->
  (RIK.IIR.iar_wrap wb = 0 ->
     rw_cells psegs m (S + 96) [C8 (Z_to_bv 64 (RIK.ZIF.zs_adler (RIK.ZAI.iz_z (RIK.ZTI.zi_init_wb wb))))]) ->
  RIK.ZGI.ichunk_ok RIK.ZIA.haII A 7176 -> RIK.ZGI.istrm_ok RIK.ZIA.haII S -> RIK.ZDR.apart S 112 A 7176 ->
  RIK.ZGD.sh_apart S A 7176 -> RIK.ZGD.sh_apart S S 112 ->
  IRA.isrA (RIK.I3I.iW (RIK.SM.fit 7176 (map bv_unsigned junk)) (RMSA.bA A, A) wb) m S.
Proof. exact IIR.isrA_init14. Qed.

(** r2: DSTEPFK's IcF instance and its rows (text 4's ICK / HNW / IP0 / HPOT / NPOT54 for the file walk), named *)
Variable need_icf : list (RMS.gptr * Z) -> rt_plan -> nat -> mrun zA -> Z -> Z -> Z -> Z.
Variable ipot : zIS zA -> Z.
Variable nmw : Z.
Hypothesis ICKF : forall (fd : Z) (eb : RMS.gptr),
  ICG.ic_gen_specJK step nexit silent MR RTBA RMSA.reffA zA RMS.gaddr envR frameR clientR (RDA.dsrA RMS.gptr RMS.gaddr)
    IRA.isrA (RDA.dsownA RMS.gptr) IRA.isownA STK.icstkA glkR need_icf ffrR ffheldR ipot nmw
    (fun r s m R => es_relA RMS.gaddr (m_es zA r) 0 m R /\ fcmpA zA RMS.gaddr fd eb r s m R) [] [(eb, RT_PIECE_MAX)].
Hypothesis HNW : nmw <= CT.CT_CALL.
Hypothesis IP0 : forall is, 0 <= ipot is.
Hypothesis IPB : forall is, ipot is <= CT.CT_CALL.
Hypothesis NPOT52 : forall Obs pl fuel2 (r2 : mrun zA) R PL MV2,
  2 + Z.of_nat (length (rownR r2)) + need_icf Obs pl fuel2 r2 R PL MV2 <= CT.hneed_tab.
(**            (v6): the front's fstat, getcwd and __errno_location at K, NAMED: no AX instance yet (open items);
    declared last, so m2_fileAX takes them after NPOT52 *)
Hypothesis FSTATKX : RtM2FileDefsJK.rta_fstat_specJK step nexit silent MR RTBA RMSA.reffA RMS.gaddr envR frameR clientR
  (fun _ => STK.fcstkA) glkR cost_fsF ffrR ffheldR.
Hypothesis GETCWDKX : RtM2FileDefsJK.rta_getcwd_specJK step nexit silent MR RTBA RMSA.reffA RMS.gaddr envR frameR clientR
  (fun _ => STK.fcstkA) glkR cost_gcF ffrR ffheldR DDF.ERRNO_A. (*            (    F2): + ffrR ffheldR *)


(** run_init's checked range from the arm, at chkmAX (U7's CHKM_R) *)
Lemma CHKM_R_F : forall c s m (sp : word) A n FRx, 0 <= n <= 2 ^ 40 ->
  ((bv_unsigned sp <= A /\ A + n + 16 <= UTOP)
   \/ (ffrR c s FRx /\ ffheldR c s m FRx /\ FRx <= A /\ A + n <= FRx + rta_ff_size - 8)) ->
  chkmR c s m sp A n.
Proof.
  intros c s m sp A n FRx HN [(H1 & H2)|((EF & _) & (EF2 & Σ0 & A0 & F0 & _) & H3 & H4)].
  - split; [lia|]. right. left. unfold USTACK_TOP, UTOP in *. lia.
  - split; [lia|]. right. right. right. subst FRx.
    split; [lia|]. split; [lia|]. intros Σ HA.
    rewrite (RGA.ART_fr_det_RTBA Σ Σ0 m HA A0), F0. left. reflexivity.
Qed.

(** ** the K bridges at the instance *)
Local Ltac rt_facts :=
  first [ exact RSA.AF_RTBA| exact RGA.AXF_RTBA| exact RGA.ART_fr_det_RTBA| exact KCS| exact ERRNS| exact RGA.KS_RTBA
        | exact RGA.KC_RTBA| exact RGA.K5_RTBA| exact RGA.KSH_RTBA| exact MALLC| exact MALLCH| exact FREEC
         | exact FREECH| exact MR_mat| exact MR_P| exact OPNJ| exact READJH| exact CLSJ| exact CHKOK
         | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtbaCmpA.rtba_icells_cmp
| exact RLA.ART_live_place_RTBA| exact LR.ART_live_disj_RTBA| exact RSA.ART_flag_place_RTBA
        | exact RLA.ART_live_ff_apart_RTBA| exact LR.ART_user_write_RTBA| exact LR.ARTM_ms_RTBA
        | exact RLV.rtba_shw| exact RLV.rtba_ic
        | (intros Σ m H; pose proof (RLV.rtba_ic Σ m H) as IC; tauto)
        | (intros Σ m f H S; exact (proj1 (proj2 (RSA.ART_flag_place_RTBA Σ m f H S))))
         | (intros; unfold cost_mchF, cost_mcpF, cost_opF, cost_rdF, cost_clF, cost_ffF, cost_scF, cost_mcmpF; lia)
| (intros; unfold RIK.cost_maAX; lia)
        | (intros; unfold RIK.need_maAX; lia)
        | (intros; unfold REK.cost_frAX; lia)
        | (cbv [STK.cstkA STK.fcstkA STK.fsstkA RT_STACK]; lia)
        | (cbv [STK.fcstkA RT_STACK]; cbv; lia) ].

Lemma MALLOCK_F : RtM2DefsJK.rta_malloc_specJK step nexit silent MR RTBA RMSA.reffA RMS.gaddr envR frameR STK.cstkA glkR
  RIK.cost_maAX RIK.need_maAX ffrR ffheldR.
Proof. eapply MKX.rta_malloc_AXJK; rt_facts. Qed.

Lemma FREEK_F : RtM2DefsJK.rta_free_specJK step nexit silent MR RTBA RMSA.reffA RMS.gaddr envR frameR STK.cstkA glkR
  REK.cost_frAX ffrR ffheldR.
Proof. eapply FKX.rta_free_AXJK; rt_facts. Qed.

Lemma MEMCHRK_F : RtM2FileDefsJK.rta_memchr_cspecJK step nexit silent MR RTBA RMS.gaddr envR frameR clientR STK.fcstkA
  glkR cost_mchF ffrR ffheldR.
Proof. eapply MCX.rta_memchr_AXJK; rt_facts. Qed.

Lemma MEMCPYK_F : RtM2FileDefsJK.rta_memcpy_cspecJK step nexit silent MR RTBA RMS.gaddr envR frameR clientR STK.fcstkA
  glkR cost_mcpF ffrR ffheldR.
Proof. eapply MPX.rta_memcpy_AXJK; rt_facts. Qed.

Lemma OPENK_F : RtM2FileDefsJK.rta_open_specJK step nexit silent MR RTBA RMSA.reffA RMS.gaddr envR frameR
  (fun _ => STK.fcstkA) glkR cost_opF.
Proof. eapply OPX.rta_open_AXJK; rt_facts. Qed.

Lemma READK_F : RtM2FileDefsJK.rta_read_specJK step nexit silent MR RTBA RMSA.reffA RMS.gaddr envR frameR
  (fun _ => STK.fcstkA) glkR cost_rdF.
Proof. eapply RDX.rta_read_AXJK; rt_facts. Qed.

Lemma CLOSEK_F : RtM2FileDefsJK.rta_close_specJK step nexit silent MR RTBA RMSA.reffA RMS.gaddr envR frameR
  (fun _ => STK.fcstkA) glkR cost_clF.
Proof. eapply CLX.rta_close_AXJK; rt_facts. Qed.

Lemma RUNINITK_F : RtM2MemDefsJK.rta_run_init_specJK step nexit silent MR RTBA RMSA.reffA zA RMS.gaddr envR frameR
  clientR STK.hstkA rcoreR rownR glkR RIK.cost_riAX RIK.need_riAX chkmR ffrR ffheldR.
Proof.
  exact (RIK.rta_run_init_KA step nexit silent MR MR_mat MR_P MALLC MALLCH cu u2win rt_cstatic KCS
           (DSK.dsrA_keep RMS.gptr RMS.gaddr) IRA.isrA IRA.isownA ISR_INITA IRA.isownA_iW IRA.isrA_keep IRA.isownA_len
           CHKM_MOVE).
Qed.

Lemma SDONEK_F : RtM2MemDefsJK.rta_stream_done_specJK step nexit silent MR RTBA RMSA.reffA zA RMS.gaddr envR frameR
  clientR STK.hstkA rcoreR rownR glkR cost_sdF ffrR ffheldR.
Proof.
  exact (SDK.rta_stream_done_KA step nexit silent MR MR_mat cu u2win rt_cstatic (DSK.dsrA_keep RMS.gptr RMS.gaddr)
           IRA.isrA IRA.isownA IRA.isrA_keep cost_sdF (fun _ _ _ _ _ => Z.le_refl 0)).
Qed.

Lemma RUNENDK_F : RtM2MemDefsJK.rta_run_end_specJK step nexit silent MR RTBA RMSA.reffA zA envR frameR clientR
  STK.hstkA rcoreR rownR glkR (REK.cost_reAX cu u2win IRA.isownA) ffrR ffheldR.
Proof.
  exact (REK.rta_run_end_KA step nexit silent MR MR_mat FREEC FREECH cu u2win rt_cstatic KCS
           (DSK.dsrA_keep RMS.gptr RMS.gaddr) IRA.isrA IRA.isownA IER.isrA_end IRA.isrA_keep).
Qed.

Lemma FSFREEK_F : RtM2FsEJK.rta_fsfree_specJKe RTBA envR frameR ffrR STK.fsstkA ffrelR ffcellsAX ffheldR glkR cost_ffF.
Proof. eapply FFX.rta_fsfree_AXJKe; rt_facts. Qed.

Lemma SHCLRK_F : RtM2FsEJK.rta_shclr_specJKe RTBA envR frameR clientR STK.fsstkA glkR cost_scF.
Proof. eapply SCX.rta_shclr_AXJKe; rt_facts. Qed.

(**            (v6): the file mode's bcmp at the instance (RtBcmpFAXJK) *)
Lemma MEMCMPK_F : RtM2FileDefsJK.rta_memcmp_fspecJK step nexit silent MR RTBA RMS.gaddr envR frameR clientR STK.cstkA
  glkR cost_mcmpF ffrR ffheldR UA_rt_entry_file.lffa_sys UA_rt_entry_file.lffa_proc.
Proof. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtBcmpFAXJK.rta_memcmp_fAXJK;
  rt_facts. Qed.

(**         (owner,     item 5): the errno cell's K spec at the instance (JK3's RtErrnoAXJK), in place of the former
    Section hypothesis ERRNOKX *)
Lemma ERRNOK_F : RtM2FileDefsJK.rta_errno_specJK step nexit silent MR RTBA RMS.gaddr envR frameR
  (fun _ => STK.fcstkA) glkR cost_erF DDF.ERRNO_A.
Proof. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtErrnoAXJK.errno_specJK_AX2; first
  [ rt_facts | (intros; unfold cost_erF; lia) ]. Qed.

(** the errno cell: a nonzero, 4-aligned int (RtM2FileJK's EA_OK at D_defs.ERRNO_A) *)
Lemma EA_OK_F : 0 < DDF.ERRNO_A /\ DDF.ERRNO_A mod 4 = 0 /\ DDF.ERRNO_A + 4 <= 2 ^ 64.
Proof. split; [| split]; [apply Z.ltb_lt| apply Z.eqb_eq| apply Z.leb_le]; vm_compute; reflexivity. Qed.

(** the two .rodata literals addressable at every envR state (RtM2FileLlitA.llit_env through envAX's ART) *)
Lemma LLIT_F : forall c s m O sp tp lo, envR c s m O sp tp lo ->
  acc psegs m UA_rt_entry_file.lffa_sys 3 /\ acc psegs m UA_rt_entry_file.lffa_proc 4.
Proof.
  apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM2FileLlitA.llit_env (St := St) envR).
  intros c s m O sp tp lo [B HB]. exists (fst B). exact (proj1 (RtbArA.art_rtba_rtb B m (proj1 HB))).
Qed.

(** ** the cost side *)
Lemma FSITE_F : forall (pl : rt_plan) (fuel : nat) (data : list Z),
  exists wC wL wP : Z, (0 <= wL <= wC) /\ 0 <= wP
    /\ wP + CT.CT_CALL + CT.CT_CALL + 2 * Z.of_nat fuel * wL + 25 * wC <= CT.fscost_tab CS.ri_bAX pl fuel data
    /\ (forall O, RIK.cost_maAX O RT_PIECE_MAX <= wC)
    /\ (forall O, RIK.cost_maAX O (rlen data + 1) <= wP)
    /\ (forall O1 O2 p n, REK.cost_frAX O1 O2 p n <= wC)
    /\ (forall O A c0, cost_mchF O A c0 data <= wC)
    /\ (forall O1 O2 p k off S, cost_mcpF O1 O2 p k off S data <= wC)
    /\ (forall O p k, cost_opF O p k data <= wC)
    /\ (forall O1 O2 b k fd want, 0 <= want <= RT_PIECE_MAX -> cost_rdF O1 O2 b k fd want <= wL)
    /\ (forall O fd, cost_clF O fd <= wC)
    /\ (forall O R PL, RIK.cost_riAX O pl R PL <= wC)
    /\ (forall O (r : mrun zA) R PL total, cost_sdF O r R PL total <= wC)
    /\ (forall O r R PL fin, REK.cost_reAX cu u2win IRA.isownA O r R PL fin <= wC)
    /\ 0 * RT_PIECE_MAX + 0 <= wL
    /\ (forall c0 O FF, cost_ffF c0 O FF <= wC)
    /\ (forall O A, cost_scF O A <= wC)
    /\ (forall O fd ST, cost_fsF O fd ST <= wC)
    /\ (forall O B, cost_gcF O B <= wC)
    /\ (forall O x, cost_erF O x <= wC)
    /\ (forall O A B xs ys, cost_mcmpF O A B xs ys <= wC).
Proof.
  intros pl fuel data.
  eapply CS.FSITE_of with (z := zA) (ri_b := CS.ri_bAX) (cost_rta_malloc_spec := RIK.cost_maAX)
            (cost_rta_free_spec := REK.cost_frAX) (cost_rta_memchr_cspec := cost_mchF)
            (cost_rta_memcpy_cspec := cost_mcpF) (cost_rta_open_spec := cost_opF) (cost_rta_read_spec := cost_rdF)
            (cost_rta_close_spec := cost_clF) (cost_rta_run_init_spec := RIK.cost_riAX)
            (cost_rta_stream_done_spec := cost_sdF)
            (cost_rta_run_end_spec := REK.cost_reAX cu u2win IRA.isownA)
            (cost_rta_fsfree_spec := cost_ffF) (cost_rta_shclr_spec := cost_scF)
            (cost_rta_fstat_spec := cost_fsF) (cost_rta_getcwd_spec := cost_gcF) (cost_rta_errno_spec := cost_erF)
            (cost_rta_memcmp_spec := cost_mcmpF)
            (rpb := 0) (rps := 0) (nmd := CT.CT_CALL) (rpmax := CT.CT_CALL).
  all: first
    [ reflexivity
    | lia
    | (intros O n Hn; exact (CS.HMA_AX n Hn))
    | exact CS.HRI_AX
    | (intros; unfold cost_sdF, CT.CT_CALL; lia)
    | (intros; exact (CS.HRE_AX _ _ cu u2win IRA.isownA _ _ _ _ _))
    | (intros; unfold cost_mchF, cost_mcpF, cost_opF, cost_rdF, cost_clF, cost_ffF, cost_scF, cost_fsF, cost_gcF, cost_erF,
         cost_mcmpF, REK.cost_frAX, CT.CT_CALL;
       lia)
    | (intros; cbv beta; unfold CT.CT_CALL; lia) ].
Qed.

Lemma dsownA_len_F : forall ds : zDS zA, (length (RDA.dsownA RMS.gptr ds) <= 5)%nat.
Proof. intros [[b|] t]; [destruct b as [[[[b0 b1] b2] b3] b4]|]; cbn; lia. Qed.

Lemma rown_len_F : forall r, (length (rownR r) <= 9)%nat.
Proof.
  intros r. unfold rown_c. rewrite !length_app. cbn [length].
  pose proof (dsownA_len_F (m_ds zA r)). pose proof (IRA.isownA_len (m_is zA r)). lia.
Qed.

(** r2: deflate_step's need on the file is the room the run's owned blocks leave; the run potential is dpot + ipot *)
Definition need_dsF (fd : Z) (eb : RMS.gptr) (Obs : list (RMS.gptr * Z)) (pl : rt_plan) (fuel : nat)
  (r : mrun zA) (R PL Q : Z) (p : list Z) (fl room : Z) (pb : RMS.gptr) (kb : Z) : Z :=
  CT.hneed_tab - 2 - Z.of_nat (length (rownR r)).
Definition rpotF (r : mrun zA) : Z := DAX.dpotF (snd (m_ds zA r)) + ipot (m_is zA r).

Lemma FNEED_F : forall (pl : rt_plan) (fuel : nat),
  (forall n, RIK.need_maAX [] n <= CT.hneed_tab)
  /\ (forall r n, Z.of_nat (length (rownR r)) + RIK.need_maAX (rownR r) n <= CT.hneed_tab)
  /\ (forall r p k n, 1 + Z.of_nat (length (rownR r)) + RIK.need_maAX ((p, k) :: rownR r) n <= CT.hneed_tab)
  /\ (forall R PL, RIK.need_riAX [] pl R PL <= CT.hneed_tab)
  /\ (forall fd eb Ob fuel' r R PL Q p fl room pb kb, (fuel' <= fuel)%nat ->
        2 + Z.of_nat (length (rownR r)) + need_dsF fd eb Ob pl fuel' r R PL Q p fl room pb kb <= CT.hneed_tab).
Proof.
  intros pl fuel. unfold RIK.need_maAX, RIK.need_riAX, need_dsF, CT.hneed_tab.
  split; [intros; lia|]. split; [intros r n; pose proof (rown_len_F r); lia|].
  split; [intros r p k n; pose proof (rown_len_F r); lia|]. split; [intros; lia|].
  intros; lia.
Qed.

(** ** r2: DSTEPFK from              's RtDStepFAXJK at rt_cstatic *)
(** DEFLATEK, the file form at rt_cstatic: RtcaDeflTop's file top via RTCA (A5EndA section 6's closing) *)
Lemma DEFLATEK_F : ZDJ.rta_deflate_spec_fileJK step nexit silent MR RTBA zA RMS.gaddr envR frameR clientR STK.zstkA
  (RDA.dsrA RMS.gptr RMS.gaddr) (RDA.dsownA RMS.gptr) glkR DAX.costF DAX.needF ffrR ffheldR RIA.cinpAX
  (fun ds : zDS zA => DAX.dpotF (snd ds)).
Proof.
  apply TOPC.rtba_deflate_file_AXJK_viaC;
    first [ exact MR_PC| exact MR_mat| exact RCA.rtca_art_facts| exact RGA.ART_fr_held_RTCA| exact STK.ZSTK_deflA
          | exact DPG.defl_pathgA4_dinvq6G| exact KCS| exact RGA.KS_RTCA| exact RGA.KC_RTCA| exact RGA.K5_RTCA
          | exact RGA.KSH_RTCA ].
Qed.

Lemma NPOT_F : forall fd eb Obs pl fuel r R PL Q p fl room pb kb fuel2 r2 MV2,
  Z.of_nat (length (rownR r2)) + (fun (_ : Z) (_ : RMS.gptr) => need_icf) fd eb Obs pl fuel2 r2 R PL MV2
  <= Z.of_nat (length (rownR r)) + need_dsF fd eb Obs pl fuel r R PL Q p fl room pb kb.
Proof. intros. cbv beta. unfold need_dsF. pose proof (NPOT52 Obs pl fuel2 r2 R PL MV2). lia. Qed.

Lemma DSTEPFK_F : forall (fd : Z) (eb : RMS.gptr),
  RtM2DStepFileDefsJK.rta_deflate_step_file_specJK step nexit silent MR RTBA RMSA.reffA zA RMS.gaddr envR frameR clientR
    STK.hstkA rcoreR rownR (fcmpA zA RMS.gaddr fd eb) [(eb, RT_PIECE_MAX)] glkR (need_dsF fd eb) ffrR ffheldR rpotF 0 0
    CT.CT_CALL.
Proof.
  intros fd eb.
  refine (DSFA.rta_deflate_step_file_AXJK_fcmp rt_cstatic step nexit silent MR MR_mat cu u2win IRA.isrA IRA.isownA
            IRA.isrA_keep STK.zstkA STK.hstkA STK.icstkA STK.HDS_A DAX.costF DAX.needF
            (fun ds : zDS zA => DAX.dpotF (snd ds)) (fun (_ : Z) (_ : RMS.gptr) => need_icf) ipot nmw DEFLATEK_F ICKF
            CT.CT_CALL HNW _ IP0 _ rpotF 0 0 CT.CT_CALL _ _ _ _ need_dsF NPOT_F fd eb).
  all: first [ (intros; unfold DAX.needF, CT.CT_CALL; lia) | (intros; unfold DAX.dpotF; lia)
             | (intros; unfold rpotF; reflexivity) | lia ].
Qed.

Lemma HRPOT_F : forall r, 0 <= rpotF r <= CT.CT_CALL.
Proof. intros r. unfold rpotF, DAX.dpotF. pose proof (IP0 (m_is zA r)). pose proof (IPB (m_is zA r)). lia. Qed.

(** ** MFK *)
Theorem m2_fileAX : M3D.m2_file_stmtJK step nexit silent MR RTBA RMSA.reffA zA envR frameR clientR STK.cstkA STK.hstkA
  STK.fcstkA STK.fsstkA ffrR ffrelR ffcellsAX ffheldR glkR (CT.fscost_tab CS.ri_bAX) CT.hneed_tab.
Proof using CE__ AR__ LAY rt_cstatic step nexit silent MR MR_mat cu u2win KCS ERRNS MR_P MR_PC MALLC MALLCH FREEC FREECH OPNJ READJH CLSJ CHKOK CHKM_MOVE need_icf ipot nmw ICKF HNW IP0 IPB NPOT52 FSTATKX GETCWDKX.
  eapply FJK.m2_fileJK with (rcore := rcoreR) (rown := rownR)
            (cost_rta_malloc_spec := RIK.cost_maAX) (need_rta_malloc_spec := RIK.need_maAX)
            (cost_rta_free_spec := REK.cost_frAX) (cost_rta_memchr_cspec := cost_mchF)
            (cost_rta_memcpy_cspec := cost_mcpF) (cost_rta_open_spec := cost_opF) (cost_rta_read_spec := cost_rdF)
            (cost_rta_close_spec := cost_clF) (cost_rta_run_init_spec := RIK.cost_riAX)
            (need_rta_run_init_spec := RIK.need_riAX) (cost_rta_stream_done_spec := cost_sdF)
            (cost_rta_run_end_spec := REK.cost_reAX cu u2win IRA.isownA)
            (need_rta_deflate_step_file_spec := need_dsF) (cost_rta_fsfree_spec := cost_ffF)
            (cost_rta_shclr_spec := cost_scF) (chkm := chkmR)
            (cost_rta_fstat_spec := cost_fsF) (cost_rta_getcwd_spec := cost_gcF) (cost_rta_errno_spec := cost_erF)
            (cost_rta_memcmp_spec := cost_mcmpF) (EA := DDF.ERRNO_A)
            (rpot := rpotF) (rpb := 0) (rps := 0) (nmd := CT.CT_CALL) (rpmax := CT.CT_CALL).
  all: first
    [ exact (LX.LF8_X rt_cstatic)| exact (LX.LF9_X rt_cstatic)| exact (LX.LAWS_X rt_cstatic)| exact LR.MON_RTBA
    | exact (LX.CLAWS_X rt_cstatic)| exact LX.L_cmono_X| exact (X2.L_cown_X2 rt_cstatic)| exact (LX.LSP_X rt_cstatic)
    | exact (LX.LSA_X rt_cstatic)| exact (X2.LSOWN_ff_X2 rt_cstatic)| exact (LX.LFP_X rt_cstatic)| exact LR.LFC_RTBA| exact LX.LSF_X
    | exact (X2.LSFREE_X2 rt_cstatic)| exact LX.LFF_X| exact (X2.LSO_X2 rt_cstatic)
    | exact (LR.RCX_A cu u2win (RDA.dsrA RMS.gptr RMS.gaddr) IRA.isrA (RDA.dsownA RMS.gptr) IRA.isownA
               (DSK.dsrA_keep RMS.gptr RMS.gaddr) IRA.isrA_keep)
    | exact (LR.RCE_A cu u2win (RDA.dsrA RMS.gptr RMS.gaddr) IRA.isrA)
    | exact (LR.ROE_A cu u2win (RDA.dsownA RMS.gptr) IRA.isownA)
    | exact (LR.RCC_AX cu u2win (RDA.dsrA RMS.gptr RMS.gaddr) IRA.isrA (RDA.dsownA RMS.gptr) IRA.isownA
               (DSK.dsrA_keep RMS.gptr RMS.gaddr) IRA.isrA_keep)
    | exact (LX.JLAWS_X rt_cstatic)| exact LR.LFREL_RTBA| exact LR.ARTM_ms_RTBA| exact MR_mat
    | exact (LX.GLK_MONO_X rt_cstatic)
    | exact HRPOT_F| (unfold CT.CT_CALL; lia)| lia
    | exact FSITE_F| exact FNEED_F| exact CHKM_R_F
    | exact MALLOCK_F| exact FREEK_F| exact MEMCHRK_F| exact MEMCPYK_F| exact OPENK_F| exact READK_F| exact CLOSEK_F
    | exact RUNINITK_F| exact SDONEK_F| exact RUNENDK_F| exact DSTEPFK_F| exact FSFREEK_F| exact SHCLRK_F
    | exact (X2.LOU_X2 rt_cstatic)| exact (X2.LA7_X2 rt_cstatic)
    | exact FSTATKX| exact GETCWDKX| exact ERRNOK_F| exact MEMCMPK_F| exact EA_OK_F| exact LLIT_F ].
Qed.
End M2FileAX.
