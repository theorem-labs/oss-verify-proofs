(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtM3AXJK — M3 at the AX instance over RTBA (       ,           ;           s3 /        s2, plan
                              ).  NEW.  r2a (       s4b +       ): no Module aliases (inlined by                                   ; an alias copies its library into this .vo).
    [m3AXJK]: RtM3DefsJK.m3A_stmtJK at RT := RTBA, e :=
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.reffA, z :=
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.rzc_specA cu u2win, the AX env / frame
      /
    client / fake-frame family at RTBA (      's RtLawsRtbaX notations, the client statics abstract), link
    RtEnvAXLawsJK2.glk2, cin := RtDeflInpAX.cinpAX, and g-residue's cost table (         hcost_tab / hneed_tab at
    ri_b := RtCostSitesAX.ri_bAX) - the M3 hypothesis of RtFuzzJAX (       l.122) at that instance.
    Proof: RtM3AJK.m3AJK with MON := RtLawsRtba.MON_RTBA, JMEVT := RtLawsRtbaX.JMEVT_X, glk_mono := GLK_MONO_X,
    PDS := RtGluePlan.plan_decode_suffix, HCOST / HW0 / HM0 / HF0 :=        's *_tab; the four K cuts are Section
    hypotheses here (PCHK / MWK / MMK / MFK), each discharged by its own AX text (RtPlanChainAX / RtM2WholeAX /
    RtM2MemAX / RtM2FileAX, the plan's texts 2-5). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.MState
  ubsan_halts.Lib.Mem ubsan_halts.Lib.Frame ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Exec Asan.Lib.ImageA Asan.Lib.RzCPS ubsan_halts.Lib.Ceiling.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtGluePlan.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.ZL2W.RtImageA Asan.ZL2W.RtKitA
  AsanOnly.ZL2W.RtM2ShA AsanOnly.ZL2W.RtM2FsA AsanOnly.ZL2W.RtEnvA0 AsanOnly.ZL2W.RtEnvA5 AsanOnly.ZL2W.RtEnvAX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2W.RtM2Defs Core.ZL2W.RtM2MemDefs
  AsanOnly.ZL2W.RtM2DefsA AsanOnly.ZL2W.RtM2MemDefsA AsanOnly.ZL2W.RtM3DefsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtEnvAXLawsJK2
  AsanOnly.ZL2W.RtM3DefsJK AsanOnly.ZL2W.RtM3AJK AsanOnly.ZL2W.RtDeflInpAX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtLawsRtba
  AsanOnly.ZL2W.RtLawsRtbaX AsanOnly.ZL2W.RtCostTabAX AsanOnly.ZL2W.RtCostSitesAX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.RtbArA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.RtbaSlotsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.RtStkA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Z_infl_defs_tac.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Z_infl_defs_tac.slia_W5N_P_Z_infl_defs. (* slia
  pin (        applier): winner W5N/P/Z_infl_defs.v *)
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageA.rta_psegs.

Section M3AX.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.AsanRes}
  {LAY : layoutA}.
Local Notation RTBA := (@RtbArA.RTBA CE__ AR__ LAY).
Local Notation St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Prog.PState.
Variable rt_cstatic : Z -> Prop.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Hypothesis MR_mat : forall mm mo mo', MR mm mo ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.AS.AsanAcct.same_but_materialized mo mo' ->
  MR mm mo'.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Local Notation zA := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.rzc_specA cu u2win).
(** the stack budgets:       's W5D.RtStkA (RtRunInitKA's K instances are stated at them) *)
Local Notation cstk := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtStkA.cstkA.
Local Notation hstk := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtStkA.hstkA.
Local Notation fcstk := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtStkA.fcstkA.
Local Notation fsstk := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtStkA.fsstkA.

Local Notation envR := (envAX (St := St) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr
  (rts RTBA) (ART RTBA) (rt_live RTBA) (rt_frames RTBA) (rt_sp0 RTBA)
                         (rt_ceil RTBA) slot5_B rt_cstatic flag5_B
                           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtbaSlotsA.allowBA).
Local Notation frameR := (frameAX (St := St)).
Local Notation clientR := (clientAX (St := St)).
Local Notation ffrR := (ffrAX (St := St)).
Local Notation ffreshR := (@ffreshAX St (rts RTBA) (ART RTBA) (rt_frames RTBA) ff5_B).
Local Notation ffrelR := (@ffrelAX St (rts RTBA) (ART RTBA) (rt_frames RTBA)).
Local Notation ffheldR := (ffheldAX (St := St) (rts RTBA) (ART RTBA) (rt_frames RTBA) flag5_B).
Local Notation glkR := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtEnvAXLawsJK2.glk2 (St
  := St) RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr (ART RTBA) (rt_live RTBA)
  (rt_frames RTBA) (rt_sp0 RTBA)
                         (rt_ceil RTBA) slot5_B rt_cstatic flag5_B
                           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtbaSlotsA.allowBA).
(**         at the AX run_init budget *)
Local Notation hcostR := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtCostTabAX.hcost_tab
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtCostSitesAX.ri_bAX).
Local Notation mscostR := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtCostTabAX.mscost_tab
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtCostSitesAX.ri_bAX).
Local Notation fscostR := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtCostTabAX.fscost_tab
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtCostSitesAX.ri_bAX).

(** r2 (          (a), the constant cure): the four K cut types and M3's are CONSTANTS at the instance, so a consumer
    that instantiates m3AXJK (or a cut theorem stated at its constant) substitutes into a few nodes, not into the
    statements' shared DAGs (measured: applying r1's m3AXJK to one cut made a 97 MB .vo). Each is the r1 text, word
    for word; [M3_T] unfolds to RtFuzzJAX's M3 hypothesis at this instance. *)
Definition PCHK_T : Prop :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM3DefsJK.plan_chain_stmtJK step nexit silent
  MR RTBA envR frameR clientR fsstk ffrR ffreshR ffrelR
  ffcellsAX ffheldR glkR OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtCostTabAX.pcost_tab
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtDeflInpAX.cinpAX.
Definition MWK_T : Prop :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM3DefsJK.m2_whole_stmtJK step nexit silent MR
  RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.reffA zA envR frameR clientR cstk ffrR
  ffrelR
  ffcellsAX ffheldR glkR OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtCostTabAX.wcost_tab
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtCostTabAX.hneed_tab
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtDeflInpAX.cinpAX.
Definition MMK_T : Prop :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM3DefsJK.m2_mem_stmtJK step nexit silent MR
  RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.reffA zA envR frameR clientR hstk
  fsstk ffrR
  ffrelR ffcellsAX ffheldR glkR mscostR
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtCostTabAX.hneed_tab
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtDeflInpAX.cinpAX.
Definition MFK_T : Prop :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM3DefsJK.m2_file_stmtJK step nexit silent MR
  RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.reffA zA envR frameR clientR cstk hstk
  fcstk
  fsstk ffrR ffrelR ffcellsAX ffheldR glkR fscostR
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtCostTabAX.hneed_tab.
Definition M3_T : Prop := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM3DefsJK.m3A_stmtJK
  step nexit silent MR RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.reffA zA envR
  frameR clientR cstk hstk fcstk fsstk
  ffrR ffreshR ffrelR ffcellsAX glkR hcostR
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtCostTabAX.hneed_tab
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtDeflInpAX.cinpAX.

(** the four K cuts at the instance (texts 2-5 of the plan prove them) *)
Hypothesis PCHK : PCHK_T.
Hypothesis MWK : MWK_T.
Hypothesis MMK : MMK_T.
Hypothesis MFK : MFK_T.

(** RtM3AJK's [PDS], from RtGluePlan *)
Lemma PDS_AX : forall c, exists pre, c = pre ++ snd (plan_decode c).
Proof. intros c. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtGluePlan.plan_decode_suffix
  c). Qed.

Theorem m3AXJK : M3_T.
Proof using CE__ AR__ LAY rt_cstatic step nexit silent MR MR_mat cu u2win PCHK MWK MMK MFK.
  exact (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM3AJK.m3AJK step nexit silent MR RTBA
    St OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr rcX
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.reffA zA envR frameR clientR cstk hstk
    fcstk fsstk
           ffrR ffreshR ffrelR ffcellsAX ffheldR glkR hcostR
             OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtCostTabAX.pcost_tab
             OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtCostTabAX.wcost_tab mscostR
             fscostR OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtCostTabAX.hneed_tab
           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtDeflInpAX.cinpAX
           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtba.MON_RTBA
             (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX.JMEVT_X step nexit
             silent MR MR_mat)
             (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX.GLK_MONO_X rt_cstatic)
             PDS_AX
           (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtCostTabAX.HCOST_tab
             OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtCostSitesAX.ri_bAX)
             (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtCostTabAX.HW0_tab)
             (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtCostTabAX.HM0_tab
             OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtCostSitesAX.ri_bAX)
             (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtCostTabAX.HF0_tab
             OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtCostSitesAX.ri_bAX)
           PCHK MWK MMK MFK).
Qed.
End M3AX.
