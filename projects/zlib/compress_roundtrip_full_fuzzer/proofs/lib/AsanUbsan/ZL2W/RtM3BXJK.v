(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtM3BXJK — M3 at the AX instance over the B RTBA (       ,           ;           s3,        s4b: the B twin
      of ZL2W/RtM3AXJK r2, with the cut and M3 types as constants from the start).  NEW.
    [m3BXJK]: RtM3DefsJKB.m3B_stmtJK at RT := W5E RtbArA's RTBA, e := RtMSpecA.reffA, z := RtMSpecA.rzc_specA cu u2win,
    the AX env / frame / client / fake-frame family at the B RTBA (RtEnvBX's envAX .. ffheldAX with W5BB slot5_B /
    flag5_B and W5E allowBA; the client statics abstract), link RtEnvBXLawsJK2.glk2, cin := RtDeflInpBX.cinpAX, the B
    stacks (W5E/RtStkA,        's            ), and g-residue's B cost table (RtCostTabBX: hcost_tab / mscost_tab /
    fscost_tab at run_init's budget [ri_bB], a Variable until RtCostSitesBX r2b names it).
    Proof: RtM3AJKB.m3BJK with MON := RtLawsRtbaB.MON_RTBA, JMEVT := RtLawsRtbaXB.JMEVT_X, glk_mono := GLK_MONO_X,
    PDS := RtGluePlan.plan_decode_suffix, HCOST / HW0 / HM0 / HF0 := RtCostTabBX's *_tab. The four K cuts are Section
    hypotheses, typed by the constants PCHK_T / MWK_T / MMK_T / MFK_T (each the B statement word for word); the cutters'
    theorems (       's RtPlanChainBX, unit-d's RtM2WholeBX,       's RtM2MemBX,        's RtM2FileBX) fill them by
    delta. No Module alias of a big library (an alias copies the library into this .vo). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes ubsan_halts.Lib.FP ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2W.RtM2Defs Core.ZL2W.RtM2MemDefs
  Core.ZL2W.RtM2ZDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtEnvB0
  AsanUbsan.ZL2W.RtEnvB5 AsanUbsan.ZL2W.RtEnvBX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMSpec Asan.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtGluePlan.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.RT_iface
  AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5BB.RT_B AsanUbsan.W5BB.RTB_flag.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5E.RtbArA AsanUbsan.W5E.RtbaSlotsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5E.RtStkA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtEnvBXLawsJK2
  AsanUbsan.ZL2W.RtDeflInpBX AsanUbsan.ZL2W.RtCostTabBX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtM3DefsPKB
  AsanUbsan.ZL2W.RtM3DefsJKB AsanUbsan.ZL2W.RtM3AJKB AsanUbsan.ZL2W.RtLawsRtbaB AsanUbsan.ZL2W.RtLawsRtbaXB.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* the body that zify_convert_to_euclidean_division_equations_flag has here comes from AsanUbsan/W5B/AS/AsanPlanSound.v
  *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Notation mem := (word -> option byte).

Section M3BX.
Context {CE__ : Ceiling.Ceiling} {AR__ : RtMSpecA.AsanRes} {LAY : AsanUbsan.W5B.A.RT_state.layoutA}.
Local Notation RTBA := (@W5E.RtbArA.RTBA CE__ AR__ LAY).
Local Notation St := ubsan_halts.Spec.Prog.PState.
Variable rt_cstatic : Z -> Prop.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> same_but_materialized mo mo' -> MR mm mo'.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Local Notation zA := (RtMSpecA.rzc_specA cu u2win).
(** run_init's budget at a plan (RtCostSitesBX r2b names it at             's run pair;       's MemBX ri_bB) *)
Variable ri_bB : rt_plan -> Z.

(** the B stacks: W5E/RtStkA (           ) *)
Local Notation cstk := W5E.RtStkA.cstkA.
Local Notation hstk := W5E.RtStkA.hstkA.
Local Notation fcstk := W5E.RtStkA.fcstkA.
Local Notation fsstk := W5E.RtStkA.fsstkA.

Local Notation envR := (envAX (St := St) Core.ZL2.RtMSpec.gaddr (AsanUbsan.W5B.A.RT_iface.rts RTBA)
  (AsanUbsan.W5B.A.RT_iface.ART RTBA) (AsanUbsan.W5B.A.RT_iface.rt_live RTBA) (AsanUbsan.W5B.A.RT_iface.rt_frames RTBA)
                         (AsanUbsan.W5B.A.RT_iface.rt_sp0 RTBA) (AsanUbsan.W5B.A.RT_iface.rt_ceil RTBA)
                           W5BB.RT_B.slot5_B rt_cstatic W5BB.RTB_flag.flag5_B W5E.RtbaSlotsA.allowBA).
Local Notation frameR := (frameAX (St := St)).
Local Notation clientR := (clientAX (St := St)).
Local Notation ffrR := (ffrAX (St := St)).
Local Notation ffreshR := (@ffreshAX St (AsanUbsan.W5B.A.RT_iface.rts RTBA) (AsanUbsan.W5B.A.RT_iface.ART RTBA)
  (AsanUbsan.W5B.A.RT_iface.rt_frames RTBA) W5BB.RT_B.ff5_B).
Local Notation ffrelR := (@ffrelAX St (AsanUbsan.W5B.A.RT_iface.rts RTBA) (AsanUbsan.W5B.A.RT_iface.ART RTBA)
  (AsanUbsan.W5B.A.RT_iface.rt_frames RTBA)).
Local Notation ffheldR := (ffheldAX (St := St) (AsanUbsan.W5B.A.RT_iface.rts RTBA) (AsanUbsan.W5B.A.RT_iface.ART RTBA)
  (AsanUbsan.W5B.A.RT_iface.rt_frames RTBA) W5BB.RTB_flag.flag5_B).
Local Notation glkR := (RtEnvBXLawsJK2.glk2 (St := St) RTBA Core.ZL2.RtMSpec.gaddr (AsanUbsan.W5B.A.RT_iface.ART RTBA)
  (AsanUbsan.W5B.A.RT_iface.rt_live RTBA) (AsanUbsan.W5B.A.RT_iface.rt_frames RTBA)
                         (AsanUbsan.W5B.A.RT_iface.rt_sp0 RTBA) (AsanUbsan.W5B.A.RT_iface.rt_ceil RTBA)
                           W5BB.RT_B.slot5_B rt_cstatic W5BB.RTB_flag.flag5_B W5E.RtbaSlotsA.allowBA).
(** the B cost table at run_init's budget *)
Local Notation hcostR := (RtCostTabBX.hcost_tab ri_bB).
Local Notation mscostR := (RtCostTabBX.mscost_tab ri_bB).
Local Notation fscostR := (RtCostTabBX.fscost_tab ri_bB).

(** the four B K cut types and M3's, as CONSTANTS at the instance (          s4b) *)
Definition PCHK_T : Prop := RtM3DefsPKB.plan_chain_stmtJKB step nexit silent MR RTBA envR frameR clientR fsstk ffrR
  ffreshR
  ffrelR ffcellsAX ffheldR glkR RtCostTabBX.pcost_tab RtDeflInpBX.cinpAX.
Definition MWK_T : Prop := RtM3DefsJKB.m2_whole_stmtJKB step nexit silent MR RTBA RtMSpecA.reffA zA envR frameR clientR
  cstk ffrR
  ffrelR ffcellsAX ffheldR glkR RtCostTabBX.wcost_tab RtCostTabBX.hneed_tab RtDeflInpBX.cinpAX.
Definition MMK_T : Prop := RtM3DefsJKB.m2_mem_stmtJKB step nexit silent MR RTBA RtMSpecA.reffA zA envR frameR clientR
  hstk fsstk ffrR
  ffrelR ffcellsAX ffheldR glkR mscostR RtCostTabBX.hneed_tab RtDeflInpBX.cinpAX.
Definition MFK_T : Prop := RtM3DefsJKB.m2_file_stmtJKB step nexit silent MR RTBA RtMSpecA.reffA zA envR frameR clientR
  cstk hstk
  fcstk fsstk ffrR ffrelR ffcellsAX ffheldR glkR fscostR RtCostTabBX.hneed_tab.
Definition M3_T : Prop := RtM3DefsJKB.m3B_stmtJK step nexit silent MR RTBA RtMSpecA.reffA zA envR frameR clientR cstk
  hstk fcstk
  fsstk ffrR ffreshR ffrelR ffcellsAX glkR hcostR RtCostTabBX.hneed_tab RtDeflInpBX.cinpAX.

(** the four B K cuts at the instance (        / unit-d /        /         prove them) *)
Hypothesis PCHK : PCHK_T.
Hypothesis MWK : MWK_T.
Hypothesis MMK : MMK_T.
Hypothesis MFK : MFK_T.

(** RtM3AJKB's [PDS], from RtGluePlan *)
Lemma PDS_BX : forall c, exists pre, c = pre ++ snd (plan_decode c).
Proof. intros c. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtGluePlan.plan_decode_suffix
  c). Qed.

Theorem m3BXJK : M3_T.
Proof using CE__ AR__ LAY rt_cstatic step nexit silent MR MR_mat cu u2win ri_bB PCHK MWK MMK MFK.
  exact (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtM3AJKB.m3BJK step nexit silent MR
    RTBA St Core.ZL2.RtMSpec.gptr rcX RtMSpecA.reffA zA
           envR frameR clientR cstk hstk fcstk fsstk ffrR ffreshR ffrelR ffcellsAX ffheldR glkR hcostR
             RtCostTabBX.pcost_tab
           RtCostTabBX.wcost_tab mscostR fscostR RtCostTabBX.hneed_tab RtDeflInpBX.cinpAX
           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtLawsRtbaB.MON_RTBA
           (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtLawsRtbaXB.JMEVT_X step nexit
             silent MR MR_mat)
           (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtLawsRtbaXB.GLK_MONO_X rt_cstatic)
             PDS_BX
           (RtCostTabBX.HCOST_tab ri_bB) RtCostTabBX.HW0_tab (RtCostTabBX.HM0_tab ri_bB) (RtCostTabBX.HF0_tab ri_bB)
           PCHK MWK MMK MFK).
Qed.
End M3BX.
