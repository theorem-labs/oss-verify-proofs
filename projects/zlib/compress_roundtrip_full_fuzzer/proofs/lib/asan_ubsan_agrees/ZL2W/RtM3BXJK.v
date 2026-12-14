(** * ZL2W.RtM3BXJK — M3 at the AX instance over the B RTBA (       ,           ;           s3,        s4b: the B twin
      of ZL2W/RtM3AXJK r2, with the cut and M3 types as constants from the start).  NEW.
    [m3BXJK]: RtM3DefsJKB.m3B_stmtJK at RT := W5E RtbArA's RTBA, e := RMSA.reffA, z := RMSA.rzc_specA cu u2win, the AX
    env / frame / client / fake-frame family at the B RTBA (RtEnvBX's envAX .. ffheldAX with W5BB slot5_B / flag5_B
    and W5E allowBA; the client statics abstract), link RtEnvBXLawsJK2.glk2, cin := RtDeflInpBX.cinpAX, the B stacks
    (W5E/RtStkA,        's            ), and g-residue's B cost table (RtCostTabBX: hcost_tab / mscost_tab / fscost_tab
    at run_init's budget [ri_bB], a Variable until RtCostSitesBX r2b names it).
    Proof: RtM3AJKB.m3BJK with MON := RtLawsRtbaB.MON_RTBA, JMEVT := RtLawsRtbaXB.JMEVT_X, glk_mono := GLK_MONO_X,
    PDS := RtGluePlan.plan_decode_suffix, HCOST / HW0 / HM0 / HF0 := RtCostTabBX's *_tab. The four K cuts are Section
    hypotheses, typed by the constants PCHK_T / MWK_T / MMK_T / MFK_T (each the B statement word for word); the cutters'
    theorems (       's RtPlanChainBX, unit-d's RtM2WholeBX,       's RtM2MemBX,        's RtM2FileBX) fill them by
    delta. No Module alias of a big library (an alias copies the library into this .vo). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS Require Import AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac Arr Bytes FP ITree Nodes RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop plain_halts.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Gz.GzDefs asan_ubsan_agrees.Gz.GzRel asan_ubsan_agrees.Gz.GzContracts asan_ubsan_agrees.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtM2Defs RtM2MemDefs RtM2ZDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtEnvB0 RtEnvB5 RtEnvBX.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtGluePlan.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_state.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RT_B OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RTB_flag.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbArA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaSlotsA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtEnvBXLawsJK2 RtDeflInpBX RtCostTabBX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtM3DefsPKB RtM3DefsJKB RtM3AJKB RtLawsRtbaB RtLawsRtbaXB.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** small definition modules only (each well under 1 MB); everything else by its full path *)
Module RMS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.
Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Module PRG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Prog.
Module RI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Module LAYm := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_state.
Module RTBm := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RT_B.
Module RTBF := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RTB_flag.
Module RBA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbArA.
Module RSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaSlotsA.
Module STK := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.
Module J := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtEnvBXLawsJK2.
Module RIA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflInpBX.
Module CT := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostTabBX.
Module PKB := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM3DefsPKB.
Module M3D := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM3DefsJKB.
Local Notation mem := (word -> option byte).

Section M3BX.
Context {CE__ : Ceiling.Ceiling} {AR__ : RMSA.AsanRes} {LAY : LAYm.layoutA}.
Local Notation RTBA := (@RBA.RTBA CE__ AR__ LAY).
Local Notation St := PRG.PState.
Variable rt_cstatic : Z -> Prop.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> same_but_materialized mo mo' -> MR mm mo'.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Local Notation zA := (RMSA.rzc_specA cu u2win).
(** run_init's budget at a plan (RtCostSitesBX r2b names it at             's run pair;       's MemBX ri_bB) *)
Variable ri_bB : rt_plan -> Z.

(** the B stacks: W5E/RtStkA (           ) *)
Local Notation cstk := STK.cstkA.
Local Notation hstk := STK.hstkA.
Local Notation fcstk := STK.fcstkA.
Local Notation fsstk := STK.fsstkA.

Local Notation envR := (envAX (St := St) RMS.gaddr (RI.rts RTBA) (RI.ART RTBA) (RI.rt_live RTBA) (RI.rt_frames RTBA)
                         (RI.rt_sp0 RTBA) (RI.rt_ceil RTBA) RTBm.slot5_B rt_cstatic RTBF.flag5_B RSA.allowBA).
Local Notation frameR := (frameAX (St := St)).
Local Notation clientR := (clientAX (St := St)).
Local Notation ffrR := (ffrAX (St := St)).
Local Notation ffreshR := (@ffreshAX St (RI.rts RTBA) (RI.ART RTBA) (RI.rt_frames RTBA) RTBm.ff5_B).
Local Notation ffrelR := (@ffrelAX St (RI.rts RTBA) (RI.ART RTBA) (RI.rt_frames RTBA)).
Local Notation ffheldR := (ffheldAX (St := St) (RI.rts RTBA) (RI.ART RTBA) (RI.rt_frames RTBA) RTBF.flag5_B).
Local Notation glkR := (J.glk2 (St := St) RTBA RMS.gaddr (RI.ART RTBA) (RI.rt_live RTBA) (RI.rt_frames RTBA)
                         (RI.rt_sp0 RTBA) (RI.rt_ceil RTBA) RTBm.slot5_B rt_cstatic RTBF.flag5_B RSA.allowBA).
(** the B cost table at run_init's budget *)
Local Notation hcostR := (CT.hcost_tab ri_bB).
Local Notation mscostR := (CT.mscost_tab ri_bB).
Local Notation fscostR := (CT.fscost_tab ri_bB).

(** the four B K cut types and M3's, as CONSTANTS at the instance (          s4b) *)
Definition PCHK_T : Prop := PKB.plan_chain_stmtJKB step nexit silent MR RTBA envR frameR clientR fsstk ffrR ffreshR
  ffrelR ffcellsAX ffheldR glkR CT.pcost_tab RIA.cinpAX.
Definition MWK_T : Prop := M3D.m2_whole_stmtJKB step nexit silent MR RTBA RMSA.reffA zA envR frameR clientR cstk ffrR
  ffrelR ffcellsAX ffheldR glkR CT.wcost_tab CT.hneed_tab RIA.cinpAX.
Definition MMK_T : Prop := M3D.m2_mem_stmtJKB step nexit silent MR RTBA RMSA.reffA zA envR frameR clientR hstk fsstk ffrR
  ffrelR ffcellsAX ffheldR glkR mscostR CT.hneed_tab RIA.cinpAX.
Definition MFK_T : Prop := M3D.m2_file_stmtJKB step nexit silent MR RTBA RMSA.reffA zA envR frameR clientR cstk hstk
  fcstk fsstk ffrR ffrelR ffcellsAX ffheldR glkR fscostR CT.hneed_tab.
Definition M3_T : Prop := M3D.m3B_stmtJK step nexit silent MR RTBA RMSA.reffA zA envR frameR clientR cstk hstk fcstk
  fsstk ffrR ffreshR ffrelR ffcellsAX glkR hcostR CT.hneed_tab RIA.cinpAX.

(** the four B K cuts at the instance (        / unit-d /        /         prove them) *)
Hypothesis PCHK : PCHK_T.
Hypothesis MWK : MWK_T.
Hypothesis MMK : MMK_T.
Hypothesis MFK : MFK_T.

(** RtM3AJKB's [PDS], from RtGluePlan *)
Lemma PDS_BX : forall c, exists pre, c = pre ++ snd (plan_decode c).
Proof. intros c. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtGluePlan.plan_decode_suffix c). Qed.

Theorem m3BXJK : M3_T.
Proof using CE__ AR__ LAY rt_cstatic step nexit silent MR MR_mat cu u2win ri_bB PCHK MWK MMK MFK.
  exact (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM3AJKB.m3BJK step nexit silent MR RTBA St RMS.gptr rcX RMSA.reffA zA
           envR frameR clientR cstk hstk fcstk fsstk ffrR ffreshR ffrelR ffcellsAX ffheldR glkR hcostR CT.pcost_tab
           CT.wcost_tab mscostR fscostR CT.hneed_tab RIA.cinpAX
           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLawsRtbaB.MON_RTBA
           (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLawsRtbaXB.JMEVT_X step nexit silent MR MR_mat)
           (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLawsRtbaXB.GLK_MONO_X rt_cstatic) PDS_BX
           (CT.HCOST_tab ri_bB) CT.HW0_tab (CT.HM0_tab ri_bB) (CT.HF0_tab ri_bB)
           PCHK MWK MMK MFK).
Qed.
End M3BX.
