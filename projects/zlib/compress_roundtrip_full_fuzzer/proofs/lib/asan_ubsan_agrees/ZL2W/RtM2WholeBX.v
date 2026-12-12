(** * ZL2W.RtM2WholeBX — U8's whole-mode K cut at the B AX instance over the W5E RTBA (unit-d,           ;          
      s3b /            the B twin of        's                          , text 3 of the B M3-at-AX assembly).  NEW.
      DRAFT r1: the B instance texts that exist nowhere packaged are NAMED Section hypotheses (prefix NW_), each with
      its owner below; each is closed by [exact] when its text lands, and the statement does not change.
      r2 (unit-d,          ): the premise-closing edition. Every NW_ row whose discharger is packaged is now a Section
      [Let] / Lemma proved by it (the type-check is the fit): the 22 laws by        's         (RtLawsRtbaXB / X2B at
      the abstract rt_cstatic, RtLawsRtbaB for the env-free ones), the stacks by W5E/RtStkA.cstkA (       ; cstkB is
      now that table, as        's RtM3BXJK.MWK_T has it), NW_ARTVSH0 by         's RtVsh0B, NW_AFCMP by         's
      RtbaCmpA, NW_HZB / NW_HU2 by          's RtCostSitesBX HZB_BX / HU2_BX. Left NAMED: NW_HC2 (ctabbx r2b's HC2_BX),
      and the A twin's six (MR_mat, KCS, MALLCH, FREECH, HC2J, HU2J), as        's RtM2WholeAX has them.
    [m2_wholeBX]: RtM3DefsJKB.m2_whole_stmtJKB at the B instance (W5E RtbArA's RTBA; RtEnvBX's envAX .. ffheldAX with
      W5BB's slot5_B / flag5_B and W5E RtbaSlotsA's allowBA; pc-inflate's RtEnvBXLawsJK2.glk2; the client statics
      abstract), e := RtMSpecA.reffA, z := RtMSpecA.rzc_specA cu u2win (both binary-independent, as at A),
      wcost := g-residue's RtCostTabBX.wcost_tab, hneed := hneed_tab, cin :=             's RtDeflInpBX.cinpAX, and the
      callee stack table [cstkB] a Variable (the B stacks: W5E RtStkA,        's B export spec).
    Proof:        's RtM2WholeJKB.m2_wholeJKB (               ) with
    - the six K bridges at B, each proved here at RTBA (       's pattern: [eapply bridge; rt_facts]):
      bound (unit-d's RtBoundKBX,               ; cost 0), malloc / free (            's RtMallocKBX / RtFreeKBX,
               ; the A costs mcost n / need 1 / 0, defined here as at RtRunInitKA / RtRunEndKA), compress2 /
      uncompress2 (            's RtC2BXJK / RtU2BXJK,           , at their c2_costAX .. u2_needAX; uncompress2 through
      RtU2SpecHB's iff), memcmp (unit-d's RtBcmpBXJK,               ; cost 0);
    - the W5E instance facts that exist: RtbaSlotsA (AF_RTBA, ART_flag_place_RTBA), RtcGlueA (AXF / KS / KC / K5 / KSH /
      ART_fr_det at RTBA), RtbaLawsA (ART_live_place_RTBA),           's RtbaLiftV B (                   rtba_ic /
      rtba_shw);
    - WSITE := g-residue's RtCostSitesBX.WSITE_of (         ), its malloc / free / bound / memcmp site bounds proved
      here, WS0 := WS0_of, WNEED by unfolding (needs 1 / 5 / 3 against 54).
    Section hypotheses (r1; r2's are the A twin's six and NW_HC2, see the r2 note above): the A twin's six (MR_mat,
    KCS, MALLCH, FREECH, HC2J, HU2J; at B:       's W5E MallocCoreJch / FreeCoreJch, RtC2JSB / RtU2JSB), and the
    NAMED B premises:
    - NW_LF8 .. NW_LA7 (22): the B instance laws,        's RtLawsRtbaB / RtLawsRtbaXB / RtLawsRtbaX2B (DEV r3);
    - NW_ARTVSH0: the instance's empty virtual shadow (A: RtVsh0A.ART_vsh0_RTBA), no B twin yet;
    - NW_AFCMP: memcmp's interceptor cells (A: W5D/RtbaCmpA),        's r-cmp at B +           's W5E RtbaCmpA;
    - NW_MSTK / NW_FSTK / NW_C2STK / NW_U2STK / NW_CMSTK: the B stack depths (A: W5D/RtStkA),        's B export spec;
    - NW_HZB / NW_HC2 / NW_HU2: the cost table's section 2 at B (A: RtCostSitesAX HZB_AX / HC2_AX / HU2_AX),
      g-residue's ctabbx r2. *)

Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.SliaPin.S_W5R_P_Z_dkitG.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
(* RtM2WholeJKB's imports, word for word, so the law hypotheses read as its Section hypotheses do *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS Require Import AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac Arr Bytes FP ITree Nodes RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop plain_halts.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Gz.GzDefs asan_ubsan_agrees.Gz.GzRel asan_ubsan_agrees.Gz.GzContracts asan_ubsan_agrees.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtM2KitB RtM2KitB2 RtM2KitB3 UB_rt_entry_mem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtImageB RtKitB RtKitB2 U_rt_entry_plan UB_run_end
  UB_rt_piece UB_rt_settings_decode UB_rt_entry_plan RtM2Defs RtM2MemDefs RtM2ShB RtM2DefsB
  RtM2MemDefsB RtM2FsB RtM3DefsPB RtM3DefsB RtM2PcbB UB_rt_plan_chainB0 UB_rt_alloc.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require U_rt_plan_chain U_cells_conv.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJAProofs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require GzCallJB RtEnvLawsJB RtEnvLawsJ2B RtShomeB RtM2DefsJKB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtM2FsFFB RtHarnCfB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtM3DefsPKB RtM3DefsJKB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2WKitB.
(* the B instance *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtEnvB0 RtEnvB5 RtEnvBX.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_state OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zc_iface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_consts OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_qck.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_memcpyw OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_memsetw.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_memchrw OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_strnlenw.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_m2s OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.N_cmpw.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RT_B OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RTB_flag.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbArA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaSlotsA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaLawsA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcGlueA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaLiftV.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.MallocCoreJch OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.FreeCoreJch.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtEnvBXLawsJK2 RtDeflInpBX RtCostTabBX RtCostSitesBX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtM2WholeJKB RtBoundKBX RtMallocKBX RtFreeKBX RtC2BXJK RtU2BXJK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtBcmpBXJK RtC2JSB RtU2JSB RtU2SpecHB.
(* r2: the dischargers *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtLawsRtbaB RtLawsRtbaXB RtLawsRtbaX2B RtVsh0B.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaCmpA.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.SliaPin.S_W5R_P_Z_dkitG.slia_W5R_P_Z_dkitG. (* slia pin (        applier): winner W5R/P/Z_dkitG.v *)
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Module RMS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.
Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Module PRG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Prog.
Module RI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Module LAYm := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_state.
Module ZC := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zc_iface.
Module IC0 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_consts.
Module IQK := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_qck.
Module IMC := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_memcpyw.
Module IMS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_memsetw.
Module IMH := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_memchrw.
Module ISN := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_strnlenw.
Module RM2S := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_m2s.
Module NCW := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.N_cmpw.
Module RTBm := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RT_B.
Module RTBF := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RTB_flag.
Module RBA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbArA.
Module RSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaSlotsA.
Module RLA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaLawsA.
Module RGA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcGlueA.
Module RLV := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaLiftV.
Module MCH := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.MallocCoreJch.
Module FCH := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.FreeCoreJch.
Module J := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtEnvBXLawsJK2.
Module RIA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflInpBX.
Module CT := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostTabBX.
Module CS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostSitesBX.
Module M3D := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM3DefsJKB.
Module DJK := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2DefsJKB.
Module WJB := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2WholeJKB.
Module BKX := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtBoundKBX.
Module MKX := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtMallocKBX.
Module FKX := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtFreeKBX.
Module C2X := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtC2BXJK.
Module U2X := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtU2BXJK.
Module BCX := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtBcmpBXJK.
Module C2S := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtC2JSB.
Module U2J0 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtU2JSB.
Module U2H := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtU2SpecHB.
Module LRB := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLawsRtbaB.
Module LRX := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLawsRtbaXB.
Module LRX2 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLawsRtbaX2B.
Module VSH := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtVsh0B.
Module RCA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaCmpA.
Module STK := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.
Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageB.rtb_psegs.

(** the B callee costs (bound / memcmp 0 as RtM2WholeAX's; malloc / free as RtRunInitKA's cost_maAX / need_maAX and
    RtRunEndKA's cost_frAX, the same bodies, defined here so WholeBX does not wait on the B run pair) *)
Definition bd_cost0 (O : list (RMS.gptr * Z)) (len : Z) : Z := 0.
Definition cm_cost0 (O : list (RMS.gptr * Z)) (A B : Z) (xs ys : list Z) : Z := 0.
Definition ma_costBX (O : list (RMS.gptr * Z)) (n : Z) : Z := RI.mcost n.
Definition ma_needBX (O : list (RMS.gptr * Z)) (n : Z) : Z := 1.
Definition fr_costBX (O1 O2 : list (RMS.gptr * Z)) (p : RMS.gptr) (n : Z) : Z := 0.

Lemma mcost_nnB : forall n, 0 <= RI.mcost n.
Proof. intros n. unfold RI.mcost. destruct (Z.leb_spec n 64512); lia. Qed.

Section WholeBX.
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
(** the client statics are static (      's KCS) *)
Hypothesis KCS : forall a, rt_cstatic a -> RI.client_static a.
(** the malloc / free cores in chain form (      's W5E relocations,         ) *)
Hypothesis MALLCH : MCH.malloc_coreJch step nexit silent MR RTBA PRG.ps_so RMSA.a_malloc_k.
Hypothesis FREECH : FCH.free_coreJch step nexit silent MR RTBA PRG.ps_so RMSA.a_free_k.
(** compress2's and uncompress2's J statements at RTBA (            's RtC2JSB / RtU2JSB) *)
Hypothesis HC2J : C2S.compress2_JStmt step nexit silent MR RTBA cu u2win.
Hypothesis HU2J : U2J0.uncompress2_JMstmtF step nexit silent MR RTBA cu u2win.

Local Notation envR := (envAX (St := St) RMS.gaddr (RI.rts RTBA) (RI.ART RTBA) (RI.rt_live RTBA) (RI.rt_frames RTBA)
                         (RI.rt_sp0 RTBA) (RI.rt_ceil RTBA) RTBm.slot5_B rt_cstatic RTBF.flag5_B RSA.allowBA).
Local Notation frameR := (frameAX (St := St)).
Local Notation clientR := (clientAX (St := St)).
Local Notation ffrR := (ffrAX (St := St)).
Local Notation ffrelR := (@ffrelAX St (RI.rts RTBA) (RI.ART RTBA) (RI.rt_frames RTBA)).
Local Notation ffheldR := (ffheldAX (St := St) (RI.rts RTBA) (RI.ART RTBA) (RI.rt_frames RTBA) RTBF.flag5_B).
Local Notation glkR := (J.glk2 (St := St) RTBA RMS.gaddr (RI.ART RTBA) (RI.rt_live RTBA) (RI.rt_frames RTBA)
                         (RI.rt_sp0 RTBA) (RI.rt_ceil RTBA) RTBm.slot5_B rt_cstatic RTBF.flag5_B RSA.allowBA).

(** r2: the callee stack table is W5E/RtStkA's cstkA (       ), and its five depths hold by value *)
Local Notation cstkB := STK.cstkA.
Lemma NW_MSTK : RI.RT_STACK <= cstkB RCMalloc.
Proof. exact STK.MSTK_B. Qed.
Lemma NW_FSTK : RI.RT_STACK <= cstkB RCFree.
Proof. exact STK.FSTK_B. Qed.
Lemma NW_C2STK : C2S.ZC2J_STACK <= cstkB RCCompress2.
Proof. first [exact STK.C2STK_B| (apply Z.leb_le; vm_compute; reflexivity)]. Qed.
Lemma NW_U2STK : ZC.ZHC_WRAP_STACK <= cstkB RCUncompress2.
Proof. exact STK.U2STK_B. Qed.
Lemma NW_CMSTK : 4640 <= cstkB RCMemcmp.
Proof. exact STK.CMSTK_B. Qed.

(** r2: the instance laws, RtM2WholeJKB's Section hypotheses at the instance, each proved by        's B twins
    (         RtLawsRtbaXB / X2B at the abstract rt_cstatic; RtLawsRtbaB for the laws that read no env; a law whose
    statement and proof read no env is applied without rt_cstatic) *)
Let NW_LF8 : law_ffheld_frame envR frameR ffcellsAX ffheldR := LRX.LF8_X rt_cstatic.
Let NW_LF9 : law_ffcells_apart envR clientR ffrR ffcellsAX := LRX.LF9_X rt_cstatic.
Let NW_LAWS : env_laws psegs RMS.gaddr envR frameR clientR := LRX.LAWS_X rt_cstatic.
Let NW_MON : rt_eff_spec_monad RMSA.reffA := LRB.MON_RTBA.
Let NW_LCMONO : forall c s sp sp' a n,
  clientR c s sp a n -> bv_unsigned sp' <= bv_unsigned sp -> clientR c s sp' a n := LRX.L_cmono_X.
Let NW_LCOWN : forall c s0 s m O (sp : word) tp lo (fp : word) A n,
  envR c s0 m O sp tp lo -> bv_unsigned fp <= A -> A + n <= bv_unsigned sp -> clientR c s fp A n := LRX2.L_cown_X2 rt_cstatic.
Let NW_LSP : law_sha_place envR clientR := LRX.LSP_X rt_cstatic.
Let NW_LSA : law_sha_apart envR clientR := LRX.LSA_X rt_cstatic.
Let NW_LSOWN : RtM2FsFFB.law_sha_own_ff envR frameR ffrR := LRX2.LSOWN_ff_X2 rt_cstatic.
Let NW_LFP : law_ff_place envR ffrR := LRX.LFP_X rt_cstatic.
Let NW_LFC : law_ff_client clientR ffrR := LRB.LFC_RTBA.
Let NW_JLAWS : forall k R, RtEnvLawsJ2B.env_lawsJ2 RTBA RMS.gaddr envR clientR ffrR (glkR k R) := LRX.JLAWS_X rt_cstatic.
Let NW_LFREL : forall s : St, exists m, ~ ffrelR s m := LRB.LFREL_RTBA.
Let NW_ARTM : forall Σ, mat_stable (RI.ARTM RTBA Σ) := LRB.ARTM_ms_RTBA.
Let NW_GLKMONO : forall k k' R Σ c s m O sp tp lo, k' <= k -> glkR k R Σ c s m O sp tp lo ->
  glkR k' R Σ c s m O sp tp lo := LRX.GLK_MONO_X rt_cstatic.
Let NW_CLAWS : client_laws envR frameR clientR := LRX.CLAWS_X rt_cstatic.
Let NW_LSF : law_sha_frame frameR clientR := LRX.LSF_X.
Let NW_LSFREE : law_sha_free envR frameR := LRX2.LSFREE_X2 rt_cstatic.
Let NW_LSO : law_sha_owned RMS.gaddr envR := LRX2.LSO_X2 rt_cstatic.
Let NW_LSE : law_sha_env envR := LRX.LSE_X rt_cstatic.
Let NW_LFF : law_ff_frame frameR ffrR := LRX.LFF_X.
Let NW_LA7 : law_sha_own_apart RMS.gaddr envR clientR := LRX2.LA7_X2 rt_cstatic.

(** r2: the instance's virtual shadow is empty (        's RtVsh0B) *)
Let NW_ARTVSH0 : forall (Σ : RI.rts RTBA) (m : mem), RI.ART RTBA Σ m -> RI.rt_vsh RTBA Σ = [] := VSH.ART_vsh0_RTBA.
(** r2: memcmp's interceptor cells (        's W5E RtbaCmpA) *)
Let NW_AFCMP : forall Σ m, RI.ART RTBA Σ m -> NCW.icells_cmp m := RCA.rtba_icells_cmp.

(** the cost table's section 2 at B (A: RtCostSitesAX's HZB_AX / HC2_AX / HU2_AX), stated as RtCostSitesBX's HZB /
    HC2 / HU2 at this instance's model and costs.  r2: HZB / HU2 by          's HZB_BX / HU2_BX; NW_HC2 stays NAMED
    (ctabbx r2b's HC2_BX) *)
Lemma NW_HZB : forall n, 0 <= n <= RT_INPUT_CAP -> 0 <= zc_bound zA n <= RT_INPUT_CAP + 2 ^ 17.
Proof. intros n H. exact (CS.HZB_BX _ _ cu u2win n H). Qed.
Hypothesis NW_HC2 : forall (pl : rt_plan) (data : list Z) (p : RMS.gptr) (L Src : Z), rlen data <= RT_INPUT_CAP ->
  C2X.c2_costAX [] [] p (zc_bound zA (Z.of_nat (length data))) L Src (s_level (p_set pl)) data <= CT.CT_CALL.
Lemma NW_HU2 : forall (data : list Z) (q p : RMS.gptr) (L1 L2 : Z) (cb : list Z), rlen data <= RT_INPUT_CAP ->
  Z.of_nat (length cb) <= zc_bound zA (Z.of_nat (length data)) ->
  U2X.u2_costAX [] [] [] q p (if Z.of_nat (length data) =? 0 then 1 else Z.of_nat (length data))
    (zc_bound zA (Z.of_nat (length data))) (Z.of_nat (length data)) L1 L2 cb <= CT.CT_BIG.
Proof. intros data q p L1 L2 cb H1 H2. unfold U2X.u2_costAX. exact (CS.HU2_BX _ _ cu u2win data cb H1 H2). Qed.

Local Ltac rt_facts :=
  first [ exact RSA.AF_RTBA| exact RGA.AXF_RTBA| exact RGA.ART_fr_det_RTBA| exact KCS| exact RGA.KS_RTBA
        | exact RGA.KC_RTBA| exact RGA.K5_RTBA| exact RGA.KSH_RTBA| exact MALLCH| exact FREECH| exact MR_mat
        | exact HC2J| exact HU2J| exact NW_ARTM| exact RLA.ART_live_place_RTBA
        | exact NW_ARTVSH0| exact NW_AFCMP| exact RLV.rtba_shw
        | exact NW_MSTK| exact NW_FSTK| exact NW_C2STK| exact NW_U2STK| exact NW_CMSTK
        | (intros Σ m f H S; exact (proj1 (proj2 (RSA.ART_flag_place_RTBA Σ m f H S))))
        | (intros Σ m H; pose proof (RLV.rtba_ic Σ m H) as IC; tauto)
        | (intros; unfold bd_cost0, cm_cost0, ma_costBX, ma_needBX, fr_costBX; lia)
        | (intros; apply mcost_nnB) ].

Lemma BOUNDK_W : DJK.rta_bound_specJK step nexit silent MR RTBA zA RMS.gaddr envR frameR cstkB glkR bd_cost0.
Proof. eapply BKX.rta_bound_AXJK; rt_facts. Qed.

Lemma MALLOCK_W : DJK.rta_malloc_specJK step nexit silent MR RTBA RMSA.reffA RMS.gaddr envR frameR cstkB glkR
  ma_costBX ma_needBX ffrR ffheldR.
Proof. eapply MKX.rta_malloc_AXJK; rt_facts. Qed.

Lemma FREEK_W : DJK.rta_free_specJK step nexit silent MR RTBA RMSA.reffA RMS.gaddr envR frameR cstkB glkR
  fr_costBX ffrR ffheldR.
Proof. eapply FKX.rta_free_AXJK; rt_facts. Qed.

Lemma COMPRESS2K_W : DJK.rta_compress2_specJK step nexit silent MR RTBA zA RMS.gaddr envR frameR clientR cstkB glkR
  C2X.c2_costAX C2X.c2_needAX RIA.cinpAX ffrR ffheldR.
Proof. eapply C2X.rta_compress2_AXJK; rt_facts. Qed.

Lemma UNCOMPRESS2K_W : DJK.rta_uncompress2_specJK step nexit silent MR RTBA zA RMS.gaddr envR frameR clientR cstkB
  glkR U2X.u2_costAX U2X.u2_needAX ffrR ffheldR.
Proof. apply U2H.rta_uncompress2_specJKh_iff_ksfix. eapply U2X.rta_uncompress2_AXJK; rt_facts. Qed.

Lemma MEMCMPK_W : DJK.rta_memcmp_specJK step nexit silent MR RTBA RMS.gaddr envR frameR clientR cstkB glkR cm_cost0
  ffrR ffheldR.
Proof. eapply BCX.rta_memcmp_AXJK; rt_facts. Qed.

(** WSITE_of's site premises at the B costs (          section 1): malloc by CT.mcost_le_MB, free / bound / memcmp at
    0, zc_bound / compress2 / uncompress2 the NAMED section-2 premises *)
Local Ltac ws_facts :=
  first [ (intros O n N; unfold ma_costBX; apply CT.mcost_le_MB; lia)
        | (intros; unfold fr_costBX, CT.CT_CALL; lia)
        | (intros; unfold bd_cost0, CT.CT_CALL; lia)
        | (intros; unfold cm_cost0, CT.CT_CALL; lia)
        | exact NW_HZB
        | exact NW_HC2
        | exact NW_HU2 ].

Theorem m2_wholeBX : M3D.m2_whole_stmtJKB step nexit silent MR RTBA RMSA.reffA zA envR frameR clientR cstkB ffrR
  ffrelR ffcellsAX ffheldR glkR CT.wcost_tab CT.hneed_tab RIA.cinpAX.
Proof.
  eapply (@WJB.m2_wholeJKB step nexit silent MR RTBA St RMS.gptr rcX RMSA.reffA zA RMS.gaddr envR frameR clientR cstkB
            ffrR ffrelR ffcellsAX ffheldR)
    with (glk := glkR) (cost_rta_malloc_spec := ma_costBX) (need_rta_malloc_spec := ma_needBX)
         (cost_rta_free_spec := fr_costBX) (cost_rta_bound_spec := bd_cost0)
         (cost_rta_compress2_spec := C2X.c2_costAX) (need_rta_compress2_spec := C2X.c2_needAX)
         (cost_rta_uncompress2_spec := U2X.u2_costAX) (need_rta_uncompress2_spec := U2X.u2_needAX)
         (cost_rta_memcmp_spec := cm_cost0) (wcost := CT.wcost_tab) (hneed := CT.hneed_tab).
  all: first
    [ exact NW_LF8| exact NW_LF9| exact NW_LAWS| exact NW_MON| exact NW_LCMONO| exact NW_LCOWN| exact NW_LSP
    | exact NW_LSA| exact NW_LSOWN| exact NW_LFP| exact NW_LFC| exact NW_JLAWS| exact NW_LFREL| exact NW_ARTM
    | exact MR_mat| exact NW_GLKMONO| exact NW_CLAWS| exact NW_LSF| exact NW_LSFREE| exact NW_LSO| exact NW_LSE
    | exact NW_LFF| exact NW_LA7
    | exact BOUNDK_W| exact MALLOCK_W| exact FREEK_W| exact COMPRESS2K_W| exact UNCOMPRESS2K_W| exact MEMCMPK_W
    | exact CS.WS0_of
    | (eapply CS.WSITE_of; ws_facts)
    | (intros pl data; unfold ma_needBX, C2X.c2_needAX, U2X.u2_needAX, CT.hneed_tab;
       split; [lia| split; [intros; lia| split; intros; lia]])
    ].
Qed.
End WholeBX.
