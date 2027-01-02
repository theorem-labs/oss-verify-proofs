(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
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

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.SliaPin.S_W5R_P_Z_dkitG.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
(* RtM2WholeJKB's imports, word for word, so the law hypotheses read as its Section hypotheses do *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes ubsan_halts.Lib.FP ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzP.GzCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtM2KitB
  AsanUbsan.ZL2W.RtM2KitB2 AsanUbsan.ZL2W.RtM2KitB3 AsanUbsan.ZL2W.UB_rt_entry_mem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB Asan.ZL2W.RtKitA
  Asan.ZL2W.RtKitA2 Core.ZL2W.U_rt_entry_plan AsanUbsan.ZL2W.UB_run_end AsanUbsan.ZL2W.UB_rt_piece
  AsanUbsan.ZL2W.UB_rt_settings_decode AsanUbsan.ZL2W.UB_rt_entry_plan Core.ZL2W.RtM2Defs Core.ZL2W.RtM2MemDefs
  AsanUbsan.ZL2W.RtM2ShB AsanUbsan.ZL2W.RtM2DefsB AsanUbsan.ZL2W.RtM2MemDefsB AsanUbsan.ZL2W.RtM2FsB
  AsanUbsan.ZL2W.RtM3DefsPB AsanUbsan.ZL2W.RtM3DefsB AsanUbsan.ZL2W.RtM2PcbB AsanUbsan.ZL2W.UB_rt_plan_chainB0
  AsanUbsan.ZL2W.UB_rt_alloc.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.U_rt_plan_chain Core.ZL2W.U_cells_conv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.ImplJAProofs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.GzCallJB
  AsanUbsan.ZL2W.RtEnvLawsJB AsanUbsan.ZL2W.RtEnvLawsJ2B AsanUbsan.ZL2W.RtShomeB AsanUbsan.ZL2W.RtM2DefsJKB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtM2FsFFB
  AsanUbsan.ZL2W.RtHarnCfB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtM3DefsPKB
  AsanUbsan.ZL2W.RtM3DefsJKB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtM2WKitB.
(* the B instance *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtEnvB0
  AsanUbsan.ZL2W.RtEnvB5 AsanUbsan.ZL2W.RtEnvBX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMSpec Asan.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.RT_state
  AsanUbsan.W5B.A.Zc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.I_consts AsanUbsan.W5B.A.I_qck.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.I_memcpyw
  AsanUbsan.W5B.A.I_memsetw.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.I_memchrw
  AsanUbsan.W5B.A.I_strnlenw.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.R_m2s AsanUbsan.W5B.A.N_cmpw.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5BB.RT_B AsanUbsan.W5BB.RTB_flag.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5E.RtbArA AsanUbsan.W5E.RtbaSlotsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5E.RtbaLawsA AsanUbsan.W5E.RtcGlueA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5E.RtbaLiftV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5E.MallocCoreJch
  AsanUbsan.W5E.FreeCoreJch.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtEnvBXLawsJK2
  AsanUbsan.ZL2W.RtDeflInpBX AsanUbsan.ZL2W.RtCostTabBX AsanUbsan.ZL2W.RtCostSitesBX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtM2WholeJKB
  AsanUbsan.ZL2W.RtBoundKBX AsanUbsan.ZL2W.RtMallocKBX AsanUbsan.ZL2W.RtFreeKBX AsanUbsan.ZL2W.RtC2BXJK
  AsanUbsan.ZL2W.RtU2BXJK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtBcmpBXJK AsanUbsan.ZL2W.RtC2JSB
  AsanUbsan.ZL2W.RtU2JSB AsanUbsan.ZL2W.RtU2SpecHB.
(* r2: the dischargers *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtLawsRtbaB
  AsanUbsan.ZL2W.RtLawsRtbaXB AsanUbsan.ZL2W.RtLawsRtbaX2B AsanUbsan.ZL2W.RtVsh0B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5E.RtStkA AsanUbsan.W5E.RtbaCmpA.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.SliaPin.S_W5R_P_Z_dkitG.slia_W5R_P_Z_dkitG. (*
  slia pin (        applier): winner W5R/P/Z_dkitG.v *)
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* the body that zify_convert_to_euclidean_division_equations_flag has here comes from AsanUbsan/W5B/AS/AsanPlanSound.v
  *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageB.rtb_psegs.

(** the B callee costs (bound / memcmp 0 as RtM2WholeAX's; malloc / free as RtRunInitKA's cost_maAX / need_maAX and
    RtRunEndKA's cost_frAX, the same bodies, defined here so WholeBX does not wait on the B run pair) *)
Definition bd_cost0 (O : list (Core.ZL2.RtMSpec.gptr * Z)) (len : Z) : Z := 0.
Definition cm_cost0 (O : list (Core.ZL2.RtMSpec.gptr * Z)) (A B : Z) (xs ys : list Z) : Z := 0.
Definition ma_costBX (O : list (Core.ZL2.RtMSpec.gptr * Z)) (n : Z) : Z := AsanUbsan.W5B.A.RT_iface.mcost n.
Definition ma_needBX (O : list (Core.ZL2.RtMSpec.gptr * Z)) (n : Z) : Z := 1.
Definition fr_costBX (O1 O2 : list (Core.ZL2.RtMSpec.gptr * Z)) (p : Core.ZL2.RtMSpec.gptr) (n : Z) : Z := 0.

Lemma mcost_nnB : forall n, 0 <= AsanUbsan.W5B.A.RT_iface.mcost n.
Proof. intros n. unfold AsanUbsan.W5B.A.RT_iface.mcost. destruct (Z.leb_spec n 64512); lia. Qed.

Section WholeBX.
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
(** the client statics are static (      's KCS) *)
Hypothesis KCS : forall a, rt_cstatic a -> AsanUbsan.W5B.A.RT_iface.client_static a.
(** the malloc / free cores in chain form (      's W5E relocations,         ) *)
Hypothesis MALLCH : W5E.MallocCoreJch.malloc_coreJch step nexit silent MR RTBA ubsan_halts.Spec.Prog.ps_so
  RtMSpecA.a_malloc_k.
Hypothesis FREECH : W5E.FreeCoreJch.free_coreJch step nexit silent MR RTBA ubsan_halts.Spec.Prog.ps_so
  RtMSpecA.a_free_k.
(** compress2's and uncompress2's J statements at RTBA (            's RtC2JSB / RtU2JSB) *)
Hypothesis HC2J : RtC2JSB.compress2_JStmt step nexit silent MR RTBA cu u2win.
Hypothesis HU2J : RtU2JSB.uncompress2_JMstmtF step nexit silent MR RTBA cu u2win.

Local Notation envR := (envAX (St := St) Core.ZL2.RtMSpec.gaddr (AsanUbsan.W5B.A.RT_iface.rts RTBA)
  (AsanUbsan.W5B.A.RT_iface.ART RTBA) (AsanUbsan.W5B.A.RT_iface.rt_live RTBA) (AsanUbsan.W5B.A.RT_iface.rt_frames RTBA)
                         (AsanUbsan.W5B.A.RT_iface.rt_sp0 RTBA) (AsanUbsan.W5B.A.RT_iface.rt_ceil RTBA)
                           W5BB.RT_B.slot5_B rt_cstatic W5BB.RTB_flag.flag5_B W5E.RtbaSlotsA.allowBA).
Local Notation frameR := (frameAX (St := St)).
Local Notation clientR := (clientAX (St := St)).
Local Notation ffrR := (ffrAX (St := St)).
Local Notation ffrelR := (@ffrelAX St (AsanUbsan.W5B.A.RT_iface.rts RTBA) (AsanUbsan.W5B.A.RT_iface.ART RTBA)
  (AsanUbsan.W5B.A.RT_iface.rt_frames RTBA)).
Local Notation ffheldR := (ffheldAX (St := St) (AsanUbsan.W5B.A.RT_iface.rts RTBA) (AsanUbsan.W5B.A.RT_iface.ART RTBA)
  (AsanUbsan.W5B.A.RT_iface.rt_frames RTBA) W5BB.RTB_flag.flag5_B).
Local Notation glkR := (RtEnvBXLawsJK2.glk2 (St := St) RTBA Core.ZL2.RtMSpec.gaddr (AsanUbsan.W5B.A.RT_iface.ART RTBA)
  (AsanUbsan.W5B.A.RT_iface.rt_live RTBA) (AsanUbsan.W5B.A.RT_iface.rt_frames RTBA)
                         (AsanUbsan.W5B.A.RT_iface.rt_sp0 RTBA) (AsanUbsan.W5B.A.RT_iface.rt_ceil RTBA)
                           W5BB.RT_B.slot5_B rt_cstatic W5BB.RTB_flag.flag5_B W5E.RtbaSlotsA.allowBA).

(** r2: the callee stack table is W5E/RtStkA's cstkA (       ), and its five depths hold by value *)
Local Notation cstkB := W5E.RtStkA.cstkA.
Lemma NW_MSTK : AsanUbsan.W5B.A.RT_iface.RT_STACK <= cstkB RCMalloc.
Proof. exact W5E.RtStkA.MSTK_B. Qed.
Lemma NW_FSTK : AsanUbsan.W5B.A.RT_iface.RT_STACK <= cstkB RCFree.
Proof. exact W5E.RtStkA.FSTK_B. Qed.
Lemma NW_C2STK : RtC2JSB.ZC2J_STACK <= cstkB RCCompress2.
Proof. first [exact W5E.RtStkA.C2STK_B| (apply Z.leb_le; vm_compute; reflexivity)]. Qed.
Lemma NW_U2STK : W5B.A.Zc_iface.ZHC_WRAP_STACK <= cstkB RCUncompress2.
Proof. exact W5E.RtStkA.U2STK_B. Qed.
Lemma NW_CMSTK : 4640 <= cstkB RCMemcmp.
Proof. exact W5E.RtStkA.CMSTK_B. Qed.

(** r2: the instance laws, RtM2WholeJKB's Section hypotheses at the instance, each proved by        's B twins
    (         RtLawsRtbaXB / X2B at the abstract rt_cstatic; RtLawsRtbaB for the laws that read no env; a law whose
    statement and proof read no env is applied without rt_cstatic) *)
Let NW_LF8 : law_ffheld_frame envR frameR ffcellsAX ffheldR := RtLawsRtbaXB.LF8_X rt_cstatic.
Let NW_LF9 : law_ffcells_apart envR clientR ffrR ffcellsAX := RtLawsRtbaXB.LF9_X rt_cstatic.
Let NW_LAWS : env_laws psegs Core.ZL2.RtMSpec.gaddr envR frameR clientR := RtLawsRtbaXB.LAWS_X rt_cstatic.
Let NW_MON : rt_eff_spec_monad RtMSpecA.reffA := RtLawsRtbaB.MON_RTBA.
Let NW_LCMONO : forall c s sp sp' a n,
  clientR c s sp a n -> bv_unsigned sp' <= bv_unsigned sp -> clientR c s sp' a n := RtLawsRtbaXB.L_cmono_X.
Let NW_LCOWN : forall c s0 s m O (sp : word) tp lo (fp : word) A n,
  envR c s0 m O sp tp lo -> bv_unsigned fp <= A -> A + n <= bv_unsigned sp -> clientR c s fp A n :=
    RtLawsRtbaX2B.L_cown_X2 rt_cstatic.
Let NW_LSP : law_sha_place envR clientR := RtLawsRtbaXB.LSP_X rt_cstatic.
Let NW_LSA : law_sha_apart envR clientR := RtLawsRtbaXB.LSA_X rt_cstatic.
Let NW_LSOWN : RtM2FsFFB.law_sha_own_ff envR frameR ffrR := RtLawsRtbaX2B.LSOWN_ff_X2 rt_cstatic.
Let NW_LFP : law_ff_place envR ffrR := RtLawsRtbaXB.LFP_X rt_cstatic.
Let NW_LFC : law_ff_client clientR ffrR := RtLawsRtbaB.LFC_RTBA.
Let NW_JLAWS : forall k R, RtEnvLawsJ2B.env_lawsJ2 RTBA Core.ZL2.RtMSpec.gaddr envR clientR ffrR (glkR k R) :=
  RtLawsRtbaXB.JLAWS_X rt_cstatic.
Let NW_LFREL : forall s : St, exists m, ~ ffrelR s m := RtLawsRtbaB.LFREL_RTBA.
Let NW_ARTM : forall Σ, mat_stable (AsanUbsan.W5B.A.RT_iface.ARTM RTBA Σ) := RtLawsRtbaB.ARTM_ms_RTBA.
Let NW_GLKMONO : forall k k' R Σ c s m O sp tp lo, k' <= k -> glkR k R Σ c s m O sp tp lo ->
  glkR k' R Σ c s m O sp tp lo := RtLawsRtbaXB.GLK_MONO_X rt_cstatic.
Let NW_CLAWS : client_laws envR frameR clientR := RtLawsRtbaXB.CLAWS_X rt_cstatic.
Let NW_LSF : law_sha_frame frameR clientR := RtLawsRtbaXB.LSF_X.
Let NW_LSFREE : law_sha_free envR frameR := RtLawsRtbaX2B.LSFREE_X2 rt_cstatic.
Let NW_LSO : law_sha_owned Core.ZL2.RtMSpec.gaddr envR := RtLawsRtbaX2B.LSO_X2 rt_cstatic.
Let NW_LSE : law_sha_env envR := RtLawsRtbaXB.LSE_X rt_cstatic.
Let NW_LFF : law_ff_frame frameR ffrR := RtLawsRtbaXB.LFF_X.
Let NW_LA7 : law_sha_own_apart Core.ZL2.RtMSpec.gaddr envR clientR := RtLawsRtbaX2B.LA7_X2 rt_cstatic.

(** r2: the instance's virtual shadow is empty (        's RtVsh0B) *)
Let NW_ARTVSH0 : forall (Σ : AsanUbsan.W5B.A.RT_iface.rts RTBA) (m : mem), AsanUbsan.W5B.A.RT_iface.ART RTBA Σ m ->
  AsanUbsan.W5B.A.RT_iface.rt_vsh RTBA Σ = [] := RtVsh0B.ART_vsh0_RTBA.
(** r2: memcmp's interceptor cells (        's W5E RtbaCmpA) *)
Let NW_AFCMP : forall Σ m, AsanUbsan.W5B.A.RT_iface.ART RTBA Σ m -> W5B.A.N_cmpw.icells_cmp m :=
  W5E.RtbaCmpA.rtba_icells_cmp.

(** the cost table's section 2 at B (A: RtCostSitesAX's HZB_AX / HC2_AX / HU2_AX), stated as RtCostSitesBX's HZB /
    HC2 / HU2 at this instance's model and costs.  r2: HZB / HU2 by          's HZB_BX / HU2_BX; NW_HC2 stays NAMED
    (ctabbx r2b's HC2_BX) *)
Lemma NW_HZB : forall n, 0 <= n <= RT_INPUT_CAP -> 0 <= zc_bound zA n <= RT_INPUT_CAP + 2 ^ 17.
Proof. intros n H. exact (RtCostSitesBX.HZB_BX _ _ cu u2win n H). Qed.
Hypothesis NW_HC2 : forall (pl : rt_plan) (data : list Z) (p : Core.ZL2.RtMSpec.gptr) (L Src : Z), rlen data <=
  RT_INPUT_CAP ->
  RtC2BXJK.c2_costAX [] [] p (zc_bound zA (Z.of_nat (length data))) L Src (s_level (p_set pl)) data <=
    RtCostTabBX.CT_CALL.
Lemma NW_HU2 : forall (data : list Z) (q p : Core.ZL2.RtMSpec.gptr) (L1 L2 : Z) (cb : list Z), rlen data <= RT_INPUT_CAP
  ->
  Z.of_nat (length cb) <= zc_bound zA (Z.of_nat (length data)) ->
  RtU2BXJK.u2_costAX [] [] [] q p (if Z.of_nat (length data) =? 0 then 1 else Z.of_nat (length data))
    (zc_bound zA (Z.of_nat (length data))) (Z.of_nat (length data)) L1 L2 cb <= RtCostTabBX.CT_BIG.
Proof. intros data q p L1 L2 cb H1 H2. unfold RtU2BXJK.u2_costAX. exact (RtCostSitesBX.HU2_BX _ _ cu u2win data cb H1
  H2). Qed.

Local Ltac rt_facts :=
  first [ exact W5E.RtbaSlotsA.AF_RTBA| exact W5E.RtcGlueA.AXF_RTBA| exact W5E.RtcGlueA.ART_fr_det_RTBA| exact KCS|
    exact W5E.RtcGlueA.KS_RTBA
        | exact W5E.RtcGlueA.KC_RTBA| exact W5E.RtcGlueA.K5_RTBA| exact W5E.RtcGlueA.KSH_RTBA| exact MALLCH| exact
          FREECH| exact MR_mat
        | exact HC2J| exact HU2J| exact NW_ARTM| exact W5E.RtbaLawsA.ART_live_place_RTBA
        | exact NW_ARTVSH0| exact NW_AFCMP| exact W5E.RtbaLiftV.rtba_shw
        | exact NW_MSTK| exact NW_FSTK| exact NW_C2STK| exact NW_U2STK| exact NW_CMSTK
        | (intros Σ m f H S; exact (proj1 (proj2 (W5E.RtbaSlotsA.ART_flag_place_RTBA Σ m f H S))))
        | (intros Σ m H; pose proof (W5E.RtbaLiftV.rtba_ic Σ m H) as IC; tauto)
        | (intros; unfold bd_cost0, cm_cost0, ma_costBX, ma_needBX, fr_costBX; lia)
        | (intros; apply mcost_nnB) ].

Lemma BOUNDK_W : RtM2DefsJKB.rta_bound_specJK step nexit silent MR RTBA zA Core.ZL2.RtMSpec.gaddr envR frameR cstkB glkR
  bd_cost0.
Proof. eapply RtBoundKBX.rta_bound_AXJK; rt_facts. Qed.

Lemma MALLOCK_W : RtM2DefsJKB.rta_malloc_specJK step nexit silent MR RTBA RtMSpecA.reffA Core.ZL2.RtMSpec.gaddr envR
  frameR cstkB glkR
  ma_costBX ma_needBX ffrR ffheldR.
Proof. eapply RtMallocKBX.rta_malloc_AXJK; rt_facts. Qed.

Lemma FREEK_W : RtM2DefsJKB.rta_free_specJK step nexit silent MR RTBA RtMSpecA.reffA Core.ZL2.RtMSpec.gaddr envR frameR
  cstkB glkR
  fr_costBX ffrR ffheldR.
Proof. eapply RtFreeKBX.rta_free_AXJK; rt_facts. Qed.

Lemma COMPRESS2K_W : RtM2DefsJKB.rta_compress2_specJK step nexit silent MR RTBA zA Core.ZL2.RtMSpec.gaddr envR frameR
  clientR cstkB glkR
  RtC2BXJK.c2_costAX RtC2BXJK.c2_needAX RtDeflInpBX.cinpAX ffrR ffheldR.
Proof. eapply RtC2BXJK.rta_compress2_AXJK; rt_facts. Qed.

Lemma UNCOMPRESS2K_W : RtM2DefsJKB.rta_uncompress2_specJK step nexit silent MR RTBA zA Core.ZL2.RtMSpec.gaddr envR
  frameR clientR cstkB
  glkR RtU2BXJK.u2_costAX RtU2BXJK.u2_needAX ffrR ffheldR.
Proof. apply RtU2SpecHB.rta_uncompress2_specJKh_iff_ksfix. eapply RtU2BXJK.rta_uncompress2_AXJK; rt_facts. Qed.

Lemma MEMCMPK_W : RtM2DefsJKB.rta_memcmp_specJK step nexit silent MR RTBA Core.ZL2.RtMSpec.gaddr envR frameR clientR
  cstkB glkR cm_cost0
  ffrR ffheldR.
Proof. eapply RtBcmpBXJK.rta_memcmp_AXJK; rt_facts. Qed.

(** WSITE_of's site premises at the B costs (          section 1): malloc by RtCostTabBX.mcost_le_MB, free / bound /
    memcmp at 0, zc_bound / compress2 / uncompress2 the NAMED section-2 premises *)
Local Ltac ws_facts :=
  first [ (intros O n N; unfold ma_costBX; apply RtCostTabBX.mcost_le_MB; lia)
        | (intros; unfold fr_costBX, RtCostTabBX.CT_CALL; lia)
        | (intros; unfold bd_cost0, RtCostTabBX.CT_CALL; lia)
        | (intros; unfold cm_cost0, RtCostTabBX.CT_CALL; lia)
        | exact NW_HZB
        | exact NW_HC2
        | exact NW_HU2 ].

Theorem m2_wholeBX : RtM3DefsJKB.m2_whole_stmtJKB step nexit silent MR RTBA RtMSpecA.reffA zA envR frameR clientR cstkB
  ffrR
  ffrelR ffcellsAX ffheldR glkR RtCostTabBX.wcost_tab RtCostTabBX.hneed_tab RtDeflInpBX.cinpAX.
Proof.
  eapply (@RtM2WholeJKB.m2_wholeJKB step nexit silent MR RTBA St Core.ZL2.RtMSpec.gptr rcX RtMSpecA.reffA zA
    Core.ZL2.RtMSpec.gaddr envR frameR clientR cstkB
            ffrR ffrelR ffcellsAX ffheldR)
    with (glk := glkR) (cost_rta_malloc_spec := ma_costBX) (need_rta_malloc_spec := ma_needBX)
         (cost_rta_free_spec := fr_costBX) (cost_rta_bound_spec := bd_cost0)
         (cost_rta_compress2_spec := RtC2BXJK.c2_costAX) (need_rta_compress2_spec := RtC2BXJK.c2_needAX)
         (cost_rta_uncompress2_spec := RtU2BXJK.u2_costAX) (need_rta_uncompress2_spec := RtU2BXJK.u2_needAX)
         (cost_rta_memcmp_spec := cm_cost0) (wcost := RtCostTabBX.wcost_tab) (hneed := RtCostTabBX.hneed_tab).
  all: first
    [ exact NW_LF8| exact NW_LF9| exact NW_LAWS| exact NW_MON| exact NW_LCMONO| exact NW_LCOWN| exact NW_LSP
    | exact NW_LSA| exact NW_LSOWN| exact NW_LFP| exact NW_LFC| exact NW_JLAWS| exact NW_LFREL| exact NW_ARTM
    | exact MR_mat| exact NW_GLKMONO| exact NW_CLAWS| exact NW_LSF| exact NW_LSFREE| exact NW_LSO| exact NW_LSE
    | exact NW_LFF| exact NW_LA7
    | exact BOUNDK_W| exact MALLOCK_W| exact FREEK_W| exact COMPRESS2K_W| exact UNCOMPRESS2K_W| exact MEMCMPK_W
    | exact RtCostSitesBX.WS0_of
    | (eapply RtCostSitesBX.WSITE_of; ws_facts)
    | (intros pl data; unfold ma_needBX, RtC2BXJK.c2_needAX, RtU2BXJK.u2_needAX, RtCostTabBX.hneed_tab;
       split; [lia| split; [intros; lia| split; intros; lia]])
    ].
Qed.
End WholeBX.
