(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtM2WholeAX — U8's whole-mode K cut at the AX instance over RTBA (       ,           ; text 3 of the
      M3-at-AX assembly,           s2).  NEW.  r2a (       s4b +       ): no Module aliases (inlined by                                   ; an alias copies its library into this .vo).
    [m2_wholeAX]: RtM3DefsJK.m2_whole_stmtJK at the instance of ZL2W/RtM3AXJK (RTBA, envR .. glkR, the client statics
    abstract, cstk := W5D.RtStkA.cstkA), wcost := RtCostTabAX.wcost_tab, hneed := hneed_tab, cin := cinpAX.
    Proof: unit-d's RtM2WholeJK.m2_wholeJK (U8 r3) with
    - the laws by name (      's RtLawsRtbaX, my RtLawsRtbaX2, pc-inflate's RtLawsRtba for the env-free ones);
    - the six K bridges at AX, each proved here at RTBA (      's pattern in RtRunInitKA: [eapply bridge; rt_facts]):
      bound (cost 0), malloc (mcost n, need 1: RtRunInitKA's cost_maAX / need_maAX), free (0: RtRunEndKA's
      cost_frAX), compress2 (RtC2AXJK's c2_costAX / c2_needAX), uncompress2 (RtU2AXJK's u2_costAX / u2_needAX),
      memcmp (0);
    - WSITE := RtCostSitesAX.WSITE_of at those costs (       ), WS0 := WS0_of, WNEED by unfolding (needs 1 / 5 / 3).
    Section hypotheses (premises of the final M3, each NAMED, none assumed in a shipped closure):
    MR_mat; KCS (the client statics are static); MALLCH / FREECH (the malloc / free cores, chain forms, as       's
    RtRunInitKA / RtRunEndKA name them); HC2J (compress2's J statement,               's RtC2J proves it);
    HU2J (uncompress2's J statement). *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.ZL2W.RtImageA Asan.ZL2W.RtKitA
  AsanOnly.ZL2W.RtM2ShA AsanOnly.ZL2W.RtM2FsA AsanOnly.ZL2W.RtEnvA0 AsanOnly.ZL2W.RtEnvA5 AsanOnly.ZL2W.RtEnvAX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2W.RtM2Defs Core.ZL2W.RtM2MemDefs
  AsanOnly.ZL2W.RtM2DefsA AsanOnly.ZL2W.RtM2MemDefsA AsanOnly.ZL2W.RtM3DefsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtEnvAXLawsJK2
  AsanOnly.ZL2W.RtM3DefsJK AsanOnly.ZL2W.RtM2DefsJK AsanOnly.ZL2W.RtDeflInpAX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtLawsRtba
  AsanOnly.ZL2W.RtLawsRtbaX AsanOnly.ZL2W.RtLawsRtbaX2 AsanOnly.ZL2W.RtCostTabAX AsanOnly.ZL2W.RtCostSitesAX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtM2WholeJK
  AsanOnly.ZL2W.RtBoundKAX AsanOnly.ZL2W.RtMallocKAX AsanOnly.ZL2W.RtFreeKAX AsanOnly.ZL2W.RtC2AXJK
  AsanOnly.ZL2W.RtU2AXJK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtBcmpAXJK AsanOnly.ZL2W.RtC2JS
  AsanOnly.ZL2W.RtU2J0 AsanOnly.ZL2W.RtRunInitKA AsanOnly.ZL2W.RtRunEndKA AsanOnly.ZL2W.RtVsh0A AsanOnly.ZL2W.DrvJRtba.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.RtbArA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.RtbaSlotsA AsanOnly.W5D.RtbaLawsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.RtcGlueA AsanOnly.W5D.RtbaLiftV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.RtbaCmpA AsanOnly.W5D.RtStkA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.MallocCoreJch
  AsanOnly.W5D.FreeCoreJch.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtM3AXJK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Z_infl_defs_tac.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Z_infl_defs_tac.slia_W5N_P_Z_infl_defs. (* slia
  pin (        applier): winner W5N/P/Z_infl_defs.v *)
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageA.rta_psegs.

(** the AX callee costs not defined elsewhere *)
Definition bd_cost0 (O : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr * Z)) (len
  : Z) : Z := 0.
Definition cm_cost0 (O : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr * Z)) (A B
  : Z) (xs ys : list Z) : Z := 0.

Section WholeAX.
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
(** the client statics are static (      's KCS) *)
Hypothesis KCS : forall a, rt_cstatic a -> client_static a.
(** the malloc / free cores in chain form (      's MALLCH / FREECH) *)
Hypothesis MALLCH : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.MallocCoreJch.malloc_coreJch
  step nexit silent MR RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Prog.ps_so
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.a_malloc_k.
Hypothesis FREECH : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.FreeCoreJch.free_coreJch step
  nexit silent MR RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Prog.ps_so
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.a_free_k.
(** compress2's and uncompress2's J statements at RTBA *)
Hypothesis HC2J : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtC2JS.compress2_JStmt step
  nexit silent MR RTBA cu u2win.
Hypothesis HU2J : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtU2J0.uncompress2_JMstmtF step
  nexit silent MR RTBA cu u2win.

Local Notation envR := (envAX (St := St) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr
  (rts RTBA) (ART RTBA) (rt_live RTBA) (rt_frames RTBA) (rt_sp0 RTBA)
                         (rt_ceil RTBA) slot5_B rt_cstatic flag5_B
                           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtbaSlotsA.allowBA).
Local Notation frameR := (frameAX (St := St)).
Local Notation clientR := (clientAX (St := St)).
Local Notation ffrR := (ffrAX (St := St)).
Local Notation ffrelR := (@ffrelAX St (rts RTBA) (ART RTBA) (rt_frames RTBA)).
Local Notation ffheldR := (ffheldAX (St := St) (rts RTBA) (ART RTBA) (rt_frames RTBA) flag5_B).
Local Notation glkR := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtEnvAXLawsJK2.glk2 (St
  := St) RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr (ART RTBA) (rt_live RTBA)
  (rt_frames RTBA) (rt_sp0 RTBA)
                         (rt_ceil RTBA) slot5_B rt_cstatic flag5_B
                           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtbaSlotsA.allowBA).

Local Ltac rt_facts :=
  first [ exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtbaSlotsA.AF_RTBA| exact
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcGlueA.AXF_RTBA| exact
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcGlueA.ART_fr_det_RTBA| exact KCS| exact
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcGlueA.KS_RTBA
        | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcGlueA.KC_RTBA| exact
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcGlueA.K5_RTBA| exact
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtcGlueA.KSH_RTBA| exact MALLCH| exact
          FREECH| exact MR_mat
        | exact HC2J| exact HU2J| exact
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtba.ARTM_ms_RTBA| exact
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtbaLawsA.ART_live_place_RTBA| exact
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtba.ART_live_disj_RTBA
        | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtbaSlotsA.ART_flag_place_RTBA|
          exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtbaLawsA.ART_live_ff_apart_RTBA|
          exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtVsh0A.ART_vsh0_RTBA
        | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtbaCmpA.rtba_icells_cmp| exact
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtbaLiftV.rtba_shw
        | (intros Σ m f H S; exact (proj1 (proj2
          (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtbaSlotsA.ART_flag_place_RTBA Σ m f H
          S))))
        | (intros Σ m H; pose proof
          (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtbaLiftV.rtba_ic Σ m H) as IC; tauto)
        | (intros; unfold bd_cost0, cm_cost0,
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtRunInitKA.cost_maAX,
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtRunInitKA.need_maAX,
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtRunEndKA.cost_frAX; lia)
        | (intros; apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtRunInitKA.mcost_nn)
        | (cbv [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtStkA.cstkA RT_STACK]; lia)
        | (rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtStkA.CSTK_C2_A; unfold
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtC2JS.ZC2J_STACK; lia)
        | (rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtStkA.CSTK_U2_A; lia) ].

Lemma BOUNDK_W : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM2DefsJK.rta_bound_specJK step
  nexit silent MR RTBA zA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr envR frameR
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtStkA.cstkA glkR bd_cost0.
Proof. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtBoundKAX.rta_bound_AXJK;
  rt_facts. Qed.

Lemma MALLOCK_W : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM2DefsJK.rta_malloc_specJK
  step nexit silent MR RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.reffA
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr envR frameR
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtStkA.cstkA glkR
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtRunInitKA.cost_maAX
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtRunInitKA.need_maAX ffrR ffheldR.
Proof. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtMallocKAX.rta_malloc_AXJK;
  rt_facts. Qed.

Lemma FREEK_W : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM2DefsJK.rta_free_specJK step
  nexit silent MR RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.reffA
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr envR frameR
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtStkA.cstkA glkR
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtRunEndKA.cost_frAX ffrR ffheldR.
Proof. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtFreeKAX.rta_free_AXJK; rt_facts.
  Qed.

Lemma COMPRESS2K_W :
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM2DefsJK.rta_compress2_specJK step nexit
  silent MR RTBA zA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr envR frameR clientR
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtStkA.cstkA glkR
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtC2AXJK.c2_costAX
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtC2AXJK.c2_needAX
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtDeflInpAX.cinpAX ffrR ffheldR.
Proof. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtC2AXJK.rta_compress2_AXJK;
  rt_facts. Qed.

Lemma UNCOMPRESS2K_W :
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM2DefsJK.rta_uncompress2_specJK step nexit
  silent MR RTBA zA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr envR frameR clientR
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtStkA.cstkA
  glkR OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtU2AXJK.u2_costAX
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtU2AXJK.u2_needAX ffrR ffheldR.
Proof. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtU2AXJK.rta_uncompress2_AXJK;
  rt_facts. Qed.

Lemma MEMCMPK_W : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM2DefsJK.rta_memcmp_specJK
  step nexit silent MR RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr envR frameR
  clientR OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtStkA.cstkA glkR cm_cost0
  ffrR ffheldR.
Proof. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtBcmpAXJK.rta_memcmp_AXJK;
  rt_facts. Qed.

(** WSITE's site discharges at the AX costs (       's WSITE_of hypotheses) *)
Local Ltac ws_facts :=
  first [ (intros O n N; unfold
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtRunInitKA.cost_maAX; exact
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtCostSitesAX.HMA_AX n N))
        | (intros; unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtRunEndKA.cost_frAX,
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtCostTabAX.CT_CALL; lia)
        | (intros; unfold bd_cost0,
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtCostTabAX.CT_CALL; lia)
        | (intros; unfold cm_cost0,
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtCostTabAX.CT_CALL; lia)
        | exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtCostSitesAX.HZB_AX _ _ cu
          u2win)
        | (intros; unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtC2AXJK.c2_costAX;
          exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtCostSitesAX.HC2_AX)
        | (intros data q p L1 L2 cb HD HB; exact
          (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtCostSitesAX.HU2_AX _ _ cu u2win data
          q p L1 L2 cb HD HB)) ].

(** r2 (          (a)): stated at RtM3AXJK's constant [MWK_T] (by delta, the r1 statement word for word), by its full
    path, never through a Module alias (an alias copies the library into this .vo) *)
Theorem m2_wholeAX : @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM3AXJK.MWK_T CE__ AR__
  LAY rt_cstatic step nexit silent MR
  cu u2win.
Proof using CE__ AR__ LAY rt_cstatic step nexit silent MR MR_mat cu u2win KCS MALLCH FREECH HC2J HU2J.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM3AXJK.MWK_T.
  eapply (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM2WholeJK.m2_wholeJK step nexit
    silent MR RTBA St OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr rcX
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.reffA zA
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr envR frameR clientR
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.RtStkA.cstkA
            ffrR ffrelR ffcellsAX ffheldR)
    with (glk := glkR) (cost_rta_malloc_spec :=
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtRunInitKA.cost_maAX)
      (need_rta_malloc_spec :=
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtRunInitKA.need_maAX)
         (cost_rta_free_spec :=
           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtRunEndKA.cost_frAX)
           (cost_rta_bound_spec := bd_cost0)
         (cost_rta_compress2_spec :=
           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtC2AXJK.c2_costAX)
           (need_rta_compress2_spec :=
           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtC2AXJK.c2_needAX)
         (cost_rta_uncompress2_spec :=
           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtU2AXJK.u2_costAX)
           (need_rta_uncompress2_spec :=
           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtU2AXJK.u2_needAX)
         (cost_rta_memcmp_spec := cm_cost0) (wcost :=
           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtCostTabAX.wcost_tab) (hneed :=
           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtCostTabAX.hneed_tab).
  all: first
    [ exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX.LF8_X rt_cstatic)| exact
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX.LF9_X rt_cstatic)| exact
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX.LAWS_X rt_cstatic)| exact
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtba.MON_RTBA
    | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX.L_cmono_X| exact
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX2.L_cown_X2 rt_cstatic)| exact
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX.LSP_X rt_cstatic)| exact
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX.LSA_X rt_cstatic)
    | exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX2.LSOWN_ff_X2
      rt_cstatic)| exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX.LFP_X
      rt_cstatic)| exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtba.LFC_RTBA|
      exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX.JLAWS_X rt_cstatic)
    | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtba.LFREL_RTBA| exact
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtba.ARTM_ms_RTBA| exact MR_mat|
      exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX.GLK_MONO_X rt_cstatic)
    | exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX.CLAWS_X rt_cstatic)|
      exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX.LSF_X| exact
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX2.LSFREE_X2 rt_cstatic)| exact
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX2.LSO_X2 rt_cstatic)
    | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX.LFF_X| exact
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtLawsRtbaX2.LA7_X2 rt_cstatic)
    | exact BOUNDK_W| exact MALLOCK_W| exact FREEK_W| exact COMPRESS2K_W| exact UNCOMPRESS2K_W| exact MEMCMPK_W
    | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtCostSitesAX.WS0_of
    | (eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtCostSitesAX.WSITE_of; ws_facts)
    | (intros pl data; unfold
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtRunInitKA.need_maAX,
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtC2AXJK.c2_needAX,
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtU2AXJK.u2_needAX,
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtCostTabAX.hneed_tab;
       split; [lia| split; [intros; lia| split; intros; lia]])
    ].
Qed.
End WholeAX.
