(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtPlanChainBX — the B plan chain's K cut at the AX instance over the both image's RTBA (       ,
                ;           s2: the B twin of        's RtPlanChainAX         ).  NEW.  d4.
    [plan_chainBX]: RtM3DefsPKB.plan_chain_stmtJKB at the B instance (W5E.RtbArA.RTBA; RtEnvBX's envAX at slot5_B /
    rt_cstatic / flag5_B / RtbaSlotsA.allowBA, frameAX .. ffheldAX, glk := RtEnvBXLawsJK2.glk2, cin :=
    RtDeflInpBX.cinpAX), from UB_rt_plan_chainJKB.pcb_chainJK over UB_rt_plan_fakeJKB.pcb_fakeJK (chainKB-r1; the
    fake-only K design, catch 16), every instance law by name as RtPlanChainAX does at A:        's B twins
    RtLawsRtbaB / RtLawsRtbaXB / RtLawsRtbaX2B (of pc-inflate's RtLawsRtba,       's RtLawsRtbaX,        's
    RtLawsRtbaX2), the fake-stack call's fake-only K bridge RtFsmKBX.rta_fsm_AXJKF at cost 0, and cinpAX_sub.
    The plan cost is g-residue's B table's: pcost := RtCostTabBX.pcost_tab (= CT_CALL;          ), as A's
    RtCostTabAX.pcost_tab (d3; g-residue       ).
    The fake-stack budget is        's B stacks': fsstk := W5E.RtStkA.fsstkA (= RT_STACK;            ), as A's
    W5D.RtStkA.fsstkA, with HFS by its HFS_B (d4;               ).
    Left as Section premises (none is an instance law):
    - MR_mat (a premise of the final M3, as at A);
    - SDF : rtb_settings_decode_stmtF (pc-inflate's         proves it as UB_rt_settings_decode_pf
      .rtb_settings_decode_proofF; then [exact] it). *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RT_B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RTB_rec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RTB_flag.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMSpec Asan.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB Asan.ZL2W.RtKitA
  AsanUbsan.ZL2W.RtM2ShB AsanUbsan.ZL2W.RtM2FsB AsanUbsan.ZL2W.RtEnvB0 AsanUbsan.ZL2W.RtEnvB5 AsanUbsan.ZL2W.RtEnvBX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtM3DefsPB
  AsanUbsan.ZL2W.UB_rt_plan_chainB0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtEnvBXLawsJK2
  AsanUbsan.ZL2W.RtDeflInpBX AsanUbsan.ZL2W.RtEnvLawsJ2B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtM3DefsPKB
  AsanUbsan.ZL2W.RtM2FsJKFB AsanUbsan.ZL2W.RtM2FsFFB AsanUbsan.ZL2W.UB_rt_plan_chainJKB
  AsanUbsan.ZL2W.UB_rt_plan_fakeJKB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtLawsRtbaB
  AsanUbsan.ZL2W.RtLawsRtbaXB AsanUbsan.ZL2W.RtLawsRtbaX2B AsanUbsan.ZL2W.RtFsmKBX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtCostTabBX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5E.RtStkA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.RtbArA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5E.RtbaSlotsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5E.ImplJAProofs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.AS.AsanAcct.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* the body that zify_convert_to_euclidean_division_equations_flag has here comes from AsanUbsan/W5B/AS/AsanPlanSound.v
  *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageB.rtb_psegs.

(** HFS at B's RT_STACK (A: RtPlanChainAX.HFS at W5D.RtStkA.fsstkA = RT_STACK) *)
Lemma HFS_RT : 208 <= RT_STACK.
Proof. unfold RT_STACK. lia. Qed.

Section PlanChainBX.
Context {CE__ : Ceiling} {AR__ : RtMSpecA.AsanRes} {LAY : layoutA}.
Local Notation RTBA := (@RtbArA.RTBA CE__ AR__ LAY).
Local Notation St := ubsan_halts.Spec.Prog.PState.
Variable rt_cstatic : Z -> Prop.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Hypothesis MR_mat : forall mm mo mo', MR mm mo ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.AS.AsanAcct.same_but_materialized mo mo' ->
  MR mm mo'.
(** the fake-stack budget:        's B stacks' (A: W5D.RtStkA.fsstkA = RT_STACK), and its frame room for RtFsmKBX *)
Local Notation fsstk := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.RtStkA.fsstkA.
Lemma HFS : 208 <= fsstk.
Proof. exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5E.RtStkA.HFS_B. Qed.
(** the plan chain's cost bound: the B table's (A: RtCostTabAX.pcost_tab) *)
Local Notation pcost := RtCostTabBX.pcost_tab.
Lemma HP0 : 0 <= pcost.
Proof. unfold RtCostTabBX.pcost_tab, RtCostTabBX.CT_CALL. lia. Qed.
(** SDF: pc-inflate's UB_rt_settings_decode_pf r2 proves it (gd/w/sdfb/r2); a premise until that text is packaged *)
Hypothesis SDF : rtb_settings_decode_stmtF.

Local Notation envR := (envAX (St := St) Core.ZL2.RtMSpec.gaddr (rts RTBA) (ART RTBA) (rt_live RTBA) (rt_frames RTBA)
  (rt_sp0 RTBA)
                         (rt_ceil RTBA) slot5_B rt_cstatic flag5_B W5E.RtbaSlotsA.allowBA).
Local Notation frameR := (frameAX (St := St)).
Local Notation clientR := (clientAX (St := St)).
Local Notation ffrR := (ffrAX (St := St)).
Local Notation ffreshR := (@ffreshAX St (rts RTBA) (ART RTBA) (rt_frames RTBA) ff5_B).
Local Notation ffrelR := (@ffrelAX St (rts RTBA) (ART RTBA) (rt_frames RTBA)).
Local Notation ffheldR := (ffheldAX (St := St) (rts RTBA) (ART RTBA) (rt_frames RTBA) flag5_B).
Local Notation glkR := (RtEnvBXLawsJK2.glk2 (St := St) RTBA Core.ZL2.RtMSpec.gaddr (ART RTBA) (rt_live RTBA) (rt_frames
  RTBA) (rt_sp0 RTBA)
                         (rt_ceil RTBA) slot5_B rt_cstatic flag5_B W5E.RtbaSlotsA.allowBA).

(** the fake-stack call's cost at AX: 0 *)
Definition fsm_cost0 (c : rcX) (O : list (Core.ZL2.RtMSpec.gptr * Z)) (A n FF0 : Z) (m0 : mem) : Z := 0.

(** the fake-stack call's fake-only K contract at RTBA, cost 0 *)
Lemma FSMKF_BX : RtM2FsJKFB.rtb_fsm_specJKF step nexit silent MR RTBA envR frameR clientR ffrR fsstk ffreshR ffcellsAX
  ffheldR glkR fsm_cost0.
Proof.
  exact (RtFsmKBX.rta_fsm_AXJKF step nexit silent MR rt_cstatic fsstk fsm_cost0 RtLawsRtbaB.ARTM_ms_RTBA MR_mat HFS
           (fun _ _ _ _ _ _ => Z.le_refl 0)).
Qed.

(** the instance's laws by name (RtPlanChainAX's list at A, relocated): each obligation of the two arms is closed by
    exactly one of them; SDF and MR_mat are the Section premises *)
Local Ltac lawsBX :=
  first [ exact (RtLawsRtbaXB.LAWS_X rt_cstatic) | exact (RtLawsRtbaXB.CLAWS_X rt_cstatic) | exact
    RtLawsRtbaXB.L_cmono_X | exact RtLawsRtbaXB.L_csub_X
        | exact (RtLawsRtbaX2B.L_cown_X2 rt_cstatic) | exact (RtLawsRtbaXB.LSE_X rt_cstatic) | exact RtLawsRtbaXB.LSF_X
          | exact (RtLawsRtbaXB.LSP_X rt_cstatic)
        | exact (RtLawsRtbaX2B.LSFREE_X2 rt_cstatic) | exact (RtLawsRtbaX2B.LSOWN_ff_X2 rt_cstatic) | exact
          (RtLawsRtbaXB.LFP_X rt_cstatic)
        | exact RtLawsRtbaB.LFC_RTBA | exact (RtLawsRtbaXB.LF8_X rt_cstatic) | exact (RtLawsRtbaXB.LF9_X rt_cstatic) |
          exact (RtLawsRtbaXB.JLAWS_X rt_cstatic)
        | exact RtLawsRtbaB.ARTM_ms_RTBA | exact (RtLawsRtbaX2B.LIMG_X2 rt_cstatic) | exact (RtLawsRtbaX2B.L_fresh_X2
          rt_cstatic)
        | exact (RtLawsRtbaXB.GLK_MONO_X rt_cstatic) | exact SDF | exact MR_mat | exact RtDeflInpBX.cinpAX_sub ].

(** the fake arm *)
Lemma plan_fakeBX : UB_rt_plan_chainJKB.pcb_fake_oblJK step nexit silent MR RTBA envR frameR clientR ffrR ffrelR
  ffcellsAX ffheldR glkR
  RtDeflInpBX.cinpAX.
Proof.
  eapply UB_rt_plan_fakeJKB.pcb_fakeJK; lawsBX.
Qed.

Theorem plan_chainBX : RtM3DefsPKB.plan_chain_stmtJKB step nexit silent MR RTBA envR frameR clientR fsstk ffrR ffreshR
  ffrelR
  ffcellsAX ffheldR glkR pcost RtDeflInpBX.cinpAX.
Proof using CE__ AR__ LAY rt_cstatic step nexit silent MR MR_mat SDF.
  eapply UB_rt_plan_chainJKB.pcb_chainJK;
    first [lawsBX | exact FSMKF_BX | exact plan_fakeBX | (intros; unfold fsm_cost0; exact HP0)].
Qed.
End PlanChainBX.
