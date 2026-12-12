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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import MState Mem Frame Cells Step Arr Exec ImageA RzCPS Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Gz.GzDefs asan_ubsan_agrees.Gz.GzRel asan_ubsan_agrees.Gz.GzContracts asan_ubsan_agrees.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop plain_halts.ZL2.RtMProg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_state.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RT_B.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RTB_rec.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RTB_flag.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtImageB RtKitB RtM2ShB RtM2FsB RtEnvB0 RtEnvB5 RtEnvBX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtM3DefsPB UB_rt_plan_chainB0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtEnvBXLawsJK2 RtDeflInpBX RtEnvLawsJ2B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtM3DefsPKB RtM2FsJKFB RtM2FsFFB UB_rt_plan_chainJKB UB_rt_plan_fakeJKB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtLawsRtbaB RtLawsRtbaXB RtLawsRtbaX2B RtFsmKBX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtCostTabBX.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbArA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaSlotsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJAProofs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanAcct.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Module RMS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.
Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Module PRG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Prog.
Module J := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtEnvBXLawsJK2.
Module RSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaSlotsA.
Module RIB := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflInpBX.
Module PKB := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM3DefsPKB.
Module FJF := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2FsJKFB.
Module PCB := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.UB_rt_plan_chainJKB.
Module PFB := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.UB_rt_plan_fakeJKB.
Module LR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLawsRtbaB.
Module LX := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLawsRtbaXB.
Module X2 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLawsRtbaX2B.
Module FSM := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtFsmKBX.
Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageB.rtb_psegs.

(** HFS at B's RT_STACK (A: RtPlanChainAX.HFS at W5D.RtStkA.fsstkA = RT_STACK) *)
Lemma HFS_RT : 208 <= RT_STACK.
Proof. unfold RT_STACK. lia. Qed.

Section PlanChainBX.
Context {CE__ : Ceiling} {AR__ : RMSA.AsanRes} {LAY : layoutA}.
Local Notation RTBA := (@RtbArA.RTBA CE__ AR__ LAY).
Local Notation St := PRG.PState.
Variable rt_cstatic : Z -> Prop.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanAcct.same_but_materialized mo mo' ->
  MR mm mo'.
(** the fake-stack budget:        's B stacks' (A: W5D.RtStkA.fsstkA = RT_STACK), and its frame room for RtFsmKBX *)
Local Notation fsstk := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.fsstkA.
Lemma HFS : 208 <= fsstk.
Proof. exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.HFS_B. Qed.
(** the plan chain's cost bound: the B table's (A: RtCostTabAX.pcost_tab) *)
Local Notation pcost := RtCostTabBX.pcost_tab.
Lemma HP0 : 0 <= pcost.
Proof. unfold RtCostTabBX.pcost_tab, RtCostTabBX.CT_CALL. lia. Qed.
(** SDF: pc-inflate's UB_rt_settings_decode_pf r2 proves it (gd/w/sdfb/r2); a premise until that text is packaged *)
Hypothesis SDF : rtb_settings_decode_stmtF.

Local Notation envR := (envAX (St := St) RMS.gaddr (rts RTBA) (ART RTBA) (rt_live RTBA) (rt_frames RTBA) (rt_sp0 RTBA)
                         (rt_ceil RTBA) slot5_B rt_cstatic flag5_B RSA.allowBA).
Local Notation frameR := (frameAX (St := St)).
Local Notation clientR := (clientAX (St := St)).
Local Notation ffrR := (ffrAX (St := St)).
Local Notation ffreshR := (@ffreshAX St (rts RTBA) (ART RTBA) (rt_frames RTBA) ff5_B).
Local Notation ffrelR := (@ffrelAX St (rts RTBA) (ART RTBA) (rt_frames RTBA)).
Local Notation ffheldR := (ffheldAX (St := St) (rts RTBA) (ART RTBA) (rt_frames RTBA) flag5_B).
Local Notation glkR := (J.glk2 (St := St) RTBA RMS.gaddr (ART RTBA) (rt_live RTBA) (rt_frames RTBA) (rt_sp0 RTBA)
                         (rt_ceil RTBA) slot5_B rt_cstatic flag5_B RSA.allowBA).

(** the fake-stack call's cost at AX: 0 *)
Definition fsm_cost0 (c : rcX) (O : list (RMS.gptr * Z)) (A n FF0 : Z) (m0 : mem) : Z := 0.

(** the fake-stack call's fake-only K contract at RTBA, cost 0 *)
Lemma FSMKF_BX : FJF.rtb_fsm_specJKF step nexit silent MR RTBA envR frameR clientR ffrR fsstk ffreshR ffcellsAX
  ffheldR glkR fsm_cost0.
Proof.
  exact (FSM.rta_fsm_AXJKF step nexit silent MR rt_cstatic fsstk fsm_cost0 LR.ARTM_ms_RTBA MR_mat HFS
           (fun _ _ _ _ _ _ => Z.le_refl 0)).
Qed.

(** the instance's laws by name (RtPlanChainAX's list at A, relocated): each obligation of the two arms is closed by
    exactly one of them; SDF and MR_mat are the Section premises *)
Local Ltac lawsBX :=
  first [ exact (LX.LAWS_X rt_cstatic) | exact (LX.CLAWS_X rt_cstatic) | exact LX.L_cmono_X | exact LX.L_csub_X
        | exact (X2.L_cown_X2 rt_cstatic) | exact (LX.LSE_X rt_cstatic) | exact LX.LSF_X | exact (LX.LSP_X rt_cstatic)
        | exact (X2.LSFREE_X2 rt_cstatic) | exact (X2.LSOWN_ff_X2 rt_cstatic) | exact (LX.LFP_X rt_cstatic)
        | exact LR.LFC_RTBA | exact (LX.LF8_X rt_cstatic) | exact (LX.LF9_X rt_cstatic) | exact (LX.JLAWS_X rt_cstatic)
        | exact LR.ARTM_ms_RTBA | exact (X2.LIMG_X2 rt_cstatic) | exact (X2.L_fresh_X2 rt_cstatic)
        | exact (LX.GLK_MONO_X rt_cstatic) | exact SDF | exact MR_mat | exact RIB.cinpAX_sub ].

(** the fake arm *)
Lemma plan_fakeBX : PCB.pcb_fake_oblJK step nexit silent MR RTBA envR frameR clientR ffrR ffrelR ffcellsAX ffheldR glkR
  RIB.cinpAX.
Proof.
  eapply PFB.pcb_fakeJK; lawsBX.
Qed.

Theorem plan_chainBX : PKB.plan_chain_stmtJKB step nexit silent MR RTBA envR frameR clientR fsstk ffrR ffreshR ffrelR
  ffcellsAX ffheldR glkR pcost RIB.cinpAX.
Proof using CE__ AR__ LAY rt_cstatic step nexit silent MR MR_mat SDF.
  eapply PCB.pcb_chainJK;
    first [lawsBX | exact FSMKF_BX | exact plan_fakeBX | (intros; unfold fsm_cost0; exact HP0)].
Qed.
End PlanChainBX.
