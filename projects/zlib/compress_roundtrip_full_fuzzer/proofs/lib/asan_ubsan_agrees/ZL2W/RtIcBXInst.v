(** * ZL2W.RtIcBXInst — texts 4 / 5's ICK / ICKF at the B instance, with the cap cure (       ,           ;          
      s2 /        s3: "        ... is named RtIcBXInst").  NEW.
    The B twin of        's RtIcAXInst (                ), at the instance RtInflJCB (       ) fixes: step / nexit /
    silent / MR := ZL2.RtPairA.nstep_ok / Lib.Nodes.nexit / ZL2.RtPairSim.mem_node / W5D.JInstS.MRS, RT := W5E's RTBA,
    with RtEnvBX's AX forms at rt_slot5 := slot5_B, rt_flag5 := flag5_B, rt_allowB := W5E RtbaSlotsA.allowBA and the
    client statics rt_cstatic ABSTRACT (as B texts 4 / 5):
    - [INFLATEK_B5]: bx-r4's RtInflBXJK.rta_inflate_AXJK at RTBA with isr / isown :=        's RtIRepBX.isrA / isownA,
      ichg :=        's RtIchgCapBX.ichgMB (the cap), INFJ := RtIchgCapBX.infj_capMB over        's RtInflJBX.INFJ_BXC
      over the binder INFJA (INFJ at RTCA at ichgAB; the instance passes        's RtInflJCB.INFJ_CA_B, which keeps
      ICOST_OK named), ICHG := RtIchgCapBX.ichg_capMB at
      ipot := RtIchgCapBX.ipot_win M_win, and W5E's runtime records (RtbaSlotsA.AF_RTBA; RtcGlueA's AXF / KS / KC / K5 /
      KSH; [ART_fr_held_RTB] below; RtbaLawsA.ART_live_place_RTBA; RtStkA.zstkA / ZSTK_inflA);
    - [MEMCMPK_B5] / [READK_B5]: RtBcmpBXJK.rta_memcmp_AXJK at cost 0 and       's RtReadBXJK.rta_read_AXJK at cost 0
      with fstk := RtStkA.fcstkA, their runtime facts from W5E (        's RtbaCmpA.rtba_icells_cmp among them);
    - [ICK_B5]:        's RtIcWBXJK.ic_whole_BXJK over those (ISR_K := RtIRepBX.isrA_keep, HIC := W5E.RtStkA.HIC_A,
      CMZ by 0);
    - [ICKF_B5]:        's RtIcFBXJK.ic_file_BXJK over those (HIC :=        's RtIcHicBX.HICF_BX, CMZ / CRZ by 0).
    NMW3 / NMWF are CLOSED here: their charge conjuncts (b) / (c) by the cap ([chg_le_nmw]: ichgMB <= M_win <= nmw,
    memcmp's cost 0), their cneed conjunct (a) by the binder ICN (icost under nmw).
    Left OPEN, as binders: icost / INFJA, need_icw / need_icf / nmw, ICN, HNWM (M_win <= nmw), NTIE; plus KCS (texts
    4 / 5's), and for ICKF ERRNS / READJH (text 5's; READJH closes by        's DrvJRtbaB at the instance).
    ipot is FIXED at ipot_win M_win (the cap's ICHG is stated there), so ICHG is closed, not a binder. No Module alias. *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtM2Defs RtM2MemDefs RtM2DefsB RtM2MemDefsB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtEnvBXLawsJK2 RtM2DefsJKB RtM2FileDefsJKB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtIcWBXJK RtIcFBXJK RtIcHicBX RtInflBXJK RtBcmpBXJK RtReadBXJK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtM2ZDefs RtM2FileDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtIRepBX RtIchgCapBX RtInflJSB RtInflJBX DiagIoJHB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbArA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcArA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaSlotsA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaLawsA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcGlueA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaLiftV.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaCmpA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5D.JInstS.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5D.JInstSP.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtPairA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtPairSim.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).

(** memcmp's and read's AX costs at this instance: neither spends credit (as RtIcAXInst's) *)
Definition cmp_cost0B (O : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr * Z)) (A B : Z) (xs ys : list Z) : Z := 0.
Definition cr_cost0B (O1 O2 : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr * Z))
  (b : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr) (k fd want : Z) : Z := 0.

(** ISRZ at the B rep: isrA i m S is irep i x s_z plus the stream's memory (RtIRepBX l.51, RtInflBXJK l.129) *)
Lemma ISRZ_B : forall i m S, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIRepBX.isrA i m S ->
  exists x s_z, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtInflBXJK.irep i x s_z.
Proof. intros i m S (x & s_z & _ & H1 & H2). exists x, s_z. exact (conj H1 H2). Qed.

(** the same at        's restated irepB (the same body as bx-r4's irep) *)
Lemma ISRZ_Bc : forall i m S, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIRepBX.isrA i m S ->
  exists x s_z, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIchgCapBX.irepB i x s_z.
Proof. intros i m S (x & s_z & _ & H1 & H2). exists x, s_z. exact (conj H1 H2). Qed.

Section IcB5.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.AsanRes} {LAY : layoutA}.
Local Notation RTBA := (@RtbArA.RTBA CE__ AR__ LAY).
Local Notation St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Prog.PState.
Local Notation nstep := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtPairA.nstep_ok.
Local Notation mnode := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtPairSim.mem_node.
Local Notation MRSp := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5D.JInstSP.MRSp.

(** ART_fr_held at RTBA: frames are fixed by memory (W5E RtcGlueA.ART_fr_det_RTBA) *)
Lemma ART_fr_held_RTB : forall (Σ Σ' : rts RTBA) (m : mem) (f : Z), ART RTBA Σ m -> ART RTBA Σ' m ->
  rt_frames RTBA Σ' = [(f, 5%nat)] -> rt_frames RTBA Σ = [(f, 5%nat)].
Proof.
  intros Σ Σ' m f H H' E. rewrite (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcGlueA.ART_fr_det_RTBA Σ Σ' m H H').
  exact E.
Qed.

Variable rt_cstatic : Z -> Prop.

Local Notation envR := (envAX (St := St) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr (rts RTBA) (ART RTBA) (rt_live RTBA) (rt_frames RTBA) (rt_sp0 RTBA)
                         (rt_ceil RTBA) slot5_B rt_cstatic flag5_B OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaSlotsA.allowBA).
Local Notation frameR := (frameAX (St := St)).
Local Notation clientR := (clientAX (St := St)).
Local Notation ffrR := (ffrAX (St := St)).
Local Notation ffheldR := (ffheldAX (St := St) (rts RTBA) (ART RTBA) (rt_frames RTBA) flag5_B).
Local Notation glkR := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtEnvBXLawsJK2.glk2 (St := St) RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr (ART RTBA) (rt_live RTBA) (rt_frames RTBA) (rt_sp0 RTBA)
                         (rt_ceil RTBA) slot5_B rt_cstatic flag5_B OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaSlotsA.allowBA).

(** W5E's runtime facts at RTBA (RtIcAXInst's rt_facts at B) *)
Local Ltac rt_factsB :=
  first [ exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaSlotsA.AF_RTBA
        | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcGlueA.ART_fr_det_RTBA
        | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcGlueA.K5_RTBA
        | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcGlueA.KSH_RTBA
        | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5D.JInstSP.MRSp_mat
        | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaSlotsA.ART_flag_place_RTBA
        | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaLawsA.ART_live_ff_apart_RTBA
        | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaCmpA.rtba_icells_cmp
        | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaLiftV.rtba_shw
        | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaLiftV.rtba_ic
        | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.CMSTK_B
        | (intros Σ m f H S; exact (proj1 (proj2 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaSlotsA.ART_flag_place_RTBA Σ m f H S))))
        | (intros; unfold cmp_cost0B, cr_cost0B; lia)
        | (cbv beta; unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.fcstkA; lia) ].

Lemma MEMCMPK_B5 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2DefsJKB.rta_memcmp_specJK nstep nexit mnode MRSp RTBA
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr envR frameR clientR OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.cstkA
  glkR cmp_cost0B ffrR ffheldR.
Proof. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtBcmpBXJK.rta_memcmp_AXJK; rt_factsB. Qed.

(** text 5's ERRNS and READJH (named here, as at A; READJH closes by        's DrvJRtbaB at the instance) *)
Hypothesis ERRNS : forall a, rt_cstatic a ->
  ~ (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.ERRNO_A <= a < OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.ERRNO_A + 4).
Hypothesis READJH : @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DiagIoJHB.read_implJH nstep nexit mnode MRSp RTBA St.

Lemma READK_B5 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2FileDefsJKB.rta_read_specJK nstep nexit mnode MRSp RTBA
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.reffA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr envR frameR
  (fun _ => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.fcstkA) glkR cr_cost0B.
Proof.
  eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtReadBXJK.rta_read_AXJK;
    first [ exact READJH | exact ERRNS | rt_factsB ].
Qed.

(** inflate's K top at RTBA, at the capped charge, over INFJ at RTCA through        's bridge. INFJA is the J
    statement at RTCA at        's ichgAB (        's ichgA, the same body); the instance passes        's
    RtInflJCB.INFJ_CA_B cu u2win icost ICOST_OK there (its ichg is RtInflJAB.ichgA, equal by unfolding), so this text
    reads neither          nor the loop chain behind INFJ_CA_B. *)
Definition INFLATEK_B5 := fun KCS cu u2win icost
    (INFJA : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtInflJSB.inflate_JMstmtA nstep nexit mnode MRSp
       (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcArA.RTCA CE__ AR__ LAY) cu u2win
       OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIRepBX.isrA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIRepBX.isownA icost
       OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIchgCapBX.ichgAB) =>
  @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtInflBXJK.rta_inflate_AXJK CE__ AR__ nstep nexit mnode MRSp RTBA
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaSlotsA.AF_RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcGlueA.AXF_RTBA
    cu u2win slot5_B rt_cstatic flag5_B OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaSlotsA.allowBA
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIRepBX.isrA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIRepBX.isownA icost
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIchgCapBX.ichgMB
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIchgCapBX.infj_capMB CE__ AR__ nstep nexit mnode MRSp RTBA cu u2win
       OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIRepBX.isrA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIRepBX.isownA icost
       ISRZ_Bc
       (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtInflJBX.INFJ_BXC CE__ AR__ LAY nstep nexit mnode MRSp cu u2win
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIRepBX.isrA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIRepBX.isownA icost
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIchgCapBX.ichgAB INFJA))
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIchgCapBX.ipot_win OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIchgCapBX.M_win)
    ISRZ_B OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIchgCapBX.ichg_capMB KCS
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcGlueA.KS_RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcGlueA.KC_RTBA
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcGlueA.K5_RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcGlueA.KSH_RTBA
    ART_fr_held_RTB OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaLawsA.ART_live_place_RTBA
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.zstkA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.ZSTK_inflA.

(** the cap closes NMW3 / NMWF's charge conjuncts (b) / (c) (          s2): the charge is ichgMB <= M_win <= nmw, and
    memcmp's cost is 0; the cneed conjunct (a) is the binder ICN (icost under nmw, O4's row) *)
Lemma chg_le_nmw : forall (nmw : Z) i inp room fl r, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIchgCapBX.M_win <= nmw ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIchgCapBX.ichgMB i inp room fl r + 0 <= nmw
  /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIchgCapBX.ichgMB i inp room fl r <= nmw.
Proof.
  intros nmw i inp room fl r H. pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIchgCapBX.ichgMB_le i inp room fl r).
  lia.
Qed.

(** text 4's ICK at B *)
Definition ICK_B5 := fun KCS cu u2win icost INFJA need_icw nmw
    (ICN : forall n room, icost n room <= nmw) (HNWM : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIchgCapBX.M_win <= nmw)
    NTIE =>
  @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIcWBXJK.ic_whole_BXJK CE__ AR__ LAY rt_cstatic nstep nexit mnode MRSp
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5D.JInstSP.MRSp_mat cu u2win
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIRepBX.isrA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIRepBX.isownA
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIRepBX.isrA_keep
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.cstkA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.zstkA
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.icstkA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.HIC_A
    _ _ _ cmp_cost0B need_icw
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIchgCapBX.ipot_win OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIchgCapBX.M_win)
    nmw (INFLATEK_B5 KCS cu u2win icost INFJA) MEMCMPK_B5
    (fun O A B xs ys => Z.le_refl 0)
    (fun Ob pl r R PE exp P p2 p2' rc is1 used outb off => conj (ICN _ _) (chg_le_nmw nmw _ _ _ _ _ HNWM))
    NTIE.

(** text 5's ICKF at B *)
Definition ICKF_B5 := fun KCS cu u2win icost INFJA need_icf nmw
    (ICN : forall n room, icost n room <= nmw) (HNWM : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIchgCapBX.M_win <= nmw)
    NTIE =>
  @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIcFBXJK.ic_file_BXJK CE__ AR__ LAY rt_cstatic nstep nexit mnode MRSp
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5D.JInstSP.MRSp_mat cu u2win
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIRepBX.isrA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIRepBX.isownA
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIRepBX.isrA_keep
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.cstkA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.zstkA
    (fun _ => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.fcstkA)
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtStkA.icstkA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIcHicBX.HICF_BX
    _ _ _ cmp_cost0B cr_cost0B need_icf
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIchgCapBX.ipot_win OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIchgCapBX.M_win)
    nmw (INFLATEK_B5 KCS cu u2win icost INFJA) MEMCMPK_B5 READK_B5
    (fun O A B xs ys => Z.le_refl 0) (fun O1 O2 b k fd want => Z.le_refl 0)
    (fun eb Ok pl r R P p2 p2' rc is1 used outb => conj (ICN _ _) (proj2 (chg_le_nmw nmw _ _ _ _ _ HNWM)))
    NTIE.
End IcB5.
