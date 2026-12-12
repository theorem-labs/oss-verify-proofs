(** * ZL2W.RtIcAXInst — texts 4 / 5's ICK / ICKF at the A5 instance, composed from live's dischargers over r3's
      INFJ_A5 (       ,           ;           s1: "ICK / ICKF composition at A:        , GO").  NEW.
    At step / nexit / silent / MR := ZL2.RtPairA.nstep_ok / Lib.Nodes.nexit / ZL2.RtPairSim.mem_node / W5D.JInstS.MRS,
    RT := RTBA, with RtEnvAX's AX forms at rt_slot5 := slot5_B, rt_flag5 := flag5_B, rt_allowB := RtbaSlotsA.allowBA
    and the client statics rt_cstatic ABSTRACT (as texts 4 / 5; CstaticNeA.client_static_ne at FUZZJ's instance):
    - [INFLATEK_A5]: ZL2W/RtInflAXJK.rta_inflate_AXJK at RTBA with isr / isown / ichg := RtIRepAX.isrA / isownA /
      RtInflJA.ichgA, INFJ := r3's RtInflJAX.INFJ_AXC at the instance (as RtM3AXInst.INFJ_A5: MALLCH_CA / MALLOCV_CA
      from        /       , ZFACTS := zfacts_proof), AF := RtbaSlotsA.AF_RTBA, AXF / KS / KC / K5 / KSH :=
      W5D/RtcGlueA's _RTBA, ART_fr_held := [ART_fr_held_RTBA] (below, from RtcGlueA.ART_fr_det_RTBA),
      ART_live_place := RtbaLawsA.ART_live_place_RTBA, zstk := RtStkA.zstkA, ZSTK := RtStkA.ZSTK_inflA,
      ISRZ := [ISRZ_A] (below: isrA is irep plus the stream's memory);
    - [MEMCMPK_A5] / [READK_A5]: RtBcmpAXJK.rta_memcmp_AXJK at cost 0 ([cmp_cost0], as RtM2WholeAX.cm_cost0), RtReadAXJK.rta_read_AXJK
      at cost 0 ([cr_cost0]) and fstk := RtStkA.fcstkA, their runtime facts as text 3's (RtM2WholeAX's rt_facts);
    - [ICK_A5]: ZL2W/RtIcWAXJK.ic_whole_AXJK over those (ISR_K := RtIRepAX.isrA_keep, HIC := RtStkA.HIC_A, CMZ by 0);
    - [ICKF_A5]: ZL2W/RtIcFAXJK.ic_file_AXJK over those (HIC := [HICF5], CMZ / CRZ by 0).
    Left OPEN, as binders (          OPEN list O3 / O4 and the cost table's choices): icost / ICOST_OK (INFJ_A5's),
    ipot / ICHG (the inflate potential and its charge law), need_icw / need_icf / nmw / NMW3 / NMWF / NTIE; plus
    KCS (texts 4 / 5's), and for ICKF ERRNS / READJH (text 5's; closed in live at the FUZZJ instance). No Module alias.
    r2 (       ,           /         NMW3 / NMWF's charge conjuncts are false at ichgA; the cap cure,               's
          ): INFLATEK_A5 runs at ichg := RtIchgCapAX.ichgM, INFJ := infj_capM over INFJ_AXC, ipot := ipot_win M_win,
    ICHG := ichg_capM; ICK_A5 / ICKF_A5 fix ipot := ipot_win M_win and nmw := M_win and CLOSE NMW3 / NMWF (the cneed
    conjunct by the entry bound HICM : icost <= M_win, the charge conjuncts by ichgM_le). Left OPEN now: icost /
    ICOST_OK (O3) / HICM (o5-r1's o4_NMW3_cneed at icostM), need_icw / need_icf with NTIE (o5-r1's o4_NTIE at
    need_icwM), KCS, and for ICKF ERRNS / READJH. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import MState Mem Frame Cells Step Arr Exec ImageA RzCPS Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Gz.GzDefs plain_halts.Gz.GzRel plain_halts.Gz.GzContracts plain_halts.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop plain_halts.ZL2.RtMProg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_state.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RT_B.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_rec.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_flag.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import RtImageA RtKitA RtM2ShA RtM2FsA RtEnvA0 RtEnvA5 RtEnvAX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import RtM2Defs RtM2MemDefs RtM2DefsA RtM2MemDefsA RtM3DefsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtEnvAXLawsJK2 RtM2DefsJK RtM2FileDefsJK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtIcWAXJK RtIcFAXJK RtInflAXJK RtBcmpAXJK RtReadAXJK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import RtM2ZDefs RtM2FileDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtIRepAX RtInflJA RtInflJAX DiagIoJH.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcaMallocJ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcaMallocV.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.IBrFacts.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIchgAskAX OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIchgWinAX.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIchgCapAX.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbArA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaLawsA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcGlueA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaLiftV.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaCmpA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtStkA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.JInstS OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.MrsVmgrowA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.JInstSP OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.JInstSPK.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairSim.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).

(** memcmp's and read's AX costs at this instance: neither spends credit (as RtM2WholeAX.cm_cost0) *)
Definition cmp_cost0 (O : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr * Z)) (A B : Z) (xs ys : list Z) : Z := 0.
Definition cr_cost0 (O1 O2 : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr * Z))
  (b : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr) (k fd want : Z) : Z := 0.

(** ISRZ at the AX rep: isrA i m S is irep i x s_z plus the stream's memory (RtIRepAX l.50, RtInflAXJK l.127) *)
Lemma ISRZ_A : forall i m S, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIRepAX.isrA i m S ->
  exists x s_z, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtInflAXJK.irep i x s_z.
Proof. intros i m S (x & s_z & _ & H1 & H2). exists x, s_z. exact (conj H1 H2). Qed.

Section IcA5.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.AsanRes} {LAY : layoutA}.
Local Notation RTBA := (@RtbArA.RTBA CE__ AR__ LAY).
Local Notation St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState.
Local Notation nstep := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairA.nstep_ok.
Local Notation mnode := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairSim.mem_node.
Local Notation MRSp := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.JInstSP.MRSp.

(** ART_fr_held at RTBA: frames are fixed by memory (RtcGlueA.ART_fr_det_RTBA) *)
Lemma ART_fr_held_RTBA : forall (Σ Σ' : rts RTBA) (m : mem) (f : Z), ART RTBA Σ m -> ART RTBA Σ' m ->
  rt_frames RTBA Σ' = [(f, 5%nat)] -> rt_frames RTBA Σ = [(f, 5%nat)].
Proof.
  intros Σ Σ' m f H H' E. rewrite (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcGlueA.ART_fr_det_RTBA Σ Σ' m H H').
  exact E.
Qed.

(** IcF's stack table at fstk := fcstkA (RtStkA's HIC_A and HICF_A) *)
Lemma HICF5 :
  0 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtStkA.zstkA ZInflate
  /\ 0 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtStkA.cstkA RCMemcmp
  /\ 0 <= (fun _ : RtM2FileDefs.rt_fcallee => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtStkA.fcstkA) RFRead
  /\ 112 + OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtStkA.zstkA ZInflate <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtStkA.icstkA
  /\ 112 + OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtStkA.cstkA RCMemcmp <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtStkA.icstkA
  /\ 112 + (fun _ : RtM2FileDefs.rt_fcallee => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtStkA.fcstkA) RFRead
     <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtStkA.icstkA.
Proof.
  pose proof OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtStkA.HIC_A as (H1 & H2 & H3 & H4).
  pose proof OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtStkA.HICF_A as (H5 & H6).
  cbv beta. repeat split; assumption.
Qed.

Variable rt_cstatic : Z -> Prop.

Local Notation envR := (envAX (St := St) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (rts RTBA) (ART RTBA) (rt_live RTBA) (rt_frames RTBA) (rt_sp0 RTBA)
                         (rt_ceil RTBA) slot5_B rt_cstatic flag5_B OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA.allowBA).
Local Notation frameR := (frameAX (St := St)).
Local Notation clientR := (clientAX (St := St)).
Local Notation ffrR := (ffrAX (St := St)).
Local Notation ffheldR := (ffheldAX (St := St) (rts RTBA) (ART RTBA) (rt_frames RTBA) flag5_B).
Local Notation glkR := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLawsJK2.glk2 (St := St) RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (ART RTBA) (rt_live RTBA) (rt_frames RTBA) (rt_sp0 RTBA)
                         (rt_ceil RTBA) slot5_B rt_cstatic flag5_B OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA.allowBA).

(** text 3's runtime facts at RTBA (RtM2WholeAX's rt_facts, the alternatives memcmp / read need) *)
Local Ltac rt_facts :=
  first [ exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA.AF_RTBA
        | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcGlueA.ART_fr_det_RTBA
        | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcGlueA.K5_RTBA
        | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcGlueA.KSH_RTBA
        | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.JInstSP.MRSp_mat
        | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA.ART_flag_place_RTBA
        | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaLawsA.ART_live_ff_apart_RTBA
        | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaCmpA.rtba_icells_cmp
        | exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaLiftV.rtba_shw
        | (intros Σ m f H S; exact (proj1 (proj2 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA.ART_flag_place_RTBA Σ m f H S))))
        | (intros Σ m H; pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaLiftV.rtba_ic Σ m H) as IC; tauto)
        | (intros; unfold cmp_cost0, cr_cost0; lia)
        | (cbv [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtStkA.cstkA RT_STACK]; lia)
        | (cbv beta; unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtStkA.fcstkA; lia) ].

Lemma MEMCMPK_A5 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM2DefsJK.rta_memcmp_specJK nstep nexit mnode MRSp RTBA
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr envR frameR clientR OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtStkA.cstkA
  glkR cmp_cost0 ffrR ffheldR.
Proof. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtBcmpAXJK.rta_memcmp_AXJK; rt_facts. Qed.

(** text 5's ERRNS and READJH (closed in live at the FUZZJ instance: CstaticNeA.ERRNS_ne, DiagIoJH.read_implJH_ok) *)
Hypothesis ERRNS : forall a, rt_cstatic a ->
  ~ (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.ERRNO_A <= a < OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.ERRNO_A + 4).
Hypothesis READJH : @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.DiagIoJH.read_implJH nstep nexit mnode MRSp RTBA St.

Lemma READK_A5 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM2FileDefsJK.rta_read_specJK nstep nexit mnode MRSp RTBA
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.reffA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr envR frameR
  (fun _ => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtStkA.fcstkA) glkR cr_cost0.
Proof.
  eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtReadAXJK.rta_read_AXJK;
    first [ exact READJH | exact ERRNS | rt_facts ].
Qed.

(** inflate's K top at RTBA, r2 (          /       , the cap cure): at ichg := RtIchgCapAX.ichgM, its INFJ from r3's
    INFJ_AXC (INFJ at ichgA) by RtIchgCapAX.infj_capM, ipot := RtIchgWinAX.ipot_win M_win and ICHG := ichg_capM
    (              's        /        , as its       zz_inflatek_capM states the switch) *)
Definition INFLATEK_A5 := fun KCS cu u2win icost ICOST_OK =>
  @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtInflAXJK.rta_inflate_AXJK CE__ AR__ nstep nexit mnode MRSp RTBA
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA.AF_RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcGlueA.AXF_RTBA
    cu u2win slot5_B rt_cstatic flag5_B OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA.allowBA
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIRepAX.isrA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIRepAX.isownA icost
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIchgCapAX.ichgM
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIchgCapAX.infj_capM CE__ AR__ nstep nexit mnode MRSp RTBA cu u2win
       OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIRepAX.isrA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIRepAX.isownA icost
       ISRZ_A
       (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtInflJAX.INFJ_AXC CE__ AR__ LAY nstep nexit mnode MRSp
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.JInstSP.MRSp_mat (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.JInstSPK.mr_pcl_RTCA CE__ AR__ LAY)
          (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcaMallocJ.mallc_RTCA_ch OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.JInstSPK.artm_kbl_ok)
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcaMallocV.rtca_mallocV_gen cu u2win
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.IBrFacts.zfacts_proof icost ICOST_OK))
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIchgWinAX.ipot_win OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIchgAskAX.M_win)
    ISRZ_A OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIchgCapAX.ichg_capM KCS
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcGlueA.KS_RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcGlueA.KC_RTBA
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcGlueA.K5_RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtcGlueA.KSH_RTBA
    ART_fr_held_RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaLawsA.ART_live_place_RTBA
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtStkA.zstkA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtStkA.ZSTK_inflA.

(** NMW3 / NMWF at nmw := M_win, r2: the cneed conjunct from the entry bound [HICM] (icost <= M_win; o5-r1's
    o4_NMW3_cneed at icostM), the charge conjuncts by RtIchgCapAX.ichgM_le (no rep), memcmp / read charging 0 *)
Local Ltac nmw_cap HICM :=
  intros; repeat split;
  cbv [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtInflAXJK.infl_cneedAX
       OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtInflAXJK.infl_costAX cmp_cost0 cr_cost0];
  first
    [ apply HICM
    | match goal with
      | |- context [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIchgCapAX.ichgM ?a ?b ?c ?d ?e] =>
          pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIchgCapAX.ichgM_le a b c d e); lia
      end ].

(** text 4's ICK, r2: ipot := ipot_win M_win (INFLATEK_A5's), nmw := M_win; NMW3 closed as above *)
Definition ICK_A5 := fun KCS cu u2win icost ICOST_OK
    (HICM : forall n room : Z, icost n room <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIchgAskAX.M_win)
    need_icw NTIE =>
  @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIcWAXJK.ic_whole_AXJK CE__ AR__ LAY rt_cstatic nstep nexit mnode MRSp
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.JInstSP.MRSp_mat cu u2win
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIRepAX.isrA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIRepAX.isownA
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIRepAX.isrA_keep
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtStkA.cstkA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtStkA.zstkA
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtStkA.icstkA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtStkA.HIC_A
    _ _ _ cmp_cost0 need_icw
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIchgWinAX.ipot_win OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIchgAskAX.M_win)
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIchgAskAX.M_win
    (INFLATEK_A5 KCS cu u2win icost ICOST_OK) MEMCMPK_A5
    (fun O A B xs ys => Z.le_refl 0) ltac:(nmw_cap HICM) NTIE.

(** text 5's ICKF, r2: the same values; NMWF closed as NMW3 *)
Definition ICKF_A5 := fun KCS cu u2win icost ICOST_OK
    (HICM : forall n room : Z, icost n room <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIchgAskAX.M_win)
    need_icf NTIE =>
  @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIcFAXJK.ic_file_AXJK CE__ AR__ LAY rt_cstatic nstep nexit mnode MRSp
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.JInstSP.MRSp_mat cu u2win
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIRepAX.isrA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIRepAX.isownA
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIRepAX.isrA_keep
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtStkA.cstkA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtStkA.zstkA
    (fun _ => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtStkA.fcstkA)
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtStkA.icstkA HICF5
    _ _ _ cmp_cost0 cr_cost0 need_icf
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIchgWinAX.ipot_win OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIchgAskAX.M_win)
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIchgAskAX.M_win
    (INFLATEK_A5 KCS cu u2win icost ICOST_OK) MEMCMPK_A5 READK_A5
    (fun O A B xs ys => Z.le_refl 0) (fun O1 O2 b k fd want => Z.le_refl 0) ltac:(nmw_cap HICM) NTIE.
End IcA5.
