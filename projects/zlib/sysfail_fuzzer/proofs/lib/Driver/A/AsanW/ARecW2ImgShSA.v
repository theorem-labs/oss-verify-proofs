(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Exec Step Frame Arr RunConst ITree Nodes AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2 Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AImg AProto ABase AQConst ARep ARepQ ARepQP AHeapP ASec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require FrameShA AddrAS ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ALayout ARepFrame ASecFacts ARecycleS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ARecW2S ARecW2N ARecW2Q ARecW2G ARecW2H.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.



Local Notation IMGSH_LO := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.shadow_of OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.img_lo)) (only parsing).
Local Notation IMGSH_HI := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.shadow_of OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.img_hi)) (only parsing).



Lemma imgsh_band : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS <= IMGSH_LO /\ IMGSH_LO <= IMGSH_HI
  /\ IMGSH_HI <= addr! OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.KHIGH.
Proof. vm_compute. split; [discriminate | split; discriminate]. Qed.

Lemma imgsh_above_image : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI <= IMGSH_LO.
Proof. vm_compute. discriminate. Qed.

Lemma imgsh_below_shad_top :
  IMGSH_HI <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI / 8 + ASHOFF.
Proof. vm_compute. discriminate. Qed.

 
Lemma instance_in_image : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.img_lo <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AINSTANCE
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AINSTANCE + 920 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI.
Proof. vm_compute. split; discriminate. Qed.

Lemma disjoint_from_Forall_inv : forall (W : list (Z * Z)) A n,
  disjoint_from W A n -> Forall (fun iv : Z * Z => snd iv <= A \/ A + n <= fst iv) W.
Proof.
  induction W as [|[lo hi] W IH]; intros A n D; cbn [disjoint_from] in D; [constructor|].
  destruct D as [D1 D2]. constructor; [cbn [fst snd]; lia| apply IH; exact D2].
Qed.

Section CANSEC1. Context {rc : runConstT}.

 
Lemma recy_W_band : forall L st (bs : list abatch) (qs : list qbatchc) X (sp : word) STK A n,
  alayout_ok L -> awf L st X ->
  Forall (sec_wf1 L) (sec_chunks_of (qplus st bs)) -> 0 <= a_nres st <= 1048576 ->
  Forall (qentry_ok X) (qentries bs qs) -> Forall (bslot_ok st) qs ->
  ATOP <= bv_unsigned sp - STK -> 0 <= n ->
  AIMG_HI <= A -> KLS <= A -> A + n <= addr! OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.KHIGH ->
  A + n <= AIMG_HI / 8 + ASHOFF ->
  disjoint_from (recy_W L st bs qs sp STK) A n.
Proof.
  intros L st bs qs X sp STK A n ALO AWF SWF NR QOK QSK SPL HN HA1 HA2 HA3 HA4.
  pose proof atop_range as ATR. pose proof (alayout_space L ALO) as (SP1 & SP2 & SP3 & SP4).
  pose proof (ao_t _ ALO) as (OT0 & OT1 & OT2 & OTs & OTi). pose proof (ao_ptr _ ALO) as (OP0 & OP1 & OP2 & OPs & OPi).
  unfold sclr, iclr, KLS, AIMG_LO, AIMG_HI in OTs, OTi, OPs, OPi.
  pose proof (keys_ok L st X bs qs AWF QOK) as KSF.
  pose proof instance_in_image as ICI.
  unfold recy_W.
  apply disjoint_from_appQ; [| apply disjoint_from_appQ; [| apply disjoint_from_appQ; [| apply disjoint_from_appQ;
    [| apply disjoint_from_appQ]]]].
  - cbn [disjoint_from]. unfold AINSTANCE, K_SPACE_SIZE, K_SPACE_EXTRA, AIMG_LO, AIMG_HI, KLS in *.
    change (2 ^ 37) with 137438953472 in *.
    repeat split; lia.
  - unfold farr_W. apply disjoint_from_flat_mapQ. intros c INC0. apply in_map_iff in INC0.
    destruct INC0 as (i & <- & INI). apply in_seq in INI.
    cbn [disjoint_from]. rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.FrameShA.shad_div, !shlen_div.
    unfold afreearr, aregion, K_REGION, K_FREEARR_OFF, K_FREEARR_MAX, K_NUM_CLASSES, K_SPACE_SIZE,
      K_SPACE_EXTRA, AIMG_LO, AIMG_HI, KLS in *.
    change (2 ^ 32) with 4294967296. change (2 ^ 37) with 137438953472 in SP2.
    repeat split; Z.div_mod_to_equations; lia.
  - unfold slots_W. apply disjoint_from_flat_mapQ. intros [c kk] INK0. destruct (KSF c kk INK0) as (KC & K0 & K1 & K2).
    pose proof (size_of_class_facts _ KC) as (S1 & S2). cbn [disjoint_from fst snd].
    assert (SB : al_space_beg L <= aslot_addr L c kk
                 /\ aslot_addr L c kk + size_of_class c <= al_space_beg L + 137438953472).
    { unfold aslot_addr, aregion, K_REGION, K_FREEARR_OFF, K_NUM_CLASSES in *. change (2 ^ 32) with 4294967296.
      clear -KC K0 K1 K2 S1. nia. }
    destruct SB as (SB1 & SB2).
    rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.FrameShA.shad_div, !shlen_div.
    unfold K_SPACE_SIZE, K_SPACE_EXTRA, AIMG_LO, AIMG_HI, KLS in *.
    change (2 ^ 37) with 137438953472 in SP2.
    clear OTs OTi OPs OPi. repeat split; Z.div_mod_to_equations; lia.
  - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ARepQP.disjoint_from_Forall. apply Forall_map.
    eapply Forall_impl; [| exact QSK]. intros q QK.
    destruct (batch_bounds L st q ALO QK) as (_ & _ & _ & _ & BR & _).
    cbv beta. cbn [fst snd]. unfold aregion, K_REGION, K_BATCH_CLASS, Q_BATCH_BYTES, AIMG_LO, AIMG_HI, KLS in *. lia.
  - apply disjoint_from_flat_mapQ. intros ch INC0. destruct ch as [c0 n0 | mb ms n0]; [exact I|].
    assert (WF : sec_wf1 L (CSec mb ms n0)).
    { rewrite Forall_forall in SWF. apply SWF. apply sec_in_qplus_b. exact INC0. }
    cbn [sec_wf1] in WF. destruct WF as (G1 & G2 & G3 & _).
    cbn [sec_W disjoint_from]. rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.FrameShA.shad_div, !shlen_div.
    unfold ablk, AIMG_LO, AIMG_HI, KLS in *.
    clear OTs OTi OPs OPi. repeat split; Z.div_mod_to_equations; lia.
  - unfold sec_hdr_W. apply disjoint_from_flat_mapQ. intros ch INC0. destruct ch as [c0 n0 | mb ms n0]; [exact I|].
    assert (WF : sec_wf1 L (CSec mb ms n0)).
    { rewrite Forall_forall in SWF. apply SWF. apply in_app_iff in INC0.
      destruct INC0 as [INC0|INC0]; [apply sec_in_qplus_a| apply sec_in_qplus_b]; exact INC0. }
    cbn [sec_wf1] in WF. destruct WF as (G1 & G2 & G3 & G4 & G5 & G6 & _).
    pose proof (sec_facts n0 ltac:(lia) G6) as (_ & _ & _ & RSR & _ & NSE & _ & MSR & _). rewrite <- G4 in MSR.
    cbn [disjoint_from]. unfold ablk, AIMG_LO, AIMG_HI, KLS in *.
    clear OTs OTi OPs OPi. repeat split; lia.
Qed.

 
Lemma aquar_q_window_band : forall A, AIMG_HI <= A -> AQUAR_Q + 0xc0 <= A.
Proof. intros A H. pose proof instance_in_image as ICI. unfold AQUAR_Q, AINSTANCE, AIMG_HI in *. lia. Qed.

 
Lemma recy_W_imgsh : forall L st (bs : list abatch) (qs : list qbatchc) X (sp : word) STK,
  alayout_ok L -> awf L st X ->
  Forall (sec_wf1 L) (sec_chunks_of (qplus st bs)) -> 0 <= a_nres st <= 1048576 ->
  Forall (qentry_ok X) (qentries bs qs) -> Forall (bslot_ok st) qs ->
  ATOP <= bv_unsigned sp - STK ->
  Forall (fun iv : Z * Z => snd iv <= IMGSH_LO \/ IMGSH_HI <= fst iv)
         ((AQUAR_Q, AQUAR_Q + 0xc0) :: recy_W L st bs qs sp STK).
Proof.
  intros L st bs qs X sp STK ALO AWF SWF NR QOK QSK SPL.
  pose proof imgsh_band as (B1 & B2 & B3). pose proof imgsh_above_image as B4. pose proof imgsh_below_shad_top as B5.
  constructor.
  - cbn [fst snd]. left. apply aquar_q_window_band. exact B4.
  - pose proof (recy_W_band L st bs qs X sp STK IMGSH_LO (IMGSH_HI - IMGSH_LO) ALO AWF SWF NR QOK QSK SPL
                  ltac:(lia) B4 B1 ltac:(lia) ltac:(lia)) as D.
    apply disjoint_from_Forall_inv in D. eapply Forall_impl; [| exact D]. intros iv H. cbv beta in H. lia.
Qed.
End CANSEC1.
