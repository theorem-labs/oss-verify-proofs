(*                      (                        , owner; split                             ;                   ; api r2
           , ASan+UBSan pin 82286177, lps         ): D17b/DUAU/Tr2/AsanW/ARecW2H.v =               r14 (                         ,
   TOOLS         ) of the placed DUA r2 text                              (md5                                 , 0 replay lines): module paths D17b.DUA -> D17b.DUAU, AddrA ->
   AddrAU, DAImg -> DAUImg; FrameShA is NOT ported to AU (                     ): its Require is re-pointed to the placed AU D17b.DUAU.Tr2.AsanW ARepFrame, AU's     home of shad_div (same statement and proof;                       ). REVIEW-DEC: 65536 =         (the image floor on AU as on DUA, or a size) and 1048576 = 2^20 are values, unchanged. The walks are kernel-checked against the AU image (the cold build). The ASan headers
   follow. *)
(*                           (                     , bundle W5-recw2 of                           ; api r2          ASAN,
   pin         , lps         ): D17b/DUA/Tr2/AsanW/ARecW2H.v, module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARecW2H
   = the r2 port of         D17b/AsanW/ARecW2H.v (replay 0) by           's relabel_a1 + repath_a1 (symbol plus offset; module
   moves D17b.AsanW -> D17b.DUA.Tr2.AsanW etc.); no decimal pre-pass (declines_a1: no image address in decimal; any decimal it lists is a size, kept). Names and statements are the 11-15 ones.
   r2 edits after the base: shad_div is FrameShA's in r2 (re-pointed, + Require FrameShA;                    ); speed (   ): the whole-context lia / nia sentences of recy_W_apart and recy_W_batch take the facts they need (clear -) and HA's two halves apart, each with the 11-15 tactic as fallback. *)
(*            (W2, Quarantine::Recycle;          ): DoRecycle's footprint recy_W (W4's continuation has no wmono)
   apart from what Recycle keeps across it: image cells outside the allocator instance's window (the quarantine's
   constants, mutex and global cache, the init flag) and the stack above DoRecycle's frame (Recycle's saved words).
   After mmap-port's F_adorec DSHI. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Cells Exec Step Frame Arr RunConst ITree Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF ITreeAU2 Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg AProto ABase AQConst ARep ARepQ ARepQP AHeapP ASec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ARepFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ALayout ARepFrame ASecFacts ARecycleS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ARecW2S ARecW2N ARecW2Q ARecW2G.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section CANSEC1. Context {rc : runConstT}.

Lemma disjoint_from_appQ : forall l1 l2 A n, disjoint_from l1 A n -> disjoint_from l2 A n -> disjoint_from (l1 ++ l2) A n.
Proof.
  induction l1 as [|[lo hi] l1 IH]; intros l2 A n D1 D2; cbn [app disjoint_from] in *; [exact D2|].
  destruct D1 as [C D1]. split; [exact C| apply IH; assumption].
Qed.
Lemma disjoint_from_flat_mapQ : forall {T} (f : T -> list (Z * Z)) l A n,
  (forall x, In x l -> disjoint_from (f x) A n) -> disjoint_from (flat_map f l) A n.
Proof.
  intros T f l. induction l as [|x l IH]; intros A n H; cbn [flat_map]; [exact I|].
  apply disjoint_from_appQ; [apply H; left; reflexivity| apply IH; intros y Hy; apply H; right; exact Hy].
Qed.

Lemma sec_in_qplus_b : forall st bs mb ms n0,
  In (CSec mb ms n0) (flat_map b_chunks bs) -> In (CSec mb ms n0) (sec_chunks_of (qplus st bs)).
Proof.
  intros st bs mb ms n0 IN. unfold sec_chunks_of, achunks, qplus, set_qglob. cbn [a_live a_qloc a_qglob].
  apply filter_In. split; [| reflexivity]. apply in_or_app. right. rewrite !flat_map_app.
  apply in_or_app. right. apply in_or_app. right. exact IN.
Qed.
Lemma sec_in_qplus_a : forall st bs mb ms n0,
  In (CSec mb ms n0) (achunks st) -> In (CSec mb ms n0) (sec_chunks_of (qplus st bs)).
Proof.
  intros st bs mb ms n0 IN. unfold sec_chunks_of. apply filter_In. split; [| reflexivity].
  unfold achunks, qplus, set_qglob in *. cbn [a_live a_qloc a_qglob] in *. rewrite !flat_map_app in *.
  apply in_app_iff in IN. destruct IN as [IN|IN]; apply in_or_app; [left; exact IN| right].
  apply in_app_iff in IN. destruct IN as [IN|IN]; apply in_or_app; [left; exact IN| right].
  apply in_or_app. left. exact IN.
Qed.

(** the keys of the batches' primary entries: busy, so inside their classes' mapped user areas *)
Lemma keys_ok : forall L st X (bs : list abatch) (qs : list qbatchc), awf L st X -> Forall (qentry_ok X) (qentries bs qs) ->
  forall c kk, In (c, kk) (qprim_ids (qentries bs qs)) ->
    1 <= c < K_NUM_CLASSES /\ 0 <= kk /\ (kk + 1) * size_of_class c <= c_mapped_user (get_cls st c)
    /\ c_mapped_user (get_cls st c) <= K_FREEARR_OFF.
Proof.
  intros L st X bs qs AWF QOK c kk IN. unfold qprim_ids in IN. apply in_flat_map in IN. destruct IN as ([ch k0] & INE & INK).
  destruct ch as [c0 n0 | mb0 ms0 n0]; cbn in INK; [| destruct INK]. destruct INK as [EK | []].
  injection EK as <- <-. rewrite Forall_forall in QOK. destruct (QOK _ INE) as (b1 & ctx & INQ).
  pose proof (busy_slot_okQ _ _ _ _ AWF INQ) as BO. cbn in BO. exact BO.
Qed.

(** recy_W is apart from image cells outside the instance's window and from the stack outside DoRecycle's frame *)
Lemma recy_W_apart : forall L st (bs : list abatch) (qs : list qbatchc) X (sp : word) STK A n,
  alayout_ok L -> awf L st X ->
  Forall (sec_wf1 L) (sec_chunks_of (qplus st bs)) -> 0 <= a_nres st <= 1048576 ->
  Forall (qentry_ok X) (qentries bs qs) ->
  Forall (fun q => AIMG_HI <= abatch_addr L (qb_slot q) /\ abatch_addr L (qb_slot q) + Q_BATCH_BYTES <= ATOP) qs ->
  ATOP <= bv_unsigned sp - STK -> 0 <= n ->
  ((AIMG_LO <= A /\ A + n <= AIMG_HI /\ (A + n <= AINSTANCE \/ AINSTANCE + 728 <= A))
   \/ (ATOP <= A /\ (A + n <= bv_unsigned sp - STK \/ bv_unsigned sp <= A))) ->
  disjoint_from (recy_W L st bs qs sp STK) A n.
Proof.
  intros L st bs qs X sp STK A n ALO AWF SWF NR QOK QBA SPL HN HA.
  pose proof atop_range as ATR. pose proof (alayout_space L ALO) as (SP1 & SP2 & SP3 & SP4).
  pose proof (ao_t _ ALO) as (OT0 & OT1 & OT2 & OTs & OTi). pose proof (ao_ptr _ ALO) as (OP0 & OP1 & OP2 & OPs & OPi).
  unfold sclr, iclr, KLS, AIMG_LO, AIMG_HI in OTs, OTi, OPs, OPi.
  pose proof (keys_ok L st X bs qs AWF QOK) as KSF.
  unfold recy_W.
  apply disjoint_from_appQ; [| apply disjoint_from_appQ; [| apply disjoint_from_appQ; [| apply disjoint_from_appQ;
    [| apply disjoint_from_appQ]]]].
  - cbn [disjoint_from]. unfold AINSTANCE, K_SPACE_SIZE, K_SPACE_EXTRA, AIMG_LO, AIMG_HI in *.
    change (2 ^ 37) with 137438953472 in *.
    (* r2 speed (   ; 11-15: whole-context lia, 2.1 s): HA's two halves apart, with the facts each needs *)
    first [ clear - HA HN SPL ATR SP1 SP2 OT2 OTi OP2 OPi NR;
            destruct HA as [(HA1 & HA2 & HA3) | (HA1 & HA2)]; repeat split; lia
          | repeat split; lia ].
  - unfold farr_W. apply disjoint_from_flat_mapQ. intros c INC0. apply in_map_iff in INC0.
    destruct INC0 as (i & <- & INI). apply in_seq in INI.
    cbn [disjoint_from]. rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.shad_div, !shlen_div.
    unfold afreearr, aregion, K_REGION, K_FREEARR_OFF, K_FREEARR_MAX, K_NUM_CLASSES, ASHOFF, K_SPACE_SIZE,
      K_SPACE_EXTRA, AIMG_LO, AIMG_HI in *.
    change (2 ^ 32) with 4294967296. change (2 ^ 37) with 137438953472 in SP2.
    repeat split; Z.div_mod_to_equations; lia.
  - unfold slots_W. apply disjoint_from_flat_mapQ. intros [c kk] INK0. destruct (KSF c kk INK0) as (KC & K0 & K1 & K2).
    pose proof (size_of_class_facts _ KC) as (S1 & S2). cbn [disjoint_from fst snd].
    assert (SB : al_space_beg L <= aslot_addr L c kk
                 /\ aslot_addr L c kk + size_of_class c <= al_space_beg L + 137438953472).
    { unfold aslot_addr, aregion, K_REGION, K_FREEARR_OFF, K_NUM_CLASSES in *. change (2 ^ 32) with 4294967296.
      clear -KC K0 K1 K2 S1. nia. }
    destruct SB as (SB1 & SB2).
    assert (SH : ASHOFF <= shad (aslot_addr L c kk)
                 /\ shad (aslot_addr L c kk) + shlen (size_of_class c) <= 35184372088832).
    { rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.shad_div, !shlen_div. unfold ASHOFF. clear -SB1 SB2 SP4 S1. Z.div_mod_to_equations. lia. }
    destruct SH as (SH1 & SH2). unfold ASHOFF, K_SPACE_SIZE, K_SPACE_EXTRA, AIMG_LO, AIMG_HI in *.
    change (2 ^ 37) with 137438953472 in SP2.
    (* r2 speed (   ): the al_t / ptr-array disjunctions out, HA's halves apart *)
    first [ clear OTs OTi OPs OPi; destruct HA as [(HA1 & HA2 & HA3) | (HA1 & HA2)]; repeat split; lia
          | repeat split; lia ].
  - apply ARepQP.disjoint_from_Forall. apply Forall_map. eapply Forall_impl; [| exact QBA]. intros q (Q1 & Q2).
    cbv beta. cbn [fst snd]. unfold Q_BATCH_BYTES, AIMG_LO, AIMG_HI in *. lia.
  - apply disjoint_from_flat_mapQ. intros ch INC0. destruct ch as [c0 n0 | mb ms n0]; [exact I|].
    assert (WF : sec_wf1 L (CSec mb ms n0)).
    { rewrite Forall_forall in SWF. apply SWF. apply sec_in_qplus_b. exact INC0. }
    cbn [sec_wf1] in WF. destruct WF as (G1 & G2 & G3 & _).
    cbn [sec_W disjoint_from]. rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.shad_div, !shlen_div. unfold ASHOFF, ablk, AIMG_LO, AIMG_HI, KLS in *.
    first [ clear OTs OTi OPs OPi; destruct HA as [(HA1 & HA2 & HA3) | (HA1 & HA2)]; repeat split; Z.div_mod_to_equations; lia
          | repeat split; Z.div_mod_to_equations; lia ].
  - unfold sec_hdr_W. apply disjoint_from_flat_mapQ. intros ch INC0. destruct ch as [c0 n0 | mb ms n0]; [exact I|].
    assert (WF : sec_wf1 L (CSec mb ms n0)).
    { rewrite Forall_forall in SWF. apply SWF. apply in_app_iff in INC0.
      destruct INC0 as [INC0|INC0]; [apply sec_in_qplus_a| apply sec_in_qplus_b]; exact INC0. }
    cbn [sec_wf1] in WF. destruct WF as (G1 & G2 & G3 & G4 & G5 & G6 & _).
    pose proof (sec_facts n0 ltac:(lia) G6) as (_ & _ & _ & RSR & _ & NSE & _ & MSR & _). rewrite <- G4 in MSR.
    cbn [disjoint_from]. unfold ablk, AIMG_LO, AIMG_HI, KLS in *.
    first [ clear OTs OTi OPs OPi; destruct HA as [(HA1 & HA2 & HA3) | (HA1 & HA2)]; repeat split; lia
          | repeat split; lia ].
Qed.

(** recy_W is apart from the thread's quarantine cache (below its class caches at al_t + 208) *)
Lemma recy_W_tcache : forall L st (bs : list abatch) (qs : list qbatchc) X (sp : word) STK A n,
  alayout_ok L -> awf L st X ->
  Forall (sec_wf1 L) (sec_chunks_of (qplus st bs)) -> 0 <= a_nres st <= 1048576 ->
  Forall (qentry_ok X) (qentries bs qs) -> Forall (bslot_ok st) qs ->
  ATOP <= bv_unsigned sp - STK -> 0 <= n -> al_t L <= A -> A + n <= al_t L + 208 ->
  disjoint_from (recy_W L st bs qs sp STK) A n.
Proof.
  intros L st bs qs X sp STK A n ALO AWF SWF NR QOK QSK SPL HN HA1 HA2.
  pose proof atop_range as ATR. pose proof (alayout_space L ALO) as (SP1 & SP2 & SP3 & SP4).
  pose proof (ao_t _ ALO) as (OT0 & OT1 & OT2 & OTs & OTi). pose proof (ao_space _ ALO) as RSP.
  pose proof (ad_t_res _ ALO) as DTR. pose proof (ad_t_ptr _ ALO) as DTP. unfold adisj in DTR, DTP.
  unfold sclr, iclr, KLS, AIMG_LO, AIMG_HI in OTs, OTi.
  pose proof (keys_ok L st X bs qs AWF QOK) as KSF.
  unfold recy_W.
  apply disjoint_from_appQ; [| apply disjoint_from_appQ; [| apply disjoint_from_appQ; [| apply disjoint_from_appQ;
    [| apply disjoint_from_appQ]]]].
  - cbn [disjoint_from]. unfold AINSTANCE, K_SPACE_SIZE, K_SPACE_EXTRA in *.
    change (2 ^ 37) with 137438953472 in *. repeat split; lia.
  - unfold farr_W. apply disjoint_from_flat_mapQ. intros c INC0. apply in_map_iff in INC0.
    destruct INC0 as (i & <- & INI). apply in_seq in INI.
    cbn [disjoint_from]. rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.shad_div, !shlen_div.
    unfold afreearr, aregion, K_REGION, K_FREEARR_OFF, K_FREEARR_MAX, K_NUM_CLASSES, ASHOFF, K_SPACE_SIZE,
      K_SPACE_EXTRA in *.
    change (2 ^ 32) with 4294967296. change (2 ^ 37) with 137438953472 in SP2.
    repeat split; Z.div_mod_to_equations; lia.
  - unfold slots_W. apply disjoint_from_flat_mapQ. intros [c kk] INK0. destruct (KSF c kk INK0) as (KC & K0 & K1 & K2).
    pose proof (size_of_class_facts _ KC) as (S1 & S2). cbn [disjoint_from fst snd].
    assert (SB : al_space_beg L <= aslot_addr L c kk
                 /\ aslot_addr L c kk + size_of_class c <= al_space_beg L + 137438953472).
    { unfold aslot_addr, aregion, K_REGION, K_FREEARR_OFF, K_NUM_CLASSES in *. change (2 ^ 32) with 4294967296.
      clear -KC K0 K1 K2 S1. nia. }
    destruct SB as (SB1 & SB2).
    assert (SH : ASHOFF <= shad (aslot_addr L c kk)
                 /\ shad (aslot_addr L c kk) + shlen (size_of_class c) <= 17594333495296).
    { rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.shad_div, !shlen_div. unfold ASHOFF. unfold K_SPACE_SIZE, K_SPACE_EXTRA in SP2.
      change (2 ^ 37) with 137438953472 in SP2. clear -SB1 SB2 SP2 SP4 S1 ATR. Z.div_mod_to_equations. lia. }
    destruct SH as (SH1 & SH2). unfold ASHOFF, K_SPACE_SIZE, K_SPACE_EXTRA in *.
    change (2 ^ 37) with 137438953472 in SP2. repeat split; lia.
  - apply ARepQP.disjoint_from_Forall. apply Forall_map. eapply Forall_impl; [| exact QSK]. intros q Hq.
    destruct (batch_bounds L st q ALO Hq) as (B1 & B2 & _). cbv beta. cbn [fst snd]. unfold Q_BATCH_BYTES. lia.
  - apply disjoint_from_flat_mapQ. intros ch INC0. destruct ch as [c0 n0 | mb ms n0]; [exact I|].
    assert (WF : sec_wf1 L (CSec mb ms n0)).
    { rewrite Forall_forall in SWF. apply SWF. apply sec_in_qplus_b. exact INC0. }
    cbn [sec_wf1] in WF. destruct WF as (G1 & G2 & G3 & _ & _ & _ & (SC1 & _)).
    cbn [sec_W disjoint_from]. rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.shad_div, !shlen_div. unfold ASHOFF, ablk, AIMG_HI, KLS in *.
    repeat split; Z.div_mod_to_equations; lia.
  - unfold sec_hdr_W. apply disjoint_from_flat_mapQ. intros ch INC0. destruct ch as [c0 n0 | mb ms n0]; [exact I|].
    assert (WF : sec_wf1 L (CSec mb ms n0)).
    { rewrite Forall_forall in SWF. apply SWF. apply in_app_iff in INC0.
      destruct INC0 as [INC0|INC0]; [apply sec_in_qplus_a| apply sec_in_qplus_b]; exact INC0. }
    cbn [sec_wf1] in WF. destruct WF as (G1 & G2 & G3 & G4 & G5 & G6 & (SC1 & _)).
    pose proof (sec_facts n0 ltac:(lia) G6) as (_ & _ & _ & RSR & _ & NSE & _ & MSR & _). rewrite <- G4 in MSR.
    cbn [disjoint_from]. unfold ablk, AIMG_HI, KLS in *. repeat split; lia.
Qed.

(** recy_W is apart from a batch slot that is neither recycled nor a recycled chunk's slot *)
Lemma recy_W_batch : forall L st (bs : list abatch) (qs : list qbatchc) X (sp : word) STK k,
  alayout_ok L -> awf L st X ->
  Forall (sec_wf1 L) (sec_chunks_of (qplus st bs)) -> 0 <= a_nres st <= 1048576 ->
  Forall (qentry_ok X) (qentries bs qs) -> Forall (bslot_ok st) qs ->
  ATOP <= bv_unsigned sp - STK ->
  0 <= k -> (k + 1) * 8192 <= c_mapped_user (get_cls st K_BATCH_CLASS) ->
  c_mapped_user (get_cls st K_BATCH_CLASS) <= K_FREEARR_OFF ->
  ~ In k (map qb_slot qs) -> ~ In (K_BATCH_CLASS, k) (qprim_ids (qentries bs qs)) ->
  disjoint_from (recy_W L st bs qs sp STK) (abatch_addr L k) Q_BATCH_BYTES.
Proof.
  intros L st bs qs X sp STK k ALO AWF SWF NR QOK QSK SPL K0 K1 K2 NK NKK.
  pose proof atop_range as ATR. pose proof (alayout_space L ALO) as (SP1 & SP2 & SP3 & SP4).
  pose proof (ao_t _ ALO) as (OT0 & OT1 & OT2 & OTs & OTi). pose proof (ao_space _ ALO) as RSP.
  pose proof (ad_t_res _ ALO) as DTR. pose proof (ad_ptr_res _ ALO) as DPR. unfold adisj in DTR, DPR.
  pose proof (ao_ptr _ ALO) as (OP0 & OP1 & OP2 & OPs & OPi).
  assert (S24 : size_of_class K_BATCH_CLASS = 8192) by (vm_compute; reflexivity).
  assert (BEQ : abatch_addr L k = al_space_beg L + 24 * 4294967296 + k * 8192)
    by (unfold abatch_addr, aslot_addr, aregion, K_REGION; rewrite S24; unfold K_BATCH_CLASS; ring).
  pose proof (keys_ok L st X bs qs AWF QOK) as KSF.
  unfold K_FREEARR_OFF in K2. unfold recy_W. unfold Q_BATCH_BYTES.
  apply disjoint_from_appQ; [| apply disjoint_from_appQ; [| apply disjoint_from_appQ; [| apply disjoint_from_appQ;
    [| apply disjoint_from_appQ]]]].
  - cbn [disjoint_from]. rewrite BEQ. unfold AINSTANCE, K_SPACE_SIZE, K_SPACE_EXTRA, AIMG_HI in *.
    change (2 ^ 37) with 137438953472 in *. repeat split; lia.
  - unfold farr_W. apply disjoint_from_flat_mapQ. intros c INC0. apply in_map_iff in INC0.
    destruct INC0 as (i & <- & INI). apply in_seq in INI. cbn [disjoint_from]. rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.shad_div, !shlen_div. rewrite BEQ.
    unfold afreearr, aregion, K_REGION, K_FREEARR_OFF, K_FREEARR_MAX, K_NUM_CLASSES, ASHOFF in *.
    change (2 ^ 32) with 4294967296. repeat split; Z.div_mod_to_equations; lia.
  - unfold slots_W. apply disjoint_from_flat_mapQ. intros [c kk] INK0. destruct (KSF c kk INK0) as (KC & KK0 & KK1 & KK2).
    pose proof (size_of_class_facts _ KC) as (S1 & S2).
    assert (NEQ : c <> K_BATCH_CLASS \/ kk <> k).
    { destruct (Z.eq_dec c K_BATCH_CLASS) as [EC|NEC]; [| left; exact NEC]. right. intros EK. apply NKK.
      rewrite <- EC, <- EK. exact INK0. }
    cbn [disjoint_from fst snd]. rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.shad_div, !shlen_div. rewrite BEQ.
    unfold aslot_addr, aregion, K_REGION, K_FREEARR_OFF, K_NUM_CLASSES, ASHOFF, K_BATCH_CLASS in *.
    change (2 ^ 32) with 4294967296.
    destruct (Z.eq_dec c 24) as [EC|NEC].
    + subst c. rewrite S24 in *. destruct NEQ as [NEQ|NEQ]; [lia|].
      repeat split; Z.div_mod_to_equations; nia.
    + (* r2 speed (   ; 11-15: whole-context nia, 11.9 s + 15.4 s): the class bounds, the batch slot, the space window *)
      assert (KS0 : 0 <= kk * size_of_class c) by (first [clear - KK0 S1; nia | nia]).
      first [ clear - NEC KC KK0 KK1 KK2 S1 K0 K1 K2 SP1 SP4 KS0; repeat split; Z.div_mod_to_equations; nia
            | repeat split; Z.div_mod_to_equations; nia ].
  - apply ARepQP.disjoint_from_Forall. apply Forall_map. rewrite Forall_forall. intros q INq.
    rewrite Forall_forall in QSK. destruct (QSK q INq) as (Q0 & Q1 & Q2).
    assert (NE : qb_slot q <> k) by (intros E; apply NK; rewrite <- E; apply in_map; exact INq).
    assert (BEQ2 : abatch_addr L (qb_slot q) = al_space_beg L + 24 * 4294967296 + qb_slot q * 8192)
      by (unfold abatch_addr, aslot_addr, aregion, K_REGION; rewrite S24; unfold K_BATCH_CLASS; ring).
    cbv beta. cbn [fst snd]. rewrite BEQ, BEQ2. unfold Q_BATCH_BYTES. lia.
  - apply disjoint_from_flat_mapQ. intros ch INC0. destruct ch as [c0 n0 | mb ms n0]; [exact I|].
    assert (WF : sec_wf1 L (CSec mb ms n0)).
    { rewrite Forall_forall in SWF. apply SWF. apply sec_in_qplus_b. exact INC0. }
    cbn [sec_wf1] in WF. destruct WF as (G1 & G2 & G3 & _ & _ & _ & (_ & _ & SRES & _)).
    cbn [sec_W disjoint_from]. rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.shad_div, !shlen_div. rewrite BEQ. unfold ASHOFF, ablk, AIMG_HI, KLS in *.
    unfold K_SPACE_SIZE in *. change (2 ^ 37) with 137438953472 in *.
    repeat split; Z.div_mod_to_equations; lia.
  - unfold sec_hdr_W. apply disjoint_from_flat_mapQ. intros ch INC0. destruct ch as [c0 n0 | mb ms n0]; [exact I|].
    assert (WF : sec_wf1 L (CSec mb ms n0)).
    { rewrite Forall_forall in SWF. apply SWF. apply in_app_iff in INC0.
      destruct INC0 as [INC0|INC0]; [apply sec_in_qplus_a| apply sec_in_qplus_b]; exact INC0. }
    cbn [sec_wf1] in WF. destruct WF as (G1 & G2 & G3 & G4 & G5 & G6 & (_ & _ & SRES & _)).
    pose proof (sec_facts n0 ltac:(lia) G6) as (_ & _ & _ & RSR & _ & NSE & _ & MSR & _). rewrite <- G4 in MSR.
    cbn [disjoint_from]. rewrite BEQ. unfold ablk, AIMG_HI, KLS in *. repeat split; lia.
Qed.

(** ** footprint inclusion: DoRecycle's recy_W (at the split's state and the recycled batches) inside Recycle's *)
Lemma incl_flat_mapQ : forall {T U} (f : T -> list U) l1 l2, incl l1 l2 -> incl (flat_map f l1) (flat_map f l2).
Proof.
  intros T U f l1 l2 I x Hx. apply in_flat_map in Hx. destruct Hx as (y & Hy & Hx). apply in_flat_map.
  exists y. split; [apply I; exact Hy| exact Hx].
Qed.

Lemma sub_fp_coverQ : forall (W1 W2 : list (Z * Z)),
  (forall lo hi, In (lo, hi) W1 -> lo < hi -> exists lo' hi', In (lo', hi') W2 /\ lo' <= lo /\ hi <= hi') -> sub_fp W1 W2.
Proof.
  intros W1 W2 H x O. apply outside_of. intros lo hi IN Hx.
  destruct (H lo hi IN ltac:(lia)) as (lo' & hi' & IN' & L1 & L2).
  apply (outside_In _ _ _ _ O IN'). lia.
Qed.

Lemma recy_W_sub : forall L st st1 (bs bs' : list abatch) (qs qs' : list qbatchc) (sp sp1 : word) STK STK1,
  a_nres st1 = a_nres st ->
  incl (qprim_ids (qentries bs' qs')) (qprim_ids (qentries bs qs)) ->
  incl (map qb_slot qs') (map qb_slot qs) ->
  incl (flat_map b_chunks bs') (flat_map b_chunks bs) ->
  incl (achunks st1 ++ flat_map b_chunks bs') (achunks st ++ flat_map b_chunks bs) ->
  bv_unsigned sp - STK <= bv_unsigned sp1 - STK1 -> bv_unsigned sp1 <= bv_unsigned sp ->
  sub_fp (recy_W L st1 bs' qs' sp1 STK1) (recy_W L st bs qs sp STK).
Proof.
  intros L st st1 bs bs' qs qs' sp sp1 STK STK1 ENR IK IS IC IA S1 S2.
  apply sub_fp_coverQ. intros lo hi IN NE. unfold recy_W in IN |- *. rewrite ENR in IN.
  apply in_app_iff in IN. destruct IN as [IN|IN].
  - cbn [In] in IN. destruct IN as [E|IN].
    + injection E as <- <-. exists (bv_unsigned sp - STK), (bv_unsigned sp). split; [left; reflexivity| lia].
    + exists lo, hi. split; [| lia]. apply in_or_app. left. right. exact IN.
  - exists lo, hi. split; [| lia]. apply in_or_app. right.
    apply in_app_iff in IN. destruct IN as [IN|IN]; [apply in_or_app; left; exact IN|]. apply in_or_app. right.
    apply in_app_iff in IN. destruct IN as [IN|IN].
    { apply in_or_app. left. unfold slots_W in *. eapply incl_flat_mapQ; [exact IK| exact IN]. }
    apply in_or_app. right. apply in_app_iff in IN. destruct IN as [IN|IN].
    + apply in_or_app. left. apply in_map_iff in IN. destruct IN as (q' & E & INq'). cbv beta in E.
      assert (INS : In (qb_slot q') (map qb_slot qs)) by (apply IS; apply in_map; exact INq').
      apply in_map_iff in INS. destruct INS as (q & ES & INq). apply in_map_iff. exists q. cbv beta.
      split; [rewrite ES; exact E| exact INq].
    + apply in_or_app. right. apply in_app_iff in IN. destruct IN as [IN|IN].
      * apply in_or_app. left. eapply incl_flat_mapQ; [exact IC| exact IN].
      * apply in_or_app. right. unfold sec_hdr_W in *. eapply incl_flat_mapQ; [exact IA| exact IN].
Qed.

(** the inclusions, from the split's permutations (D the recycled pairs, Rr those that stay) *)
Section Incl.
Variables (st : astate) (qs : list qbatchc) (D Rr : list (abatch * qbatchc)) (b2 : Z).
Hypothesis LEN : length (a_qglob st) = length qs.
Hypothesis PS : Permutation (qslots (D ++ Rr)) (qslots (combine (a_qglob st) qs)).
Hypothesis PC : Permutation (qchunks (D ++ Rr)) (qchunks (combine (a_qglob st) qs)).
Hypothesis PE : Permutation (qents (D ++ Rr)) (qents (combine (a_qglob st) qs)).

Lemma keys_incl : incl (qprim_ids (qentries (map fst D) (map snd D))) (qprim_ids (qentries (a_qglob st) qs)).
Proof.
  intros [c k] IN. rewrite qentries_pairs in IN. rewrite qentries_qents by exact LEN.
  unfold qprim_ids in IN |- *. apply in_flat_map in IN. destruct IN as (e & INE & INK). apply in_flat_map.
  exists e. split; [| exact INK]. eapply Permutation_in; [exact PE|]. rewrite qents_app. apply in_or_app. left. exact INE.
Qed.

Lemma slots_incl : incl (map qb_slot (map snd D)) (map qb_slot qs).
Proof.
  intros s IN. rewrite <- (qslots_combine (a_qglob st) qs LEN). eapply Permutation_in; [exact PS|].
  rewrite qslots_app. apply in_or_app. left. rewrite map_map in IN. exact IN.
Qed.

Lemma chunks_in : forall ch, In ch (qchunks (D ++ Rr)) -> In ch (flat_map b_chunks (a_qglob st)).
Proof.
  intros ch IN. rewrite <- (map_fst_combineQ (a_qglob st) qs LEN). rewrite <- qchunks_fst.
  eapply Permutation_in; [exact PC| exact IN].
Qed.

Lemma chunks_incl : incl (flat_map b_chunks (map fst D)) (flat_map b_chunks (a_qglob st)).
Proof.
  intros ch IN. apply chunks_in. rewrite qchunks_app. apply in_or_app. left. rewrite qchunks_fst. exact IN.
Qed.

Lemma achunks_incl : incl (achunks (set_qglob (map fst Rr) b2 st) ++ flat_map b_chunks (map fst D))
                          (achunks st ++ flat_map b_chunks (a_qglob st)).
Proof.
  intros ch IN. apply in_app_iff in IN. destruct IN as [IN|IN]; [| apply in_or_app; right; apply chunks_incl; exact IN].
  apply in_or_app. left. unfold achunks, set_qglob in *. cbn [a_live a_qloc a_qglob] in *.
  apply in_app_iff in IN. destruct IN as [IN|IN]; [apply in_or_app; left; exact IN|]. apply in_or_app. right.
  rewrite flat_map_app in IN |- *. apply in_app_iff in IN. destruct IN as [IN|IN]; [apply in_or_app; left; exact IN|].
  apply in_or_app. right. apply chunks_in. rewrite qchunks_app. apply in_or_app. right. rewrite qchunks_fst. exact IN.
Qed.
End Incl.

(** the recycled keys are busy: the chunks' entries quarantined, the batches' slots batch entries *)
Lemma rec_keys_ok : forall X (D Rr : list (abatch * qbatchc)) (bs : list abatch) (qs : list qbatchc) es0 pend,
  length bs = length qs -> Permutation (qents (D ++ Rr)) (qents (combine bs qs)) ->
  (forall c k, In (c, k) (qprim_ids (es0 ++ qentries bs qs) ++ pend) <->
               exists b, In b (x_busy X) /\ xb_st b = BQuar /\ xb_class b = c /\ xb_slot b = k) ->
  Forall (bslot_busy X) (map snd D) ->
  Forall (fun ck => exists b, In b (x_busy X) /\ (xb_class b, xb_slot b) = ck /\ (xb_st b = BQuar \/ xb_st b = BBatch))
    (qprim_ids (qentries (map fst D) (map snd D)) ++ map (fun q => (K_BATCH_CLASS, qb_slot q)) (map snd D)).
Proof.
  intros X D Rr bs qs es0 pend LEN PE QBQ BB. apply Forall_app. split.
  - apply Forall_forall. intros [c k] IN. rewrite qentries_pairs in IN.
    assert (IN2 : In (c, k) (qprim_ids (es0 ++ qentries bs qs) ++ pend)).
    { apply in_or_app. left. rewrite qprim_ids_app. apply in_or_app. right. rewrite qentries_qents by exact LEN.
      unfold qprim_ids in IN |- *. apply in_flat_map in IN. destruct IN as (e & INE & INK). apply in_flat_map.
      exists e. split; [| exact INK]. eapply Permutation_in; [exact PE|]. rewrite qents_app. apply in_or_app. left.
      exact INE. }
    destruct (proj1 (QBQ c k) IN2) as (b & B1 & B2 & B3 & B4). exists b. split; [exact B1|].
    split; [rewrite B3, B4; reflexivity| left; exact B2].
  - apply Forall_map. eapply Forall_impl; [| exact BB]. intros q (b & B1 & B2 & B3 & B4). exists b. split; [exact B1|].
    split; [rewrite B3, B4; reflexivity| right; exact B2].
Qed.

End CANSEC1.
