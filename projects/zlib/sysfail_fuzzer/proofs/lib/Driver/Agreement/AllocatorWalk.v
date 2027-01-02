(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.MokA Require AMallocSafeA MokFreeA MokMallocFdsA MokFreeFdsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokRulesFdsSA MokRoomSA MokHpreSA MokRulesSA MokReqSA MokLogicFdsSA MokInvSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import TsafeQA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require Import AllocatorInvariants.
From LinuxProcessSemantics.LinuxProcessSem Require Import State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad AsanCtrl AsanCtrlProps AsanQTot.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA OwnA AFreeOwn.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require Import J3CapSitesSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokOwnXSA MokLogicSA.
From Stdlib Require Import List Lia.
From stdpp Require Import gmap.
Import ListNotations.
Local Open Scope Z_scope.

Section Allocator.
  Context {rc : runConstT}.
  Variables (B6 L6 B8 NL0 NA0 N0 Y0 KS : Z).
  Variable resv : list (Z * Z).
  #[local] Abbreviation nm := MokRoomSA.NMAX_A.
  #[local] Abbreviation h := MokRoomSA.H_A.
  #[local] Abbreviation lim := MokRoomSA.LIM_A.
  #[local] Abbreviation pre := (AMallocSafeA.PRE_W nm B6 L6 B8 NL0 NA0 N0 Y0 h lim
    MokRoomSA.CARVE_MAX_A MokRoomSA.PTR_MAX_A MokRoomSA.SEC_MAX_A KS MokRoomSA.RMAP_MAX_A).
  #[local] Abbreviation fpre := (MokFreeA.FPRE_W nm B6 L6 B8 NL0 NA0 N0 Y0 h lim
    MokRoomSA.CARVE_MAX_A MokRoomSA.PTR_MAX_A MokRoomSA.SEC_MAX_A KS MokRoomSA.RMAP_MAX_A).
  Local Opaque MokRoomSA.NMAX_A.

  Lemma malloc_safe : MokRulesFdsSA.AMALLOC_SAFE_XF nm resv B6 L6 B8 NL0 NA0 N0 Y0 h pre.
  Proof.
    intros G GS st mo rng allowed k n P HG.
    eapply tsafeQ_epost_mono.
    - exact (MokMallocFdsA.amalloc_safe_wf nm resv B6 L6 B8 NL0 NA0 N0 Y0 h lim MokRoomSA.CARVE_MAX_A
      MokRoomSA.PTR_MAX_A MokRoomSA.SEC_MAX_A KS MokRoomSA.RMAP_MAX_A MokRoomSA.capc_A
      ltac:(apply Z.leb_le; vm_compute; reflexivity) G GS st mo rng allowed k n P HG).
    - intros r rng' allowed' mo' _ [(k' & A) GH]. split; [exists k'; now apply malloc_post|exact GH].
  Qed.
  Lemma free_safe : MokRulesFdsSA.AFREE_SAFE_XF nm B6 L6 B8 NL0 NA0 N0 Y0 h fpre.
  Proof.
    intros G GS st mo rng allowed k id P HG.
    eapply tsafeQ_epost_mono.
    - exact (MokFreeFdsA.afree_safe_wf nm B6 L6 B8 NL0 NA0 N0 Y0 h lim MokRoomSA.CARVE_MAX_A
      MokRoomSA.PTR_MAX_A MokRoomSA.SEC_MAX_A KS MokRoomSA.RMAP_MAX_A MokRoomSA.capc_A G GS st mo rng allowed k id P HG).
    - intros r rng' allowed' mo' _ [A GH]. split; [now apply free_post|exact GH].
  Qed.

  #[local] Abbreviation own := (MokRulesSA.OWNA_A lim).
  #[local] Abbreviation inv := (MokLogicSA.INV nm B6 L6 B8 NL0 NA0 N0 Y0 KS h own).
  Hypothesis room : MokInvSA.ROOM_MAX nm NL0 NA0 N0 Y0 MokRoomSA.CARVE_MAX_A MokRoomSA.PTR_MAX_A
    MokRoomSA.SEC_MAX_A KS MokRoomSA.RMAP_MAX_A lim.

  Local Lemma malloc_pre X s mo rng allowed k n kb : inv X s mo rng allowed k ->
    MokReqSA.REQOK_A X n -> k + MokInvSA.kinc n <= kb -> kb <= KS ->
    pre (psa_m s) mo rng allowed k n /\ n <= Q_MAX.
  Proof.
    revert X s mo rng allowed k n kb.
    intros X s mo RNG A k n kb (HO & HK & HF & Ha & Hhw & Hhk & Hk) (R1 & R2 & R3 & R4) Hkb HkS.
    destruct HO as (Hak & ND & Hin & Hout & Hq & Hl & Hmi & Hha & Hfa & OX).
    pose proof OX as (S1 & S2 & S3 & S4 & S5 & S6 & S7).
    pose proof (MokOwnXSA.sec_total_le X (psa_m s) Hak OX Hout Hin ND) as ST.
    pose proof MokHpreSA.qsec_le_slack as QS.
    assert (RQ : MokReqSA.RQ_MAX <= Q_MAX) by (unfold MokReqSA.RQ_MAX, Q_MAX; lia).
    split; [|lia].
    split; [exact room|]. split; [exact Hl|]. split; [lia|]. split; [change (k + MokInvSA.kinc n <= KS); lia|].
    split; [exact Hak|]. split; [exact Hhw|]. split; [exact Hhk|]. split; [exact Hfa|].
    split; [unfold MokReqSA.RQ_MAX in R3; lia|]. split; [exact Hmi|]. split; [exact Hha|].
    split.
    { intros Hp. pose proof (primary_class_facts n ltac:(lia) Hp) as F. cbv zeta in F. destruct F as (F1 & _).
      split; [exact (cls_room_of_cap PRIM_CAP_A MokRoomSA.ALLOC_CAP_A CNT_CAP_A (psa_m s) (class_id (needed_size n)) Hak S3
                       caps_ok_A ltac:(lia))|].
      apply MokOwnXSA.held_le_H; [exact Hak| exact S3| lia]. }
    split.
    { intros Hp. split; [exact (MokOwnXSA.sec_room_ok X (psa_m s) Hak OX)|].
      apply MokOwnXSA.rmap_ok; [lia| exact Hp]. }
    split; [exact (MokOwnXSA.ptr_ok X (psa_m s) OX)|].
    split.
    { change (MokInvSA.sec_total (psa_m s) + MokReqSA.lsec1 n <= MokRoomSA.SEC_MAX_A). lia. }
    split; [apply kernel_inv; exact HK| apply shadow_inv; exact HF].
  Qed.
  Local Lemma free_pre X p n s mo rng allowed k : inv ((p,n)::X) s mo rng allowed k ->
    fpre (psa_m s) mo rng allowed k p.
  Proof.
    revert X p n s mo rng allowed k.
    intros X p n s mo RNG A k (HO & HK & HF & Ha & Hhw & Hhk & Hk).
    destruct HO as (Hak & ND & Hin & Hout & Hq & Hl & Hmi & Hha & Hfa & OX).
    pose proof OX as (S1 & S2 & S3 & S4 & S5 & S6 & S7).
    pose proof (MokOwnXSA.sec_total_le _ (psa_m s) Hak OX Hout Hin ND) as ST.
    pose proof MokHpreSA.qsec_le_slack as QS.
    pose proof (MokOwnXSA.ptr_ok _ (psa_m s) OX) as PT.
    split; [exact room|]. split; [exact Hl|]. split; [lia|].
    split; [exact Hak|]. split; [exact Hhw|]. split; [exact Hhk|]. split; [exact Hfa|].
    split; [exact Hmi|]. split; [exact Hha|].
    split.
    { intros ch Lp. destruct (Hin p n (or_introl eq_refl)) as (ch0 & L0 & S0). rewrite Lp in L0. injection L0 as <-.
      destruct (live_wf _ _ _ S2 Lp) as (W1 & _). inversion Hq as [|x l Hx _]; subst. cbn [snd] in Hx. lia. }
    split; [exact (cls_room_of_cap PRIM_CAP_A MokRoomSA.ALLOC_CAP_A CNT_CAP_A (psa_m s) K_BATCH_CLASS Hak S3 caps_ok_A
                     ltac:(unfold K_BATCH_CLASS; lia))|].
    split; [apply MokOwnXSA.held_le_H; [exact Hak| exact S3| unfold K_BATCH_CLASS; lia]|].
    split; [unfold K_CHUNKS_BLOCK in PT; lia|].
    split; [|split; [apply kernel_inv; exact HK| apply shadow_inv; exact HF]].
    change (MokInvSA.sec_total (psa_m s) <= MokRoomSA.SEC_MAX_A).
    assert (0 <= MokReqSA.lsecA ((p, n) :: X)); [|lia].
    change (MokReqSA.lsecA ((p, n) :: X)) with (MokReqSA.zsumf MokReqSA.lsec1 ((p, n) :: X)).
    apply MokReqSA.zsumf_nonneg. intros [q m] Hqm. cbn [snd].
    destruct (Hin q m Hqm) as (ch & Lq & Sq). destruct (live_wf _ _ _ S2 Lq) as (W1 & _).
    rewrite List.Forall_forall in Hq. specialize (Hq (q, m) Hqm). cbn [snd] in Hq.
    pose proof (MokReqSA.lsec1_le m ltac:(unfold Q_MAX in Hq; lia)). lia.
  Qed.

  Theorem malloc_rule : MokLogicFdsSA.AMALLOC_FDS nm resv B6 L6 B8 NL0 NA0 N0 Y0 KS h own MokReqSA.REQOK_A.
  Proof. exact (MokRulesFdsSA.amalloc_fds_ok nm resv B6 L6 B8 NL0 NA0 N0 Y0 KS h lim pre malloc_safe
    MokReqSA.REQOK_A malloc_pre (MokHpreSA.hoxpush_A resv lim)). Qed.

  Theorem free_rule : MokLogicFdsSA.AFREE_FDS nm B6 L6 B8 NL0 NA0 N0 Y0 KS h own.
  Proof. exact (MokRulesFdsSA.afree_fds_ok nm B6 L6 B8 NL0 NA0 N0 Y0 KS h lim fpre free_safe
    free_pre (MokHpreSA.hoxpop_A lim)). Qed.
End Allocator.
