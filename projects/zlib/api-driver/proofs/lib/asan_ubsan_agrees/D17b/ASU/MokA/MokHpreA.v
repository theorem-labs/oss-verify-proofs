                                                                                                                      
                                                                                                                   
                  
                                                                                                                       
                                                   
                                                                                                            
                                                               
                                                                                                          
                                                                                                 
From Stdlib Require Import ZArith List Lia.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad AsanCtrl AsanCtrlProps AsanQTot AsanQTotM.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import AcctCore ExecF ITreeAU2 NodesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA OwnA J3CapSites AFreeOwn.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokInvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.MokA Require HighWaterA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.MokA Require HwFaA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokLogicA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokRulesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokReqA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokRoomA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokOwnXA.
Import ListNotations.
Open Scope Z_scope.

                                                                                                                
                                                                                          
Theorem hoxpush_A : forall {rc : runConstT} (RESV : list (Z * Z)) LIM X s mo st' p n,
  D17b.ASU.MokA.MokRulesA.OWNA_A LIM X s mo -> D17b.ASU.MokA.MokReqA.REQOK_A X n ->
  AsanQTotM.amalloc_post (RESV ++ asec_ranges (psa_m s)) ATOP (psa_m s) n (st', Some p) ->
  D17b.ASU.MokA.MokOwnXA.OWNX ((p, n) :: X) st'.
Proof.
  intros rc RESV LIM X s mo st' p n (Hak & ND & Hin & Hout & Hq & Hl & Hmi & Hha & Hfa & OX) HR Hap.
  exact (D17b.ASU.MokA.MokOwnXA.ownx_push _ _ X (psa_m s) (st', Some p) n p Hak OX Hout Hin HR Hap eq_refl).
Qed.

Theorem hoxpop_A : forall LIM X p n s mo st', D17b.ASU.MokA.MokRulesA.OWNA_A LIM ((p, n) :: X) s mo ->
  D17b.ASU.MokA.MokRulesA.afree_xpost (psa_m s) p st' -> D17b.ASU.MokA.MokOwnXA.OWNX X st'.
Proof.
  intros LIM X p n s mo st' (Hak & ND & Hin & Hout & Hq & Hl & Hmi & Hha & Hfa & OX)
    ((_ & _ & _ & _ & Hinc & _ & _ & QL & QG) & CV & NR).
  exact (D17b.ASU.MokA.MokOwnXA.ownx_pop X (psa_m s) st' p n Hak OX Hout Hin Hq Hinc QL QG CV NR).
Qed.

Section Hpre.
  Context {rc : runConstT}.
  Variables (B6 L6 B8 NL0 NA0 N0 Y0 K_SEC : Z).
                                                                                     
  Hypothesis HB : 0 <= NL0 <= 2 ^ 30 /\ 0 <= NA0 <= 5 * 2 ^ 20 /\ 0 <= N0 <= 2 ^ 12 /\ 0 <= Y0 <= 2 ^ 45
                  /\ 0 <= K_SEC <= 2 ^ 22.

  #[local] Notation NMAX := D17b.ASU.MokA.MokRoomA.NMAX_A.
  #[local] Notation LIM := D17b.ASU.MokA.MokRoomA.LIM_A.
  #[local] Notation H := D17b.ASU.MokA.MokRoomA.H_A.
  #[local] Notation INV := (D17b.ASU.MokA.MokLogicA.INV NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H (D17b.ASU.MokA.MokRulesA.OWNA_A LIM)).

  Lemma room_A : D17b.ASU.MokA.MokInvA.ROOM_MAX NMAX NL0 NA0 N0 Y0 D17b.ASU.MokA.MokRoomA.CARVE_MAX_A D17b.ASU.MokA.MokRoomA.PTR_MAX_A D17b.ASU.MokA.MokRoomA.SEC_MAX_A K_SEC
                   D17b.ASU.MokA.MokRoomA.RMAP_MAX_A LIM.
  Proof. destruct HB as (H1 & H2 & H3 & H4 & H5). exact (D17b.ASU.MokA.MokRoomA.room_max_A NL0 NA0 N0 Y0 K_SEC H1 H2 H3 H4 H5). Qed.

  Lemma qsec_le_slack : D17b.ASU.MokA.MokReqA.SEC_LIVE + D17b.ASU.MokA.MokOwnXA.QSEC_BYTES <= D17b.ASU.MokA.MokRoomA.SEC_MAX_A.
  Proof. unfold D17b.ASU.MokA.MokReqA.SEC_LIVE, D17b.ASU.MokA.MokOwnXA.QSEC_BYTES, D17b.ASU.MokA.MokRoomA.SEC_MAX_A, D17b.ASU.MokA.MokReqA.SEC_LIVE, Q_CACHE, Q_MAX. lia. Qed.

                                                            
  Theorem hpre_A : forall X s mo RNG A k n kb, INV X s mo RNG A k -> D17b.ASU.MokA.MokReqA.REQOK_A X n ->
    k + D17b.ASU.MokA.MokInvA.kinc n <= kb -> kb <= K_SEC ->
    (D17b.ASU.MokA.MokInvA.ROOM_MAX NMAX NL0 NA0 N0 Y0 D17b.ASU.MokA.MokRoomA.CARVE_MAX_A D17b.ASU.MokA.MokRoomA.PTR_MAX_A D17b.ASU.MokA.MokRoomA.SEC_MAX_A K_SEC
       D17b.ASU.MokA.MokRoomA.RMAP_MAX_A LIM /\ LIM <= vm_limit (m_vmmaps mo)
     /\ 0 <= k /\ k + D17b.ASU.MokA.MokInvA.kinc n <= K_SEC
     /\ akeep (psa_m s) /\ HighWaterA.ahw (psa_m s) /\ HighWaterA.hw_ok H (psa_m s) /\ HwFaA.fa_ok (psa_m s)
     /\ 0 <= n <= 2 ^ 32
     /\ minvA mo /\ m_halted mo = None
     /\ (is_primary n = true -> cls_room (get_cls (psa_m s) (class_id (needed_size n)))
                                /\ held (psa_m s) [] 0 (class_id (needed_size n)) <= H (class_id (needed_size n)))
     /\ (is_primary n = false -> sec_room (psa_m s) /\ sec_map_size n <= D17b.ASU.MokA.MokRoomA.RMAP_MAX_A)
     /\ 8 * (a_nres (psa_m s) + K_CHUNKS_BLOCK) <= D17b.ASU.MokA.MokRoomA.PTR_MAX_A
     /\ D17b.ASU.MokA.MokInvA.sec_total (psa_m s) + (if is_primary n then 0 else sec_map_size n) <= D17b.ASU.MokA.MokRoomA.SEC_MAX_A
     /\ D17b.ASU.MokA.MokInvA.kall B6 L6 B8 NL0 N0 Y0 (psa_m s) mo /\ D17b.ASU.MokA.MokInvA.mok_finvy NA0 k (psa_m s) [] mo RNG A)
    /\ n <= Q_MAX.
  Proof.
    intros X s mo RNG A k n kb (HO & HK & HF & Ha & Hhw & Hhk & Hk) (R1 & R2 & R3 & R4) Hkb HkS.
    destruct HO as (Hak & ND & Hin & Hout & Hq & Hl & Hmi & Hha & Hfa & OX).
    pose proof OX as (S1 & S2 & S3 & S4 & S5 & S6 & S7).
    pose proof (D17b.ASU.MokA.MokOwnXA.sec_total_le X (psa_m s) Hak OX Hout Hin ND) as ST.
    pose proof qsec_le_slack as QS.
    assert (RQ : D17b.ASU.MokA.MokReqA.RQ_MAX <= Q_MAX) by (unfold D17b.ASU.MokA.MokReqA.RQ_MAX, Q_MAX; lia).
    split; [|lia].
    split; [exact room_A|]. split; [exact Hl|]. split; [lia|]. split; [lia|].
    split; [exact Hak|]. split; [exact Hhw|]. split; [exact Hhk|]. split; [exact Hfa|].
    split; [unfold D17b.ASU.MokA.MokReqA.RQ_MAX in R3; lia|]. split; [exact Hmi|]. split; [exact Hha|].
    split.
    { intros Hp. pose proof (primary_class_facts n ltac:(lia) Hp) as F. cbv zeta in F. destruct F as (F1 & _).
      split; [exact (cls_room_of_cap PRIM_CAP_A D17b.ASU.MokA.MokRoomA.ALLOC_CAP_A CNT_CAP_A (psa_m s) (class_id (needed_size n)) Hak S3
                       caps_ok_A ltac:(lia))|].
      apply D17b.ASU.MokA.MokOwnXA.held_le_H; [exact Hak| exact S3| lia]. }
    split.
    { intros Hp. split; [exact (D17b.ASU.MokA.MokOwnXA.sec_room_ok X (psa_m s) Hak OX)|].
      apply D17b.ASU.MokA.MokOwnXA.rmap_ok; [lia| exact Hp]. }
    split; [exact (D17b.ASU.MokA.MokOwnXA.ptr_ok X (psa_m s) OX)|].
    split.
    { change (if is_primary n then 0 else sec_map_size n) with (D17b.ASU.MokA.MokReqA.lsec1 n). lia. }
    split; [exact HK| exact HF].
  Qed.

                                                           
  Theorem hfpre_A : forall X p n s mo RNG A k, INV ((p, n) :: X) s mo RNG A k ->
    D17b.ASU.MokA.MokInvA.ROOM_MAX NMAX NL0 NA0 N0 Y0 D17b.ASU.MokA.MokRoomA.CARVE_MAX_A D17b.ASU.MokA.MokRoomA.PTR_MAX_A D17b.ASU.MokA.MokRoomA.SEC_MAX_A K_SEC
      D17b.ASU.MokA.MokRoomA.RMAP_MAX_A LIM /\ LIM <= vm_limit (m_vmmaps mo) /\ 0 <= k <= K_SEC
    /\ akeep (psa_m s) /\ HighWaterA.ahw (psa_m s) /\ HighWaterA.hw_ok H (psa_m s) /\ HwFaA.fa_ok (psa_m s)
    /\ minvA mo /\ m_halted mo = None
    /\ (forall ch, (a_live (psa_m s)) !! p = Some ch -> 0 <= chunk_size ch <= Q_MAX)
    /\ cls_room (get_cls (psa_m s) K_BATCH_CLASS) /\ held (psa_m s) [] 0 K_BATCH_CLASS <= H K_BATCH_CLASS
    /\ 8 * a_nres (psa_m s) <= D17b.ASU.MokA.MokRoomA.PTR_MAX_A /\ D17b.ASU.MokA.MokInvA.sec_total (psa_m s) <= D17b.ASU.MokA.MokRoomA.SEC_MAX_A
    /\ D17b.ASU.MokA.MokInvA.kall B6 L6 B8 NL0 N0 Y0 (psa_m s) mo /\ D17b.ASU.MokA.MokInvA.mok_finvy NA0 k (psa_m s) [] mo RNG A.
  Proof.
    intros X p n s mo RNG A k (HO & HK & HF & Ha & Hhw & Hhk & Hk).
    destruct HO as (Hak & ND & Hin & Hout & Hq & Hl & Hmi & Hha & Hfa & OX).
    pose proof OX as (S1 & S2 & S3 & S4 & S5 & S6 & S7).
    pose proof (D17b.ASU.MokA.MokOwnXA.sec_total_le _ (psa_m s) Hak OX Hout Hin ND) as ST.
    pose proof qsec_le_slack as QS.
    pose proof (D17b.ASU.MokA.MokOwnXA.ptr_ok _ (psa_m s) OX) as PT.
    split; [exact room_A|]. split; [exact Hl|]. split; [lia|].
    split; [exact Hak|]. split; [exact Hhw|]. split; [exact Hhk|]. split; [exact Hfa|].
    split; [exact Hmi|]. split; [exact Hha|].
    split.
    { intros ch Lp. destruct (Hin p n (or_introl eq_refl)) as (ch0 & L0 & S0). rewrite Lp in L0. injection L0 as <-.
      destruct (live_wf _ _ _ S2 Lp) as (W1 & _). inversion Hq as [|x l Hx _]; subst. cbn [snd] in Hx. lia. }
    split; [exact (cls_room_of_cap PRIM_CAP_A D17b.ASU.MokA.MokRoomA.ALLOC_CAP_A CNT_CAP_A (psa_m s) K_BATCH_CLASS Hak S3 caps_ok_A
                     ltac:(unfold K_BATCH_CLASS; lia))|].
    split; [apply D17b.ASU.MokA.MokOwnXA.held_le_H; [exact Hak| exact S3| unfold K_BATCH_CLASS; lia]|].
    split; [unfold K_CHUNKS_BLOCK in PT; lia|].
    split; [|split; [exact HK| exact HF]].
    assert (0 <= D17b.ASU.MokA.MokReqA.lsecA ((p, n) :: X)); [|lia].
    change (D17b.ASU.MokA.MokReqA.lsecA ((p, n) :: X)) with (D17b.ASU.MokA.MokReqA.zsumf D17b.ASU.MokA.MokReqA.lsec1 ((p, n) :: X)).
    apply D17b.ASU.MokA.MokReqA.zsumf_nonneg. intros [q m] Hqm. cbn [snd].
    destruct (Hin q m Hqm) as (ch & Lq & Sq). destruct (live_wf _ _ _ S2 Lq) as (W1 & _).
    rewrite List.Forall_forall in Hq. specialize (Hq (q, m) Hqm). cbn [snd] in Hq.
    pose proof (D17b.ASU.MokA.MokReqA.lsec1_le m ltac:(unfold Q_MAX in Hq; lia)). lia.
  Qed.
End Hpre.
