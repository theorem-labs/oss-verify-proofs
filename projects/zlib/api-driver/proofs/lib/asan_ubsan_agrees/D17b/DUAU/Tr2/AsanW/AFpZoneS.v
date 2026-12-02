(*                      (                        , owner; split                             ;                   ; api r2
           , ASan+UBSan pin 82286177, lps         ): D17b/DUAU/Tr2/AsanW/AFpZoneS.v =               r14 (                         ,
   TOOLS         ) of the placed DUA r2 text                               (md5                                 , 0 replay lines): module paths D17b.DUA -> D17b.DUAU, AddrA ->
   AddrAU, DAImg -> DAUImg; REVIEW-HEX 0x10007fff8000: ASan shadow-layout constants (shadow offset 0x7fff8000, kHighMemBeg 0x10007fff8000, and the bounds derived from them; the same mapping on the AU runtime), kept with             rows as the DUA text's; 0xE0000000 / 0x40000000 are sizes, kept with             rows; REVIEW-DEC: 65536 =         (the image floor on AU as on DUA, or a size) and 1048576 = 2^20 are values, unchanged. The walks are kernel-checked against the AU image (the cold build). The ASan headers
   follow. *)
(*         (the release path,                     ; r0 NEW): AFpZone's zone against the allocator's own text (above
   AHeapP / ASec / ARep). A recycled chunk is in the zone (sec_zone_of_wf1); the recycled chunks' shadows form a zone_W
   (zone_W_secW); the heap's footprint (AHeapP.arng) crosses a release of zone chunks' shadows when the live chunks'
   ranges are apart from them (arng_keep), and so do the remaining chunks' ranges (RSEC_keep). *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ABase ALayout ARep AHeapP ASec AFpKeep AFpZone.
Import ListNotations.
Open Scope Z_scope.

Section AFpZoneS. Context {rc : runConstT}.

(** the recycled chunks' shadows, one interval per secondary chunk of [cs] *)
Definition secW (cs : list achunk) : list (Z * Z) :=
  map (fun ch => (shad (sec_mb ch), shad (sec_mb ch) + shlen (sec_ms ch))) (List.filter is_sec cs).

Lemma secW_app : forall l1 l2, secW (l1 ++ l2) = secW l1 ++ secW l2.
Proof. intros l1 l2. unfold secW. rewrite List.filter_app, map_app. reflexivity. Qed.

Lemma secW_nil : secW [] = [].
Proof. reflexivity. Qed.

Lemma secW_cons_sec : forall mb ms n l, secW (CSec mb ms n :: l) = (shad mb, shad mb + shlen ms) :: secW l.
Proof. reflexivity. Qed.

Lemma secW_cons_prim : forall c n l, secW (CPrim c n :: l) = secW l.
Proof. reflexivity. Qed.

Lemma sec_zone_of_wf1 : forall L mb ms n, sec_wf1 L (CSec mb ms n) -> sec_zone L mb ms.
Proof. intros L mb ms n (_ & B & _ & _ & _ & _ & C). unfold sec_clear in C. exact (conj B C). Qed.

Lemma zone_W_secW : forall L cs, Forall (sec_wf1 L) (List.filter is_sec cs) -> zone_W L (secW cs).
Proof.
  intros L cs H. unfold zone_W, secW. rewrite Forall_map. eapply Forall_impl; [| exact H].
  intros [c n|mb ms n] W; [destruct W|]. cbn [sec_mb sec_ms]. exists mb, ms. split; [| reflexivity].
  exact (sec_zone_of_wf1 L mb ms n W).
Qed.

(** a zone-apart range is apart from a zone_W *)
Lemma apart_of_zapart : forall L W lo n, zone_W L W -> zapart L lo n -> apart lo n W.
Proof.
  intros L W lo n ZW Z. unfold apart, zone_W in *. rewrite Forall_forall in ZW |- *. intros iv Hiv.
  destruct (ZW iv Hiv) as (mb & ms & S & ->). cbn [fst snd]. destruct (Z mb ms S); lia.
Qed.

Lemma rng_keep_zone : forall L W R R' lo n, zone_W L W -> fp_keep W R R' -> rng R lo n -> zapart L lo n -> rng R' lo n.
Proof. intros L W R R' lo n ZW K H Z. exact (rng_fpk L R R' lo n (fpk_of_keep L W R R' ZW K) H Z). Qed.

(** a chunk apart from [mb', mb' + ms') has its shadow apart from that chunk's *)
Lemma sec_shadow_apart : forall mb ms mb' ms',
  mb + ms <= mb' \/ mb' + ms' <= mb -> apart (shad mb) (ms / 8) [(shad mb', shad mb' + shlen ms')].
Proof.
  intros mb ms mb' ms' D. constructor; [| constructor]. cbn [fst snd].
  pose proof (shad_end_le mb' ms') as E'. pose proof (shr3_add mb ms) as A.
  unfold shad, shlen in *. rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
  destruct D as [D|D]; [left| right]; Z.div_mod_to_equations; lia.
Qed.

(** the chunk's bytes lie in client memory: apart from every zone shadow *)
Lemma sec_bytes_zapart : forall L mb ms n, sec_wf1 L (CSec mb ms n) -> zapart L mb ms.
Proof. intros L mb ms n (_ & B & _). exact (zapart_ablk L mb ms B). Qed.

(** every other chunk of a well-formed list is apart from one chunk's shadow: its bytes are client memory, its shadow
    is apart because the chunks are *)
Lemma others_apart : forall L cs mb ms n, sec_disjoint cs -> Forall (sec_wf1 L) cs -> In (CSec mb ms n) cs ->
  forall l, incl l cs -> ~ In (CSec mb ms n) l ->
  Forall (fun ch => apart (sec_mb ch) (sec_ms ch) [(shad mb, shad mb + shlen ms)]
                    /\ apart (shad (sec_mb ch)) (sec_ms ch / 8) [(shad mb, shad mb + shlen ms)]) l.
Proof.
  intros L cs mb ms n [_ D] F IN0 l INC NI. rewrite Forall_forall in F |- *. intros ch IN.
  assert (C : In ch cs) by (apply INC; exact IN).
  assert (NE : ch <> CSec mb ms n) by (intros ->; exact (NI IN)).
  pose proof (F ch C) as W. destruct ch as [c k|mb' ms' n']; [destruct W|]. cbn [sec_mb sec_ms].
  pose proof (F _ IN0) as W0.
  split.
  - eapply apart_of_zapart; [exact (zone_W_one L mb ms (sec_zone_of_wf1 L mb ms n W0))|].
    exact (sec_bytes_zapart L mb' ms' n' W).
  - apply sec_shadow_apart. pose proof (D _ _ C IN0 NE) as DD. cbn [sec_mb sec_ms] in DD. lia.
Qed.

Lemma apart_app_r : forall lo n W1 W2, apart lo n W1 -> apart lo n W2 -> apart lo n (W1 ++ W2).
Proof. intros lo n W1 W2 H1 H2. apply apart_app. split; assumption. Qed.

(** RSEC across a release, when every kept chunk is apart from it *)
Lemma RSEC_keep : forall W cs R R',
  Forall (fun ch => apart (sec_mb ch) (sec_ms ch) W /\ apart (shad (sec_mb ch)) (sec_ms ch / 8) W) cs ->
  fp_keep W R R' -> RSEC cs R -> RSEC cs R'.
Proof.
  intros W cs R R' A K H. unfold RSEC in *. rewrite Forall_forall in A, H |- *. intros ch IN.
  destruct (H ch IN) as [H1 H2]. destruct (A ch IN) as [A1 A2].
  split; eapply rng_fp_keep; eassumption.
Qed.

(** the class regions, their free arrays and the windows below them lie in the primary reserve; its shadow is apart
    from every zone chunk's (sec_clear's al_res clause) *)
Lemma zapart_res : forall L lo n,
  shad (al_res L) <= lo -> lo + n <= shad (al_res L + 137439023104) -> zapart L lo n.
Proof.
  intros L lo n. apply zapart_shad. intros mb ms (_ & _ & _ & R & _). lia.
Qed.

(** the heap's footprint across a release of zone chunks' shadows: every part but RSEC is zone-apart *)
Lemma arng_keep : forall L W R R' st X,
  zone_W L W -> fp_keep W R R' -> alayout_ok L -> awf L st X -> 0 <= a_nres st <= 1048576 ->
  Forall (fun ch => apart (sec_mb ch) (sec_ms ch) W /\ apart (shad (sec_mb ch)) (sec_ms ch / 8) W) (sec_chunks_of st) ->
  arng L R st -> arng L R' st.
Proof.
  intros L W R R' st X ZW K ALO WF NR RS (A1 & A2 & A3 & A4 & A5 & A6 & A6a & A6b & A6c & A7 & A8 & A9 & A10).
  pose proof (fpk_of_keep L W R R' ZW K) as FK.
  assert (M : forall lo n, rng R lo n -> zapart L lo n -> rng R' lo n) by (intros; eapply rng_fpk; eassumption).
  pose proof (alayout_space L ALO) as (SB1 & SB2 & SAL & SB4).
  pose proof (ao_space L ALO) as SR. pose proof (ao_res_hi L ALO) as RH.
  pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi.
  destruct WF as (_ & _ & _ & _ & _ & CLS & _).
  assert (AO : forall a n, aobj a n -> zapart L a n) by (intros a n (_ & _ & _ & S & _); exact (zapart_sclr L a n S)).
  assert (HI : forall lo n, 0x10007fff8000 <= lo -> zapart L lo n)
    by (intros lo n H; apply zapart_hi; pose proof (@shad_atop_lt rc) as [S _]; lia).
  assert (RS2 : forall x k lo n, al_res L <= x -> x + k <= al_res L + 137439023104 ->
                  shad x <= lo -> lo + n <= shad (x + k) -> zapart L lo n).
  { intros x k lo n X1 X2 L1 L2. apply zapart_res.
    - pose proof (shr3_mono _ _ X1). unfold shad in *. lia.
    - pose proof (shr3_mono _ _ X2). unfold shad in *. lia. }
  unfold K_SPACE_SIZE, K_SPACE_EXTRA in SB2. change (2 ^ 37) with 137438953472 in SB2.
  split; [apply M; [exact A1| apply zapart_low; unfold shad, ASHOFF, AIMG_HI;
                    rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia]|].
  split; [apply M; [exact A2| exact (AO _ _ (ao_t L ALO))]|].
  split; [apply M; [exact A3| exact (AO _ _ (ao_ctx L ALO))]|].
  split; [apply M; [exact A4| exact (AO _ _ (ao_nodes L ALO))]|].
  split; [apply M; [exact A5| exact (AO _ _ (ao_store L ALO))]|].
  split; [apply M; [exact A6| apply HI; unfold K_SPACE_SIZE; lia]|].
  split; [apply M; [exact A6a| exact (AO _ _ (ao_fake L ALO))]|].
  split; [apply M; [exact A6b| apply zapart_fake; [lia| exact (shad_end_le _ _)]]|].
  split; [apply M; [exact A6c| exact (AO _ _ (ao_dtls L ALO))]|].
  split.
  { intros c Hc. destruct (A7 c Hc) as (B1 & B2 & B3 & B4). cbv zeta in CLS.
    destruct (CLS c Hc) as (C1 & [C2 C3] & _ & _ & _ & C6 & _).
    unfold afreearr, aregion, K_REGION, K_FREEARR_OFF, K_FREEARR_MAX, K_NUM_CLASSES in *.
    change (2 ^ 32) with 4294967296 in *.
    split; [apply M; [exact B1| apply HI; lia]|].
    split; [apply M; [exact B2| eapply (RS2 (al_space_beg L + c * 4294967296) (c_mapped_user (get_cls st c)));
                                [lia| lia| lia| exact (shad_end_le _ _)]]|].
    split; [apply M; [exact B3| apply HI; lia]|].
    apply M; [exact B4| eapply (RS2 (al_space_beg L + c * 4294967296 + 0xE0000000)
                                   (c_mapped_free_array (get_cls st c)));
                        [lia| lia| lia| exact (shad_end_le _ _)]]. }
  split; [apply M; [exact A8| eapply zapart_sub; [exact (AO _ _ (ao_ptr L ALO))| lia| lia]]|].
  split; [exact (RSEC_keep W _ R R' RS K A9)|].
  intros c Hc. apply M; [exact (A10 c Hc)|]. unfold aregion, K_REGION, UWIN, K_NUM_CLASSES in *.
  change (2 ^ 32) with 4294967296 in *.
  eapply (RS2 (al_space_beg L + c * 4294967296 - 32768) (0x40000000 + 32768)); [lia| lia| | ].
  - unfold shad. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
  - unfold shad, shlen. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

End AFpZoneS.
