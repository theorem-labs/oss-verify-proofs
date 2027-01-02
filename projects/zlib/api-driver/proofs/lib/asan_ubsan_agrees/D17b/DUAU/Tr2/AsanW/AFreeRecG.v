(*                      (                        , owner; split                                ;                   ; api r2
           , ASan+UBSan pin 82286177, lps         ): D17b/DUAU/Tr2/AsanW/AFreeRecG.v =               r14 (                         ,
   TOOLS         ) of the placed DUA r2 text                                (md5                                 , 0 replay lines): module paths D17b.DUA -> D17b.DUAU, AddrA ->
   AddrAU, DAImg -> DAUImg; FrameShA is NOT ported to AU (                     ): its Require is re-pointed to the placed AU D17b.DUAU.Tr2.AsanW ARepFrame, AU's     home of shad_div (same statement and proof;                       ). REVIEW lines decided by hand: REVIEW-DEC 65536 / 1048576 are values (65536 also the image floor,         on AU as on DUA), unchanged. The walks are kernel-checked against the AU image (the cold build). The ASan headers
   follow. *)
(* reloc14 84fdb8a9e5c8eafdcc46dff9e352d090 *)
(* mmap-port (AFreeRec P3,          ): the geometry of W2's writes (ARecycleS.recy_W) against what __asan_free's
   caller keeps: the fake-stack hole's area (fake_untouched, for the munch-only fake frame). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import MState Mem Cells Frame Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.   (*               addr! for the hand-named leftovers *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg ABase AQConst ARep ARepQ ALayout AHeapP ARepFrame ARecycleS ASecFacts ASec AMalloc_iface ADepot_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ARecW2G ARecW2H AInstanceM.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ARepFrame.   (*             , r2 (   ): shad_div is FrameShA's; r2 ARepFrame imports it, no longer restates it *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section CANSEC1. Context {rc : runConstT}.

(** one interval of fake_untouched *)
Definition fake_iv (L : alayout) (iv : Z * Z) : Prop :=
     (snd iv <= al_fake L \/ al_fake L + 11571200 <= fst iv)
  /\ (snd iv <= shad (al_fake L) \/ shad (al_fake L) + shlen 11571200 <= fst iv)
  /\ (snd iv <= al_dtls L \/ al_dtls L + 4096 <= fst iv)
  /\ (snd iv <= AddrAU.d__ZN14__interception19real___tls_get_addrE \/ AddrAU.d__ZN14__interception19real___tls_get_addrE + 8 <= fst iv)
  /\ (snd iv <= (addr! (ATP - 8)) \/ (addr! (ATP - 8)) + 16 <= fst iv)
  /\ (snd iv <= (addr! (ATP + 8)) \/ (addr! (ATP + 8)) + 8 <= fst iv)
  /\ (snd iv <= (addr! (ATP + 0x28)) \/ (addr! (ATP + 0x28)) + 8 <= fst iv)
  /\ (snd iv <= (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0x89) \/ (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0x89) + 1 <= fst iv)
  /\ (snd iv <= AddrAU.d__ZN11__sanitizer17current_verbosityE \/ AddrAU.d__ZN11__sanitizer17current_verbosityE + 4 <= fst iv).

Lemma fake_untouched_iv : forall L W, Forall (fake_iv L) W -> fake_untouched L W.
Proof. intros L W H. exact H. Qed.

(** the fake area and its shadow, as plain bounds *)
Lemma fake_bounds : forall L, alayout_ok L ->
     al_fake L mod 8 = 0 /\ (al_fake L + 11571200 <= 2147446784 \/ 17594333495296 <= al_fake L)
  /\ AIMG_HI <= al_fake L /\ al_fake L + 11571200 <= ATOP
  /\ 2147450880 <= shad (al_fake L) /\ shad (al_fake L) + shlen 11571200 <= 17594333495296
  /\ al_dtls L mod 8 = 0 /\ (al_dtls L + 4096 <= 2147446784 \/ 17594333495296 <= al_dtls L)
  /\ (al_dtls L + 4096 <= AIMG_LO \/ AIMG_HI <= al_dtls L) /\ al_dtls L + 4096 <= ATOP.
Proof.
  intros L ALO. pose proof atop_range as ATR.
  pose proof (ao_fake _ ALO) as (F0 & F1 & F2 & Fs & Fi). pose proof (ao_dtls _ ALO) as (D0 & D1 & D2 & Ds & Di).
  unfold sclr, iclr, KLS, AIMG_LO, AIMG_HI in *.
  assert (FH : AddrAU.img_hi <= al_fake L) by (destruct Fi as [_ [Fi|Fi]]; lia).
  split; [clear -F0; Z.div_mod_to_equations; lia|]. split; [lia|]. split; [unfold AIMG_HI; lia|]. split; [lia|].
  rewrite shad_div, shlen_div. unfold ASHOFF.
  split; [clear -F1; Z.div_mod_to_equations; lia|]. split; [clear -F2 ATR; Z.div_mod_to_equations; lia|].
  split; [clear -D0; Z.div_mod_to_equations; lia|]. split; [lia|]. split; [unfold AIMG_LO, AIMG_HI; lia| lia].
Qed.

(** an interval above the shadow (the allocator's space, a high mapping), apart from the fake area and the TLS page *)
Lemma fake_iv_hi : forall L lo hi, alayout_ok L -> 17594333495296 <= lo -> lo <= hi -> hi <= ATOP ->
  (hi <= al_fake L \/ al_fake L + 11571200 <= lo) -> (hi <= al_dtls L \/ al_dtls L + 4096 <= lo) -> fake_iv L (lo, hi).
Proof.
  intros L lo hi ALO H1 H2 H3 DF DD. pose proof (fake_bounds L ALO) as (_ & _ & _ & _ & S1 & S2 & _).
  unfold fake_iv. cbn [fst snd]. repeat split; try lia.
Qed.

(** an interval below KLS (a low object or mapping), outside the image's words, apart from the fake area and the TLS
    page *)
Lemma fake_iv_low : forall L lo hi, alayout_ok L -> lo <= hi -> hi <= 2147446784 -> (hi <= AIMG_LO \/ AIMG_HI <= lo) ->
  (hi <= al_fake L \/ al_fake L + 11571200 <= lo) -> (hi <= al_dtls L \/ al_dtls L + 4096 <= lo) -> fake_iv L (lo, hi).
Proof.
  intros L lo hi ALO H1 H2 HI DF DD. pose proof (fake_bounds L ALO) as (_ & _ & _ & _ & S1 & S2 & _).
  unfold fake_iv, AIMG_LO, AIMG_HI in *. cbn [fst snd]. repeat split; lia.
Qed.

(** the stack above ATOP *)
Lemma fake_iv_stack : forall L lo hi, alayout_ok L -> ATOP <= lo -> fake_iv L (lo, hi).
Proof.
  intros L lo hi ALO H. pose proof atop_range as ATR.
  pose proof (fake_bounds L ALO) as (_ & _ & _ & F3 & S1 & S2 & _ & _ & _ & D3).
  unfold fake_iv. cbn [fst snd]. repeat split; right; lia.
Qed.

(** the shadow of an 8-aligned interval apart from the fake area, between the image and 2^47 *)
Lemma fake_iv_shad : forall L a n, alayout_ok L -> a mod 8 = 0 -> 0 <= n -> AIMG_HI <= a -> a + n <= 2^47 ->
  (a + n <= al_fake L \/ al_fake L + 11571200 <= a) -> fake_iv L (shad a, shad a + shlen n).
Proof.
  intros L a n ALO A8 N0 AL AH DF.
  pose proof (fake_bounds L ALO) as (F8 & FL & FI & F3 & S1 & S2 & D8 & DL & DI & D3).
  assert (SA : 2147450880 <= shad a /\ shad a + shlen n <= 17594333495296)
    by (rewrite shad_div, shlen_div; unfold ASHOFF, AIMG_HI in *; clear -AL AH N0; Z.div_mod_to_equations; lia).
  assert (SF : shad a + shlen n <= shad (al_fake L) \/ shad (al_fake L) + shlen 11571200 <= shad a).
  { rewrite !shad_div, !shlen_div. clear -A8 F8 N0 DF. Z.div_mod_to_equations. lia. }
  unfold fake_iv, AIMG_LO, AIMG_HI in *. cbn [fst snd]. repeat split; lia.
Qed.

(** a secondary mapping (sec_wf1): its own range, its header, its shadow *)
Lemma fake_iv_sec : forall L mb ms n0 lo hi, alayout_ok L -> sec_wf1 L (CSec mb ms n0) -> mb <= lo -> lo <= hi ->
  hi <= mb + ms -> fake_iv L (lo, hi) /\ fake_iv L (shad mb, shad mb + shlen ms).
Proof.
  intros L mb ms n0 lo hi ALO WF H1 H2 H3. cbn [sec_wf1] in WF.
  destruct WF as (G1 & G2 & G3 & G4 & G5 & G6 & (_ & _ & _ & _ & _ & _ & CF & CD)).
  pose proof (sec_facts n0 ltac:(unfold AREQMAX in *; lia) G6) as SF. pose proof atop_range as ATR.
  unfold ablk, KLS, AIMG_HI in G2.
  split.
  - destruct G2 as [(B1 & B2)|(B1 & B2)].
    + apply fake_iv_low; [exact ALO| lia| lia| unfold AIMG_LO, AIMG_HI; lia| lia| lia].
    + apply fake_iv_hi; [exact ALO| lia| lia| lia| lia| lia].
  - apply fake_iv_shad; [exact ALO| clear -G1; Z.div_mod_to_equations; lia| lia| unfold AIMG_HI; lia| lia| lia].
Qed.

(** W2's writes are apart from the fake hole (AHeapP.fake_untouched), so a munch-only fake frame keeps it *)
Lemma recy_W_fake : forall L st (bs : list abatch) (qs : list qbatchc) X (sp : word) STK,
  alayout_ok L -> awf L st X ->
  Forall (sec_wf1 L) (sec_chunks_of (qplus st bs)) ->
  0 <= a_nres st <= 1048576 -> Forall (qentry_ok X) (qentries bs qs) -> Forall (ARecW2G.bslot_ok st) qs ->
  ATOP <= bv_unsigned sp - STK ->
  fake_untouched L (recy_W L st bs qs sp STK).
Proof.
  intros L st bs qs X sp STK ALO AWF SWF NR QOK QB SPL.
  apply fake_untouched_iv. apply Forall_forall. intros iv IN.
  pose proof atop_range as ATR. pose proof (alayout_space L ALO) as (SP1 & SP2 & SP3 & SP4).
  pose proof (ao_res _ ALO) as (R0 & R1 & R2 & Rs & Ri). pose proof (ao_res_hi _ ALO) as RH.
  pose proof (ao_space _ ALO) as SPB.
  pose proof (ad_fake_res _ ALO) as DFR. pose proof (ad_dtls_res _ ALO) as DDR. unfold adisj in DFR, DDR.
  assert (INRES : forall lo hi, al_res L <= lo -> hi <= al_res L + 137439023104 -> lo <= hi -> hi <= ATOP ->
                    fake_iv L (lo, hi)).
  { intros lo hi H1 H2 H3 H4. apply fake_iv_hi; [exact ALO| lia| lia| lia| lia| lia]. }
  unfold recy_W in IN. rewrite !in_app_iff in IN.
  destruct IN as [IN|[IN|[IN|[IN|[IN|IN]]]]].
  - cbn [In] in IN. destruct IN as [<-|[<-|[<-|[<-|[<-|[]]]]]].
    + apply fake_iv_stack; [exact ALO| exact SPL].
    + pose proof (ao_t _ ALO) as (T0 & T1 & T2 & Ts & Ti).
      pose proof (ad_t_fake _ ALO) as DTF. pose proof (ad_t_dtls _ ALO) as DTD.
      unfold adisj, sclr, iclr, KLS in *. destruct Ts as [Ts|Ts].
      * apply fake_iv_low; [exact ALO| lia| lia| unfold AIMG_LO, AIMG_HI in *; lia| lia| lia].
      * apply fake_iv_hi; [exact ALO| lia| lia| lia| lia| lia].
    + pose proof (fake_bounds L ALO) as (_ & FL & FI & _ & S1 & _ & _ & DL & DI & _).
      unfold fake_iv, AINSTANCE, AIMG_LO, AIMG_HI in *. cbn [fst snd]. repeat split; lia.
    + apply INRES; unfold K_SPACE_SIZE, K_SPACE_EXTRA in *; change (2^37) with 137438953472 in *; lia.
    + pose proof (ao_ptr _ ALO) as (P0 & P1 & P2 & Ps & Pi).
      pose proof (ad_fake_ptr _ ALO) as DFP. pose proof (ad_dtls_ptr _ ALO) as DDP.
      pose proof AWF as (_ & PAE & _).
      unfold adisj, sclr, iclr, KLS in *. destruct Ps as [Ps|Ps].
      * apply fake_iv_low; [exact ALO| lia| lia| unfold AIMG_LO, AIMG_HI in *; lia| lia| lia].
      * apply fake_iv_hi; [exact ALO| lia| lia| lia| lia| lia].
  - unfold farr_W in IN. apply in_flat_map in IN. destruct IN as (c & INC & IN).
    apply in_map_iff in INC. destruct INC as (i & <- & INI). apply in_seq in INI.
    unfold K_NUM_CLASSES in INI. change (Z.to_nat (32 - 1)) with 31%nat in INI.
    assert (FA : al_res L <= afreearr L (Z.of_nat i)
                 /\ afreearr L (Z.of_nat i) + K_FREEARR_MAX <= al_res L + 137439023104
                 /\ afreearr L (Z.of_nat i) mod 8 = 0).
    { unfold afreearr, aregion, K_REGION, K_FREEARR_OFF, K_FREEARR_MAX, K_SPACE_SIZE, K_SPACE_EXTRA, K_ALIGN in *.
      change (2^32) with 4294967296. change (2^37) with 137438953472 in *.
      clear -SPB SP3 INI. Z.div_mod_to_equations. lia. }
    cbn [In] in IN. destruct IN as [<-|[<-|[]]].
    + apply INRES; unfold K_FREEARR_MAX in *; lia.
    + apply fake_iv_shad; [exact ALO| lia| unfold K_FREEARR_MAX; lia| unfold AIMG_HI; lia| lia| lia].
  - unfold slots_W in IN. apply in_flat_map in IN. destruct IN as ([c kk] & INK & IN).
    destruct (ARecW2H.keys_ok L st X bs qs AWF QOK c kk INK) as (KC & K0 & K1 & K2).
    pose proof (size_of_class_facts _ KC) as (S1 & S2).
    assert (SB : al_res L <= aslot_addr L c kk /\ aslot_addr L c kk + size_of_class c <= al_res L + 137439023104
                 /\ aslot_addr L c kk mod 8 = 0).
    { pose proof AWF as (_ & _ & _ & _ & _ & PERC & _). destruct (PERC c KC) as (A1 & _).
      unfold aslot_addr, aregion, K_REGION, K_FREEARR_OFF, K_NUM_CLASSES, K_SPACE_SIZE, K_SPACE_EXTRA, K_ALIGN in *.
      change (2^32) with 4294967296. change (2^37) with 137438953472 in *.
      clear -SPB SP3 KC K0 K1 K2 S1 S2 A1. Z.div_mod_to_equations. nia. }
    cbn [In fst snd] in IN. destruct IN as [<-|[<-|[]]].
    + apply INRES; lia.
    + apply fake_iv_shad; [exact ALO| lia| lia| unfold AIMG_HI; lia| lia| lia].
  - apply in_map_iff in IN. destruct IN as (q & <- & INQ).
    rewrite Forall_forall in QB. pose proof (ARecW2G.batch_bounds L st q ALO (QB q INQ)) as (B1 & B2 & B3 & B4 & _).
    apply INRES; unfold Q_BATCH_BYTES; lia.
  - rewrite in_flat_map in IN. destruct IN as (ch & INC & IN). destruct ch as [c0 n0 | mb ms n0]; [contradiction|].
    rewrite Forall_forall in SWF. pose proof (SWF _ (ARecW2H.sec_in_qplus_b st bs mb ms n0 INC)) as WF.
    pose proof WF as WF1. cbn [sec_wf1] in WF1. destruct WF1 as (_ & _ & _ & G4 & G5 & G6 & _).
    pose proof (sec_facts n0 ltac:(unfold AREQMAX in *; lia) G6) as SF.
    cbn [sec_W In] in IN. destruct IN as [<-|[<-|[]]].
    + exact (proj1 (fake_iv_sec L mb ms n0 mb (mb + ms) ALO WF ltac:(lia) ltac:(lia) ltac:(lia))).
    + exact (proj2 (fake_iv_sec L mb ms n0 mb (mb + ms) ALO WF ltac:(lia) ltac:(lia) ltac:(lia))).
  - unfold sec_hdr_W in IN. rewrite in_flat_map in IN. destruct IN as (ch & INC & IN).
    destruct ch as [c0 n0 | mb ms n0]; [contradiction|].
    rewrite Forall_forall in SWF.
    assert (WF : sec_wf1 L (CSec mb ms n0)).
    { apply SWF. apply in_app_iff in INC. destruct INC as [INC|INC];
        [apply ARecW2H.sec_in_qplus_a| apply ARecW2H.sec_in_qplus_b]; exact INC. }
    pose proof WF as WF1. cbn [sec_wf1] in WF1. destruct WF1 as (_ & _ & _ & G4 & G5 & G6 & _).
    pose proof (sec_facts n0 ltac:(unfold AREQMAX in *; lia) G6) as SF.
    cbn [In] in IN. destruct IN as [<-|[]].
    exact (proj1 (fake_iv_sec L mb ms n0 mb (mb + 32) ALO WF ltac:(lia) ltac:(lia) ltac:(lia))).
Qed.

(** the thread's two fake-stack words at al_t + 48 (AFake_iface.afake_cells' dc_at), which fake_untouched leaves out *)
Definition t48_iv (L : alayout) (iv : Z * Z) : Prop := snd iv <= al_t L + 48 \/ al_t L + 64 <= fst iv.

(** W2's writes, with Drain's quarantine words, are apart from them *)
Lemma recy_W_t48 : forall L st (bs : list abatch) (qs : list qbatchc) X (sp : word) STK,
  alayout_ok L -> awf L st X ->
  Forall (sec_wf1 L) (sec_chunks_of (qplus st bs)) ->
  0 <= a_nres st <= 1048576 -> Forall (qentry_ok X) (qentries bs qs) -> Forall (ARecW2G.bslot_ok st) qs ->
  ATOP <= bv_unsigned sp - STK ->
  Forall (t48_iv L) ((AQUAR_Q, AQUAR_Q + 192) :: recy_W L st bs qs sp STK).
Proof.
  intros L st bs qs X sp STK ALO AWF SWF NR QOK QB SPL.
  apply Forall_forall. intros iv IN.
  pose proof atop_range as ATR. pose proof (alayout_space L ALO) as (SP1 & SP2 & SP3 & SP4).
  pose proof (ao_res _ ALO) as (R0 & R1 & R2 & Rs & Ri). pose proof (ao_res_hi _ ALO) as RH.
  pose proof (ao_space _ ALO) as SPB.
  pose proof (ao_t _ ALO) as (T0 & T1 & T2 & Ts & Ti). pose proof (ad_t_res _ ALO) as DTR. unfold adisj in DTR.
  unfold sclr, iclr, KLS, AIMG_LO, AIMG_HI in Ts, Ti.
  assert (INRES : forall lo hi, al_res L <= lo -> hi <= al_res L + 137439023104 -> t48_iv L (lo, hi)).
  { intros lo hi H1 H2. unfold t48_iv. cbn [fst snd]. lia. }
  assert (SHD : forall a n, AIMG_HI <= a -> 0 <= n -> a + n <= 2^47 -> t48_iv L (shad a, shad a + shlen n)).
  { intros a n H1 H2 H3. unfold t48_iv. cbn [fst snd].
    assert (SA : 2147450880 <= shad a /\ shad a + shlen n <= 17594333495296)
      by (rewrite shad_div, shlen_div; unfold ASHOFF, AIMG_HI in *; clear -H1 H2 H3; Z.div_mod_to_equations; lia).
    lia. }
  destruct IN as [<-|IN].
  { unfold t48_iv, AQUAR_Q. cbn [fst snd]. lia. }
  unfold recy_W in IN. rewrite !in_app_iff in IN.
  destruct IN as [IN|[IN|[IN|[IN|[IN|IN]]]]].
  - cbn [In] in IN. destruct IN as [<-|[<-|[<-|[<-|[<-|[]]]]]]; unfold t48_iv; cbn [fst snd].
    + lia.
    + lia.
    + unfold AINSTANCE. lia.
    + unfold K_SPACE_SIZE, K_SPACE_EXTRA in *. change (2^37) with 137438953472 in *. lia.
    + pose proof (ad_t_ptr _ ALO) as DTP. unfold adisj in DTP. lia.
  - unfold farr_W in IN. apply in_flat_map in IN. destruct IN as (c & INC & IN).
    apply in_map_iff in INC. destruct INC as (i & <- & INI). apply in_seq in INI.
    unfold K_NUM_CLASSES in INI. change (Z.to_nat (32 - 1)) with 31%nat in INI.
    assert (FA : al_res L <= afreearr L (Z.of_nat i)
                 /\ afreearr L (Z.of_nat i) + K_FREEARR_MAX <= al_res L + 137439023104
                 /\ afreearr L (Z.of_nat i) mod 8 = 0).
    { unfold afreearr, aregion, K_REGION, K_FREEARR_OFF, K_FREEARR_MAX, K_SPACE_SIZE, K_SPACE_EXTRA, K_ALIGN in *.
      change (2^32) with 4294967296. change (2^37) with 137438953472 in *.
      clear -SPB SP3 INI. Z.div_mod_to_equations. lia. }
    cbn [In] in IN. destruct IN as [<-|[<-|[]]].
    + apply INRES; unfold K_FREEARR_MAX in *; lia.
    + apply SHD; unfold K_FREEARR_MAX, AIMG_HI in *; lia.
  - unfold slots_W in IN. apply in_flat_map in IN. destruct IN as ([c kk] & INK & IN).
    destruct (ARecW2H.keys_ok L st X bs qs AWF QOK c kk INK) as (KC & K0 & K1 & K2).
    pose proof (size_of_class_facts _ KC) as (S1 & S2).
    assert (SB : al_res L <= aslot_addr L c kk /\ aslot_addr L c kk + size_of_class c <= al_res L + 137439023104).
    { pose proof AWF as (_ & _ & _ & _ & _ & PERC & _). destruct (PERC c KC) as (A1 & _).
      unfold aslot_addr, aregion, K_REGION, K_FREEARR_OFF, K_NUM_CLASSES, K_SPACE_SIZE, K_SPACE_EXTRA, K_ALIGN in *.
      change (2^32) with 4294967296. change (2^37) with 137438953472 in *.
      clear -SPB SP3 KC K0 K1 K2 S1 S2 A1. Z.div_mod_to_equations. nia. }
    cbn [In fst snd] in IN. destruct IN as [<-|[<-|[]]].
    + apply INRES; lia.
    + apply SHD; unfold AIMG_HI in *; lia.
  - apply in_map_iff in IN. destruct IN as (q & <- & INQ).
    rewrite Forall_forall in QB. pose proof (ARecW2G.batch_bounds L st q ALO (QB q INQ)) as (B1 & B2 & B3 & B4 & _).
    apply INRES; unfold Q_BATCH_BYTES; lia.
  - rewrite in_flat_map in IN. destruct IN as (ch & INC & IN). destruct ch as [c0 n0 | mb ms n0]; [contradiction|].
    rewrite Forall_forall in SWF. pose proof (SWF _ (ARecW2H.sec_in_qplus_b st bs mb ms n0 INC)) as WF.
    cbn [sec_wf1] in WF. destruct WF as (G1 & G2 & G3 & G4 & G5 & G6 & (CT & _)).
    pose proof (sec_facts n0 ltac:(unfold AREQMAX in *; lia) G6) as SF. unfold ablk, KLS, AIMG_HI in G2.
    cbn [sec_W In] in IN. destruct IN as [<-|[<-|[]]].
    + unfold t48_iv. cbn [fst snd]. lia.
    + apply SHD; unfold AIMG_HI; clear -G2 G3 G4 SF ATR; lia.   (*                   lia over the facts it uses (2.9 s) *)
  - unfold sec_hdr_W in IN. rewrite in_flat_map in IN. destruct IN as (ch & INC & IN).
    destruct ch as [c0 n0 | mb ms n0]; [contradiction|].
    rewrite Forall_forall in SWF.
    assert (WF : sec_wf1 L (CSec mb ms n0)).
    { apply SWF. apply in_app_iff in INC. destruct INC as [INC|INC];
        [apply ARecW2H.sec_in_qplus_a| apply ARecW2H.sec_in_qplus_b]; exact INC. }
    cbn [sec_wf1] in WF. destruct WF as (G1 & G2 & G3 & G4 & G5 & G6 & (CT & _)).
    pose proof (sec_facts n0 ltac:(unfold AREQMAX in *; lia) G6) as SF.
    cbn [In] in IN. destruct IN as [<-|[]].
    unfold t48_iv. cbn [fst snd]. lia.
Qed.

(* ------------------------------------------------------------------------------------------------------------------ *)
(** ** the client memory against W2's writes (aheap_pres after Recycle)                                              *)
(* ------------------------------------------------------------------------------------------------------------------ *)

Lemma outside_of_forall : forall W a, (forall iv, In iv W -> ~ (fst iv <= a < snd iv)) -> outside W a.
Proof.
  induction W as [|[lo hi] W IH]; intros a H; cbn [outside]; [exact I|].
  split; [exact (H (lo, hi) (or_introl eq_refl))| apply IH; intros iv IN; apply H; right; exact IN].
Qed.

Lemma disjoint_from_In : forall W A n iv, disjoint_from W A n -> In iv W -> 0 < n ->
  forall a, A <= a < A + n -> ~ (fst iv <= a < snd iv).
Proof.
  induction W as [|[lo hi] W IH]; intros A n iv D IN N a Ha; [destruct IN|].
  cbn [disjoint_from] in D. destruct D as [D1 D2]. destruct IN as [<-|IN]; [cbn [fst snd]; lia|].
  exact (IH A n iv D2 IN N a Ha).
Qed.

(** a quarantined primary key is a BQuar busy entry *)
Lemma qkey_busy : forall X es c k, Forall (qentry_ok X) es -> In (c, k) (qprim_ids es) ->
  exists b, In b (x_busy X) /\ xb_class b = c /\ xb_slot b = k /\ xb_st b = BQuar.
Proof.
  intros X es c k QOK IN. unfold qprim_ids in IN. apply in_flat_map in IN. destruct IN as ([ch k0] & INe & INk).
  destruct ch as [c0 n0 | mb ms n0]; cbn [fst snd] in INk; [| contradiction].
  destruct INk as [E|[]]. injection E as <- <-. rewrite Forall_forall in QOK.
  pose proof (QOK _ INe) as Q. cbn [qentry_ok fst snd] in Q. destruct Q as (b1 & ctx & INB).
  exists (mkXBusy c0 k0 n0 BQuar b1 ctx). cbn. auto.
Qed.

(** a live entry's key is no other entry's *)
Lemma live_key_apart : forall L st X b p b', awf L st X -> In b (x_busy X) -> xb_st b = BLive p -> In b' (x_busy X) ->
  xb_st b' <> BLive p -> xb_class b <> xb_class b' \/ xb_slot b <> xb_slot b'.
Proof.
  intros L st X b p b' WF Hb Sb Hb' Sb'.
  destruct (Z.eq_dec (xb_class b) (xb_class b')) as [EC|NC]; [| left; exact NC].
  destruct (Z.eq_dec (xb_slot b) (xb_slot b')) as [EK|NK]; [| right; exact NK].
  exfalso. pose proof (AInstanceM.busy_of_of_In L st X b WF Hb) as E1.
  pose proof (AInstanceM.busy_of_of_In L st X b' WF Hb') as E2.
  rewrite <- EC, <- EK in E2. rewrite E1 in E2. injection E2 as <-. congruence.
Qed.

(** two busy entries with different keys have disjoint slots, each inside its class's mapped user area *)
Lemma slots_apart : forall L c1 k1 c2 k2, alayout_ok L ->
  1 <= c1 < K_NUM_CLASSES -> 0 <= k1 -> (k1 + 1) * size_of_class c1 <= K_FREEARR_OFF ->
  1 <= c2 < K_NUM_CLASSES -> 0 <= k2 -> (k2 + 1) * size_of_class c2 <= K_FREEARR_OFF ->
  (c1 <> c2 \/ k1 <> k2) ->
  aslot_addr L c1 k1 + size_of_class c1 <= aslot_addr L c2 k2 \/ aslot_addr L c2 k2 + size_of_class c2 <= aslot_addr L c1 k1.
Proof.
  intros L c1 k1 c2 k2 ALO C1 K1 M1 C2 K2 M2 NE.
  pose proof (size_of_class_facts _ C1) as (Z1 & _). pose proof (size_of_class_facts _ C2) as (Z2 & _).
  destruct (Z.eq_dec c1 c2) as [<-|NC].
  - apply slots_disjoint; [lia| lia| destruct NE; [congruence| exact H]| lia].
  - assert (P1 : 0 <= k1 * size_of_class c1) by (apply Z.mul_nonneg_nonneg; lia).
    assert (P2 : 0 <= k2 * size_of_class c2) by (apply Z.mul_nonneg_nonneg; lia).
    unfold aslot_addr, aregion, K_REGION, K_FREEARR_OFF, K_NUM_CLASSES in *. change (2^32) with 4294967296 in *.
    rewrite Z.mul_add_distr_r, Z.mul_1_l in M1, M2. nia.
Qed.

(** a busy entry's slot: inside its class's region below the free array, in the reservation *)
Lemma busy_slot_geo : forall L st X b, alayout_ok L -> awf L st X -> In b (x_busy X) ->
  let A := aslot_addr L (xb_class b) (xb_slot b) in let S := size_of_class (xb_class b) in
     1 <= xb_class b < K_NUM_CLASSES /\ 0 <= xb_slot b /\ (xb_slot b + 1) * S <= K_FREEARR_OFF
  /\ aregion L (xb_class b) <= A /\ A + S <= aregion L (xb_class b) + K_FREEARR_OFF
  /\ al_res L <= A /\ A + S <= al_space_beg L + K_SPACE_SIZE /\ al_space_beg L + K_SPACE_SIZE <= al_res L + 137439023104
  /\ A + S <= ATOP /\ 17594333495296 <= A /\ A mod 8 = 0.
Proof.
  intros L st X b ALO AWF IN. cbv zeta.
  destruct (ARecW2G.busy_slot_okQ L st X b AWF IN) as (C & K & S1 & M).
  pose proof (size_of_class_facts _ C) as (Z1 & Z2). pose proof (ao_space _ ALO) as SPB.
  pose proof (ao_res_hi _ ALO) as RH. pose proof (alayout_space L ALO) as (SP1 & SP2 & SP3 & SP4).
  assert (P : 0 <= xb_slot b * size_of_class (xb_class b)) by (apply Z.mul_nonneg_nonneg; lia).
  unfold aslot_addr, aregion, K_REGION, K_FREEARR_OFF, K_NUM_CLASSES, K_SPACE_SIZE, K_SPACE_EXTRA, K_ALIGN in *.
  change (2^32) with 4294967296 in *. change (2^37) with 137438953472 in *.
  rewrite Z.mul_add_distr_r, Z.mul_1_l in S1.
  split; [lia|]. split; [lia|]. split; [nia|]. split; [lia|]. split; [nia|]. split; [lia|]. split; [nia|].
  split; [lia|]. split; [lia|]. split; [lia|].
  clear -SP3 Z2. Z.div_mod_to_equations. nia.
Qed.

(** a live primary block (inside its BLive entry's slot) is apart from every range of W2's writes *)
Lemma recy_W_prim : forall L st (qs : list qbatchc) X (sp : word) STK b p a,
  alayout_ok L -> awf L st X -> Forall (sec_wf1 L) (sec_chunks_of (qplus st (a_qglob st))) ->
  0 <= a_nres st <= 1048576 ->
  Forall (qentry_ok X) (qentries (a_qglob st) qs) -> Forall (ARecW2G.bslot_busy X) qs ->
  ATOP <= bv_unsigned sp - STK ->
  In b (x_busy X) -> xb_st b = BLive p -> aslot_addr L (xb_class b) (xb_slot b) <= a
  -> a < aslot_addr L (xb_class b) (xb_slot b) + size_of_class (xb_class b) ->
  forall iv, In iv (recy_W L st (a_qglob st) qs sp STK) -> ~ (fst iv <= a < snd iv).
Proof.
  intros L st qs X sp STK b p a ALO AWF SWF NR QOK BB SPL INB SB HA1 HA2 iv IN.
  pose proof atop_range as ATR.
  pose proof (busy_slot_geo L st X b ALO AWF INB) as G. cbv zeta in G.
  destruct G as (GC & GK & GS & GR1 & GR2 & GRS1 & GRS2 & GRS3 & GTOP & GHI & G8).
  pose proof (size_of_class_facts _ GC) as (Z1 & Z2).
  set (A := aslot_addr L (xb_class b) (xb_slot b)) in *. set (S := size_of_class (xb_class b)) in *.
  pose proof (alayout_space L ALO) as (SP1 & SP2 & SP3 & SP4).
  unfold recy_W in IN. rewrite !in_app_iff in IN.
  destruct IN as [IN|[IN|[IN|[IN|[IN|IN]]]]].
  - cbn [In] in IN. destruct IN as [<-|[<-|[<-|[<-|[<-|[]]]]]]; cbn [fst snd].
    + unfold K_SPACE_SIZE, K_SPACE_EXTRA in *. lia.
    + assert (H1 : al_space_beg L <= A) by (unfold aregion, K_REGION, K_NUM_CLASSES in *; change (2^32) with 4294967296 in *; lia). assert (H2 : A + S <= al_space_beg L + K_SPACE_SIZE) by lia.
      assert (H3 : 0 <= S) by lia. destruct (alayout_slot_disj L A S ALO H1 H2 H3) as (DT & _). lia.
    + unfold AINSTANCE. lia.
    + unfold K_SPACE_SIZE, K_SPACE_EXTRA in *. lia.
    + pose proof (ad_ptr_res _ ALO) as DP. pose proof (ao_ptr _ ALO) as (_ & _ & _ & _ & _).
      unfold adisj in DP. lia.
  - unfold farr_W in IN. apply in_flat_map in IN. destruct IN as (c & INC & IN).
    apply in_map_iff in INC. destruct INC as (i & <- & INI). apply in_seq in INI.
    unfold K_NUM_CLASSES in INI, GC. change (Z.to_nat (32 - 1)) with 31%nat in INI.
    cbn [In] in IN. destruct IN as [<-|[<-|[]]]; cbn [fst snd].
    + unfold afreearr, aregion, K_REGION, K_FREEARR_OFF, K_FREEARR_MAX in *. change (2^32) with 4294967296 in *.
      clear -GR1 GR2 GC INI HA1 HA2 Z1. lia.
    + assert (FE : 0 <= afreearr L (Z.of_nat i) /\ afreearr L (Z.of_nat i) + K_FREEARR_MAX <= ATOP)
        by (unfold afreearr, aregion, K_REGION, K_FREEARR_OFF, K_FREEARR_MAX, K_SPACE_SIZE, K_SPACE_EXTRA in *;
            change (2^32) with 4294967296; change (2^37) with 137438953472 in *; lia).
      rewrite shad_div, shlen_div. unfold ASHOFF, K_FREEARR_MAX in *. clear -GHI HA1 FE ATR. Z.div_mod_to_equations. lia.
  - unfold slots_W in IN. apply in_flat_map in IN. destruct IN as ([c k] & INK & IN).
    destruct (qkey_busy X _ c k QOK INK) as (b' & INB' & Cb' & Kb' & Sb').
    pose proof (live_key_apart L st X b p b' AWF INB SB INB' ltac:(rewrite Sb'; discriminate)) as NE.
    pose proof (busy_slot_geo L st X b' ALO AWF INB') as G'. cbv zeta in G'.
    destruct G' as (GC' & GK' & GS' & _ & _ & _ & _ & _ & GTOP' & GHI' & _). rewrite Cb', Kb' in *.
    pose proof (slots_apart L (xb_class b) (xb_slot b) c k ALO GC GK GS GC' GK' GS' NE)
      as D.
    cbn [In fst snd] in IN. destruct IN as [<-|[<-|[]]]; cbn [fst snd].
    + fold A S in D. lia.
    + rewrite shad_div, shlen_div. unfold ASHOFF. clear -GHI GHI' GTOP' HA1 ATR. Z.div_mod_to_equations. lia.
  - apply in_map_iff in IN. destruct IN as (q & <- & INQ). cbn [fst snd].
    rewrite Forall_forall in BB. destruct (BB q INQ) as (b' & INB' & Sb' & Cb' & Kb').
    pose proof (live_key_apart L st X b p b' AWF INB SB INB' ltac:(rewrite Sb'; discriminate)) as NE.
    pose proof (busy_slot_geo L st X b' ALO AWF INB') as G'. cbv zeta in G'.
    destruct G' as (GC' & GK' & GS' & _). rewrite Cb', Kb' in *.
    pose proof (slots_apart L (xb_class b) (xb_slot b) K_BATCH_CLASS (qb_slot q) ALO GC GK GS GC' GK' GS'
                  NE) as D.
    unfold abatch_addr, Q_BATCH_BYTES. assert (S24 : size_of_class K_BATCH_CLASS = 8192) by (vm_compute; reflexivity).
    rewrite S24 in D. fold A S in D. lia.
  - rewrite in_flat_map in IN. destruct IN as (ch & INC & IN). destruct ch as [c0 n0 | mb ms n0]; [contradiction|].
    rewrite Forall_forall in SWF. pose proof (SWF _ (ARecW2H.sec_in_qplus_b st (a_qglob st) mb ms n0 INC)) as WF.
    cbn [sec_wf1] in WF. destruct WF as (W1 & W2 & W3 & W4 & W5 & W6 & (_ & _ & WR & _)).
    pose proof (sec_facts n0 ltac:(unfold AREQMAX in *; lia) W6) as SF. unfold ablk, AIMG_HI, KLS in W2.
    cbn [sec_W In] in IN. destruct IN as [<-|[<-|[]]]; cbn [fst snd].
    + lia.
    + rewrite shad_div, shlen_div. unfold ASHOFF. clear -GHI W2 W3 W4 SF HA1 ATR. Z.div_mod_to_equations. lia.
  - unfold sec_hdr_W in IN. rewrite in_flat_map in IN. destruct IN as (ch & INC & IN).
    destruct ch as [c0 n0 | mb ms n0]; [contradiction|].
    rewrite Forall_forall in SWF.
    assert (WF : sec_wf1 L (CSec mb ms n0)).
    { apply SWF. apply in_app_iff in INC. destruct INC as [INC|INC];
        [apply ARecW2H.sec_in_qplus_a| apply ARecW2H.sec_in_qplus_b]; exact INC. }
    cbn [sec_wf1] in WF. destruct WF as (W1 & W2 & W3 & W4 & W5 & W6 & (_ & _ & WR & _)).
    pose proof (sec_facts n0 ltac:(unfold AREQMAX in *; lia) W6) as SF.
    cbn [In] in IN. destruct IN as [<-|[]]; cbn [fst snd]. lia.
Qed.

Lemma NoDup_app_twice : forall {T} (l1 l2 : list T) x, List.NoDup (l1 ++ l2) -> In x l1 -> In x l2 -> False.
Proof.
  intros T l1. induction l1 as [|y l1 IH]; intros l2 x ND I1 I2; [destruct I1|].
  cbn [app] in ND. inversion ND as [|y' l' NI ND' E]; subst. destruct I1 as [<-|I1].
  - apply NI. apply in_or_app. right. exact I2.
  - exact (IH l2 x ND' I1 I2).
Qed.

Lemma achunk_dec_r : forall c1 c2 : achunk, {c1 = c2} + {c1 <> c2}.
Proof. decide equality; apply Z.eq_dec. Qed.

(** two secondary chunks of the state: the same one, or disjoint mappings; a live one is in no batch *)
Lemma sec_pair : forall L st ch ch', asec_wf L st (sec_chunks_of st) -> In ch (achunks st) -> In ch' (achunks st) ->
  is_sec ch = true -> is_sec ch' = true ->
  ch = ch' \/ sec_mb ch + sec_ms ch <= sec_mb ch' \/ sec_mb ch' + sec_ms ch' <= sec_mb ch.
Proof.
  intros L st ch ch' ASW I1 I2 S1 S2. destruct ASW as (_ & _ & _ & _ & _ & _ & (_ & SD)).
  destruct (achunk_dec_r ch ch') as [E|NE]; [left; exact E| right].
  apply SD; [unfold sec_chunks_of; apply filter_In; auto| unfold sec_chunks_of; apply filter_In; auto| exact NE].
Qed.

Lemma live_not_queued : forall L st (p : aptr) ch, asec_wf L st (sec_chunks_of st) -> (a_live st) !! p = Some ch ->
  is_sec ch = true -> ~ In ch (flat_map b_chunks (a_qloc st ++ a_qglob st)).
Proof.
  intros L st p ch ASW LP S IN. destruct ASW as (_ & _ & _ & _ & _ & _ & (ND & _)).
  unfold sec_chunks_of, achunks in ND. rewrite filter_app in ND.
  eapply (NoDup_app_twice _ _ ch ND); apply filter_In; split; try exact S.
  - apply in_map_iff. exists (p, ch). split; [reflexivity|]. apply list_elem_of_In. apply elem_of_map_to_list. exact LP.
  - exact IN.
Qed.

(** a live secondary block (inside its chunk's mapping, past the header) is apart from every range of W2's writes *)
Lemma recy_W_sec : forall L st (qs : list qbatchc) X (sp : word) STK (p : aptr) mb ms n a,
  alayout_ok L -> awf L st X -> asec_wf L st (sec_chunks_of st) ->
  Forall (sec_wf1 L) (sec_chunks_of (qplus st (a_qglob st))) ->
  Forall (qentry_ok X) (qentries (a_qglob st) qs) -> Forall (ARecW2G.bslot_ok st) qs ->
  ATOP <= bv_unsigned sp - STK ->
  (a_live st) !! p = Some (CSec mb ms n) -> mb + SEC_UOFF <= a -> a < mb + SEC_UOFF + n ->
  forall iv, In iv (recy_W L st (a_qglob st) qs sp STK) -> ~ (fst iv <= a < snd iv).
Proof.
  intros L st qs X sp STK p mb ms n a ALO AWF ASW SWF QOK QB SPL LP HA1 HA2 iv IN.
  pose proof atop_range as ATR.
  assert (INA : In (CSec mb ms n) (achunks st)).
  { unfold achunks. apply in_or_app. left. apply in_map_iff. exists (p, CSec mb ms n). split; [reflexivity|].
    apply list_elem_of_In. apply elem_of_map_to_list. exact LP. }
  assert (WF : sec_wf1 L (CSec mb ms n)).
  { pose proof ASW as (_ & _ & _ & _ & _ & SW & _). rewrite Forall_forall in SW. apply SW.
    unfold sec_chunks_of. apply filter_In. split; [exact INA| reflexivity]. }
  pose proof WF as WF1. cbn [sec_wf1] in WF1.
  destruct WF1 as (W1 & W2 & W3 & W4 & W5 & W6 & (CT & CC & CR & CP & CN & CS & CF & CD)).
  pose proof (sec_facts n ltac:(unfold AREQMAX in *; lia) W6) as SF.
  pose proof (rounded_size_ge n) as RS.
  unfold SEC_UOFF in *. unfold ablk, AIMG_HI, KLS in W2.
  assert (BIN : mb + 6144 + n <= mb + ms) by (clear -W4 SF RS; lia).                                    
  pose proof (alayout_space L ALO) as (SP1 & SP2 & SP3 & SP4).
  pose proof (ao_space _ ALO) as SPB. pose proof (ao_res_hi _ ALO) as RH.
  pose proof ASW as (_ & _ & (_ & NR) & _).
  unfold recy_W in IN. rewrite !in_app_iff in IN.
  destruct IN as [IN|[IN|[IN|[IN|[IN|IN]]]]].
  - cbn [In] in IN. destruct IN as [<-|[<-|[<-|[<-|[<-|[]]]]]]; cbn [fst snd].
    + clear -W3 SPL HA1 HA2 BIN. lia.
    + clear -CT HA1 HA2 BIN. lia.
    + unfold AINSTANCE. clear -W2 HA1 HA2 BIN. lia.
    + unfold K_SPACE_SIZE, K_SPACE_EXTRA in *. change (2^37) with 137438953472 in *.
      clear -CR SPB HA1 HA2 BIN. lia.
    + clear -CP NR HA1 HA2 BIN. lia.
  - unfold farr_W in IN. apply in_flat_map in IN. destruct IN as (c & INC & IN).
    apply in_map_iff in INC. destruct INC as (i & <- & INI). apply in_seq in INI.
    unfold K_NUM_CLASSES in INI. change (Z.to_nat (32 - 1)) with 31%nat in INI.
    assert (FE : al_res L <= afreearr L (Z.of_nat i) /\ afreearr L (Z.of_nat i) + K_FREEARR_MAX <= al_res L + 137439023104
                 /\ afreearr L (Z.of_nat i) + K_FREEARR_MAX <= ATOP).
    { clear -SPB SP2 INI ATR.   (*                   as FA in recy_W_t48 (the whole context made this lia 106.6 s) *)
      unfold afreearr, aregion, K_REGION, K_FREEARR_OFF, K_FREEARR_MAX, K_SPACE_SIZE, K_SPACE_EXTRA in *.
      change (2^32) with 4294967296. change (2^37) with 137438953472 in *. lia. }
    cbn [In] in IN. destruct IN as [<-|[<-|[]]]; cbn [fst snd].
    + unfold K_FREEARR_MAX in *. clear -CR FE HA1 HA2 BIN. lia.
    + rewrite shad_div, shlen_div. unfold ASHOFF, K_FREEARR_MAX in *.
      assert (0 <= afreearr L (Z.of_nat i)) by (clear -FE RH; lia).
      clear -W2 FE ATR HA1 HA2 BIN H. Z.div_mod_to_equations. lia.
  - unfold slots_W in IN. apply in_flat_map in IN. destruct IN as ([c k] & INK & IN).
    destruct (qkey_busy X _ c k QOK INK) as (b' & INB' & Cb' & Kb' & _).
    pose proof (busy_slot_geo L st X b' ALO AWF INB') as G'. cbv zeta in G'.
    destruct G' as (GC' & _ & _ & _ & _ & GR1 & GR2 & GR3 & GTOP & GHI & _). rewrite Cb', Kb' in *.
    pose proof (size_of_class_facts _ GC') as (Z1 & _).
    cbn [In fst snd] in IN. destruct IN as [<-|[<-|[]]]; cbn [fst snd].
    + unfold K_SPACE_SIZE in *. change (2^37) with 137438953472 in *. clear -CR GR1 GR2 GR3 HA1 HA2 BIN. lia.
    + rewrite shad_div, shlen_div. unfold ASHOFF. clear -W2 GTOP GHI ATR HA1 HA2 BIN Z1. Z.div_mod_to_equations. lia.
  - apply in_map_iff in IN. destruct IN as (q & <- & INQ). cbn [fst snd].
    rewrite Forall_forall in QB. pose proof (ARecW2G.batch_bounds L st q ALO (QB q INQ)) as (B1 & B2 & _).
    unfold Q_BATCH_BYTES. clear -CR B1 B2 HA1 HA2 BIN. lia.
  - rewrite in_flat_map in IN. destruct IN as (ch & INC & IN). destruct ch as [c0 n0 | mb' ms' n0]; [contradiction|].
    assert (NQ : CSec mb' ms' n0 <> CSec mb ms n).
    { intros E. rewrite E in INC. apply (live_not_queued L st p (CSec mb ms n) ASW LP eq_refl).
      rewrite flat_map_app. apply in_or_app. right. exact INC. }
    assert (INQ : In (CSec mb' ms' n0) (achunks st)).
    { unfold achunks. apply in_or_app. right. rewrite flat_map_app. apply in_or_app. right. exact INC. }
    destruct (sec_pair L st (CSec mb ms n) (CSec mb' ms' n0) ASW INA INQ eq_refl eq_refl) as [E|D];
      [symmetry in E; contradiction|]. cbn [sec_mb sec_ms] in D.
    rewrite Forall_forall in SWF. pose proof (SWF _ (ARecW2H.sec_in_qplus_b st (a_qglob st) mb' ms' n0 INC)) as WF'.
    cbn [sec_wf1] in WF'. destruct WF' as (V1 & V2 & V3 & V4 & V5 & V6 & _).
    pose proof (sec_facts n0 ltac:(unfold AREQMAX in *; lia) V6) as SF'. unfold ablk, AIMG_HI, KLS in V2.
    cbn [sec_W In] in IN. destruct IN as [<-|[<-|[]]]; cbn [fst snd].
    + clear -D HA1 HA2 BIN. lia.
    + rewrite shad_div, shlen_div. unfold ASHOFF. clear -W2 V2 V3 V4 SF' ATR HA1 HA2 BIN. Z.div_mod_to_equations. lia.
  - unfold sec_hdr_W in IN. rewrite in_flat_map in IN. destruct IN as (ch & INC & IN).
    destruct ch as [c0 n0 | mb' ms' n0]; [contradiction|].
    assert (INQ : In (CSec mb' ms' n0) (achunks st)).
    { apply in_app_iff in INC. destruct INC as [INC|INC]; [exact INC|].
      unfold achunks. apply in_or_app. right. rewrite flat_map_app. apply in_or_app. right. exact INC. }
    rewrite Forall_forall in SWF.
    assert (WF' : sec_wf1 L (CSec mb' ms' n0)).
    { apply SWF. apply in_app_iff in INC. destruct INC as [INC|INC];
        [apply ARecW2H.sec_in_qplus_a| apply ARecW2H.sec_in_qplus_b]; exact INC. }
    cbn [sec_wf1] in WF'. destruct WF' as (V1 & V2 & V3 & V4 & V5 & V6 & _).
    pose proof (sec_facts n0 ltac:(unfold AREQMAX in *; lia) V6) as SF'.
    cbn [In] in IN. destruct IN as [<-|[]]; cbn [fst snd].
    destruct (sec_pair L st (CSec mb ms n) (CSec mb' ms' n0) ASW INA INQ eq_refl eq_refl) as [E|D].
    + injection E as <- <- <-. clear -HA1. lia.
    + cbn [sec_mb sec_ms] in D. clear -D HA1 HA2 BIN V4 SF'. lia.
Qed.

(** where W2's ranges sit against the shadow region: a plain range is below it or above it; a shadow range is the
    shadow of an object between the image and ATOP *)
Definition shz_iv {rc : runConstT} (iv : Z * Z) : Prop :=
  (snd iv <= ASHOFF \/ 17594333495296 <= fst iv) \/ (ASHOFF + AIMG_HI / 8 <= fst iv /\ snd iv <= ASHOFF + ATOP / 8).

Lemma shz_shad : forall lo n, AIMG_HI <= lo -> 0 <= n -> lo + n <= ATOP -> shz_iv (shad lo, shad lo + shlen n).
Proof.
  intros lo n H1 H2 H3. right. cbn [fst snd]. rewrite shad_div, shlen_div. unfold AIMG_HI in *.
  clear -H1 H2 H3. Z.div_mod_to_equations. lia.
Qed.

Lemma recy_W_shz : forall L st (bs : list abatch) (qs : list qbatchc) X (sp : word) STK,
  alayout_ok L -> awf L st X ->
  Forall (sec_wf1 L) (sec_chunks_of (qplus st bs)) -> 0 <= a_nres st <= 1048576 ->
  Forall (qentry_ok X) (qentries bs qs) -> Forall (ARecW2G.bslot_ok st) qs ->
  ATOP <= bv_unsigned sp - STK ->
  Forall shz_iv (recy_W L st bs qs sp STK).
Proof.
  intros L st bs qs X sp STK ALO AWF SWF NR QOK QB SPL.
  apply Forall_forall. intros iv IN.
  pose proof atop_range as ATR. pose proof (alayout_space L ALO) as (SP1 & SP2 & SP3 & SP4).
  pose proof (ao_space _ ALO) as SPB. pose proof (ao_res_hi _ ALO) as RH.
  unfold recy_W in IN. rewrite !in_app_iff in IN.
  destruct IN as [IN|[IN|[IN|[IN|[IN|IN]]]]].
  - cbn [In] in IN. destruct IN as [<-|[<-|[<-|[<-|[<-|[]]]]]]; unfold shz_iv; cbn [fst snd]; left.
    + right. clear -SPL ATR. lia.
    + pose proof (ao_t _ ALO) as (_ & _ & _ & Ts & _). unfold sclr, KLS, ASHOFF in *. clear -Ts. lia.
    + unfold AINSTANCE, ASHOFF. lia.
    + right. unfold K_SPACE_SIZE in *. change (2^37) with 137438953472 in *. clear -SP1. lia.
    + pose proof (ao_ptr _ ALO) as (_ & _ & _ & Ps & _). unfold sclr, KLS, ASHOFF in *. clear -Ps NR. lia.
  - unfold farr_W in IN. apply in_flat_map in IN. destruct IN as (c & INC & IN).
    apply in_map_iff in INC. destruct INC as (i & <- & INI). apply in_seq in INI.
    unfold K_NUM_CLASSES in INI. change (Z.to_nat (32 - 1)) with 31%nat in INI.
    assert (FE : 17594333495296 <= afreearr L (Z.of_nat i) /\ afreearr L (Z.of_nat i) + K_FREEARR_MAX <= ATOP).
    { unfold afreearr, aregion, K_REGION, K_FREEARR_OFF, K_FREEARR_MAX, K_SPACE_SIZE, K_SPACE_EXTRA in *.
      change (2^32) with 4294967296. change (2^37) with 137438953472 in *. clear -SP1 SP2 INI. lia. }
    cbn [In] in IN. destruct IN as [<-|[<-|[]]].
    + left. right. cbn [fst]. lia.
    + apply shz_shad; unfold AIMG_HI, K_FREEARR_MAX in *; lia.
  - unfold slots_W in IN. apply in_flat_map in IN. destruct IN as ([c k] & INK & IN).
    destruct (qkey_busy X _ c k QOK INK) as (b' & INB' & Cb' & Kb' & _).
    pose proof (busy_slot_geo L st X b' ALO AWF INB') as G'. cbv zeta in G'.
    destruct G' as (GC' & _ & _ & _ & _ & _ & _ & _ & GTOP & GHI & _). rewrite Cb', Kb' in *.
    pose proof (size_of_class_facts _ GC') as (Z1 & _).
    cbn [In fst snd] in IN. destruct IN as [<-|[<-|[]]].
    + left. right. cbn [fst]. lia.
    + apply shz_shad; unfold AIMG_HI in *; lia.
  - apply in_map_iff in IN. destruct IN as (q & <- & INQ). left. right. cbn [fst].
    rewrite Forall_forall in QB. pose proof (ARecW2G.batch_bounds L st q ALO (QB q INQ)) as (B1 & _).
    clear -B1 RH. lia.
  - rewrite in_flat_map in IN. destruct IN as (ch & INC & IN). destruct ch as [c0 n0 | mb ms n0]; [contradiction|].
    rewrite Forall_forall in SWF. pose proof (SWF _ (ARecW2H.sec_in_qplus_b st bs mb ms n0 INC)) as WF.
    cbn [sec_wf1] in WF. destruct WF as (W1 & W2 & W3 & W4 & W5 & W6 & _).
    pose proof (sec_facts n0 ltac:(unfold AREQMAX in *; lia) W6) as SF. unfold ablk, AIMG_HI, KLS in W2.
    cbn [sec_W In] in IN. destruct IN as [<-|[<-|[]]].
    + left. cbn [fst snd]. unfold ASHOFF. clear -W2. lia.
    + apply shz_shad; unfold AIMG_HI; clear -W2 W3 W4 SF; lia.
  - unfold sec_hdr_W in IN. rewrite in_flat_map in IN. destruct IN as (ch & INC & IN).
    destruct ch as [c0 n0 | mb ms n0]; [contradiction|].
    rewrite Forall_forall in SWF.
    assert (WF : sec_wf1 L (CSec mb ms n0)).
    { apply SWF. apply in_app_iff in INC. destruct INC as [INC|INC];
        [apply ARecW2H.sec_in_qplus_a| apply ARecW2H.sec_in_qplus_b]; exact INC. }
    cbn [sec_wf1] in WF. destruct WF as (W1 & W2 & W3 & W4 & W5 & W6 & _).
    pose proof (sec_facts n0 ltac:(unfold AREQMAX in *; lia) W6) as SF. unfold ablk, AIMG_HI, KLS in W2.
    cbn [In] in IN. destruct IN as [<-|[]]. left. cbn [fst snd]. unfold ASHOFF. clear -W2 W4 SF. lia.
Qed.

(** the client memory of __asan_free's caller (aclient_addr: its stack, the image's client data CI, the live blocks,
    their shadows) is outside W2's writes: so aheap_pres survives Recycle *)
Lemma recy_W_client : forall (CI : list (Z * Z)) L st (qs : list qbatchc) X LB (sp : word) STK SPU a,
  Forall (fun iv => AddrAU.img_lo <= fst iv /\ (snd iv <= ADEPOT_LO \/ ADEPOT_HI <= fst iv) /\ snd iv <= AIMG_HI
                  /\ (snd iv <= AINSTANCE + 728 \/ AINSTANCE + 920 <= fst iv)
                  /\ (snd iv <= AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE \/ AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE + (AddrAU.dz__ZN11__sanitizerL26internal_alloc_placeholderE - 16) <= fst iv)
                  /\ (snd iv <= AddrAU.d__ZN11__sanitizerL30internal_allocator_initializedE \/ AddrAU.d__ZN11__sanitizerL30internal_allocator_initializedE + 4 <= fst iv)) CI ->
  Forall (fun iv => snd iv <= AINSTANCE \/ AINSTANCE + 728 <= fst iv) CI ->
  alayout_ok L -> awf L st X -> asec_wf L st (sec_chunks_of st) ->
  Forall (sec_wf1 L) (sec_chunks_of (qplus st (a_qglob st))) -> ablocks L st X LB ->
  Forall (qentry_ok X) (qentries (a_qglob st) qs) -> Forall (ARecW2G.bslot_busy X) qs ->
  Forall (ARecW2G.bslot_ok st) qs ->
  ATOP <= bv_unsigned sp - STK -> 0 <= STK -> bv_unsigned sp <= SPU ->
  0 <= a < 2^64 -> aclient_addr CI LB SPU a ->
  outside ((AQUAR_Q, AQUAR_Q + 192) :: recy_W L st (a_qglob st) qs sp STK) a.
Proof.
  intros CI L st qs X LB sp STK SPU a HCI HCI2 ALO AWF ASW SWFQ BL QOK BB QB SPL STK0 SPU' HA HC.
  pose proof atop_range as ATR. pose proof ASW as (_ & _ & (_ & NR) & _).
  pose proof (recy_W_fake L st (a_qglob st) qs X sp STK ALO AWF SWFQ NR QOK QB SPL) as FK.
  pose proof (recy_W_shz L st (a_qglob st) qs X sp STK ALO AWF SWFQ NR QOK QB SPL) as SZ.
  assert (QBA : Forall (fun q => AIMG_HI <= abatch_addr L (qb_slot q) /\ abatch_addr L (qb_slot q) + Q_BATCH_BYTES <= ATOP)
                  qs).
  { eapply Forall_impl; [| exact QB]. intros q QK.
    destruct (ARecW2G.batch_bounds L st q ALO QK) as (_ & _ & B1 & B2 & _). unfold Q_BATCH_BYTES. lia. }
  pose proof (fake_bounds L ALO) as (F8 & FL & FI & F3 & S1 & S2 & _).
  unfold fake_untouched in FK. rewrite Forall_forall in FK, SZ.
  cbn [outside].
  destruct HC as [HS|[HCIa|[HB|(a' & HA' & ->)]]].
  - (* the caller's stack *)
    split; [unfold AQUAR_Q; lia|].
    apply (disjoint_outside _ a 1 a); [| lia].
    eapply ARecW2H.recy_W_apart; [exact ALO| exact AWF| exact SWFQ| exact NR| exact QOK| exact QBA| exact SPL| lia|].
    right. lia.
  - (* the image's client data *)
    destruct HCIa as (iv & INiv & B). rewrite Forall_forall in HCI, HCI2.
    pose proof (HCI iv INiv) as (C1 & _ & C3 & C4 & _). pose proof (HCI2 iv INiv) as C5.
    (*             , r2: AQUAR_Q is AddrA's instance symbol + 0x2d8 and C4 says AINSTANCE: unfold both (11-15: two numerals) *)
    split; [clear -B C4; unfold AQUAR_Q, AINSTANCE in *; lia|].
    apply (disjoint_outside _ a 1 a); [| lia].
    eapply ARecW2H.recy_W_apart; [exact ALO| exact AWF| exact SWFQ| exact NR| exact QOK| exact QBA| exact SPL| lia|].
    left. unfold AIMG_LO. lia.
  - (* a live block *)
    destruct HB as (b & INb & Ba). destruct b as [[p|cls] A n]; cbn [ab_addr ab_size] in Ba.
    + destruct BL as (B1 & _). destruct (B1 p A n INb) as [(b0 & Hb0 & Sb0 & Ub0 & Nb0)|(mb & ms & Lp & EA & G)].
      * pose proof (busy_slot_geo L st X b0 ALO AWF Hb0) as G0. cbv zeta in G0.
        destruct G0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & GHI & _).
        pose proof (awf_fits L st X b0 AWF Hb0) as FT. unfold xb_fits in FT. rewrite Sb0 in FT.
        destruct FT as (FT1 & FT2 & FT3). unfold xb_user, xb_alloc in Ub0. subst A n.
        split; [unfold AQUAR_Q; lia|].
        apply outside_of_forall. intros iv INiv.
        exact (recy_W_prim L st qs X sp STK b0 p a ALO AWF SWFQ NR QOK BB SPL Hb0 Sb0 ltac:(lia) ltac:(lia) iv INiv).
      * cbn [sec_wf1] in G. destruct G as (_ & G2 & _). unfold ablk, AIMG_HI, KLS in G2. subst A.
        split; [unfold AQUAR_Q, SEC_UOFF in *; lia|].
        apply outside_of_forall. intros iv INiv.
        exact (recy_W_sec L st qs X sp STK p mb ms n a ALO AWF ASW SWFQ QOK QB SPL Lp ltac:(lia) ltac:(lia) iv INiv).
    + destruct BL as (_ & B2 & _). destruct (B2 cls A n INb) as (D1 & D2 & D3).
      split; [unfold AQUAR_Q, AIMG_HI in *; lia|].
      apply outside_of_forall. intros iv INiv. pose proof (FK iv INiv) as (K1 & _). lia.
  - (* a shadow: of the stack, of the client data, of a fake block *)
    assert (A0 : 0 <= a').
    { destruct HA' as [HA'|[(iv & INiv & B)|(cls & A & n & INf & Bf)]]; [lia| |].
      - pose proof HCI as HCI'. rewrite Forall_forall in HCI'. destruct (HCI' iv INiv) as (C1 & _). lia.
      - pose proof BL as (_ & B2 & _). destruct (B2 cls A n INf) as (D1 & _). unfold AIMG_HI in *. lia. }
    split; [rewrite shad_div; unfold AQUAR_Q, ASHOFF; clear -A0; Z.div_mod_to_equations; lia|].
    apply outside_of_forall. intros iv INiv.
    destruct HA' as [HA'|[HCIa|HFa]].
    + pose proof (SZ iv INiv) as Z0. unfold shz_iv in Z0. rewrite shad_div. unfold ASHOFF in *.
      clear -Z0 HA' ATR. Z.div_mod_to_equations. lia.
    + destruct HCIa as (iv' & INiv' & B). rewrite Forall_forall in HCI. pose proof (HCI iv' INiv') as (C1 & _ & C3 & _).
      pose proof (SZ iv INiv) as Z0. unfold shz_iv in Z0. rewrite shad_div. unfold ASHOFF, AIMG_HI in *.
      clear -Z0 B C1 C3. Z.div_mod_to_equations. lia.
    + destruct HFa as (cls & A & n & INf & Bf). destruct BL as (_ & B2 & _). destruct (B2 cls A n INf) as (D1 & D2 & D3).
      pose proof (FK iv INiv) as (_ & K2 & _). rewrite !shad_div, !shlen_div in *. clear -K2 D1 D2 D3 Bf F8.
      Z.div_mod_to_equations. lia.
Qed.

End CANSEC1.
