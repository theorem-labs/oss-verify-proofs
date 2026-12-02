(*                      (                        , owner; split                             ;                   ; api r2
           , ASan+UBSan pin 82286177, lps         ): D17b/DUAU/Tr2/AsanW/ARecW2F.v =               r14 (                         ,
   TOOLS         ) of the placed DUA r2 text                              (md5                                 , 0 replay lines): module paths D17b.DUA -> D17b.DUAU, AddrA ->
   AddrAU, DAImg -> DAUImg; FrameShA is NOT ported to AU (                     ): its Require is re-pointed to the placed AU D17b.DUAU.Tr2.AsanW ARepFrame, AU's     home of shad_div (same statement and proof;                       ). REVIEW-HEX 0x7fff8000 / 0x10007fff8000: ASan shadow-layout constants (shadow offset 0x7fff8000, kHighMemBeg 0x10007fff8000, and the bounds derived from them; the same mapping on the AU runtime), kept with             rows as the DUA text's; REVIEW-DEC: 65536 =         (the image floor on AU as on DUA, or a size) and 1048576 = 2^20 are values, unchanged. The walks are kernel-checked against the AU image (the cold build). The ASan headers
   follow. *)
(*                           (                     , bundle W5-recw2 of                           ; api r2          ASAN,
   pin         , lps         ): D17b/DUA/Tr2/AsanW/ARecW2F.v, module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARecW2F
   = the r2 port of         D17b/AsanW/ARecW2F.v (replay 0) by           's relabel_a1 + repath_a1 (symbol plus offset; module
   moves D17b.AsanW -> D17b.DUA.Tr2.AsanW etc.); no decimal pre-pass (declines_a1: no image address in decimal; any decimal it lists is a size, kept). Names and statements are the 11-15 ones.
   r2 edits after the base: shad_div is FrameShA's in r2 (re-pointed, + Require FrameShA;                    ); r2 ARepFrame's rt_hulls names GOT_PGSZ / GOT_CFLAGS / the TLS cell ATP + 16 (unfolded for lia) and its RELRO shadow block is a closed shiftr + KLOW expression (bounds by vm_compute), both as          's ARepExt. *)
(*            (W2, Quarantine::Recycle;          ): the heap representation (both holes off) across Recycle's own
   writes (ARecW2X.rec_machine's footprint: its frame above ATOP, the quarantine's mutex word and global cache, and
   the global cache's batch slots), with wmono: what W4 takes at DoRecycle's entry. The batch slots are busy BBatch
   entries, junk to AREP (FsKit.dc_at_any2 under wmono); every other range of AREP is apart from the footprint.
   After ARepExt.AREP_frame_ext. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Cells Exec Step Frame Arr Tac ITree Nodes Decode InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AQConst. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ABytes. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AsanW Require Import AModelFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ARep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ALayout. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AHeapP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ARepKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ARepFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ARepFrame ARepExt FsKit ARepQ ARepQP ARecycleS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ARecW2L ARecW2G ARecW2A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section CANSEC1. Context {rc : runConstT}.

(** a busy entry's slot lies below its class's allocated user end *)
Lemma busy_slot_alloc : forall L st X b, awf L st X -> In b (x_busy X) ->
  (xb_slot b + 1) * size_of_class (xb_class b) <= c_allocated_user (get_cls st (xb_class b)).
Proof.
  intros L st X b AWF IN. destruct AWF as (_ & _ & _ & _ & _ & W6 & _ & W8 & _).
  destruct (W8 b IN) as (HC & _).
  destruct (W6 (xb_class b) HC) as (A1 & (A2 & _) & _ & _ & _ & _ & _ & _ & _ & _ & _ & KR).
  assert (INS : In (xb_slot b) (busy_slots X (xb_class b))).
  { unfold busy_slots. apply in_map. apply filter_In. split; [exact IN| apply Z.eqb_refl]. }
  specialize (KR (xb_slot b) ltac:(apply in_app_iff; right; apply in_app_iff; right; exact INS)).
  pose proof (size_of_class_facts _ HC) as (S1 & _). unfold ndist in KR.
  pose proof (Z.mul_div_le (c_allocated_user (get_cls st (xb_class b))) (size_of_class (xb_class b)) ltac:(lia)) as MD.
  nia.
Qed.

(** rec_machine's footprint, apart from a range *)
Lemma w1_apart : forall L (bs : list abatch) (qs : list qbatchc) (sp : word) A n,
  (forall q, In q qs -> A + n <= abatch_addr L (qb_slot q) \/ abatch_addr L (qb_slot q) + Q_BATCH_BYTES <= A) ->
  A + n <= bv_unsigned sp - REC_STK -> (A + n <= AQ_MUTEX \/ AQ_MUTEX + 4 <= A) ->
  (A + n <= AQ_GCACHE \/ AQ_GCACHE + 32 <= A) ->
  disjoint_from ((bv_unsigned sp - REC_STK, bv_unsigned sp) :: (AQ_MUTEX, AQ_MUTEX + 4) :: (AQ_GCACHE, AQ_GCACHE + 32)
                 :: qrange L (combine bs qs)) A n.
Proof.
  intros L bs qs sp A n HQ H1 H2 H3. cbn [disjoint_from]. split; [lia|]. split; [exact H2|]. split; [exact H3|].
  apply ARepQP.disjoint_from_Forall. apply Forall_forall. intros iv IN. unfold qrange in IN. apply in_map_iff in IN.
  destruct IN as ([b q] & <- & INp). pose proof (in_combine_r _ _ _ _ INp) as INq. unfold qa. cbn [fst snd].
  destruct (HQ q INq) as [Hq|Hq]; lia.
Qed.

Theorem arep_frame_rec : forall H L st X m m' (bs : list abatch) (qs : list qbatchc) (sp : word),
  ahole_laws H -> alayout_ok L -> AREP (hq_off H) L st X m -> Forall (bslot_busy X) qs ->
  ATOP <= bv_unsigned sp - REC_STK ->
  munch ((bv_unsigned sp - REC_STK, bv_unsigned sp) :: (AQ_MUTEX, AQ_MUTEX + 4) :: (AQ_GCACHE, AQ_GCACHE + 32)
         :: qrange L (combine bs qs)) m m' -> wmono asegs m m' ->
  AREP (hqs_off H) L st X m'.
Proof.
  intros H L st X m m' bs qs sp HL ALO AR QBUSY SPA MU WM.
  set (W := (bv_unsigned sp - REC_STK, bv_unsigned sp) :: (AQ_MUTEX, AQ_MUTEX + 4) :: (AQ_GCACHE, AQ_GCACHE + 32)
            :: qrange L (combine bs qs)) in *.
  pose proof atop_range as ATR. pose proof (alayout_space L ALO) as (SP1 & SP2 & SP3 & SP4).
  pose proof (ao_t L ALO) as (OT0 & OT1 & OT2 & OTs & OTi). pose proof (ao_ctx L ALO) as (OC0 & OC1 & OC2 & OCs & OCi).
  pose proof (ao_res L ALO) as (OR0 & OR1 & OR2 & ORs & ORi). pose proof (ao_res_hi L ALO) as ORH.
  unfold iclr, AIMG_LO, AIMG_HI in OTi, OCi. clear OTs OCs ORs ORi. pose proof (ao_space L ALO) as RSP.
  pose proof (ad_t_res L ALO) as D_t_res. pose proof (ad_ctx_res L ALO) as D_c_res.
  unfold adisj in D_t_res, D_c_res.
  assert (S24 : size_of_class K_BATCH_CLASS = 8192) by (vm_compute; reflexivity).
  destruct AR as (WF & RT & INST & THR & CLS & HQ & HS & HD & HRO & RT2 & AVL & RT3).
  pose proof WF as WF0. destruct WF0 as (SBE & PAE & SAL & SLO & SHI & PERC & OUTC & BUSY & LIVE & FRESH & UNIQ).
  destruct (PERC K_BATCH_CLASS ltac:(unfold K_BATCH_CLASS, K_NUM_CLASSES; lia)) as (R24a & R24b & _).
  (* the global cache's batch slots *)
  assert (BQ : forall q, In q qs ->
             abatch_addr L (qb_slot q) = al_space_beg L + 24 * 4294967296 + qb_slot q * 8192
          /\ 0 <= qb_slot q /\ (qb_slot q + 1) * 8192 <= c_allocated_user (get_cls st K_BATCH_CLASS)
          /\ (exists b, In b (x_busy X) /\ xb_st b = BBatch /\ xb_class b = K_BATCH_CLASS /\ xb_slot b = qb_slot q)).
  { intros q IN. rewrite Forall_forall in QBUSY. destruct (QBUSY q IN) as (b & B1 & B2 & B3 & B4).
    pose proof (busy_slot_alloc L st X b WF B1) as BA. pose proof (busy_slot_okQ L st X b WF B1) as (_ & B0 & _).
    rewrite B3, B4, S24 in BA. rewrite B4 in B0.
    split; [unfold abatch_addr, aslot_addr, aregion, K_REGION; rewrite S24; unfold K_BATCH_CLASS; ring|].
    split; [exact B0|]. split; [exact BA|]. exists b. split; [exact B1| split; [exact B2| split; assumption]]. }
  (* the regions AREP lives in, apart from the footprint *)
  assert (Kimg : forall A k, 0 <= k -> A + k <= AIMG_HI -> (A + k <= AQ_MUTEX \/ AQ_GCACHE + 32 <= A) -> disjoint_from W A k).
  { intros A k H0 H1 H2. apply w1_apart; [| clear -H1 ATR SPA; unfold AIMG_HI in *; lia
                                         | clear -H2; unfold AQ_MUTEX, AQ_GCACHE in *; lia
                                         | clear -H2; unfold AQ_MUTEX, AQ_GCACHE in *; lia].
    intros q IN. destruct (BQ q IN) as (BE & B0 & _). left. rewrite BE. clear -H1 B0 SP1. unfold AIMG_HI in *. lia. }
  assert (Klow : forall A k, 0 <= k -> 0x7fff8000 <= A -> A + k <= 0x10007fff8000 -> disjoint_from W A k).
  { intros A k H0 H1 H2. apply w1_apart; [| clear -H2 ATR SPA; lia| clear -H1; unfold AQ_MUTEX; lia
                                         | clear -H1; unfold AQ_GCACHE; lia].
    intros q IN. destruct (BQ q IN) as (BE & B0 & _). left. rewrite BE. clear -H2 B0 SP1. lia. }
  assert (Kobj : forall A k, 0 <= k -> A + k <= ATOP -> (A + k <= AIMG_LO \/ AIMG_HI <= A) ->
                   (A + k <= al_res L \/ al_res L + 137439023104 <= A) -> disjoint_from W A k).
  { intros A k H0 H1 H2 H3. apply w1_apart; [| clear -H1 SPA; lia| clear -H2; unfold AQ_MUTEX, AIMG_LO, AIMG_HI in *; lia
                                         | clear -H2; unfold AQ_GCACHE, AIMG_LO, AIMG_HI in *; lia].
    intros q IN. destruct (BQ q IN) as (BE & B0 & B1 & _). rewrite BE.
    unfold K_FREEARR_OFF in R24b. unfold Q_BATCH_BYTES. clear -H3 RSP B0 B1 R24a R24b. lia. }
  assert (Kres : forall A k, 0 <= k -> al_res L <= A -> A + k <= al_res L + 137439023104 ->
                   (forall q, In q qs -> A + k <= abatch_addr L (qb_slot q) \/ abatch_addr L (qb_slot q) + 8192 <= A) ->
                   disjoint_from W A k).
  { intros A k H0 H1 H2 H3. apply w1_apart; [unfold Q_BATCH_BYTES; exact H3| clear -H2 OR2 SPA; lia
                                            | clear -H1 ORH; unfold AQ_MUTEX; lia| clear -H1 ORH; unfold AQ_GCACHE; lia]. }
  assert (Kt : forall A k, al_t L <= A -> 0 <= k -> A + k <= al_t L + 4096 -> disjoint_from W A k).
  { intros A k H1 H2 H3. apply Kobj; [exact H2| clear -H3 OT2; lia| unfold AIMG_LO, AIMG_HI; clear -H1 H3 OTi; lia
                                     | clear -H1 H3 D_t_res; lia]. }
  assert (Kctx : forall A k, al_ctx L <= A -> 0 <= k -> A + k <= al_ctx L + 65536 -> disjoint_from W A k).
  { intros A k H1 H2 H3. apply Kobj; [exact H2| clear -H3 OC2; lia| unfold AIMG_LO, AIMG_HI; clear -H1 H3 OCi; lia
                                     | clear -H1 H3 D_c_res; lia]. }
  (* a slot that is not a global batch slot *)
  assert (KSLOT : forall c k, 1 <= c < K_NUM_CLASSES -> 0 <= k < ndist st c ->
            (forall q, In q qs -> c = K_BATCH_CLASS -> qb_slot q <> k) ->
            disjoint_from W (aslot_addr L c k) (size_of_class c)).
  { intros c k Hc Hk NB. destruct (PERC c Hc) as (Q1 & Q2 & _).
    pose proof (size_of_class_facts c Hc) as [QS QS16].
    pose proof (slot_in_region L st c k ltac:(clear -QS; lia) (proj1 Q1) Hk) as (P5 & P4 & P0).
    apply Kres; [clear -QS; lia| | |].
    - unfold aregion, K_REGION in P5. change (2^32) with 4294967296 in P5. clear -P5 RSP Hc. lia.
    - unfold aregion, K_REGION, K_FREEARR_OFF, K_NUM_CLASSES in *. change (2^32) with 4294967296 in *.
      clear -P4 Q1 Q2 RSP Hc. lia.
    - intros q IN. destruct (BQ q IN) as (BE & B0 & B1 & _). rewrite BE.
      unfold aslot_addr, aregion, K_REGION, K_FREEARR_OFF, K_NUM_CLASSES, K_BATCH_CLASS in *.
      change (2^32) with 4294967296 in *.
      destruct (Z.eq_dec c 24) as [EC|NEC].
      + subst c. rewrite S24 in *. specialize (NB q IN eq_refl). clear -NB B0 P0. nia.
      + clear -NEC Hc P5 P4 Q1 Q2 B0 B1 R24a R24b. lia. }
  split; [exact WF|].
  split. { eapply arep_rt_frame; [exact MU | exact WM | exact RT |]. unfold rt_hulls, ATP88, ATSD.
           (* r2: ARep's cells are named (GOT_PGSZ / GOT_CFLAGS, the TLS cell ATP + 16; 11-15: literals), so they are
              unfolded for lia too (as          's ARepExt) *)
           repeat (apply Forall_cons; [cbn [fst snd]; first [apply Kimg; clear; unfold AIMG_HI, AQ_MUTEX, AQ_GCACHE, ATP, GOT_PGSZ, GOT_CFLAGS; lia
                                                            | apply Kctx; clear; lia] |]). apply Forall_nil. }
  split. { eapply ainstance_frame; [exact MU | exact WM | exact INST | reflexivity | reflexivity | | |];
           apply Kimg; clear; unfold AINSTANCE, AIMG_HI, AQ_MUTEX, AQ_GCACHE; lia. }
  split.
  { destruct THR as (T0 & T40 & CACHES & CSTATS & [sj [STATS LSJ]] & UNW & TFS & TSH). unfold athread.
    split; [eapply cells_frame; [exact T0 | exact MU | exact WM | cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; apply Kt; clear; lia]|].
    split; [eapply cells_frame; [exact T40 | exact MU | exact WM | cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; apply Kt; clear; lia]|].
    split. { intros c Hc. eapply acache_cells_frame; [exact MU | exact WM | exact (CACHES c Hc) | reflexivity | reflexivity | reflexivity |].
             unfold acache_addr. unfold K_NUM_CLASSES in Hc. apply Kt; clear -Hc; lia. }
    split; [eapply junk_frame; [exact CSTATS | exact MU | exact WM | intros _; apply Kt; clear; lia]|].
    split; [exists sj; split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.u64arr_frame; [exact STATS | exact MU | exact WM | replace (8 * Z.of_nat (length sj)) with 368 by (rewrite LSJ; reflexivity); apply Kt; clear; lia] | exact LSJ]|].
    split; [eapply cells_frame; [exact UNW | exact MU | exact WM | cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; apply Kt; clear; lia]|].
    split; [destruct TFS as (fs & TF1 & TF2); exists fs; split; [eapply cells_frame; [exact TF1 | exact MU | exact WM | cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; apply Kt; clear; lia] | exact TF2] | eapply wr_at_transport; [exact TSH | exact WM]]. }
  split.
  { intros c Hc. destruct (CLS c Hc) as (REG & FARR & SLOTS & SHADOW).
    destruct (PERC c Hc) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & QLENF & QLENC & QCNTB & QND & QRANGE).
    pose proof (size_of_class_facts c Hc) as [QS QS16]. pose proof (aregion_mod L c SAL) as RM. unfold K_NUM_CLASSES in Hc.
    assert (RI : al_res L <= aregion L c /\ aregion L c + K_REGION <= al_space_beg L + K_SPACE_SIZE
                 /\ al_space_beg L + K_SPACE_SIZE + 4096 <= al_res L + 137439023104).
    { unfold aregion, K_REGION, K_SPACE_SIZE. change (2^37) with 137438953472. clear -Hc RSP. lia. }
    destruct RI as (RI1 & RI2 & RI3). unfold K_REGION, K_SPACE_SIZE in RI2, RI3. change (2^37) with 137438953472 in RI2, RI3.
    (* the region's own ranges past its user area, apart from the batch slots *)
    assert (KB : forall A k, 0 <= k -> aregion L c + c_allocated_user (get_cls st c) <= A -> A + k <= aregion L c + 4294967296 ->
                   forall q, In q qs -> A + k <= abatch_addr L (qb_slot q) \/ abatch_addr L (qb_slot q) + 8192 <= A).
    { intros A k H0 H1 H2 q IN. destruct (BQ q IN) as (BE & B0 & B1 & _). rewrite BE.
      unfold aregion, K_REGION, K_BATCH_CLASS, K_FREEARR_OFF in *. change (2^32) with 4294967296 in *.
      destruct (Z.eq_dec c 24) as [EC|NEC]; [subst c; right; clear -H1 B1; lia| clear -NEC Hc H0 H1 H2 B0 B1 R24a R24b Q1; lia]. }
    split; [| split; [| split]].
    - eapply aregion_cells_frame; [exact MU | exact WM | exact REG | reflexivity | reflexivity | reflexivity | reflexivity |].
      apply Kres; [clear; lia| unfold aregion_info, ARI_STRIDE, K_SPACE_SIZE; change (2^37) with 137438953472; clear -Hc RSP; lia
                  | unfold aregion_info, ARI_STRIDE, K_SPACE_SIZE; change (2^37) with 137438953472; clear -Hc RSP; lia|].
      intros q IN. destruct (BQ q IN) as (BE & B0 & B1 & _). rewrite BE. right.
      unfold aregion_info, ARI_STRIDE, K_SPACE_SIZE, K_FREEARR_OFF in *. change (2^37) with 137438953472.
      clear -Hc B0 B1 R24a R24b. lia.
    - eapply afreearray_frame; [exact MU | exact WM | exact FARR | reflexivity | reflexivity | reflexivity | exact QLENF | exact Q5 | | clear -Q6; lia |].
      + apply Kres; [clear -Q5 Q6; lia| unfold afreearr, K_FREEARR_OFF in *; clear -RI1; lia
                    | unfold afreearr, K_FREEARR_OFF, K_FREEARR_MAX in *; clear -RI2 RI3 Q6; lia|].
        apply KB; [clear -Q5 Q6; lia| unfold afreearr, K_FREEARR_OFF in *; clear -Q1 Q2; lia
                  | unfold afreearr, K_FREEARR_OFF, K_FREEARR_MAX in *; clear -Q6; lia].
      + apply Klow; [apply shlen_nonneg; clear -Q5 Q6; lia| |].
        * rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.shad_div. unfold ASHOFF. pose proof (Z.div_pos (afreearr L c) 8 ltac:(unfold afreearr, K_FREEARR_OFF; lia) ltac:(lia)). lia.
        * rewrite <- shad_add_shlen by (unfold afreearr, K_FREEARR_OFF; clear -RM; Z.div_mod_to_equations; lia).
          rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.shad_div. unfold ASHOFF, afreearr, K_FREEARR_OFF, K_FREEARR_MAX in *. clear -RI2 RI3 Q6 SP2 ATR.
          unfold K_SPACE_SIZE, K_SPACE_EXTRA in SP2. change (2^37) with 137438953472 in SP2. Z.div_mod_to_equations. lia.
    - unfold aslots in SLOTS |- *. cbv zeta in SLOTS |- *. destruct SLOTS as (SL & UND). split.
      + intros k Hk. specialize (SL k Hk).
        assert (NB : busy_of X c k = None \/ (exists b, busy_of X c k = Some b /\ xb_st b <> BBatch) ->
                     forall q, In q qs -> c = K_BATCH_CLASS -> qb_slot q <> k).
        { intros CB q IN EC EK. destruct (BQ q IN) as (_ & _ & _ & (b' & B1 & B2 & B3 & B4)).
          destruct CB as [CB|(b & CB & NBB)].
          - unfold busy_of in CB. pose proof (find_none _ _ CB b' B1) as FN. cbn beta in FN.
            rewrite B3, B4, <- EC, EK, !Z.eqb_refl in FN. discriminate.
          - pose proof (busy_of_Some_facts X c k b CB) as (I1 & C1 & K1).
            assert (EB : b = b') by (eapply busy_unique; [exact WF| exact I1| exact B1| congruence| congruence]).
            subst b'. congruence. }
        destruct (busy_of X c k) as [b|] eqn:EB.
        * pose proof (busy_of_Some_facts X c k b EB) as (INB & BC & BK).
          destruct (xb_st b) eqn:ES.
          -- eapply aslot_busy_frame; [exact MU | exact WM | exact SL | exact (awf_fits L st X b WF INB) |].
             unfold xb_alloc. rewrite BC, BK. apply KSLOT; [unfold K_NUM_CLASSES; clear -Hc; lia| exact Hk|].
             apply NB. right. exists b. rewrite ES. split; [reflexivity| discriminate].
          -- eapply aslot_busy_frame; [exact MU | exact WM | exact SL | exact (awf_fits L st X b WF INB) |].
             unfold xb_alloc. rewrite BC, BK. apply KSLOT; [unfold K_NUM_CLASSES; clear -Hc; lia| exact Hk|].
             apply NB. right. exists b. rewrite ES. split; [reflexivity| discriminate].
          -- unfold aslot_busy in SL |- *. cbv zeta in SL |- *. rewrite ES in SL |- *.
             eapply dc_at_any2; [exact SL| exact WM| right].
             pose proof (slot_in_region L st c k ltac:(clear -QS; lia) (proj1 Q1) Hk) as (P5 & _ & _).
             unfold xb_alloc. rewrite BC, BK. clear -P5 RI1 ORH. lia.
        * eapply junk_frame; [exact SL | exact MU | exact WM |]. intros _.
          apply KSLOT; [unfold K_NUM_CLASSES; clear -Hc; lia| exact Hk|]. apply NB. left. reflexivity.
      + eapply junk_frame; [exact UND | exact MU | exact WM |]. intros POS.
        apply Kres; [clear -POS; lia| clear -Q1 RI1; lia| clear -Q1 Q2 RI2 RI3; unfold K_FREEARR_OFF in *; lia|].
        apply KB; [clear -POS; lia| clear; lia| unfold K_FREEARR_OFF in *; clear -Q1 Q2; lia].
    - eapply (aslot_shadow_update L W m m' MU WM st st X X c (-1)); [exact SHADOW | reflexivity | reflexivity | reflexivity | | | intros Hk; exfalso; clear -Hk; lia | apply shlen_nonneg; clear -QS; lia].
      + intros k Hk _. pose proof (slot_in_region L st c k ltac:(clear -QS; lia) (proj1 Q1) Hk) as (P5 & P4 & P0).
        pose proof (slot_aligned L c k SAL ltac:(unfold K_NUM_CLASSES; clear -Hc; lia)) as AL.
        split; [reflexivity|]. apply Klow; [apply shlen_nonneg; clear -QS; lia| |].
        * rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.shad_div. unfold ASHOFF. pose proof (Z.div_pos (aslot_addr L c k) 8 ltac:(lia) ltac:(lia)). lia.
        * rewrite <- shad_add_shlen by (clear -AL; Z.div_mod_to_equations; lia). rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.shad_div. unfold ASHOFF.
          unfold K_SPACE_SIZE, K_SPACE_EXTRA, K_FREEARR_OFF in *. change (2^37) with 137438953472 in SP2.
          clear -P4 Q1 Q2 RI2 SP2 ATR. Z.div_mod_to_equations. lia.
      + intros POS. apply Klow; [clear -POS; lia| |].
        * rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.shad_div. unfold ASHOFF. pose proof (Z.div_pos (aregion L c + c_allocated_user (get_cls st c)) 8 ltac:(lia) ltac:(lia)). lia.
        * rewrite <- shad_add_shlen by (pose proof (mod16_of_class _ _ Q3 QS16 ltac:(clear -QS; lia)) as AM; clear -AM RM; Z.div_mod_to_equations; lia).
          rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.shad_div. unfold ASHOFF. unfold K_SPACE_SIZE, K_SPACE_EXTRA, K_FREEARR_OFF in *.
          change (2^37) with 137438953472 in SP2. clear -Q1 Q2 RI2 SP2 ATR. Z.div_mod_to_equations. lia. }
  split; [exact I|].
  split; [exact I|].
  split.
  { pose proof (ao_nodes L ALO) as (ON0 & ON1 & ON2 & ONs & ONi). pose proof (ao_store L ALO) as (OS0 & OS1 & OS2 & OSs & OSi).
    pose proof (ad_nodes_res L ALO) as D_n_res. pose proof (ad_store_res L ALO) as D_s_res. unfold adisj in D_n_res, D_s_res.
    unfold iclr, AIMG_LO, AIMG_HI in ONi, OSi. clear ONs OSs.
    eapply (hd_frame _ HL L m m' W); [exact HD | exact MU | exact WM |].
    unfold W. apply Forall_cons; [cbn [fst snd]; intros a Ha; unfold REC_STK, DORC_STK in Ha, SPA; clear -Ha SPA ON2 OS2 ATR; lia|].
    apply Forall_cons; [cbn [fst snd]; intros a Ha; unfold AQ_MUTEX in Ha; clear -Ha ONi OSi; lia|].
    apply Forall_cons; [cbn [fst snd]; intros a Ha; unfold AQ_GCACHE in Ha; clear -Ha ONi OSi; lia|].
    apply Forall_forall. intros iv IN. unfold qrange in IN. apply in_map_iff in IN. destruct IN as ([b q] & <- & INp).
    pose proof (in_combine_r _ _ _ _ INp) as INq. destruct (BQ q INq) as (BE & B0 & B1 & _).
    unfold qa. cbn [fst snd]. rewrite BE. unfold Q_BATCH_BYTES, K_FREEARR_OFF in *. intros a Ha.
    clear -Ha B0 B1 R24a R24b RSP SP1 D_n_res D_s_res OR2. lia. }
  split; [eapply arelro_frame; [exact MU | exact HRO | apply Kimg; clear; unfold ARELRO_LO, ARELRO_HI, AIMG_HI, AQ_MUTEX, AQ_GCACHE; lia]|].
  split; [eapply arep_rt2_frame; [exact MU | exact WM | exact RT2 | | |]; apply Kimg; clear; unfold AIMG_HI, AQ_MUTEX, AQ_GCACHE; lia|].
  split; [| eapply arep_rt3_frame; [exact MU | exact WM | exact RT3 |]; unfold rt3_hulls;
            repeat (apply Forall_cons; [cbn [fst snd]; first [apply Kimg; clear; unfold AIMG_HI, AQ_MUTEX, AQ_GCACHE, ATP, GOT_PGSZ, GOT_CFLAGS; lia
                                                            | apply Klow; clear; lia
                                                            (* r2: the RELRO shadow block is ARep's closed expression
                                                               (shiftr + KLOW): its bounds by computation (as ARepExt) *)
                                                            | apply Klow; [clear; lia| apply Z.leb_le; vm_compute; reflexivity
                                                                          | apply Z.leb_le; vm_compute; reflexivity]] |]); apply Forall_nil].
  intros c Hc. destruct (PERC c Hc) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & _). unfold K_NUM_CLASSES in Hc.
  assert (RI : al_res L <= aregion L c /\ aregion L c + K_REGION <= al_space_beg L + K_SPACE_SIZE
               /\ al_space_beg L + K_SPACE_SIZE + 4096 <= al_res L + 137439023104).
  { unfold aregion, K_REGION, K_SPACE_SIZE. change (2^37) with 137438953472. clear -Hc RSP. lia. }
  destruct RI as (RI1 & RI2 & RI3). unfold K_REGION, K_SPACE_SIZE in RI2, RI3. change (2^37) with 137438953472 in RI2, RI3.
  eapply (ashadow_avail_frame L W m m' MU WM st); [exact (AVL c ltac:(unfold K_NUM_CLASSES; clear -Hc; lia)) | reflexivity | reflexivity | |].
  - intros POS. apply Klow; [clear -POS; lia| |].
    + rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.shad_div. unfold ASHOFF. pose proof (Z.div_pos (aregion L c + c_mapped_user (get_cls st c)) 8 ltac:(lia) ltac:(lia)). lia.
    + rewrite <- shad_add_shlen by (pose proof (aregion_mod L c SAL) as RM; clear -RM Q4; unfold K_USER_MAP in *; Z.div_mod_to_equations; lia).
      rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.shad_div. unfold ASHOFF, K_FREEARR_OFF, K_SPACE_SIZE, K_SPACE_EXTRA in *. change (2^37) with 137438953472 in SP2.
      clear -Q1 Q2 RI2 SP2 ATR. Z.div_mod_to_equations. lia.
  - intros POS. apply Klow; [clear -POS; lia| |].
    + rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.shad_div. unfold ASHOFF. pose proof (Z.div_pos (afreearr L c + c_mapped_free_array (get_cls st c)) 8 ltac:(unfold afreearr, K_FREEARR_OFF; lia) ltac:(lia)). lia.
    + rewrite <- shad_add_shlen by (pose proof (aregion_mod L c SAL) as RM; unfold afreearr, K_FREEARR_OFF; clear -RM Q7; unfold K_FREEARR_MAP in *; Z.div_mod_to_equations; lia).
      rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.shad_div. unfold ASHOFF, afreearr, K_FREEARR_OFF, K_FREEARR_MAX, K_SPACE_SIZE, K_SPACE_EXTRA in *.
      change (2^37) with 137438953472 in SP2. clear -Q5 Q6 RI2 RI3 SP2 ATR. Z.div_mod_to_equations. lia.
Qed.

End CANSEC1.
