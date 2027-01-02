(*                      (                        , owner; split                                ;                   ; api r2
           , ASan+UBSan pin 82286177, lps         ): D17b/DUAU/Tr2/AsanW/AFreeRec.v =               r14 (                         ,
   TOOLS         ) of the placed DUA r2 text                               (md5                                 , 0 replay lines): module paths D17b.DUA -> D17b.DUAU, AddrA ->
   AddrAU, DAImg -> DAUImg; REVIEW lines 0. The walks are kernel-checked against the AU image (the cold build). The ASan headers
   follow. *)
(* reloc14 0fec745b9050192df7b35c4369ceb1da *)
(* mmap-port (AFreeRec,          ): __asan_free on Drain's recycle branch, from Recycle's entry (AFreeStoreRec.rec_entry,
   which every store_rec* gives) to afree_post: W2 (ARecycleS.rec_stmtA, a Section hypothesis) runs Recycle with the
   model's continuation aret, then Put's epilogue and __asan_free's (AFreeRecE.rec_epi). The heap at the end is W2's
   AREP H at recycle_st, with the live blocks and the client memory kept (recy_W is apart from them). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Cells Exec Step Frame Arr Tac ITree Nodes Decode InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF ITreeAU2 StepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrlSt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ASecFacts AImg AProto ABase ABytes AQConst AMalloc_iface ADepot_iface ARep ARepQ ARepQP ALayout AHeapP ARepKit ARepFrame AKit ASec F_afree_arep AQDrainKit AQDrainKit2 ARecycleS AFreeStoreRec AFreeRecE ADorecD ARecW2B.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require F_afreeC_iface ARecW2H ARecW2G AInstanceM AFreeRecG.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section CANSEC1. Context {rc : runConstT}.

(** Recycle's stack need below __asan_free's sp: Put's and the walk's frames (2208 to Recycle's sp), then REC_STK *)
Definition AFREE_REC_STACK : Z := 2208 + REC_STK.

(** the fake-stack hole's frame without wmono (W2's continuation has none: W8 unmaps), like ARecycleS.adepot_mframe;
    the instance at the top supplies it (AFreeRecI). Besides fake_untouched, W also misses the thread's two words at
    al_t + 48, which AFAKE keeps writable *)
Definition afake_mframe (AFK : alayout -> list ablock -> amem -> Prop) : Prop :=
  forall L LB m m' W, AFK L LB m -> munch W m m' -> fake_untouched L W ->
    Forall (fun iv => snd iv <= al_t L + 48 \/ al_t L + 64 <= fst iv) W -> AFK L LB m'.

(** recycling changes no live chunk *)
Lemma cds_live : forall st c, a_live (AsanCtrlSt.cache_dealloc_st st c) = a_live st.
Proof.
  intros st c. unfold AsanCtrlSt.cache_dealloc_st, AsanCtrlSt.ensure_st, init_cache. cbv zeta.
  repeat match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity.
Qed.
Lemma recycle_chunks_st_live : forall l st, a_live (AsanCtrlSt.recycle_chunks_st st l) = a_live st.
Proof.
  induction l as [|ch l IH]; intros st; cbn [AsanCtrlSt.recycle_chunks_st]; [reflexivity|].
  rewrite IH. destruct ch; cbn [AsanCtrlSt.recycle_chunk_st]; [apply cds_live| reflexivity].
Qed.
Lemma do_recycle_st_live : forall bs st, a_live (AsanCtrlSt.do_recycle_st st bs) = a_live st.
Proof.
  induction bs as [|b bs IH]; intros st; cbn [AsanCtrlSt.do_recycle_st]; [reflexivity|].
  rewrite IH, cds_live, recycle_chunks_st_live. reflexivity.
Qed.
Lemma recycle_st_live : forall st ms, a_live (AsanCtrlSt.recycle_st st ms) = a_live st.
Proof.
  intros st ms. unfold AsanCtrlSt.recycle_st. destruct (AsanCtrlSt.recycle_split st ms) as [[rest b2] bs].
  rewrite do_recycle_st_live. reflexivity.
Qed.

Section S.
Variable DI : ADepotIface.
Variable AFK : alayout -> list ablock -> amem -> Prop.
Hypothesis HL : ahole_laws (AHQ DI ASEC_of AFK).
Hypothesis HDM : adepot_mframe (AHQ DI ASEC_of AFK).
Variable CI : list (Z * Z).
Hypothesis CI_OK : Forall (fun iv => AddrAU.img_lo <= fst iv /\ (snd iv <= ADEPOT_LO \/ ADEPOT_HI <= fst iv) /\ snd iv <= AIMG_HI
  /\ (snd iv <= AINSTANCE + 728 \/ AINSTANCE + 920 <= fst iv)
  /\ (snd iv <= AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE \/ AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE + (AddrAU.dz__ZN11__sanitizerL26internal_alloc_placeholderE - 16) <= fst iv)
  /\ (snd iv <= AddrAU.d__ZN11__sanitizerL30internal_allocator_initializedE \/ AddrAU.d__ZN11__sanitizerL30internal_allocator_initializedE + 4 <= fst iv)) CI.
Hypothesis CI_OK2 : Forall (fun iv => snd iv <= AINSTANCE \/ AINSTANCE + 728 <= fst iv) CI.
Hypothesis HFM : afake_mframe AFK.
Hypothesis RECY : ARecycleS.rec_stmtA.

(** from Recycle's entry to afree_post, the model piece being recycle r Q_MIN aret *)
Lemma rec_tail : forall (L : alayout) (RNG : footprint) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (F : bvmap 5 word) (fc : bv 32) (st : astate) (LB : list ablock) (p : aptr) (lo : Z) (m : amem) (r : astate) ms,
  rec_entry (AHQ DI ASEC_of AFK) CI L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (al_t L)
            (lb_remove p LB) lo m r ms ->
  tp = Z_to_bv 64 ATP -> ATOP <= lo -> lo <= bv_unsigned sp - AFREE_REC_STACK ->
  rng RNG lo (bv_unsigned sp - lo) -> a_qglob r <> [] ->
  implS asegs RNG (aembed ATOP (recycle r Q_MIN (fun st3 => aret st3)))
        (epostF (afree_post CI (AHEAP_P (AHQ DI ASEC_of AFK)) L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
                            st LB p lo m))
        ms.
Proof.
  intros until ms. intros RE TP CEIL LO RSTK QG.
  unfold AFREE_REC_STACK, REC_STK, DORC_STK in LO.
  destruct RE as (t0 & t1 & t2 & xs0 & xs1 & xs2 & xs3 & xs4 & xs5 & xs6 & ps0 & ps1 & ps2 & ps3 & ps4 & ps5 & spv & a3 & a4
                  & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & csA & csT & junk2 & RE).
  cbv zeta in RE.
  destruct RE as (-> & MI & STK & PFR & CSA & CSAs & CST & CSTs & FRS & APR & AH).
  pose proof atop_range as ATR. word_range sp SPR.
  destruct AH as (ALO & ARNG & (X & Qc & AR & AQ & BL) & HFK).
  rewrite AQUAR_mb_r in AQ.
  (* the cache is initialized: a global batch's slot is busy (qcoupled), and awf's a_cinit conjunct *)
  assert (CIN : a_cinit r = true).
  { pose proof AR as (WF & _). destruct WF as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & CIN). apply CIN.
    pose proof AQ as (_ & _ & _ & _ & QC & _). destruct QC as (_ & LG & _ & _ & _ & BS & _).
    destruct (q_glob Qc) as [|q qs] eqn:EQ.
    { exfalso. destruct (a_qglob r); [contradiction| cbn in LG; discriminate]. }
    destruct (proj1 (BS (qb_slot q))) as (b & Hb & _).
    { apply in_map. apply in_or_app. right. try rewrite EQ. left. reflexivity. }
    intros E. rewrite E in Hb. exact Hb. }
  pose proof ARNG as (RIMG & _).
  pose proof RECY as RC. unfold ARecycleS.rec_stmtA in RC.
  eapply (RC RNG astate (fun st3 => aret st3)) with (H := AHQ DI ASEC_of AFK) (L := L) (st := r) (X := X) (Qc := Qc)
           (lo := lo) (m := m').
  all: try first [ exact CEIL | exact MI | exact TP | exact AR | exact AQ | exact ARNG | exact CIN | exact HL
                 | exact HDM | reflexivity ].
  all: try (lazymatch goal with
    | |- stk _ _ _ (bv_unsigned (Z_to_bv 64 _)) => rewrite unsigned_lit by lia; exact STK
    | |- _ <= bv_unsigned (Z_to_bv 64 _) - _ => rewrite unsigned_lit by lia; unfold REC_STK, DORC_STK; lia
    | |- rng _ _ (bv_unsigned (Z_to_bv 64 _) - _) => rewrite unsigned_lit by lia; eapply rng_sub; [exact RSTK| lia| lia]
    | |- rng _ AQUAR_Q _ => eapply rng_sub; [exact RIMG| unfold AQUAR_Q; lia| unfold AQUAR_Q; lia]
    | |- forall _ _ _ _, _ <-> _ => intros; reflexivity
    | |- _ = Z_to_bv 64 (acache_addr _ _) => unfold acache_addr; f_equal; lia
    end).
  all: lazymatch goal with |- forall _, _ => idtac | |- ?g => idtac "RPREM" g end.
  intros st' X' RNG' m'' u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 FP EST XR AR' ARNG' MU MI' ST'.
  apply implS_ret.
  (* W2's writes are apart from the frames above Recycle's sp (ARecW2H.recy_W_apart, its stack case) *)
  pose proof AR as (AWF & _ & _ & _ & _ & _ & HS & _). cbn [ah_sec hq_off AHQ] in HS.
  pose proof HS as ((_ & _ & (_ & NR) & _ & _ & SWF & _) & _).
  assert (SWFQ : Forall (sec_wf1 L) (sec_chunks_of (qplus r (a_qglob r)))).
  { eapply incl_Forall; [| exact SWF]. intros ch IN. unfold sec_chunks_of, achunks, qplus in *.
    apply filter_In in IN. destruct IN as [IN SE]. apply filter_In. split; [| exact SE].
    cbn [a_live a_qloc a_qglob set_qglob] in IN. rewrite !in_app_iff in IN |- *.
    rewrite !flat_map_app, !in_app_iff in IN. rewrite !flat_map_app, !in_app_iff. tauto. }
  pose proof AQ as (_ & _ & _ & _ & QC & _). cbv zeta in QC.
  pose proof QC as (_ & _ & QOK & _ & _ & BS & _ & _).
  assert (QOKG : Forall (qentry_ok X) (qentries (a_qglob r) (q_glob Qc))) by (apply Forall_app in QOK; exact (proj2 QOK)).
  assert (BB : Forall (ARecW2G.bslot_busy X) (q_glob Qc)).
  { apply Forall_forall. intros q IN. apply (proj1 (BS (qb_slot q))). apply in_map. apply in_or_app. right. exact IN. }
  pose proof (ARecW2G.batch_slots_ok L r X (q_glob Qc) AWF BB) as BOK.
  assert (QBA : Forall (fun q => AIMG_HI <= abatch_addr L (qb_slot q) /\ abatch_addr L (qb_slot q) + Q_BATCH_BYTES <= ATOP)
                  (q_glob Qc)).
  { eapply Forall_impl; [| exact BOK]. intros q QK.
    destruct (ARecW2G.batch_bounds L r q ALO QK) as (_ & _ & B1 & B2 & _). unfold Q_BATCH_BYTES. lia. }
  assert (FRD : forall A n, ATOP <= A -> bv_unsigned sp - 2128 - 80 <= A -> 0 <= n ->
            disjoint_from ((AQUAR_Q, AQUAR_Q + 0xc0)
                           :: recy_W L r (a_qglob r) (q_glob Qc) (Z_to_bv 64 (bv_unsigned sp - 2128 - 80)) REC_STK) A n).
  { intros A n HA1 HA2 HN. cbn [disjoint_from]. split; [unfold AQUAR_Q; lia|].
    eapply ARecW2H.recy_W_apart; [exact ALO| exact AWF| exact SWFQ| exact NR| exact QOKG| exact QBA| | exact HN|].
    - rewrite unsigned_lit by lia. unfold REC_STK, DORC_STK. lia.
    - right. split; [exact HA1|]. right. rewrite unsigned_lit by lia. exact HA2. }
  rewrite unsigned_lit in ST' by lia.
  eapply rec_epi.
  all: try first [ exact ST' | exact CEIL | exact MI' | lia | exact CSAs | exact CSTs ].
  all: try (lazymatch goal with
    | |- rw_cells _ _ _ _ =>
        eapply cells_munchD; [first [exact PFR | exact CSA | exact CST | exact FRS] | exact MU |];
        apply FRD; [lia| lia| lia]
    | |- rng _ _ _ => eapply AFpZone.rng_fpk; [exact FP| first [exact RIMG | exact RSTK]| AFpZone.zap]
    end).
  all: lazymatch goal with |- forall _, _ => idtac | |- ?g => idtac "EPREM" g end.
  intros u0' u1' u2' c0 c1 c2 c3 c4 c5 c6 c7 u3' u4' u5' u6' ST2.
  unfold afree_post. split; [exact FP|].
  do 15 eexists. exists m''. split; [reflexivity|]. split; [exact MI'|]. split; [exact ST2|].
  destruct XR as (R & XRi & RF).
  split.
  - (* the client memory: outside W2's writes (AFreeRecG.recy_W_client), so kept with its writability *)
    eapply aheap_pres_trans; [exact APR|].
    pose proof HS as (ASWr & _).
    intros a Ha Hc.
    pose proof (AFreeRecG.recy_W_client CI L r (q_glob Qc) X (lb_remove p LB) (Z_to_bv 64 (bv_unsigned sp - 2128 - 80))
                  REC_STK (bv_unsigned sp) a CI_OK CI_OK2 ALO AWF ASWr SWFQ BL QOKG BB BOK
                  ltac:(rewrite unsigned_lit by lia; unfold REC_STK, DORC_STK; lia)
                  ltac:(unfold REC_STK, DORC_STK; lia) ltac:(rewrite unsigned_lit by lia; lia) Ha Hc) as OUT.
    assert (E : m'' (wa a) = m' (wa a)) by (apply MU; rewrite wa_unsigned by lia; exact OUT).
    split; [exact E|]. unfold wview. rewrite E. auto.
  - (* the heap at recycle_st: W2's AREP, (z2)'s arng, the live blocks kept (only quarantined and batch entries left
       the busy list, and no live chunk changed), the fake hole framed *)
    unfold AHEAP_P. split; [exact ALO|]. split; [exact ARNG'|]. split.
    + exists X'. split; [exact AR'|].
      eapply ablocks_mono; [exact BL| |].
      * intros b p0 Hb Sb. apply (proj2 (XRi b)). split; [exact Hb|]. intros INR.
        rewrite Forall_forall in RF. destruct (RF _ INR) as (b' & Hb' & Kb' & Sb').
        pose proof (AInstanceM.busy_of_of_In L r X b AWF Hb) as E1.
        pose proof (AInstanceM.busy_of_of_In L r X b' AWF Hb') as E2.
        injection Kb' as Ec Ek. rewrite Ec, Ek in E2. rewrite E1 in E2. injection E2 as <-. destruct Sb' as [S'|S']; congruence.
      * intros p0 mb ms n0 Hl. rewrite EST, recycle_st_live. exact Hl.
    + cbn [ah_fake AHQ] in HFK |- *. eapply HFM; [exact HFK| exact MU| |
        exact (AFreeRecG.recy_W_t48 L r (a_qglob r) (q_glob Qc) X (Z_to_bv 64 (bv_unsigned sp - 2128 - 80)) REC_STK
                 ALO AWF SWFQ NR QOKG BOK
                 ltac:(rewrite unsigned_lit by lia; unfold REC_STK, DORC_STK; lia))].
      apply Forall_cons.
      * pose proof (AFreeRecG.fake_bounds L ALO) as (_ & FL & FI & _ & S1 & _ & _ & DLx & DIx & _).
        cbn [fst snd]. unfold AQUAR_Q, AIMG_LO, AIMG_HI in *. repeat split; lia.
      * eapply AFreeRecG.recy_W_fake; [exact ALO| exact AWF| exact SWFQ| exact NR| exact QOKG| exact BOK|].
        rewrite unsigned_lit by lia. unfold REC_STK, DORC_STK. lia.
Qed.

End S.
End CANSEC1.
