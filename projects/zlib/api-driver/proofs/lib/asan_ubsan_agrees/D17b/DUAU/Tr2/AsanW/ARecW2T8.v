(*                      (                        , owner; split                             ;                   ; api r2
           , ASan+UBSan pin 82286177, lps         ): D17b/DUAU/Tr2/AsanW/ARecW2T8.v =               r14 (                         ,
   TOOLS         ) of the placed DUA r2 text                               (md5                                 , 0 replay lines): module paths D17b.DUA -> D17b.DUAU, AddrA ->
   AddrAU, DAImg -> DAUImg; REVIEW lines 0. The walks are kernel-checked against the AU image (the cold build). The ASan headers
   follow. *)
(*                           (                     , bundle W5-recw2 of                           ; api r2          ASAN,
   pin         , lps         ): D17b/DUA/Tr2/AsanW/ARecW2T8.v, module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARecW2T8
   = the r2 port of         D17b/AsanW/ARecW2T8.v (replay 0) by           's relabel_a1 + repath_a1 (symbol plus offset; module
   moves D17b.AsanW -> D17b.DUA.Tr2.AsanW etc.); decimal pre-pass                    first (11-15 image addresses written in decimal -> hex, powers of two kept as sizes), so relabel_a1 names them: __asan::instance + 0x2d8 / 0x370 / 0x378, Quarantine::Recycle + 0xa8 / 0xbc / 0x170, DoRecycle; declines_a1 after: none. Names and statements are the 11-15 ones.
   r2 edits after the base: the relabel sums (AddrAU.X + 0xNN) wrapped as (addr! (..)) for the walk steps (+ Require Import AddrEval;                     ). *)
(* reloc14 9c7130f56dee26a826692dd345c8bcc6 *)
(*            (W2, Quarantine::Recycle;          ): W2 at r8, rec_spec8 : ARecycleS.rec_stmtA (r8: + (z2)), with
   W3 (ARecycleS.merge_stmtA) and W4 at r8 (ARecycleS.dorec_stmtA: + (z1)) as Section hypotheses. S17 port by
   mmap-port (         ): band, decimals, r8's names.
   ARecW2T's proof, with W4's (z1) passed on as W2's (z2). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Arr InitMem ITree Nodes MState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrlSt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg ABase AQConst ABytes AProto.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import StepF ITreeAU2 SysStepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AKit AKit2 AKitQ ARep ARepQ ARepFrame ARepQP ARecycleS ADorecS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ALayout AHeapP ASec ASecFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ARecW2S ARecW2L ARecW2N ARecW2U ARecW2X ARecW2Q ARecW2G.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ARecW2H ARecW2A ARecW2B ARecW2F ADorecD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Stdio_pure.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section CANSEC1. Context {rc : runConstT}.

Section W2T8.
Hypothesis MERGE : merge_stmtA.
Hypothesis DOREC : ARecycleS.dorec_stmtA.

Theorem rec_spec8 : ARecycleS.rec_stmtA.
Proof.
  unfold ARecycleS.rec_stmtA. intros RNG R k Q ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 F fc m H L st X Qc lo.
  intros ST CEIL LO MI TP EA0 EA1 EA2 AR AQ HQ HS RSTK ARNG CI HL HDM RQ KONT.
  pose proof atop_range as ATR. word_range sp SPR. unfold REC_STK, DORC_STK in LO.
  pose proof AQ as ((GMX & GMU) & TC & GC & IA & QCP & QN).
  pose proof QN as (N1 & N2 & N3 & N4 & N5).
  pose proof QCP as (LQ & LG & QOK & QND & QNDS & QBB & QBQ & QSP).
  set (bs := a_qglob st) in *. set (qs := q_glob Qc) in *.
  assert (LEN : length bs = length qs) by (symmetry; exact LG).
  assert (FS : Forall (fun b => Q_BATCH_BYTES <= b_size b) bs) by (apply Forall_app in N3; exact (proj2 N3)).
  rewrite N2 in GC.
  assert (OK : Forall qok (combine bs qs)) by exact (abatches_qok L m bs qs 0 (proj2 GC) FS).
  assert (ESL : qslots (combine bs qs) = map qb_slot qs).
  { unfold qslots. rewrite <- (map_snd_combineQ bs qs LEN) at 2. rewrite map_map. reflexivity. }
  assert (ND : List.NoDup (qslots (combine bs qs))).
  { rewrite ESL. rewrite map_app in QNDS. exact (NoDup_app_remove_l _ _ QNDS). }
  assert (NDQ : List.NoDup (map qb_slot qs)) by (rewrite <- ESL; exact ND).
  assert (QS0 : Forall (fun q => 0 <= qb_slot q) qs).
  { rewrite map_app, Forall_app in QSP. apply Forall_map. exact (proj2 QSP). }
  (* the heap at entry: its well-formedness, the layout (through the secondary hole), the batch slots *)
  pose proof AR as AR0. destruct AR0 as (AWF & _ & _ & _ & _ & _ & AHS & _).
  assert (AS0 : ASEC_of L st X m) by (apply HS; exact AHS).
  pose proof AS0 as ((ALO & _) & _).
  assert (QBUSY : Forall (bslot_busy X) qs).
  { apply Forall_forall. intros q IN. unfold bslot_busy. apply QBB. apply in_map. apply in_or_app. right. exact IN. }
  pose proof (batch_slots_ok L st X qs AWF QBUSY) as QSOK.
  pose proof (qbok_of L RNG st bs qs ALO ARNG QSOK) as QB.
  pose proof (bb_ge_len bs FS) as OVH.
  assert (BBM : batches_bytes bs <= 2 * Q_MAX + Q_CACHE + Q_BATCH_BYTES) by (rewrite <- N2; exact N5).
  assert (LN : Z.of_nat (length bs) < 2^32) by (unfold Q_MAX, Q_CACHE, Q_BATCH_BYTES in *; lia).
  set (D := (Q_BATCH_BYTES * Z.of_nat (length bs) <? batches_bytes bs)
            && (batches_bytes bs * 100 <? Q_BATCH_BYTES * Z.of_nat (length bs) * 200)).
  destruct (if D then match combine bs qs with [] => ([], [], 0) | c :: r => merge_bq c r end
            else (combine bs qs, [], 0)) as [[gl ex] exb] eqn:MDL.
  symmetry in MDL.
  destruct (deq_q gl (batches_bytes (map fst gl)) Q_MIN) as [[tk rest] b2] eqn:DQ.
  pose proof (rec_lists D bs qs gl ex exb tk rest b2 LEN OK MDL DQ)
    as (EG & EB2 & B2 & EBG & EXB & PSL & PCH & PEN & OKL).
  pose proof (recycle_split_q st qs D gl ex exb tk rest b2 LEN OK N2 eq_refl MDL DQ) as RS.
  (* the split as recycled (ex ++ tk) then staying (rest) *)
  assert (PL : Permutation ((ex ++ tk) ++ rest) (gl ++ ex)) by (rewrite EG, <- app_assoc; apply Permutation_app_comm).
  assert (PS' : Permutation (qslots ((ex ++ tk) ++ rest)) (qslots (combine bs qs)))
    by (eapply Permutation_trans; [unfold qslots; apply Permutation_map; exact PL| exact PSL]).
  assert (PC' : Permutation (qchunks ((ex ++ tk) ++ rest)) (qchunks (combine bs qs)))
    by (eapply Permutation_trans; [unfold qchunks; apply Permutation_flat_map; exact PL| exact PCH]).
  assert (PE' : Permutation (qents ((ex ++ tk) ++ rest)) (qents (combine bs qs)))
    by (eapply Permutation_trans; [unfold qents; apply Permutation_flat_map; exact PL| exact PEN]).
  pose proof (qbok_slots L RNG _ _ QB PS') as QBD. apply Forall_app in QBD. destruct QBD as (QBD & QBR).
  rewrite (recycle_eq R st Q_MIN k); [| rewrite N2; exact OVH | rewrite RS; cbn [fst snd]; exact B2].
  rewrite RS. cbn [fst snd].
  iprefix.
  eapply (rec_machine MERGE bs qs L RNG _ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
            s10 s11 t3 t4 t5 t6 F fc m lo exb b2 gl ex tk rest).
  - exact EA0.
  - exact EA1.
  - exact ST.
  - exact CEIL.
  - exact LO.
  - exact MI.
  - exact GMU.
  - exact GC.
  - exact LEN.
  - exact OK.
  - exact ND.
  - exact QB.
  - exact QS0.
  - exact BBM.
  - exact LN.
  - exact OVH.
  - exact MDL.
  - exact DQ.
  - exact B2.
  - exact RSTK.
  - exact RQ.
  - intros mm t0' t1' t2' s0' s1' s2' s3' s4' a4' a5' a6' a7' t3' t4' t5' t6' MUr WMr MIr STr SVr MXr AGr ATr.
    apply evtF_done. cbv beta.
    name_sp sp (-80).
    (* the secondary chunks at qplus (W4's entry), and the recycled batches' facts *)
    assert (ASQ : ASEC_of L (qplus (set_qglob (map fst rest) b2 st) (map fst (ex ++ tk))) X mm).
    { eapply asec_hs_frame; [exact AS0| exact MUr| exact WMr| | eapply sec_same_qplus; [exact LEN| exact PC']].
      unfold sec_untouched, aknown.
      apply Forall_cons; [cbn [fst snd]; intros a Ha; do 4 right; left; unfold REC_STK, DORC_STK in Ha; lia|].
      apply Forall_cons; [cbn [fst snd]; intros a Ha; left; left; unfold AQ_MUTEX, AIMG_HI, AINSTANCE in *; lia|].
      apply Forall_cons; [cbn [fst snd]; intros a Ha; left; left; unfold AQ_GCACHE, AIMG_HI, AINSTANCE in *; lia|].
      apply Forall_forall. intros iv IN. unfold qrange in IN. apply in_map_iff in IN. destruct IN as ([b q] & <- & INp).
      pose proof (in_combine_r _ _ _ _ INp) as INq. rewrite Forall_forall in QSOK.
      destruct (batch_bounds L st q ALO (QSOK q INq)) as (BB1 & BB2 & _). cbn [fst snd]. intros a Ha.
      do 7 right; left. unfold qa, Q_BATCH_BYTES in Ha. cbn [snd] in Ha. lia. }
    pose proof ASQ as ((_ & _ & (_ & NRQ) & _ & _ & SWFQ & _) & _).
    assert (RBD : rbatches_ok X (map fst (ex ++ tk)) (map snd (ex ++ tk)))
      by (eapply rbatches_ok_of; [exact LEN| exact PS'| exact PE'| exact QOK| exact NDQ| exact QS0| exact QBUSY]).
    pose proof RBD as (QOKD & _ & _ & RBB).
    assert (QBA : Forall (fun q => AIMG_HI <= abatch_addr L (qb_slot q) /\ abatch_addr L (qb_slot q) + Q_BATCH_BYTES <= ATOP)
                    (map snd (ex ++ tk))).
    { apply Forall_map. eapply Forall_impl; [| exact QBD]. intros p (A1 & A2 & _). unfold qa in A1, A2. lia. }
    eapply DOREC with (H := H) (L := L) (st := set_qglob (map fst rest) b2 st) (X := X) (bs := map fst (ex ++ tk))
                      (qs := map snd (ex ++ tk)) (T := bv_unsigned sp + -80)
                      (bytes := batches_bytes (map fst (ex ++ tk))) (lo := lo).
    + rewrite Hsp. exact STr.
    + exact CEIL.
    + rewrite Hsp. unfold REC_STK, DORC_STK in *. lia.
    + exact MIr.
    + exact TP.
    + exact Esp.
    + exact EA2.
    + exact HS.
    + exact (arep_frame_rec H L st X m mm bs qs sp HL ALO AR QBUSY ltac:(unfold REC_STK, DORC_STK; lia) MUr WMr).
    + exact ASQ.
    + exact ATr.
    + reflexivity.
    + exact RBD.
    + eapply nodup_prim_of; [exact LEN| exact PE'| exact QND].
    + apply Forall_map. eapply Forall_impl; [| exact QBD]. intros p (A1 & A2 & _). unfold qa in A1, A2. right. lia.
    + right. rewrite Hsp. lia.
    + unfold REC_STK, DORC_STK in *. lia.
    + rewrite Hsp. eapply rng_sub; [exact RSTK| lia| lia].
    + eapply arng_qplus; [exact LEN| exact PC'| exact ARNG].
    + exact CI.
    + exact HL.
    + exact HDM.
    + eapply rng_sub; [exact RSTK| unfold REC_STK, DORC_STK in *; lia| lia].
    + (* back from DoRecycle at [a1115]: the epilogue *)
      intros st2 X2 RNG2 m2 u0 u1 u2 v0 v1 v2 v3 v4 v5 v6 v7 u3 u4 u5 u6 FP2 EST2 XR2 AR2 ARNG2 TZ2 MU2 MI2 ST2.
      replace (ret_pc (Z_to_bv 64 (addr! (AddrAU.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE7RecycleEmS2_ + 0x170)))) with (Z_to_bv 64 (addr! (AddrAU.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE7RecycleEmS2_ + 0x170))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
      assert (SV2 : rw_cells asegs m2 (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
      { eapply cells_munchD; [exact SVr| exact MU2|]. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
        cbn [disjoint_from]. split; [lia|].
        eapply recy_W_apart; [exact ALO| exact AWF| exact SWFQ| exact NRQ| exact QOKD| exact QBA| | lia|].
        - rewrite Hsp. unfold DORC_STK. lia.
        - right. rewrite Hsp. lia. }
      assert (FR : rw_cells asegs m2 (bv_unsigned sp0)
                     ([C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]
                      ++ [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])).
      { rewrite Hsp. apply Stdio_pure.rw_cells_app. split; [exact TZ2|].
        cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
        replace (bv_unsigned sp + -80 + Z.of_nat 32) with (bv_unsigned sp + -48) by lia. exact SV2. }
      cbn [app] in FR. clear SV2 TZ2.
      (*         r1 (the release path, ARecycleS r10): the stack crosses W4's fpk (it lies above ATOP's shadow) *)
      assert (RSTK2 : rng RNG2 lo (bv_unsigned sp - lo))
        by (eapply AFpZone.rng_fpk; [exact FP2| exact RSTK| apply AFpZone.zapart_atop; exact CEIL]).
      iprefix.
      do 6 step.                                (* ld ra,72(sp); ld s0,64(sp); ld s1,56(sp); ld s2,48(sp); ld s3 .. s4 *)
      step.                                     (* add sp,sp,80 *)
      release_frame FR ST2 (bv_unsigned sp).
      setreg 2 sp ltac:(apply bv_eq; rewrite ?unsigned_lit by lia; lia).
      step.                                     (* ret *)
      apply evtF_done.
      eapply KONT.
      * exact FP2.
      * rewrite EST2. unfold AsanCtrlSt.recycle_st. rewrite RS. reflexivity.
      * eexists. split; [exact XR2|]. eapply (rec_keys_ok X (ex ++ tk) rest bs qs); [exact LEN| exact PE'| exact QBQ| exact RBB].
      * apply arep_of_hq; [exact AR2|]. apply HQ.
        assert (OKL' : Forall qok ((ex ++ tk) ++ rest)).
        { apply Forall_forall. intros p IN. rewrite Forall_forall in OKL. apply OKL. eapply Permutation_in; [exact PL| exact IN]. }
        eapply (aquar_after L st X Qc (ex ++ tk) rest b2 X2 st2 m mm m2 sp sp0 (bv_unsigned sp + -80));
          [exact ALO| exact AWF| exact NRQ| exact AQ| exact LEN| exact PS'| exact PE'| exact OKL'| exact EB2| exact B2
          | unfold REC_STK, DORC_STK; lia| exact MUr| exact WMr| exact MXr| exact AGr| lia| rewrite Hsp; unfold DORC_STK; lia
          | exact SWFQ| exact MU2| exact XR2| exact EST2].
      * exact ARNG2.
      * eapply munch_trans; [eapply munch_weaken; [| exact MUr]| eapply munch_weaken; [| exact MU2]].
        -- apply sub_fp_coverQ. intros lo1 hi1 IN NE. cbn [In] in IN.
           destruct IN as [E|[E|[E|IN]]]; try (injection E as <- <-).
           ++ exists (bv_unsigned sp - REC_STK), (bv_unsigned sp). split; [| lia].
              right. unfold recy_W. apply in_or_app. left. left. reflexivity.
           ++ exists AQUAR_Q, (AQUAR_Q + 0xc0). split; [left; reflexivity| unfold AQ_MUTEX, AQUAR_Q; lia].
           ++ exists AQUAR_Q, (AQUAR_Q + 0xc0). split; [left; reflexivity| unfold AQ_GCACHE, AQUAR_Q; lia].
           ++ exists lo1, hi1. split; [| lia]. right. unfold recy_W. apply in_or_app. right. apply in_or_app. right.
              apply in_or_app. right. apply in_or_app. left. rewrite <- (qrange_combine L bs qs LEN). exact IN.
        -- intros x O. cbn [outside] in O |- *. destruct O as (OA & O). split.
           ++ pose proof (outside_In _ _ (bv_unsigned sp - REC_STK) (bv_unsigned sp) O
                            ltac:(unfold recy_W; apply in_or_app; left; left; reflexivity)) as N.
              unfold REC_STK, DORC_STK in *. lia.
           ++ eapply (recy_W_sub L st _ bs _ qs _ sp sp0 REC_STK DORC_STK); [reflexivity| | | | | | | exact O].
              ** apply (keys_incl st qs (ex ++ tk) rest); assumption.
              ** apply (slots_incl st qs (ex ++ tk) rest); assumption.
              ** apply (chunks_incl st qs (ex ++ tk) rest); assumption.
              ** apply (achunks_incl st qs (ex ++ tk) rest b2); assumption.
              ** rewrite Hsp. unfold REC_STK, DORC_STK. lia.
              ** lia.
      * exact MI2.
      * exact ST2.
Qed.

End W2T8.
End CANSEC1.
