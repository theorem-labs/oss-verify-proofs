(*                      (                        , owner; split                             ;                   ; api r2
           , ASan+UBSan pin 82286177, lps         ): D17b/DUAU/Tr2/AsanW/ADorecC.v =               r14 (                         ,
   TOOLS         ) of the placed DUA r2 text                              (md5                                 , 0 replay lines): module paths D17b.DUA -> D17b.DUAU, AddrA ->
   AddrAU, DAImg -> DAUImg; REVIEW lines 0. The walks are kernel-checked against the AU image (the cold build). The ASan headers
   follow. *)
(* reloc14 abb94eb60d26f07236eeb4ebdec17b26 *)
(*            (W4's free-list piece (c), ADorecS r2 sec_stepA): QuarantineCallback::Recycle on the secondary chunk entry
   at the head of DoRecycle's pending list, at DREC, from W5s's contract.
   - W5s's contract is r6's: qcrs_stmtA6 below is r6d's qcrs_stmtA with the filed r6 items that touch it, (i) every
     array chunk in the footprint (RSEC cs RNG), (j) the continuation's unmapped-range clause dropped, (k) `arelro m`
     after mem_inv, (p) the thread's stats array in the continuation. Re-point to ARecycleS r6's qcrs_stmtA when r6 is
     cut (the proof uses each item once).
   - AREP across W8's footprint is piece (d), ADorecD.arep_secstep; ASec at the new state is W5s's own continuation,
     over the remaining chunks.
   - mmap-port's helpers from F_adorec / F_adorecB (not laid) are copied and renamed (suffix C). NEW.
   r1 (       , the release path,                     ): qcrs_stmtA6's continuation takes AFpKeep.fp_keep over the
   chunk's shadow (ARecycleS r9's qcrs_stmtA), and so does sec_stepA's (ADorecS r4); the heap's footprint and the
   remaining chunks' cross it by AFpZoneS.arng_keep / RSEC_keep (the chunk is in the zone; the others are apart). *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Cells Exec Step Frame Arr RunConst ITree Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg AProto ABase ABytes ARep ARepQ AHeapP ASecFacts ASec ARecycleS ADorecS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ASF_kit F_aensure ARepFrame AFpKeep AFpZone AFpZoneS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ADorecD.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section CANSEC1. Context {rc : runConstT}.

(** W5s (QuarantineCallback::Recycle on a secondary chunk) at r6: r6d's qcrs_stmtA + (i) (j) (k) (p) *)
Definition qcrs_stmtA6 : Prop :=
  forall RNG {R} (k : astate -> AM R) (Q : R -> footprint -> machine_state -> Prop)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : amem) (L : alayout) (st : astate)
    (cs order : list achunk) (i : nat) (mb ms n CBO lo : Z) (sj : list word),
    let ch := CSec mb ms n in
    stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - (48 + LDA_STK) ->
    mem_inv asegs m -> arelro m -> tp = Z_to_bv 64 ATP ->
    a0 = Z_to_bv 64 CBO -> a1 = Z_to_bv 64 (mb + SEC_UOFF - 16) ->
    (exists cw, rw_cells asegs m CBO [C8 cw]) ->
    nth_error order i = Some ch -> ~ sec_live st ch ->
    asec_wf L st cs -> Permutation.Permutation order cs ->
    u64arr asegs m (al_ptr_array L) (map (fun c0 => Z_to_bv 64 (sec_mb c0)) order) ->
    junk_at m (al_ptr_array L + 8 * a_nsec st) (8 * (a_nres st - a_nsec st)) ->
    (forall j c0, nth_error order j = Some c0 ->
       exists lv : bool, (lv = true <-> sec_live st c0) /\ asec_chunk m c0 (Z.of_nat j) lv) ->
    asec_inst L m -> aprim0 L m -> ashz L cs m -> ainstance L st m ->
    (exists s16 s24, rw_cells asegs m (AINSTANCE + 688 + 16) [C8 s16; C8 s24]) ->
    F_aensure.m3_cells L m -> u64arr asegs m (al_t L + 2800) sj -> length sj = 46%nat ->
    rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG mb ms -> rng RNG (shad mb) (shlen ms) ->
    rng RNG (al_ptr_array L) (8 * a_nres st) -> rng RNG (AINSTANCE + 688 + 16) 16 -> rng RNG (al_t L) 4096 ->
    rng RNG (al_ctx L) 4096 -> RSEC cs RNG ->
    (forall st' (cs' : list achunk) RNG' m' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
        AFpKeep.fp_keep [(shad mb, shad mb + shlen ms)] RNG RNG' -> st' = set_nsec (a_nsec st - 1) st ->
        Permutation.Permutation cs (ch :: cs') ->
        asec_wf L st' cs' -> asec_arr L st' cs' m' -> asec_inst L m' -> aprim0 L m' -> ashz L cs' m' ->
        munch (lda_W L st order mb ms (AINSTANCE + 688) sp (48 + LDA_STK)) m m' ->
        ainstance L st' m' -> (exists sj', u64arr asegs m' (al_t L + 2800) sj' /\ length sj' = 46%nat) ->
        F_aensure.m3_cells L m' -> mem_inv asegs m' -> stk asegs m' lo (bv_unsigned sp) ->
        implS asegs RNG' (aembed ATOP (k st')) (epostF Q)
              (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                       t3' t4' t5' t6')
                  F (ret_pc ra) fc None m' (seg_rom asegs))) ->
    implS asegs RNG (aembed ATOP (recycle_chunk st ch k)) (epostF Q)
          (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 A_QCRECYCLE) fc None m (seg_rom asegs)).

(** ** helpers (mmap-port's, F_adorecB / F_adorec, renamed) *)
Lemma m3_of_arepC : forall H L st X m, AREP H L st X m -> F_aensure.m3_cells L m.
Proof.
  intros H L st X m (_ & RT & AI & _ & _ & _ & _ & _ & _ & RT2 & _).
  destruct RT as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 & R18 & R19
                  & R20 & R21 & R22 & R23 & R24 & R25 & R26 & R27 & R28).
  destruct AI as (I32 & I48 & I64 & I72 & I112 & I680 & I984 & I40 & I56). destruct RT2 as (S1 & S2 & S3).
  exact (conj (conj R2 (conj R3 (conj R6 (conj R11 (conj R16 (conj R12 R23))))))
              (conj (conj R1 (conj R19 (conj R2 (conj S1 S2))))
                    (conj R13 (conj R14 (conj R24 (conj R25 (conj R28 (conj I32 (conj I40 (conj I48 I56)))))))))).
Qed.

Lemma ASECc_permC : forall cs cs' L st X m, Permutation cs cs' -> ASECc cs L st X m -> ASECc cs' L st X m.
Proof.
  intros cs cs' L st X m P (WF & AR & AI & AP & AZ).
  destruct WF as (W1 & W2 & W3 & W4 & W5 & W6 & W7).
  refine (conj (conj W1 (conj W2 (conj W3 (conj _ (conj W5 (conj _ _)))))) (conj _ (conj AI (conj AP _)))).
  - rewrite <- (Permutation_length P). exact W4.
  - rewrite Forall_forall in W6 |- *. intros c IN. apply W6. eapply Permutation_in; [apply Permutation_sym; exact P| exact IN].
  - eapply sec_disjoint_perm; [exact P| exact W7].
  - destruct AR as (order & PO & AR). exists order. split; [eapply perm_trans; [exact PO| exact P]| exact AR].
  - unfold ashz in AZ |- *. intros x XR XH XC. apply AZ; [exact XR| exact XH|].
    rewrite Forall_forall in XC |- *. intros c IN. apply XC. eapply Permutation_in; [exact P| exact IN].
Qed.

Lemma outside_app2C : forall l1 l2 x, outside (l1 ++ l2) x <-> outside l1 x /\ outside l2 x.
Proof.
  induction l1 as [|[lo hi] l1 IH]; intros l2 x; cbn; [tauto|]. rewrite IH. tauto.
Qed.
Lemma outside_flat_mapC : forall {A} (f : A -> list (Z * Z)) l a x, outside (flat_map f l) x -> In a l -> outside (f a) x.
Proof.
  intros A f. induction l as [|b l IH]; intros a x H IN; [destruct IN|]. cbn [flat_map] in H.
  apply outside_app2C in H. destruct H as [H1 H2]. destruct IN as [<- | IN]; [exact H1| eapply IH; eassumption].
Qed.
Lemma outside_flat_map_inclC : forall {A} (f : A -> list (Z * Z)) l1 l2 x, incl l1 l2 ->
  outside (flat_map f l2) x -> outside (flat_map f l1) x.
Proof.
  intros A f l1. induction l1 as [|a l1 IH]; intros l2 x INC H; [exact I|]. cbn [flat_map]. apply outside_app2C. split.
  - eapply outside_flat_mapC; [exact H| apply INC; left; reflexivity].
  - eapply IH; [| exact H]. intros y Hy. apply INC. right. exact Hy.
Qed.

(** ** new helpers *)
(** lda_W reads its chunk list only through the header words: a footprint over a superset list *)
Lemma lda_W_incl : forall L st cs cs' mb ms S sp STK m m', incl cs' cs ->
  munch (lda_W L st cs' mb ms S sp STK) m m' -> munch (lda_W L st cs mb ms S sp STK) m m'.
Proof.
  intros L st cs cs' mb ms S sp STK m m' INC MU. eapply munch_weaken; [| exact MU]. intros x OK.
  unfold lda_W in *. apply outside_app2C in OK. destruct OK as [O1 O2]. apply outside_app2C. split; [exact O1|].
  unfold sec_hdr_W in *. eapply outside_flat_map_inclC; [exact INC| exact O2].
Qed.

Lemma asec_wf_permC : forall L st cs cs', Permutation cs cs' -> asec_wf L st cs -> asec_wf L st cs'.
Proof.
  intros L st cs cs' P (W1 & W2 & W3 & W4 & W5 & W6 & W7).
  refine (conj W1 (conj W2 (conj W3 (conj _ (conj W5 (conj _ _)))))).
  - rewrite <- (Permutation_length P). exact W4.
  - rewrite Forall_forall in W6 |- *. intros c IN. apply W6. eapply Permutation_in; [apply Permutation_sym; exact P| exact IN].
  - eapply sec_disjoint_perm; [exact P| exact W7].
Qed.

(** a 16-byte junk range as two words *)
Lemma c8c8_of_junk16 : forall m A, junk_at m A 16 -> exists w1 w2, rw_cells asegs m A [C8 w1; C8 w2].
Proof.
  intros m A [bs H]. change (Z.to_nat 16) with (8 * 2)%nat in H. apply u64arr_of_CB in H. destruct H as (U & LU).
  destruct (words_of_bytes bs) as [|w1 [|w2 [|w3 ws]]] eqn:E; cbn in LU; try lia. exists w1, w2.
  destruct U as [B W]. split; [split; [cbn; tauto| exact B]| exact W].
Qed.

(** the header W5s is entered with *)
Lemma qhdr_sec : forall L mb ms n kk, sec_wf1 L (CSec mb ms n) -> qhdr L (CSec mb ms n) kk = mb + SEC_UOFF - 16.
Proof.
  intros L mb ms n kk W1. cbn [qhdr sec_wf1] in *. destruct W1 as (G1 & G2 & G3 & G4 & G5 & G6 & _).
  pose proof (sec_facts n ltac:(lia) G6) as (_ & RZ & _). rewrite RZ. unfold PG, SEC_UOFF. lia.
Qed.

(** the head of the pending list is not live: the array's chunk list has no duplicates and holds every live one *)
Lemma not_live_head : forall L st mb ms n ex,
  asec_wf L st (sec_chunks_of st ++ List.filter is_sec (CSec mb ms n :: ex)) -> ~ sec_live st (CSec mb ms n).
Proof.
  intros L st mb ms n ex WF [p Lp]. pose proof (ASF_kit.live_sec_in st p mb ms n Lp) as IN.
  destruct WF as (_ & _ & _ & _ & _ & _ & [ND _]). cbn [List.filter is_sec] in ND.
  apply NoDup_remove_2 in ND. apply ND. apply in_or_app. left. exact IN.
Qed.

(** ** piece (c) *)
Section SecStep.
Hypothesis QCRS : qcrs_stmtA6.

Theorem sec_step : sec_stepA.
Proof.
  unfold sec_stepA. intros RNG R k Q ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 F fc m H L st X ex mb ms n kk CBO lo ST LO1 LO2 MI TP E0 E1 CB DR HL HDM RLO KONT.
  pose proof DR as (AR & AS & AN & RS & CI).
  set (cs := sec_chunks_of st ++ List.filter is_sec (CSec mb ms n :: ex)) in *.
  pose proof AS as (SWF & SARR & SINST & SPZ & SSHZ).
  pose proof SINST as (_ & _ & _ & _ & _ & J16).
  destruct SARR as (order & PO & UPA & JPA & PER).
  assert (CIN : In (CSec mb ms n) cs) by (unfold cs; apply in_or_app; right; left; reflexivity).
  assert (OIN : In (CSec mb ms n) order) by (eapply Permutation_in; [apply Permutation_sym; exact PO| exact CIN]).
  pose proof (In_nth_error _ _ OIN) as (i & NTH).
  assert (W1 : sec_wf1 L (CSec mb ms n)).
  { pose proof SWF as (_ & _ & _ & _ & _ & F1 & _). rewrite Forall_forall in F1. exact (F1 _ CIN). }
  pose proof AR as (WFX & RT & AINS & THR & _ & _ & _ & _ & ARL & _).
  destruct THR as (_ & _ & _ & _ & (sj & USJ & LSJ) & _).
  pose proof AN as (A1 & A2 & A3 & A4 & A5 & A6 & A6a & A6b & A6c & A7 & A8 & A9 & A10).
  assert (RSH : RSEC (List.filter is_sec (CSec mb ms n :: ex)) RNG) by exact RS.
  cbn [List.filter is_sec] in RSH. unfold RSEC in RSH. apply Forall_cons_iff in RSH. destruct RSH as ((RMB & RSHD) & RST).
  cbn [sec_mb sec_ms] in RMB, RSHD.
  eapply QCRS with (L := L) (st := st) (cs := cs) (order := order) (i := i) (mb := mb) (ms := ms) (n := n) (CBO := CBO)
    (lo := lo) (sj := sj);
    [exact ST| exact LO1| exact LO2| exact MI| exact ARL| exact TP| exact E0| rewrite E1, (qhdr_sec L mb ms n kk W1); reflexivity
    | exact CB| exact NTH| exact (not_live_head L st mb ms n ex SWF)| exact SWF| exact PO| exact UPA| exact JPA| exact PER
    | exact SINST| exact SPZ| exact SSHZ| exact AINS
    | replace (AINSTANCE + 688 + 16) with (AddrAU.d__ZN6__asanL8instanceE + 0x2c0) by (unfold AINSTANCE; lia); exact (c8c8_of_junk16 m (AddrAU.d__ZN6__asanL8instanceE + 0x2c0) J16)
    | exact (m3_of_arepC _ _ _ _ _ AR)| exact USJ| exact LSJ| exact A1| exact RLO| exact RMB| rewrite ARepFrame.shlen_div; exact RSHD
    | exact A8| eapply rng_sub; [exact A1| unfold AINSTANCE; lia| unfold AINSTANCE; lia]| exact A2
    | eapply rng_sub; [exact A3| lia| lia]
    | unfold RSEC, cs; apply Forall_app; split; [exact A9| exact RS] |].
  intros st' cs' RNG' m' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FP EST PERM WF' ARR' INST' PZ' SHZ' MU
    AINS' STATS' M3' MI' STK'.
  assert (SWFO : asec_wf L st order) by (eapply asec_wf_permC; [apply Permutation_sym; exact PO| exact SWF]).
  assert (OINO : In (CSec mb ms n) order) by (eapply nth_error_In; exact NTH).
  assert (HSTK : ATOP <= bv_unsigned sp - (48 + LDA_STK)) by lia.
  (* r1: the release keeps what lies apart from the chunk's shadow: the heap's footprint and the other chunks *)
  pose proof SWF as (ALO & _ & (_ & NRES) & _ & _ & SF1 & SD).
  pose proof (AFpZone.zone_W_one L mb ms (AFpZoneS.sec_zone_of_wf1 L mb ms n W1)) as ZW1.
  assert (NIN : ~ In (CSec mb ms n) (sec_chunks_of st) /\ ~ In (CSec mb ms n) (List.filter is_sec ex)).
  { pose proof SD as [ND _]. unfold cs in ND. cbn [List.filter is_sec] in ND. apply NoDup_remove_2 in ND.
    split; intros IN; apply ND; apply in_or_app; [left| right]; exact IN. }
  subst st'.
  eapply KONT; [exact FP| reflexivity| | | exact MI'| exact STK'].
  - split; [| split; [| split; [| split]]].
    + exact (arep_secstep H L st X m m' order mb ms n sp (48 + LDA_STK) AR HL HDM SWFO OINO HSTK MU AINS' STATS').
    + eapply ASECc_permC; [| exact (conj WF' (conj ARR' (conj INST' (conj PZ' SHZ'))))].
      apply (Permutation_cons_inv (a := CSec mb ms n)). eapply perm_trans; [apply Permutation_sym; exact PERM|].
      unfold cs. cbn [List.filter is_sec]. apply Permutation_sym. apply Permutation_middle.
    + eapply (AFpZoneS.arng_keep L _ RNG RNG' st X ZW1 FP ALO WFX NRES); [| exact AN].
      apply (AFpZoneS.others_apart L cs mb ms n SD SF1 CIN); [| exact (proj1 NIN)].
      intros c IN. unfold cs. apply in_or_app. left. exact IN.
    + eapply AFpZoneS.RSEC_keep; [| exact FP| exact RST].
      apply (AFpZoneS.others_apart L cs mb ms n SD SF1 CIN); [| exact (proj2 NIN)].
      intros c IN. unfold cs. apply in_or_app. right. cbn [List.filter is_sec]. right. exact IN.
    + exact CI.
  - unfold sstep_W. fold cs. eapply lda_W_incl; [| exact MU]. intros c IN. eapply Permutation_in; [exact PO| exact IN].
Qed.
End SecStep.
End CANSEC1.
