(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzDpostSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU RMalloc_iface RMallocRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require GzRpresLawsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzReadLoopInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation PS := GzCallConcU.gzc_psegsU.
#[local] Abbreviation RHEAPU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP.
#[local] Abbreviation RCLU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rclient_addr.
#[local] Abbreviation RATPU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP.

Section GzReadCallKitU.
  Context {rc : runConstT}.
  #[local] Notation ZCPREU := (@GzReadLoopInvU.ZCPREU rc).
  #[local] Notation ZCPOSTCU := (@GzReadLoopInvU.ZCPOSTCU rc).

   
  Lemma cpost_transU : forall (sp tp : word) (LB LBL LBL1 LBL2 : list block) (X1 X2 : Z -> Prop) (lo B : Z)
      (m m1 m2 : mem) (st1 st2 : PState) (d1 d2 : DS) (fc1 fc2 : bv 32),
    ZCPOSTCU sp tp LB LBL X1 lo m st1 d1 m1 LBL1 fc1 B ->
    ZCPOSTCU sp tp LB LBL1 X2 lo m1 st2 d2 m2 LBL2 fc2 B ->
    ZCPOSTCU sp tp LB LBL (fun a => X1 a \/ X2 a) lo m st2 d2 m2 LBL2 fc2 B.
  Proof.
    intros sp tp LB LBL LBL1 LBL2 X1 X2 lo B m m1 m2 st1 st2 d1 d2 fc1 fc2 [D1 _] [D2 [XP2 [ND2 ID2]]].
    split; [| split; [exact XP2| split; [exact ND2| exact ID2]]].
    pose proof D1 as D1'. unfold GzCallP.gz_dpost in D1'.
    destruct D1' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & LV1).
    exact (GzDpostSeqP.gz_dpost_trans GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
             GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
             GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_rpres_transU GzCallConcU.gzc_rpres_weakenU
             GzCallConcU.gzc_rpres_listU sp tp LB LBL LBL1 LBL2 X1 X2 lo B m m1 m2 st1 st2 d1 d2 D1 D2 LV1).
  Qed.

   
  Lemma cpost_shrinkU : forall (sp tp : word) (LB LBL LBL' : list block) (X Y : Z -> Prop) (lo B : Z) (m m' : mem)
      (st' : PState) (d' : DS) (fc' : bv 32),
    ZCPOSTCU sp tp LB LBL (fun a => X a \/ Y a) lo m st' d' m' LBL' fc' B ->
    (forall a, Y a -> X a \/ (~ RCLU (LB ++ LBL) (bv_unsigned sp) a /\ ~ GzCallP.gz_in_blks LBL a)) ->
    ZCPOSTCU sp tp LB LBL X lo m st' d' m' LBL' fc' B.
  Proof.
    intros sp tp LB LBL LBL' X Y lo B m m' st' d' fc' [D XP] HY.
    split; [| exact XP].
    unfold GzCallP.gz_dpost in D |- *.
    destruct D as (MI & STK & AUX & RH & LR & RP & SC & ER & SCH & LV).
    refine (conj MI (conj STK (conj AUX (conj RH (conj LR (conj _ (conj SC (conj ER (conj SCH _))))))))).
    - intros a Ha HC HX. apply (RP a Ha HC).
      intros [[H1|H1]|H1].
      + exact (HX (or_introl H1)).
      + destruct (HY a H1) as [H2|[H2 _]]; [exact (HX (or_introl H2))| exact (H2 HC)].
      + exact (HX (or_intror H1)).
    - intros k Hk. destruct (LV k Hk) as [HL|HA]; [left; exact HL| right].
      intros a Ha. destruct (HA a Ha) as [H1|H1]; [exact H1|].
      destruct (HY a H1) as [H2|[_ H2]]; [exact H2|].
      exfalso. apply H2. exists k. split; [exact Hk| exact Ha].
  Qed.

  Lemma zcpre_memU : forall D T m st d LB LBL ra sp tp fc lo B,
    ZCPREU D T m st d LB LBL ra sp tp fc lo B ->
    mem_inv PS m /\ stk PS m lo (bv_unsigned sp) /\ lo <= bv_unsigned sp - D.
  Proof.
    intros D T m st d LB LBL ra sp tp fc lo B [DP _].
    unfold GzCallP.gz_dpre in DP. destruct DP as (_ & _ & _ & _ & _ & SY & _).
    unfold sys_pre in SY. destruct SY as (_ & ST & LO & MI & _). auto.
  Qed.

  Lemma cpost_reflU : forall D T m st d LB LBL ra sp tp fc lo B X,
    ZCPREU D T m st d LB LBL ra sp tp fc lo B -> 0 <= D ->
    ZCPOSTCU sp tp LB LBL X lo m st d m LBL fc B.
  Proof.
    intros D T m st d LB LBL ra sp tp fc lo B X HC HD.
    destruct (zcpre_memU D T m st d LB LBL ra sp tp fc lo B HC) as (MI & ST & LO).
    eapply (GzDpostSeqP.gz_call_post_frame GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
              GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
              GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U
              GzCallConcU.gzc_rheap_frameU GzCallConcU.gzc_rheap_belowU GzCallConcU.gzc_rpres_stkU
              GzCallConcU.gzc_rauxv_frameU GzCallConcU.gzc_sched_frameU GzCallConcU.gzc_sched_belowU
              D T m st d LB LBL ra sp tp fc lo B (bv_unsigned sp) m X HC).
    - lia.
    - apply munch_refl.
    - apply wmono_refl.
    - exact MI.
    - exact ST.
  Qed.

  Lemma cpost_storesU : forall D T m st d LB LBL ra sp tp fc lo B X m1 st1 d1 LBL1 fc1 m2,
    ZCPREU D T m st d LB LBL ra sp tp fc lo B -> 0 <= D ->
    ZCPOSTCU sp tp LB LBL X lo m st1 d1 m1 LBL1 fc1 B ->
    (forall x : word, ~ (X (bv_unsigned x) /\ GzCallP.gz_in_blks (LB ++ LBL1) (bv_unsigned x)) -> m2 x = m1 x) ->
    Frame.wmono PS m1 m2 -> mem_inv PS m2 ->
    ZCPOSTCU sp tp LB LBL X lo m st1 d1 m2 LBL1 fc1 B.
  Proof.
    intros D T m st d LB LBL ra sp tp fc lo B X m1 st1 d1 LBL1 fc1 m2 HC HD HP HA WM MI.
    pose proof HP as HP0. destruct HP0 as [DP _]. unfold GzCallP.gz_dpost in DP.
    destruct DP as (_ & ST1 & _).
    eapply (GzDpostSeqP.gz_call_post_seq_w GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
              GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
              GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U
              GzCallConcU.gzc_rheap_hstoreU GzCallConcU.gzc_rheap_belowU GzCallConcU.gzc_rpres_xU
              GzCallConcU.gzc_rauxv_hstoreU GzCallConcU.gzc_sched_frameU GzCallConcU.gzc_sched_belowU
              GzCallConcU.gzc_heap_apart_xsysU GzCallConcU.gzc_rpres_transU GzCallConcU.gzc_rpres_weakenU
              D T m st d LB LBL ra sp sp tp fc fc1 lo B m m1 m2 X X st1 d1 LBL1 HC).
    - lia.
    - intros x _ _. reflexivity.
    - apply wmono_refl.
    - exact HP.
    - intros x _ HX. exact (HA x HX).
    - exact WM.
    - exact MI.
    - apply (stk_empty PS m2 (bv_unsigned sp)).
      pose proof (bv_unsigned_in_range 64 sp) as R. change (bv_modulus 64) with (2 ^ 64) in R. lia.
    - intros a Ha. exact Ha.
  Qed.

  Lemma tls_offU : forall (st : PState) (LB : list block) (m : mem) (X : Z -> Prop) (tp : word),
    RHEAPU st LB m -> tp = Z_to_bv 64 RATPU ->
    (forall a, X a -> GzCallP.gz_in_blks LB a) ->
    forall i, 0 <= i < 8 -> ~ X (bv_unsigned tp - 48 + i).
  Proof.
    intros st LB m X tp RH -> HX.
    exact (GzDpostSeqP.gz_tls_off_X _ _ GzRpresLawsU.gz_rheap_tls_U st LB m X RH HX).
  Qed.

  Lemma zpre_nextU : forall (D T D2 T2 : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (ra ra2 sp tp : word)
      (fc : bv 32) (lo B : Z) (X : Z -> Prop) (st' : PState) (d' : DS) (m' : mem) (LBL' : list block) (fc' : bv 32),
    ZCPREU D T m st d LB LBL ra sp tp fc lo B ->
    ZCPOSTCU sp tp LB LBL X lo m st' d' m' LBL' fc' B ->
    (forall a, X a -> GzCallP.gz_in_blks (LB ++ LBL) a) ->
    D2 <= D -> bv_unsigned ra2 mod 2 = 0 ->
    DState.d_sched32 d' = DState.d_sched32 d -> DState.d_cfg d' = DState.d_cfg d ->
    DState.d_alloc_n d <= DState.d_alloc_n d' -> DState.d_alloc_n d' + T2 < 2^31 ->
    ZCPREU D2 T2 m' st' d' LB LBL' ra2 sp tp fc' lo B.
  Proof.
    intros D T D2 T2 m st d LB LBL ra ra2 sp tp fc lo B X st' d' m' LBL' fc' PRE POST HX HD Hra Es Ec Ea Et.
    pose proof PRE as [DP XP]. destruct DP as (RH & _). destruct XP as (Etp & _).
    exact (GzDpostSeqP.gz_call_pre_next PS GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU
             GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
             GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U GzCallConcU.gzc_rclientU
             GzCallConcU.gzc_prelro_rpresU GzCallConcU.gzc_rpres_clientU GzCallConcU.gzc_tls_clientU
             D T D2 T2 m st d LB LBL ra ra2 sp tp fc lo B X st' d' m' LBL' fc' PRE POST HX
             (tls_offU st (LB ++ LBL) m X tp RH Etp HX) HD Hra Es Ec Ea Et).
  Qed.

   
  Lemma zpre_pushU : forall (Dz Tz D T : Z) (m m1 : mem) (st : PState) (d : DS) (LB LBL : list block)
      (ra ra' sp tp : word) (fc : bv 32) (lo B : Z),
    ZCPREU Dz Tz m st d LB LBL ra sp tp fc lo B ->
    0 <= D -> D + 80 <= Dz -> 0 <= Tz -> DState.d_alloc_n d + T < 2^31 -> bv_unsigned ra' mod 2 = 0 ->
    Frame.munch [(bv_unsigned sp - 80, bv_unsigned sp)] m m1 -> Frame.wmono PS m m1 -> mem_inv PS m1 ->
    stk PS m1 lo (bv_unsigned sp - 80) ->
    ZCPREU D T m1 st d LB LBL ra' (Z_to_bv 64 (bv_unsigned sp - 80)) tp fc lo B.
  Proof.
    intros Dz Tz D T m m1 st d LB LBL ra ra' sp tp fc lo B PRE HD0 HD HTz HT Hra MU WM MI ST.
    destruct (zcpre_memU Dz Tz m st d LB LBL ra sp tp fc lo B PRE) as (_ & _ & Hlo).
    pose proof (GzDpostSeqP.gz_call_pre_push PS GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_lbl_relU
                  GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU
                  GzCallConcU.gzc_prelro0U GzCallConcU.gzc_rheap_frameU GzCallConcU.gzc_rauxv_frameU
                  GzCallConcU.gzc_sched_frameU GzCallConcU.gzc_sched_belowU GzCallConcU.gzc_prelro_frameU
                  GzRpresLawsU.gz_tls_belowU
                  Dz Tz D 0 m m1 st d LB LBL ra ra' sp tp fc (bv_unsigned sp - 80) lo B PRE HD0 ltac:(lia) ltac:(lia)
                  ltac:(lia) ltac:(replace (bv_unsigned sp - (bv_unsigned sp - 80)) with 80 by lia; reflexivity)
                  ltac:(lia) Hra MU WM MI ST) as P1.
    apply (zpre_nextU D 0 D T m1 st d LB LBL ra' ra' _ tp fc lo B (fun _ => False) st d m1 LBL fc P1
             (cpost_reflU D 0 m1 st d LB LBL ra' _ tp fc lo B (fun _ => False) P1 HD0)
             ltac:(intros a []) ltac:(lia) Hra eq_refl eq_refl ltac:(lia) HT).
  Qed.

  Lemma zpre_storesU : forall (D T D2 T2 : Z) (m m' : mem) (st : PState) (d : DS) (LB LBL : list block)
      (ra ra2 sp tp : word) (fc : bv 32) (lo B : Z) (W : Z -> Prop),
    ZCPREU D T m st d LB LBL ra sp tp fc lo B -> 0 <= D ->
    (forall a, W a -> GzCallP.gz_in_blks (LB ++ LBL) a) ->
    (forall x : word, ~ W (bv_unsigned x) -> m' x = m x) -> Frame.wmono PS m m' -> mem_inv PS m' ->
    D2 <= D -> bv_unsigned ra2 mod 2 = 0 -> DState.d_alloc_n d + T2 < 2^31 ->
    ZCPREU D2 T2 m' st d LB LBL ra2 sp tp fc lo B.
  Proof.
    intros D T D2 T2 m m' st d LB LBL ra ra2 sp tp fc lo B W PRE HD0 HW HA WM MI HD Hra HT.
    pose proof (cpost_storesU D T m st d LB LBL ra sp tp fc lo B W m st d LBL fc m' PRE HD0
                  (cpost_reflU D T m st d LB LBL ra sp tp fc lo B W PRE HD0)
                  ltac:(intros x Hx; apply HA; intros Hw; exact (Hx (conj Hw (HW _ Hw)))) WM MI) as POST.
    exact (zpre_nextU D T D2 T2 m st d LB LBL ra ra2 sp tp fc lo B W st d m' LBL fc PRE POST HW HD Hra eq_refl eq_refl
             (Z.le_refl _) HT).
  Qed.

  Lemma zpost_wfU : forall (D T : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (ra sp spk tp : word)
      (fc fc' : bv 32) (lo B : Z) (m1 m2 m' : mem) (Xk X : Z -> Prop) (st' : PState) (d' : DS) (LBL' : list block),
    ZCPREU D T m st d LB LBL ra sp tp fc lo B ->
    bv_unsigned sp - D <= bv_unsigned spk <= bv_unsigned sp ->
    (forall x : word, ~ (bv_unsigned spk <= bv_unsigned x < bv_unsigned sp) -> ~ X (bv_unsigned x) -> m1 x = m x) ->
    Frame.wmono PS m m1 ->
    ZCPOSTCU spk tp LB LBL Xk lo m1 st' d' m2 LBL' fc' B ->
    (forall x : word, ~ (bv_unsigned spk <= bv_unsigned x < bv_unsigned sp) ->
       ~ (X (bv_unsigned x) /\ GzCallP.gz_in_blks (LB ++ LBL') (bv_unsigned x)) -> m' x = m2 x) ->
    Frame.wmono PS m2 m' -> mem_inv PS m' -> stk PS m' (bv_unsigned spk) (bv_unsigned sp) ->
    (forall a, Xk a -> X a \/ bv_unsigned spk <= a < bv_unsigned sp) ->
    ZCPOSTCU sp tp LB LBL X lo m st' d' m' LBL' fc' B.
  Proof.
    intros D T m st d LB LBL ra sp spk tp fc fc' lo B m1 m2 m' Xk X st' d' LBL' PRE HS HA1 WM1 POST HA2 WM2 MI ST HX.
    exact (GzDpostSeqP.gz_call_post_seq_wf PS GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU
             GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
             GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U
             GzCallConcU.gzc_rheap_hstoreU GzCallConcU.gzc_rheap_belowU GzCallConcU.gzc_rpres_xU
             GzCallConcU.gzc_rauxv_hstoreU GzCallConcU.gzc_sched_frameU GzCallConcU.gzc_sched_belowU
             GzCallConcU.gzc_heap_apart_xsysU GzCallConcU.gzc_rpres_transU GzCallConcU.gzc_rpres_weakenU
             GzRpresLawsU.gz_rpres_shiftU
             D T m st d LB LBL ra sp spk tp fc fc' lo B m1 m2 m' Xk X st' d' LBL'
             PRE HS HA1 WM1 POST HA2 WM2 MI ST HX).
  Qed.
End GzReadCallKitU.
