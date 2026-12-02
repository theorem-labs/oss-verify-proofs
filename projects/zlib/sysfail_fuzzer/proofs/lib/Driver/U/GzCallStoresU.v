(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzDpostSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require GzRpresLawsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

Section GzCallStores.
  Context {rc : runConstT}.
  Variable psegsS : list Segment.
  Variable SYS_B : Z.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.

  #[local] Abbreviation cpre := (GzCallP.gz_call_pre psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S).

  Definition gz_call_pre_stores_stmt : Prop :=
    GzCallP.GZ_RHEAP_FRAME psegsS RHEAP -> GzCallP.GZ_RHEAP_BELOW RHEAP -> GzCallP.GZ_RPRES_STK psegsS rpresS ->
    GzCallP.GZ_RAUXV_FRAME psegsS rauxv_okS -> GzCallP.GZ_SCHED_FRAME psegsS sched_rep sched_fp ->
    GzCallP.GZ_SCHED_BELOW sched_fp -> GzCallP.GZ_RHEAP_HSTORE psegsS RHEAP -> GzCallP.GZ_RPRES_X psegsS rpresS ->
    GzCallP.GZ_RAUXV_HSTORE psegsS RHEAP rauxv_okS -> GzCallP.GZ_HEAP_APART_XSYS SYS_B RHEAP sched_fp RATPS ->
    GzDpostSeqP.GZ_RPRES_TRANS rpresS -> GzDpostSeqP.GZ_RPRES_WEAKEN rpresS ->
    GzCallP.GZ_PRELRO_RPRES SYS_B RHEAP rpresS sched_fp RATPS prelro0S -> GzCallP.GZ_RPRES_CLIENT psegsS rpresS rclientS ->
    GzCallP.GZ_TLS_CLIENT SYS_B sched_fp RATPS rclientS -> GzDpostSeqP.GZ_RHEAP_TLS RHEAP RATPS ->
    forall (D T D2 T2 : Z) (m m' : mem) (st : PState) (d : DS) (LB LBL : list block) (ra ra2 sp tp : word) (fc : bv 32)
      (lo B : Z) (W : Z -> Prop),
      cpre D T m st d LB LBL ra sp tp fc lo B -> 0 <= D ->
      (forall a, W a -> GzCallP.gz_in_blks (LB ++ LBL) a) ->
      (forall x : word, ~ W (bv_unsigned x) -> m' x = m x) -> Frame.wmono psegsS m m' -> mem_inv psegsS m' ->
      D2 <= D -> bv_unsigned ra2 mod 2 = 0 -> DState.d_alloc_n d + T2 < 2^31 ->
      cpre D2 T2 m' st d LB LBL ra2 sp tp fc lo B.

  Lemma gz_call_pre_stores : gz_call_pre_stores_stmt.
  Proof.
    intros RHF RHB RPS RXF SCF SCB RHH RPX RXH APX RTR RWK PRR RPC TLC TLS
      D T D2 T2 m m' st d LB LBL ra ra2 sp tp fc lo B W PRE HD0 HW HA WM MI HD Hra HT.
    pose proof PRE as PRE0. destruct PRE0 as [DP XP].
    pose proof DP as DP0. unfold GzCallP.gz_dpre in DP0. destruct DP0 as (RH & _ & _ & _ & _ & SY & _).
    destruct SY as (_ & ST & LO & MI0 & _).
    destruct XP as (Etp & _).
    assert (POST0 : GzCallP.gz_call_post psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                      sp tp LB LBL W lo m st d m LBL fc B).
    { eapply (GzDpostSeqP.gz_call_post_frame psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
                prelro0S RHF RHB RPS RXF SCF SCB D T m st d LB LBL ra sp tp fc lo B (bv_unsigned sp) m W PRE).
      - lia.
      - apply munch_refl.
      - apply wmono_refl.
      - exact MI0.
      - exact ST. }
    assert (POST : GzCallP.gz_call_post psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                     sp tp LB LBL W lo m st d m' LBL fc B).
    { eapply (GzDpostSeqP.gz_call_post_seq_w psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
                prelro0S RHH RHB RPX RXH SCF SCB APX RTR RWK
                D T m st d LB LBL ra sp sp tp fc fc lo B m m m' W W st d LBL PRE).
      - lia.
      - intros x _ _. reflexivity.
      - apply wmono_refl.
      - exact POST0.
      - intros x _ Hx. apply HA. intros Hw. exact (Hx (conj Hw (HW _ Hw))).
      - exact WM.
      - exact MI.
      - apply (stk_empty psegsS m' (bv_unsigned sp)).
        pose proof (bv_unsigned_in_range 64 sp) as R. change (bv_modulus 64) with (2 ^ 64) in R. lia.
      - intros a Ha. exact Ha. }
    assert (TLSOFF : forall i, 0 <= i < 8 -> ~ W (bv_unsigned tp - 48 + i)).
    { subst tp. exact (GzDpostSeqP.gz_tls_off_X RHEAP RATPS TLS st (LB ++ LBL) m W RH HW). }
    exact (GzDpostSeqP.gz_call_pre_next psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
             rclientS PRR RPC TLC D T D2 T2 m st d LB LBL ra ra2 sp tp fc lo B W st d m' LBL fc PRE POST HW TLSOFF
             HD Hra eq_refl eq_refl (Z.le_refl _) HT).
  Qed.
End GzCallStores.

 
Section GzCallStoresInst.
  Context {rc : runConstT}.

  Lemma gz_call_pre_storesU : forall (D T D2 T2 : Z) (m m' : mem) (st : PState) (d : DS) (LB LBL : list block)
      (ra ra2 sp tp : word) (fc : bv 32) (lo B : Z) (W : Z -> Prop),
    @GzCallP.gz_call_pre rc GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_lbl_relU
      GzCallConcU.gzc_sched_repU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U
      D T m st d LB LBL ra sp tp fc lo B -> 0 <= D ->
    (forall a, W a -> GzCallP.gz_in_blks (LB ++ LBL) a) ->
    (forall x : word, ~ W (bv_unsigned x) -> m' x = m x) -> Frame.wmono GzCallConcU.gzc_psegsU m m' ->
    mem_inv GzCallConcU.gzc_psegsU m' ->
    D2 <= D -> bv_unsigned ra2 mod 2 = 0 -> DState.d_alloc_n d + T2 < 2^31 ->
    @GzCallP.gz_call_pre rc GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_lbl_relU
      GzCallConcU.gzc_sched_repU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U
      D2 T2 m' st d LB LBL ra2 sp tp fc lo B.
  Proof.
    exact (gz_call_pre_stores GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU
             GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
             GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U GzCallConcU.gzc_rclientU
             GzCallConcU.gzc_rheap_frameU GzCallConcU.gzc_rheap_belowU GzCallConcU.gzc_rpres_stkU
             GzCallConcU.gzc_rauxv_frameU GzCallConcU.gzc_sched_frameU GzCallConcU.gzc_sched_belowU
             GzCallConcU.gzc_rheap_hstoreU GzCallConcU.gzc_rpres_xU GzCallConcU.gzc_rauxv_hstoreU
             GzCallConcU.gzc_heap_apart_xsysU GzCallConcU.gzc_rpres_transU GzCallConcU.gzc_rpres_weakenU
             GzCallConcU.gzc_prelro_rpresU GzCallConcU.gzc_rpres_clientU GzCallConcU.gzc_tls_clientU
             GzRpresLawsU.gz_rheap_tls_U).
  Qed.
End GzCallStoresInst.
