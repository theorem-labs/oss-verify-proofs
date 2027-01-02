(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzCallConcP GzDpostSeqP RMalloc_iface RMallocRep GzZrC0
  GzZrC1 GzZrC1b.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require GzRpresLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation PS := GzCallConcP.gzc_psegs.

Section ZeroPre.
  Context {rc : runConstT}.

  Lemma tls_off : forall (st : PState) (LB : list block) (m : mem) (X : Z -> Prop) (tp : word),
    RMalloc_iface.RHEAP st LB m -> tp = Z_to_bv 64 RMallocRep.RATP ->
    (forall a, X a -> GzCallP.gz_in_blks LB a) ->
    forall i, 0 <= i < 8 -> ~ X (bv_unsigned tp - 48 + i).
  Proof.
    intros st LB m X tp RH -> HX.
    exact (GzDpostSeqP.gz_tls_off_X _ _ GzRpresLawsP.gz_rheap_tls_P st LB m X RH HX).
  Qed.

  Lemma zpre_next : forall (D T D2 T2 : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (ra ra2 sp tp : word)
      (fc : bv 32) (lo B : Z) (X : Z -> Prop) (st' : PState) (d' : DS) (m' : mem) (LBL' : list block) (fc' : bv 32),
    GzZrC0.ZCPRE D T m st d LB LBL ra sp tp fc lo B ->
    GzZrC1.ZCPOSTC sp tp LB LBL X lo m st' d' m' LBL' fc' B ->
    (forall a, X a -> GzCallP.gz_in_blks (LB ++ LBL) a) ->
    D2 <= D -> bv_unsigned ra2 mod 2 = 0 ->
    DState.d_sched32 d' = DState.d_sched32 d -> DState.d_cfg d' = DState.d_cfg d ->
    DState.d_alloc_n d <= DState.d_alloc_n d' -> DState.d_alloc_n d' + T2 < 2^31 ->
    GzZrC0.ZCPRE D2 T2 m' st' d' LB LBL' ra2 sp tp fc' lo B.
  Proof.
    intros D T D2 T2 m st d LB LBL ra ra2 sp tp fc lo B X st' d' m' LBL' fc' PRE POST HX HD Hra Es Ec Ea Et.
    pose proof PRE as [DP XP]. destruct DP as (RH & _). destruct XP as (Etp & _).
    exact (GzDpostSeqP.gz_call_pre_next PS GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres
             GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok
             GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 GzCallConcP.gzc_rclient
             GzCallConcP.gzc_prelro_rpres GzCallConcP.gzc_rpres_client GzCallConcP.gzc_tls_client
             D T D2 T2 m st d LB LBL ra ra2 sp tp fc lo B X st' d' m' LBL' fc' PRE POST HX
             (tls_off st (LB ++ LBL) m X tp RH Etp HX) HD Hra Es Ec Ea Et).
  Qed.

  Lemma zpre_push : forall (Dz Tz D T : Z) (m m1 : mem) (st : PState) (d : DS) (LB LBL : list block)
      (ra ra' sp tp : word) (fc : bv 32) (lo B : Z),
    GzZrC0.ZCPRE Dz Tz m st d LB LBL ra sp tp fc lo B ->
    0 <= D -> D + 48 <= Dz -> 0 <= Tz -> DState.d_alloc_n d + T < 2^31 -> bv_unsigned ra' mod 2 = 0 ->
    Frame.munch [(bv_unsigned sp - 48, bv_unsigned sp)] m m1 -> Frame.wmono PS m m1 -> mem_inv PS m1 ->
    stk PS m1 lo (bv_unsigned sp - 48) ->
    GzZrC0.ZCPRE D T m1 st d LB LBL ra' (Z_to_bv 64 (bv_unsigned sp - 48)) tp fc lo B.
  Proof.
    intros Dz Tz D T m m1 st d LB LBL ra ra' sp tp fc lo B PRE HD0 HD HTz HT Hra MU WM MI ST.
    destruct (GzZrC1b.zcpre_mem Dz Tz m st d LB LBL ra sp tp fc lo B PRE) as (_ & _ & Hlo).
    pose proof (GzDpostSeqP.gz_call_pre_push PS GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP GzCallConcP.gzc_lbl_rel
                  GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP
                  GzCallConcP.gzc_prelro0 GzCallConcP.gzc_rheap_frame GzCallConcP.gzc_rauxv_frame
                  GzCallConcP.gzc_sched_frame GzCallConcP.gzc_sched_below GzCallConcP.gzc_prelro_frame
                  GzRpresLawsP.gz_tls_belowP
                  Dz Tz D 0 m m1 st d LB LBL ra ra' sp tp fc (bv_unsigned sp - 48) lo B PRE HD0 ltac:(lia) ltac:(lia)
                  ltac:(lia) ltac:(replace (bv_unsigned sp - (bv_unsigned sp - 48)) with 48 by lia; reflexivity)
                  ltac:(lia) Hra MU WM MI ST) as P1.
    apply (zpre_next D 0 D T m1 st d LB LBL ra' ra' _ tp fc lo B (fun _ => False) st d m1 LBL fc P1
             (GzZrC1b.cpost_refl D 0 m1 st d LB LBL ra' _ tp fc lo B (fun _ => False) P1 HD0)
             (fun a H => False_ind _ H) (Z.le_refl D) Hra eq_refl eq_refl (Z.le_refl _) HT).
  Qed.

  Lemma zpre_stores : forall (D T D2 T2 : Z) (m m' : mem) (st : PState) (d : DS) (LB LBL : list block)
      (ra ra2 sp tp : word) (fc : bv 32) (lo B : Z) (W : Z -> Prop),
    GzZrC0.ZCPRE D T m st d LB LBL ra sp tp fc lo B -> 0 <= D ->
    (forall a, W a -> GzCallP.gz_in_blks (LB ++ LBL) a) ->
    (forall x : word, ~ W (bv_unsigned x) -> m' x = m x) -> Frame.wmono PS m m' -> mem_inv PS m' ->
    D2 <= D -> bv_unsigned ra2 mod 2 = 0 -> DState.d_alloc_n d + T2 < 2^31 ->
    GzZrC0.ZCPRE D2 T2 m' st d LB LBL ra2 sp tp fc lo B.
  Proof.
    intros D T D2 T2 m m' st d LB LBL ra ra2 sp tp fc lo B W PRE HD0 HW HA WM MI HD Hra HT.
    pose proof (GzZrC1b.cpost_stores D T m st d LB LBL ra sp tp fc lo B W m st d LBL fc m' PRE HD0
                  (GzZrC1b.cpost_refl D T m st d LB LBL ra sp tp fc lo B W PRE HD0)
                  ltac:(intros x Hx; apply HA; intros Hw; exact (Hx (conj Hw (HW _ Hw)))) WM MI) as POST.
    exact (zpre_next D T D2 T2 m st d LB LBL ra ra2 sp tp fc lo B W st d m' LBL fc PRE POST HW HD Hra eq_refl eq_refl
             (Z.le_refl _) HT).
  Qed.

  Lemma zpost_wf : forall (D T : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (ra sp spk tp : word)
      (fc fc' : bv 32) (lo B : Z) (m1 m2 m' : mem) (Xk X : Z -> Prop) (st' : PState) (d' : DS) (LBL' : list block),
    GzZrC0.ZCPRE D T m st d LB LBL ra sp tp fc lo B ->
    bv_unsigned sp - D <= bv_unsigned spk <= bv_unsigned sp ->
    (forall x : word, ~ (bv_unsigned spk <= bv_unsigned x < bv_unsigned sp) -> ~ X (bv_unsigned x) -> m1 x = m x) ->
    Frame.wmono PS m m1 ->
    GzZrC1.ZCPOSTC spk tp LB LBL Xk lo m1 st' d' m2 LBL' fc' B ->
    (forall x : word, ~ (bv_unsigned spk <= bv_unsigned x < bv_unsigned sp) ->
       ~ (X (bv_unsigned x) /\ GzCallP.gz_in_blks (LB ++ LBL') (bv_unsigned x)) -> m' x = m2 x) ->
    Frame.wmono PS m2 m' -> mem_inv PS m' -> stk PS m' (bv_unsigned spk) (bv_unsigned sp) ->
    (forall a, Xk a -> X a \/ bv_unsigned spk <= a < bv_unsigned sp) ->
    GzZrC1.ZCPOSTC sp tp LB LBL X lo m st' d' m' LBL' fc' B.
  Proof.
    intros D T m st d LB LBL ra sp spk tp fc fc' lo B m1 m2 m' Xk X st' d' LBL' PRE HS HA1 WM1 POST HA2 WM2 MI ST HX.
    exact (GzDpostSeqP.gz_call_post_seq_wf PS GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres
             GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok
             GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0
             GzCallConcP.gzc_rheap_hstore GzCallConcP.gzc_rheap_below GzCallConcP.gzc_rpres_x
             GzCallConcP.gzc_rauxv_hstore GzCallConcP.gzc_sched_frame GzCallConcP.gzc_sched_below
             GzCallConcP.gzc_heap_apart_xsys GzCallConcP.gzc_rpres_trans GzCallConcP.gzc_rpres_weaken
             GzRpresLawsP.gz_rpres_shiftP
             D T m st d LB LBL ra sp spk tp fc fc' lo B m1 m2 m' Xk X st' d' LBL'
             PRE HS HA1 WM1 POST HA2 WM2 MI ST HX).
  Qed.
End ZeroPre.
