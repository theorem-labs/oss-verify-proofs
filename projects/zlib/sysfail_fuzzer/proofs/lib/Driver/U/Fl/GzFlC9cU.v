(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS LibBlkMap LibBlkMapKeep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzWriteS GzKeepSeqP GzFpResultP GzFpResultInstP GzBmapLawsInstP GzDpostSeqP GzOpenS GzFpKeepP GzBmapLawsP GzFlushPS5.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU GzRepsC AddrUS RMalloc_iface GzRpresFreshU GzFpResultU RMallocTree GzReadFrameU GzFlushSU5.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zr Require GzZrC0U GzZrC0bU GzZrC1U GzZrC1bU GzZrC9aU GzZrC9cU GzZrC9hU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Fl Require GzFlAU GzFlBU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseCalleeS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require USpPres GzRpresLawsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation PS := GzCallConcU.gzc_psegsU.
#[local] Notation Lof d LBL := (GzCallConcU.gzc_bmapU (DState.d_blocks d) LBL).
 
#[local] Abbreviation RHEAP_U := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP.
#[local] Abbreviation RCL_U := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rclient_addr.

 
Definition fr32 (j : list byte) (s1 s0 ra : word) : list cell := [CB 8 j; C8 s1; C8 s0; C8 ra].

Section FlushPush.
  Context {rc : runConstT}.

   
  Lemma zpre_push32 : forall (Dz Tz D T : Z) (m m1 : mem) (st : PState) (d : DS) (LB LBL : list block)
      (ra ra' sp tp : word) (fc : bv 32) (lo B : Z),
    GzZrC0U.ZCPRE Dz Tz m st d LB LBL ra sp tp fc lo B ->
    0 <= D -> D + 32 <= Dz -> 0 <= Tz -> DState.d_alloc_n d + T < 2^31 -> bv_unsigned ra' mod 2 = 0 ->
    Frame.munch [(bv_unsigned sp - 32, bv_unsigned sp)] m m1 -> Frame.wmono PS m m1 -> mem_inv PS m1 ->
    stk PS m1 lo (bv_unsigned sp - 32) ->
    GzZrC0U.ZCPRE D T m1 st d LB LBL ra' (Z_to_bv 64 (bv_unsigned sp - 32)) tp fc lo B.
  Proof.
    intros Dz Tz D T m m1 st d LB LBL ra ra' sp tp fc lo B PRE HD0 HD HTz HT Hra MU WM MI ST.
    destruct (GzZrC1bU.zcpre_mem Dz Tz m st d LB LBL ra sp tp fc lo B PRE) as (_ & _ & Hlo).
    pose proof (GzDpostSeqP.gz_call_pre_push PS GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_lbl_relU
                  GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU
                  GzCallConcU.gzc_prelro0U GzCallConcU.gzc_rheap_frameU GzCallConcU.gzc_rauxv_frameU
                  GzCallConcU.gzc_sched_frameU GzCallConcU.gzc_sched_belowU GzCallConcU.gzc_prelro_frameU
                  GzRpresLawsU.gz_tls_belowU
                  Dz Tz D 0 m m1 st d LB LBL ra ra' sp tp fc (bv_unsigned sp - 32) lo B PRE HD0 ltac:(lia) ltac:(lia)
                  ltac:(lia) ltac:(replace (bv_unsigned sp - (bv_unsigned sp - 32)) with 32 by lia; reflexivity)
                  ltac:(lia) Hra MU WM MI ST) as P1.
    apply (GzZrC9aU.zpre_next D 0 D T m1 st d LB LBL ra' ra' _ tp fc lo B (fun _ => False) st d m1 LBL fc P1
             (GzZrC1bU.cpost_refl D 0 m1 st d LB LBL ra' _ tp fc lo B (fun _ => False) P1 HD0)
             (fun a H => False_ind _ H) (Z.le_refl D) Hra eq_refl eq_refl (Z.le_refl _) HT).
  Qed.
End FlushPush.

Section FlushConc.
  Context {rc : runConstT}.
  Variables (Df Tf : Z).
  Variables (m0 : mem) (st0 : PState) (d0 : DS) (LB LBL0 : list block) (ra sp gp tp : word) (fc0 : bv 32) (lo B p : Z)
            (g0 : gzst) (s0 s1 : word) (j : list byte) (m1 : mem).
  Hypothesis PRE0 : GzZrC0U.ZCPRE Df Tf m0 st0 d0 LB LBL0 ra sp tp fc0 lo B.
  Hypothesis HDf : 32 <= Df.

  #[local] Notation spk := (Z_to_bv 64 (bv_unsigned sp + -32)).
  Definition Xe (a : Z) : Prop := gzfp (Lof d0 LBL0) p g0 a.
  Definition Fr (a : Z) : Prop :=
    ~ RCL_U (LB ++ LBL0) (bv_unsigned spk) a /\ ~ GzCallP.gz_in_blks LBL0 a.
  Definition Xc (a : Z) : Prop := Xe a \/ Fr a.

  Definition INVF (m : mem) (st : PState) (d : DS) (LBL : list block) (fc : bv 32) (g : gzst) : Prop :=
    (forall (D T : Z) (ra' : word), 0 <= D -> D + 32 <= Df -> 0 <= T -> DState.d_alloc_n d + T < 2^31 ->
       bv_unsigned ra' mod 2 = 0 -> GzZrC0U.ZCPRE D T m st d LB LBL ra' spk tp fc lo B)
    /\ GzZrC1U.ZCPOSTC spk tp LB LBL0 Xc lo m1 st d m LBL fc B
    /\ GzCallP.gz_bkeep d0 d LBL0 Xe
    /\ GzCallP.gz_lkeep GzCallConcU.gzc_bmapU d0 d LBL0 LBL
    /\ (forall a, gzfp (Lof d LBL) p g a -> Xe a \/ ~ GzCallP.gz_in_blks (LB ++ LBL0) a)
    /\ rw_cells PS m (bv_unsigned sp + -32) (fr32 j s1 s0 ra)
    /\ (forall a, p <= a < p + 248 -> GzCallP.gz_in_blks LBL a)
    /\ DState.d_alloc_n d0 <= DState.d_alloc_n d.

   
  Lemma pre0_facts : ATOP <= lo /\ lo <= bv_unsigned sp - Df /\ tp = Z_to_bv 64 GzCallConcU.gzc_RATPU
                     /\ bv_unsigned sp <= 2^47.
  Proof.
    destruct (GzZrC1bU.zcpre_mem Df Tf m0 st0 d0 LB LBL0 ra sp tp fc0 lo B PRE0) as (_ & _ & Hlo).
    pose proof PRE0 as [DP XP].
    destruct DP as (_ & _ & _ & _ & HSPB & _ & _ & _ & HAT & _). destruct XP as (Etp & _ & _ & _ & HB47 & _).
    split; [exact HAT|]. split; [exact Hlo|]. split; [exact Etp| lia].
  Qed.

  Lemma spk_val : bv_unsigned spk = bv_unsigned sp + -32.
  Proof.
    destruct pre0_facts as (HAT & Hlo & _ & HS). pose proof (@ATOP_lo rc) as AL.
    apply unsigned_lit. lia.
  Qed.

  Lemma heap_below : forall st (LBx : list block) m a, RHEAP_U st LBx m -> GzCallP.gz_in_blks LBx a ->
    a < bv_unsigned spk.
  Proof.
    intros st LBx m a RH (k & Hk & Ha).
    destruct (GzCallConcU.gzc_rheap_belowU st LBx m k RH Hk) as (_ & _ & H2).
    destruct pre0_facts as (HAT & Hlo & _ & _). rewrite spk_val. lia.
  Qed.

  Lemma xsys_below : forall a, GzCallP.gz_xsys GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_sched_fpU tp a -> a < ATOP.
  Proof.
    intros a H. destruct pre0_facts as (_ & _ & Etp & _).
    destruct H as [H|[H|H]].
    - apply (GzCallConcU.gzc_tsys_belowU a). left. exact H.
    - apply (GzCallConcU.gzc_tsys_belowU a). right. rewrite <- Etp. exact H.
    - exact (proj2 (GzCallConcU.gzc_sched_belowU a H)).
  Qed.

   
  Lemma frame_kept : forall (LBx : list block) (X : Z -> Prop) (m m' : mem),
    USpPres.rpres LBx (bv_unsigned spk) (fun a => X a \/ GzCallP.gz_xsys GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_sched_fpU tp a)
      m m' ->
    (forall a, X a -> a < bv_unsigned spk) ->
    rw_cells PS m (bv_unsigned sp + -32) (fr32 j s1 s0 ra) ->
    rw_cells PS m' (bv_unsigned sp + -32) (fr32 j s1 s0 ra).
  Proof.
    intros LBx X m m' RP HX FR.
    destruct pre0_facts as (HAT & Hlo & _ & HS). pose proof spk_val as Ek.
    pose proof (@ATOP_lo rc) as AL.
    refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocTree.rpres_except_rw_cells (fun a => a < bv_unsigned spk)
              m m' _ _ _ FR _).
    - intros a Ha Hn.
      exact (RP a Ha ltac:(left; lia) ltac:(intros [Hx|Hx]; [pose proof (HX a Hx); lia| pose proof (xsys_below a Hx); lia])).
    - intros a Ha. change (Z.of_nat (cells_size (fr32 j s1 s0 ra))) with 32 in Ha. lia.
  Qed.

   
  Lemma zwh_state_listed : forall m d (LBL : list block) g, GzZrC0U.ZWH m d LBL p g ->
    forall a, p <= a < p + 248 -> GzCallP.gz_in_blks LBL a.
  Proof. exact (GzZrC9cU.zwh_state_listed p). Qed.

   
  Lemma fp_listed : forall (d : DS) (LBL : list block) g a, (forall a, p <= a < p + 248 -> GzCallP.gz_in_blks LBL a) ->
    gzfp (Lof d LBL) p g a -> GzCallP.gz_in_blks LBL a.
  Proof.
    intros d LBL g a HS [Hp|(b & k & _ & _ & Ek & Ha)]; [exact (HS a Hp)|].
    exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Ek)| exact Ha].
  Qed.

  Lemma wa_val : forall a, 0 <= a < 2^64 -> bv_unsigned (wa a) = a.
  Proof. intros a Ha. unfold wa. apply unsigned_lit. lia. Qed.

   
  Variable ra1 : word.
  Hypothesis PRE1 : GzZrC0U.ZCPRE (Df - 32) 0 m1 st0 d0 LB LBL0 ra1 spk tp fc0 lo B.

  Lemma ids0 : List.NoDup (map fst (DState.d_blocks d0)) /\
               Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d0) (DState.d_blocks d0)
               /\ LibBlkMap.lbl_rel (DState.d_blocks d0) LBL0.
  Proof.
    pose proof PRE0 as [DP XP]. destruct DP as (_ & LR & ND & _). destruct XP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ID).
    destruct ID as [LT _]. auto.
  Qed.

   
  Lemma inv_mi : forall m st d LBL fc g, INVF m st d LBL fc g -> mem_inv PS m.
  Proof. intros m st d LBL fc g (_ & CP & _). destruct CP as [DP _]. destruct DP as (MI & _). exact MI. Qed.

  Lemma inv_heap : forall m st d LBL fc g, INVF m st d LBL fc g -> RHEAP_U st (LB ++ LBL) m.
  Proof. intros m st d LBL fc g (_ & CP & _). destruct CP as [DP _]. destruct DP as (_ & _ & _ & RH & _). exact RH. Qed.

  Lemma inv_ids : forall m st d LBL fc g, INVF m st d LBL fc g ->
    List.NoDup (map fst (DState.d_blocks d)) /\ Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d) (DState.d_blocks d).
  Proof. intros m st d LBL fc g (_ & CP & _). destruct CP as (_ & _ & ND & LT & _). auto. Qed.

  Lemma inv_lr : forall m st d LBL fc g, INVF m st d LBL fc g -> LibBlkMap.lbl_rel (DState.d_blocks d) LBL.
  Proof. intros m st d LBL fc g (_ & CP & _). destruct CP as [DP _]. destruct DP as (_ & _ & _ & _ & LR & _). exact LR. Qed.

  Lemma inv_pre : forall D T m st d LBL fc g ra', 0 <= D -> D + 32 <= Df -> 0 <= T -> INVF m st d LBL fc g ->
    DState.d_alloc_n d + T < 2^31 -> bv_unsigned ra' mod 2 = 0 -> GzZrC0U.ZCPRE D T m st d LB LBL ra' spk tp fc lo B.
  Proof. intros D T m st d LBL fc g ra' HD0 HD HT0 (P1 & _) HT Hra. exact (P1 D T ra' HD0 HD HT0 HT Hra). Qed.

   
  Lemma inv_post : forall m st d LBL fc m' st' d' LBL' fc' gc g2, INVF m st d LBL fc gc -> GzZrC0U.ZWH m d LBL p gc ->
    GzZrC1U.ZCPOSTC spk tp LB LBL (gzfp (Lof d LBL) p gc) lo m st' d' m' LBL' fc' B ->
    GzCallP.gz_bkeep d d' LBL (gzfp (Lof d LBL) p gc) -> GzCallP.gz_lkeep GzCallConcU.gzc_bmapU d d' LBL LBL' ->
    GzKeepSeqP.gz_oldkeep d d' ->
    GzZrC0U.ZWH m' d' LBL' p g2 -> gz_self g2 = gz_self gc ->
    (forall b, In b (gz_blks g2) -> In b (gz_blks gc) \/ DState.d_alloc_n d <= Z.of_N b) ->
    DState.d_sched32 d' = DState.d_sched32 d -> DState.d_cfg d' = DState.d_cfg d ->
    DState.d_alloc_n d <= DState.d_alloc_n d' ->
    INVF m' st' d' LBL' fc' g2.
  Proof.
    intros m st d LBL fc m' st' d' LBL' fc' gc g2 INV HWc CP BK LK OK HW2 Eself BREL Esc Ecf AM.
    pose proof (inv_heap m st d LBL fc gc INV) as RH.
    pose proof (inv_lr m st d LBL fc gc INV) as R1.
    destruct (inv_ids m st d LBL fc gc INV) as (ND1 & LT1).
    destruct ids0 as (_ & LT0 & R0).
    destruct INV as (P1 & CPc & BK0 & LK0 & FP & FR & SB & AN).
    set (X2 := gzfp (Lof d LBL) p gc) in *.
    assert (X2in : forall a, X2 a -> GzCallP.gz_in_blks (LB ++ LBL) a)
      by (intros a Ha; exact (GzZrC9cU.in_blks_app_l LB LBL a (fp_listed d LBL gc a SB Ha))).
    assert (X2b : forall a, X2 a -> a < bv_unsigned spk)
      by (intros a Ha; exact (heap_below st (LB ++ LBL) m a RH (X2in a Ha))).
    pose proof CPc as CPc0. destruct CPc0 as [DPc _].
    destruct DPc as (_ & _ & _ & _ & _ & _ & _ & _ & _ & LVc).
    pose proof CP as CP0. destruct CP0 as [DP2 [_ [ND2 _]]].
    destruct DP2 as (_ & _ & _ & RH2 & LR2 & RP2 & _ & _ & _ & LV2).
    assert (X2Xc : forall a, X2 a -> Xc a).
    { intros a Ha. destruct (FP a Ha) as [He|Hn]; [left; exact He| right].
      split.
      - exact (GzRpresFreshU.gz_rclient_freshU st (LB ++ LBL0) (LB ++ LBL) m (bv_unsigned spk) a RH (X2in a Ha) Hn (X2b a Ha)).
      - intros HL. apply Hn. exact (GzZrC9cU.in_blks_app_l LB LBL0 a HL). }
    refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).
    -  
      intros D T ra' HD0 HD HT0 HT Hra.
      exact (GzZrC9aU.zpre_next (Df - 32) 0 D T m st d LB LBL ra' ra' spk tp fc lo B X2 st' d' m' LBL' fc'
               (P1 (Df - 32) 0 ra' ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hra) CP X2in ltac:(lia) Hra Esc Ecf AM HT).
    -  
      apply (GzZrC1U.cpost_shrink spk tp LB LBL0 LBL' Xc X2 lo B m1 m' st' d' fc'
               (GzZrC1U.cpost_trans spk tp LB LBL0 LBL LBL' Xc X2 lo B m1 m m' st st' d d' fc fc' CPc CP)).
      intros a Ha. left. exact (X2Xc a Ha).
    -  
      intros x e L0. destruct (BK0 x e L0) as [Ld|HX]; [| right; exact HX].
      destruct (BK x e Ld) as [Ld'|HX2]; [left; exact Ld'| right].
      intros k Hk Eid a Ha.
      destruct (LVc k Hk) as [HkL|HXc].
      + destruct (FP a (HX2 k HkL Eid a Ha)) as [He|Hn]; [exact He|].
        exfalso. apply Hn. exists k. split; [apply in_or_app; right; exact Hk| exact Ha].
      + destruct (HXc a Ha) as [He|[_ HnL]]; [exact He|].
        exfalso. apply HnL. exists k. split; [exact Hk| exact Ha].
    -  
      assert (NDL1 : List.NoDup (map blk_id LBL)).
      { pose proof (GzBmapLawsInstP.rheap_nodup_U st (LB ++ LBL) m RH) as NDA.
        rewrite map_app in NDA. exact (NoDup_app_remove_l _ _ NDA). }
      exact (GzKeepSeqP.gz_lkeep_trans d0 d d' LBL0 LBL LBL' LK0 LK OK LT0 AN R0 R1 NDL1).
    -  
      intros a Ha.
      destruct (GzFpResultU.gz_fp_keepU st' d d' LB LBL LBL' m' p gc g2 X2 RH2 R1 ND1 LR2 ND2 LV2 BK (conj LT1 ND1)
                  Eself BREL a Ha) as [H1|[H1|H1]].
      + exact (FP a H1).
      + exact (FP a H1).
      + destruct (GzFpResultInstP.in_blks_dec (LB ++ LBL0) a) as [(k0 & Hk0 & Ha0)|Hn]; [| right; exact Hn].
        apply in_app_or in Hk0. destruct Hk0 as [Hk0|Hk0].
        * exfalso. apply H1. exists k0. split; [apply in_or_app; left; exact Hk0| exact Ha0].
        * destruct (LVc k0 Hk0) as [HkL|HXc].
          -- exfalso. apply H1. exists k0. split; [apply in_or_app; right; exact HkL| exact Ha0].
          -- destruct (HXc a Ha0) as [He|[_ HnL]]; [left; exact He|].
             exfalso. apply HnL. exists k0. split; [exact Hk0| exact Ha0].
    -  
      exact (frame_kept (LB ++ LBL) X2 m m' RP2 X2b FR).
    -  
      exact (zwh_state_listed m' d' LBL' g2 HW2).
    - lia.
  Qed.

   
  Hypothesis HTf : 0 <= Tf.
  Hypothesis MU1 : Frame.munch [(bv_unsigned sp - 32, bv_unsigned sp)] m0 m1.
  Hypothesis WM1 : Frame.wmono PS m0 m1.

  Lemma inv_init : GzZrC0U.ZWH m0 d0 LBL0 p g0 -> mem_inv PS m1 -> stk PS m1 lo (bv_unsigned sp + -32) ->
    rw_cells PS m1 (bv_unsigned sp + -32) (fr32 j s1 s0 ra) ->
    INVF m1 st0 d0 LBL0 fc0 g0 /\ GzZrC0U.ZWH m1 d0 LBL0 p g0.
  Proof.
    intros HW0 MI1 ST1 FR1.
    pose proof PRE0 as [DP _]. destruct DP as (RH0 & _).
    destruct pre0_facts as (HAT & Hlo & _ & HS). pose proof spk_val as Ek.
    split.
    - refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj FR1 (conj (zwh_state_listed m0 d0 LBL0 g0 HW0) _))))))).
      + intros D T ra' HD0 HD HT0 HT Hra.
        replace (bv_unsigned sp + -32) with (bv_unsigned sp - 32) by lia.
        exact (zpre_push32 Df Tf D T m0 m1 st0 d0 LB LBL0 ra ra' sp tp fc0 lo B PRE0 HD0 HD HTf HT Hra MU1 WM1 MI1
                 ltac:(replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) by lia; exact ST1)).
      + exact (GzZrC1bU.cpost_refl (Df - 32) 0 m1 st0 d0 LB LBL0 ra1 spk tp fc0 lo B Xc PRE1 ltac:(lia)).
      + intros x e L. left. exact L.
      + intros x e k _ _ Ekx. exact (LibBlkMap.bmap_In _ _ _ _ Ekx).
      + intros a Ha. left. exact Ha.
      + lia.
    - apply (GzZrC9cU.zwh_agree p m0 m1 d0 LBL0 g0 HW0 WM1).
      intros a Ha.
      destruct (fp_listed d0 LBL0 g0 a (zwh_state_listed m0 d0 LBL0 g0 HW0) Ha) as (k & Hk & Hka).
      destruct (GzCallConcU.gzc_rheap_belowU st0 (LB ++ LBL0) m0 k RH0 ltac:(apply in_or_app; right; exact Hk))
        as (H0 & _ & H2).
      pose proof (@ATOP_hi rc) as AH. pose proof (@ATOP_lo rc) as AL.
      apply MU1. rewrite (wa_val a ltac:(lia)). cbn [outside]. split; [lia| exact I].
  Qed.

   
  Lemma inv_err : forall (st2 : PState) (d2 : DS) (m2 : mem) (LBL2 : list block) (fc2 : bv 32),
    INVF m1 st0 d0 LBL0 fc0 g0 -> GzZrC0U.ZWH m1 d0 LBL0 p g0 ->
    GzZrC1U.ZCPOSTC spk tp LB LBL0 (GzOpenS.gz_error_x (Lof d0 LBL0) p g0) lo m1 st2 d2 m2 LBL2 fc2 B ->
    GzCloseCalleeS.freed_post GzCallConcU.gzc_bmapU d0 d2 LBL0 LBL2 (GzCloseCalleeS.msg_frees g0) ->
    rw_cells PS m2 (p + 120) [c4 0] -> rw_cells PS m2 (p + 128) [c8 0] ->
    INVF m2 st2 d2 LBL2 fc2 (GzFlAU.gz_err0U g0) /\ GzZrC0U.ZWH m2 d2 LBL2 p (GzFlAU.gz_err0U g0).
  Proof.
    intros st2 d2 m2 LBL2 fc2 INV HW1 CP FPOST N120 N128.
    pose proof (inv_heap m1 st0 d0 LBL0 fc0 g0 INV) as RH.
    pose proof (inv_lr m1 st0 d0 LBL0 fc0 g0 INV) as R1.
    destruct (inv_ids m1 st0 d0 LBL0 fc0 g0 INV) as (ND1 & LT1).
    destruct INV as (P1 & CPc & BK0 & LK0 & FP0 & FR & SB & AN).
    destruct FPOST as (FE & FL & FK & FM).
    set (F := GzCloseCalleeS.msg_frees g0) in *.
    set (W := GzOpenS.gz_error_x (Lof d0 LBL0) p g0) in *.
    destruct pre0_facts as (HAT & Hlo & Etp & HS).
    pose proof HW1 as (Hmd & Hrep & Hhv & Hwh & HIH).
    destruct (GzFlAU.gzrep_fieldsCU m1 (Lof d0 LBL0) p g0 Hrep) as (pa & ma & ia & oa & _ & _ & _ & Hs & _ & Hap).
    destruct HIH as (NDg & HIN & HINJ).
    pose proof (proj1 (NoDup_ListNoDup _) NDg) as NDg'.
     
    assert (Esc : DState.d_sched32 d2 = DState.d_sched32 d0) by (rewrite FE; reflexivity).
    assert (Ecf : DState.d_cfg d2 = DState.d_cfg d0) by (rewrite FE; reflexivity).
    assert (Eal : DState.d_alloc_n d2 = DState.d_alloc_n d0) by (rewrite FE; reflexivity).
     
    assert (FREE : forall x, In x F -> gz_msg_freed g0 = Some x).
    { intros x Hx. unfold F, GzCloseCalleeS.msg_frees in Hx.
      destruct (gz_msg_freed g0) as [b|]; [destruct Hx as [<-|[]]; reflexivity| destruct Hx]. }
    assert (LKF : forall x, ~ In x F -> ZHooksD.blk_lookup x (DState.d_blocks d2) = ZHooksD.blk_lookup x (DState.d_blocks d0)).
    { intros x Hx. rewrite (FL x). destruct (existsb (N.eqb x) F) eqn:E; [| reflexivity].
      exfalso. apply Hx. apply existsb_exists in E. destruct E as (y & Hy & Ey). apply N.eqb_eq in Ey. subst y. exact Hy. }
    assert (LKF0 : forall x, In x F -> ZHooksD.blk_lookup x (DState.d_blocks d2) = None).
    { intros x Hx. rewrite (FL x). replace (existsb (N.eqb x) F) with true; [reflexivity|].
      symmetry. apply existsb_exists. exists x. split; [exact Hx| apply N.eqb_refl]. }
    assert (MSGOWN : forall b, gz_msg_freed g0 = Some b -> In b (gz_owned g0)).
    { intros b Hb. unfold gz_msg_freed in Hb. destruct (gz_msg g0) as [|bm sm] eqn:EM; [discriminate|].
      destruct (gz_err g0 =? Z_MEM_ERROR); [discriminate|]. injection Hb as <-. exact (in_owned_msg g0 bm sm EM). }
    assert (OWNB : forall b, In b (gz_owned g0) -> In b (gz_blks g0)).
    { intros b H. change (gz_blks g0) with (gz_self g0 :: gz_owned g0). right. exact H. }
     
    assert (WXe : forall a, W a -> Xe a).
    { intros a [Ha|[Ha|(b & Hb & (b0 & k & [<-|[]] & Lk & Hka))]].
      - left. lia.
      - left. lia.
      - right. exists b, k. split; [exact (OWNB b (MSGOWN b Hb))|].
        split; [exact (owned_not_self (Lof d0 LBL0) g0 p b Hap Hs (MSGOWN b Hb))|]. split; [exact Lk| exact Hka]. }
    assert (Win : forall a, W a -> GzCallP.gz_in_blks (LB ++ LBL0) a)
      by (intros a Ha; exact (GzZrC9cU.in_blks_app_l LB LBL0 a (fp_listed d0 LBL0 g0 a SB (WXe a Ha)))).
    assert (Wb : forall a, W a -> a < bv_unsigned spk)
      by (intros a Ha; exact (heap_below st0 (LB ++ LBL0) m1 a RH (Win a Ha))).
    pose proof CP as CP0. destruct CP0 as [DP2 [_ [ND2 _]]].
    destruct DP2 as (_ & _ & _ & RH2 & LR2 & RP2 & _ & _ & _ & LV2).
    assert (NDL0 : List.NoDup (map blk_id LBL0)).
    { pose proof (GzBmapLawsInstP.rheap_nodup_U st0 (LB ++ LBL0) m1 RH) as NDA.
      rewrite map_app in NDA. exact (NoDup_app_remove_l _ _ NDA). }
     
    assert (NFG1 : forall b, In b (gz_blks (GzFlAU.gz_err0U g0)) -> In b (gz_blks g0) /\ ~ In b F).
    { intros b Hb. destruct (GzFpKeepP.err0_blks g0 None b NDg' Hb) as (Hb0 & NF). split; [exact Hb0|].
      intros HF. apply NF. exact (FREE b HF). }
    assert (MK : forall b, In b (gz_blks (GzFlAU.gz_err0U g0)) -> Lof d2 LBL2 b = Lof d0 LBL0 b).
    { intros b Hb. destruct (NFG1 b Hb) as (Hb0 & NF). destruct (HIN b Hb0) as (k & Ek & Ik).
      rewrite Ek. exact (FM b k NF Ek). }
     
    assert (AG : forall a, gzfp (Lof d0 LBL0) p (gz_set_msg GzNoMsg g0) a -> ~ (p + 120 <= a < p + 124) ->
                 ~ (p + 128 <= a < p + 136) -> m2 (wa a) = m1 (wa a)).
    { intros a Ha H1 H2.
      assert (Hin : GzCallP.gz_in_blks (LB ++ LBL0) a).
      { destruct Ha as [Hp|(b & k & Hb & Hns & Lk & Hka)].
        - exact (GzZrC9cU.in_blks_app_l LB LBL0 a (SB a Hp)).
        - exists k. split; [apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ Lk)| exact Hka]. }
      assert (HnW : ~ W a).
      { intros [Hc|[Hc|(b & Hb & (b0 & k & [<-|[]] & Lk & Hka))]]; [lia| lia|].
        destruct Ha as [Hp|(b' & k' & Hb' & Hns & Lk' & Hka')].
        - destruct (Hap b k (MSGOWN b Hb) Lk); lia.
        - assert (Ho' : In b' (gz_owned (gz_set_msg GzNoMsg g0))).
          { change (gz_blks (gz_set_msg GzNoMsg g0)) with (gz_self g0 :: gz_owned (gz_set_msg GzNoMsg g0)) in Hb'.
            destruct Hb' as [E|Hb']; [exfalso; apply Hns; symmetry; exact E| exact Hb']. }
          assert (Hb1 : In b' (gz_blks (GzFlAU.gz_err0U g0))).
          { rewrite GzFlAU.gz_err0U_eq.
            change (gz_blks (gz_set_msg GzNoMsg (gz_set_err 0 g0))) with (gz_self g0 :: gz_owned (gz_set_msg GzNoMsg g0)).
            right. exact Ho'. }
          destruct (GzFpKeepP.err0_blks g0 None b' NDg' Hb1) as (Hb0' & NF').
          assert (NE : b' <> b) by (intros E; subst b'; exact (NF' Hb)).
          assert (NEid : blk_id k' <> blk_id k).
          { intros Eid. apply NE. exact (HINJ b' b k' k Hb0' (OWNB b (MSGOWN b Hb)) Lk' Lk Eid). }
          destruct (GzCallConcU.gzc_rheap_disjU st0 (LB ++ LBL0) m1 k' k RH
                      ltac:(apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ Lk'))
                      ltac:(apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ Lk)) NEid); lia. }
      destruct Hin as (k0 & Hk0 & Ha0).
      destruct (GzCallConcU.gzc_rheap_belowU st0 (LB ++ LBL0) m1 k0 RH Hk0) as (B0 & _ & B2).
      pose proof (@ATOP_hi rc) as AH.
      destruct (GzCallConcU.gzc_rpres_blkU (LB ++ LBL0) (bv_unsigned spk)
                  (fun a => W a \/ GzCallP.gz_xsys GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_sched_fpU tp a) m1 m2 a RP2
                  ltac:(lia) (ex_intro _ k0 (conj Hk0 Ha0))) as [E _]; [| exact E].
      intros [Hw|Hx]; [exact (HnW Hw)|].
      rewrite Etp in Hx. exact (GzCallConcU.gzc_heap_apart_xsysU st0 _ m1 a RH (ex_intro _ k0 (conj Hk0 Ha0)) Hx). }
    pose proof (GzFlBU.zwh_err0U m1 m2 d0 d2 LBL0 LBL2 p g0 HW1 MK AG N120 N128) as HW2.
    pose proof HW2 as (_ & _ & _ & _ & HIH2).
    assert (LK2 : GzCallP.gz_lkeep GzCallConcU.gzc_bmapU d0 d2 LBL0 LBL2).
    { intros x e k Ld0 Ld2 Bk.
      apply (FK k (LibBlkMap.bmap_In _ _ _ _ Bk)).
      intros b Hb Eb.
      assert (Exb : x = b) by exact (GzFpResultInstP.bmap_inj (DState.d_blocks d0) LBL0 x b k R1 ND1 NDL0 Bk Eb).
      subst b. rewrite (LKF0 x Hb) in Ld2. discriminate. }
    assert (KP : forall (x : N) (e : bptr * Z), ZHooksD.blk_lookup x (DState.d_blocks d0) = Some e ->
                 gz_msg_freed g0 <> Some x -> ZHooksD.blk_lookup x (DState.d_blocks d2) = Some e).
    { intros x e L0 NF. rewrite (LKF x); [exact L0|]. intros HF. apply NF. exact (FREE x HF). }
    assert (FP2 : forall a, gzfp (Lof d2 LBL2) p (GzFlAU.gz_err0U g0) a -> Xe a).
    { intros a Ha.
      exact (GzFpKeepP.gzfp_keep_err0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP LibBlkMap.lbl_rel
               LibBlkMap.bmap GzBmapLawsInstP.bmap_lookup_inst GzBmapLawsInstP.rheap_nodup_U
               d0 d2 LB LBL0 LBL2 st2 m2 p g0 None a R1 LR2 RH2 (conj NDg (conj HIN HINJ)) HIH2 LK2 KP Ha). }
    assert (BK2 : GzCallP.gz_bkeep d0 d2 LBL0 Xe).
    { intros x e L0.
      destruct (in_dec N.eq_dec x F) as [HF|HF].
      - right. intros k Hk Eid a Ha.
        pose proof (FREE x HF) as Fx.
        destruct (HIN x (OWNB x (MSGOWN x Fx))) as (km & Ekm & Ikm).
        pose proof (GzBmapLawsInstP.bmap_lookup_inst _ _ _ _ R1 Ekm) as Lm. rewrite L0 in Lm.
        injection Lm as Ee. subst e. cbn [fst] in Eid.
        assert (Ekk : k = km) by exact (GzFpResultInstP.nodup_map_eq blk_id LBL0 k km NDL0 Hk Ikm Eid).
        subst k. right. exists x, km. split; [exact (OWNB x (MSGOWN x Fx))|].
        split; [exact (owned_not_self (Lof d0 LBL0) g0 p x Hap Hs (MSGOWN x Fx))|]. split; [exact Ekm| exact Ha].
      - left. rewrite (LKF x HF). exact L0. }
    split; [| exact HW2].
    refine (conj _ (conj _ (conj BK2 (conj LK2 (conj _ (conj _ (conj _ _))))))).
    - intros D T ra' HD0 HD HT0 HT Hra.
      exact (GzZrC9aU.zpre_next (Df - 32) 0 D T m1 st0 d0 LB LBL0 ra' ra' spk tp fc0 lo B W st2 d2 m2 LBL2 fc2
               (P1 (Df - 32) 0 ra' ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hra) CP Win ltac:(lia) Hra Esc Ecf
               ltac:(lia) HT).
    - apply (GzZrC1U.cpost_shrink spk tp LB LBL0 LBL2 Xc W lo B m1 m2 st2 d2 fc2
               (GzZrC1U.cpost_trans spk tp LB LBL0 LBL0 LBL2 Xc W lo B m1 m1 m2 st0 st2 d0 d2 fc0 fc2 CPc CP)).
      intros a Ha. left. unfold Xc. left. exact (WXe a Ha).
    - intros a Ha. left. exact (FP2 a Ha).
    - exact (frame_kept (LB ++ LBL0) W m1 m2 RP2 Wb FR).
    - exact (zwh_state_listed m2 d2 LBL2 (GzFlAU.gz_err0U g0) HW2).
    - lia.
  Qed.

   
  Variables (s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word).
  Lemma inv_exit : forall (r : Z) (gF : gzst) (mF : mem) (stF : PState) (dF : DS) (LBLF : list block) (fcF : bv 32)
      (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word),
    INVF mF stF dF LBLF fcF gF -> GzZrC0U.ZWH mF dF LBLF p gF ->
    GzFlushPS5.gzflush_post PS GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU
      GzCallConcU.gzc_bmapU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 d0 LB LBL0 lo p g0 m0 B
      ((r, gF), dF) stF
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F' (ret_pc ra) fcF None mF (seg_rom PS)).
  Proof.
    intros r gF mF stF dF LBLF fcF t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' INV HW.
    destruct INV as (_ & CP & BK & LK & _ & FR & _).
    destruct pre0_facts as (HAT & Hlo & Etp & HS).
    pose proof (@ATOP_lo rc) as AL.
    pose proof spk_val as Ek.
    pose proof CP as CP0. destruct CP0 as [DPF _]. destruct DPF as (MIF & STF & _).
    unfold GzFlushPS5.gzflush_post. cbv beta iota.
    exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F', fcF, mF, LBLF.
    split; [reflexivity|].
    destruct HW as (Hmd & Hrep & Hhv & Hwh & HIH).
    split.
    - apply (GzZrC9aU.zpost_wf Df Tf m0 st0 d0 LB LBL0 ra sp spk tp fc0 fcF lo B m1 mF mF Xe Xe stF dF LBLF PRE0).
      + rewrite Ek. lia.
      + intros x Hx _. apply MU1. cbn [outside]. rewrite Ek in Hx. split; [lia| exact I].
      + exact WM1.
      + exact (GzZrC1U.cpost_shrink spk tp LB LBL0 LBLF Xe Fr lo B m1 mF stF dF fcF CP (fun a Ha => or_intror Ha)).
      + intros x _ _. reflexivity.
      + apply wmono_refl.
      + exact MIF.
      + rewrite Ek. pose proof (Frame.stk_of_rw_cells _ _ _ _ FR) as STK.
        cbn [fr32 cells_size csize] in STK.
        replace (bv_unsigned sp + -32 + Z.of_nat (8 + (8 + (8 + (8 + 0))))) with (bv_unsigned sp) in STK by lia.
        exact STK.
      + intros a Ha. left. exact Ha.
    - split; [exact Hrep|]. split; [exact HIH|].
      split; [intros HR; rewrite Hmd in HR; unfold GZ_WRITE, GZ_READ in HR; lia|].
      intros _. split; [exact Hhv| exact Hwh].
  Qed.
End FlushConc.
