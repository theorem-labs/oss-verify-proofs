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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzWriteS GzRpresFreshP GzKeepSeqP GzFpResultP GzFpResultInstP GzBmapLawsInstP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU GzRepsC AddrUS RMalloc_iface RMallocTree GzReadFrameHU GzRpresFreshU GzFpResultU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zr Require GzZrW2U GzZrC0U GzZrC0bU GzZrC1U GzZrC1bU GzZrC9aU GzZrC9bU GzZrC9hU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation PS := GzCallConcU.gzc_psegsU.
#[local] Notation Lof d LBL := (GzCallConcU.gzc_bmapU (DState.d_blocks d) LBL).
 
#[local] Abbreviation RHEAPU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP.
#[local] Abbreviation RCLU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rclient_addr.

 
Lemma gzfp_ext : forall (L : N -> option block) p g g' a, gz_blks g' = gz_blks g -> gz_self g' = gz_self g ->
  gzfp L p g' a -> gzfp L p g a.
Proof. intros L p g g' a Eb Es H. unfold gzfp in *. rewrite Eb, Es in H. exact H. Qed.

Lemma set_in_blks : forall g b s s', gz_in g = Some (b, s) -> gz_blks (gz_set_in (Some (b, s')) g) = gz_blks g.
Proof. intros g b s s' E. unfold gz_blks. cbn [gz_set_in gz_in gz_out gz_msg gz_strm gz_self]. rewrite E. reflexivity. Qed.

Lemma in_blks_app_l : forall (L1 L2 : list block) a, GzCallP.gz_in_blks L2 a -> GzCallP.gz_in_blks (L1 ++ L2) a.
Proof. intros L1 L2 a (k & Hk & Ha). exists k. split; [apply in_or_app; right; exact Hk| exact Ha]. Qed.

Section ZeroConc.
  Context {rc : runConstT}.
  Variables (Dz Tz : Z).
  Variables (m0 : mem) (st0 : PState) (d0 : DS) (LB LBL0 : list block) (ra sp gp tp : word) (fc0 : bv 32) (lo B p : Z)
            (g0 : gzst) (s0 s1 s2 s3 : word) (j : list byte) (m1 : mem).
  Hypothesis PRE0 : GzZrC0U.ZCPRE Dz Tz m0 st0 d0 LB LBL0 ra sp tp fc0 lo B.
  Hypothesis HDz : 48 <= Dz.

  #[local] Notation spk := (Z_to_bv 64 (bv_unsigned sp + -48)).
  Definition Xe (a : Z) : Prop := gzfp (Lof d0 LBL0) p g0 a.
  Definition Fr (a : Z) : Prop :=
    ~ RCLU (LB ++ LBL0) (bv_unsigned spk) a /\ ~ GzCallP.gz_in_blks LBL0 a.
  Definition Xc (a : Z) : Prop := Xe a \/ Fr a.

  Definition INVC (m : mem) (st : PState) (d : DS) (LBL : list block) (fc : bv 32) (g : gzst) : Prop :=
    (forall (D T : Z) (ra' : word), 0 <= D -> D + 48 <= Dz -> 0 <= T -> DState.d_alloc_n d + T < 2^31 ->
       bv_unsigned ra' mod 2 = 0 -> GzZrC0U.ZCPRE D T m st d LB LBL ra' spk tp fc lo B)
    /\ GzZrC1U.ZCPOSTC spk tp LB LBL0 Xc lo m1 st d m LBL fc B
    /\ GzCallP.gz_bkeep d0 d LBL0 Xe
    /\ GzCallP.gz_lkeep GzCallConcU.gzc_bmapU d0 d LBL0 LBL
    /\ (forall a, gzfp (Lof d LBL) p g a -> Xe a \/ ~ GzCallP.gz_in_blks (LB ++ LBL0) a)
    /\ rw_cells PS m (bv_unsigned sp + -48) (GzZrW2U.zfr j s3 s2 s1 s0 ra)
    /\ (forall a, p <= a < p + 248 -> GzCallP.gz_in_blks LBL a)
    /\ DState.d_alloc_n d0 <= DState.d_alloc_n d.

   
  Lemma pre0_facts : ATOP <= lo /\ lo <= bv_unsigned sp - Dz /\ tp = Z_to_bv 64 GzCallConcU.gzc_RATPU
                     /\ bv_unsigned sp <= 2^47.
  Proof.
    destruct (GzZrC1bU.zcpre_mem Dz Tz m0 st0 d0 LB LBL0 ra sp tp fc0 lo B PRE0) as (_ & _ & Hlo).
    pose proof PRE0 as [DP XP].
    destruct DP as (_ & _ & _ & _ & HSPB & _ & _ & _ & HAT & _). destruct XP as (Etp & _ & _ & _ & HB47 & _).
    split; [exact HAT|]. split; [exact Hlo|]. split; [exact Etp| lia].
  Qed.

  Lemma spk_val : bv_unsigned spk = bv_unsigned sp + -48.
  Proof.
    destruct pre0_facts as (HAT & Hlo & _ & HS). pose proof (@ATOP_lo rc) as AL.
    apply unsigned_lit. lia.
  Qed.

  Lemma heap_below : forall st (LBx : list block) m a, RHEAPU st LBx m -> GzCallP.gz_in_blks LBx a ->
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
    rw_cells PS m (bv_unsigned sp + -48) (GzZrW2U.zfr j s3 s2 s1 s0 ra) ->
    rw_cells PS m' (bv_unsigned sp + -48) (GzZrW2U.zfr j s3 s2 s1 s0 ra).
  Proof.
    intros LBx X m m' RP HX FR.
    destruct pre0_facts as (HAT & Hlo & _ & HS). pose proof spk_val as Ek.
    pose proof (@ATOP_lo rc) as AL.
    refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocTree.rpres_except_rw_cells (fun a => a < bv_unsigned spk)
              m m' _ _ _ FR _).
    - intros a Ha Hn.
      exact (RP a Ha ltac:(left; lia) ltac:(intros [Hx|Hx]; [pose proof (HX a Hx); lia| pose proof (xsys_below a Hx); lia])).
    - intros a Ha. change (Z.of_nat (cells_size (GzZrW2U.zfr j s3 s2 s1 s0 ra))) with 48 in Ha. lia.
  Qed.

   
  Lemma zwh_state_listed : forall m d (LBL : list block) g, GzZrC0U.ZWH m d LBL p g ->
    forall a, p <= a < p + 248 -> GzCallP.gz_in_blks LBL a.
  Proof.
    intros m d LBL g HW a Ha.
    pose proof HW as (_ & Hrep & _ & _ & HIH).
    destruct Hrep as (pa & ma & ia & oa & nx & st' & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                      HS & _).
    destruct HS as (k & Ek & Eka & Hks).
    destruct HIH as (_ & HIN & _).
    destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k' & Ek' & Ik').
    rewrite Ek in Ek'. injection Ek' as <-.
    exists k. split; [exact Ik'| lia].
  Qed.

   
  Lemma fp_listed : forall (d : DS) (LBL : list block) g a, (forall a, p <= a < p + 248 -> GzCallP.gz_in_blks LBL a) ->
    gzfp (Lof d LBL) p g a -> GzCallP.gz_in_blks LBL a.
  Proof.
    intros d LBL g a HS [Hp|(b & k & _ & _ & Ek & Ha)]; [exact (HS a Hp)|].
    exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Ek)| exact Ha].
  Qed.

  Lemma wa_val : forall a, 0 <= a < 2^64 -> bv_unsigned (wa a) = a.
  Proof. intros a Ha. unfold wa. apply unsigned_lit. lia. Qed.

   
  Lemma frame_store : forall (m m' : mem) (W : Z -> Prop), Frame.wmono PS m m' ->
    (forall x : word, ~ W (bv_unsigned x) -> m' x = m x) -> (forall a, W a -> a < bv_unsigned spk) ->
    rw_cells PS m (bv_unsigned sp + -48) (GzZrW2U.zfr j s3 s2 s1 s0 ra) ->
    rw_cells PS m' (bv_unsigned sp + -48) (GzZrW2U.zfr j s3 s2 s1 s0 ra).
  Proof.
    intros m m' W WM Hout HW FR.
    apply (GzStateP.rw_cells_agree PS m m' _ _ FR WM).
    intros a Ha. change (Z.of_nat (cells_size (GzZrW2U.zfr j s3 s2 s1 s0 ra))) with 48 in Ha.
    destruct pre0_facts as (HAT & Hlo & _ & HS). pose proof spk_val as Ek. pose proof (@ATOP_lo rc) as AL.
    apply Hout. rewrite (wa_val a ltac:(lia)). intros Hw. pose proof (HW a Hw). lia.
  Qed.

   
  Variable ra1 : word.
  Hypothesis PRE1 : GzZrC0U.ZCPRE (Dz - 48) 0 m1 st0 d0 LB LBL0 ra1 spk tp fc0 lo B.

  Lemma ids0 : List.NoDup (map fst (DState.d_blocks d0)) /\
               Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d0) (DState.d_blocks d0)
               /\ LibBlkMap.lbl_rel (DState.d_blocks d0) LBL0.
  Proof.
    pose proof PRE0 as [DP XP]. destruct DP as (_ & LR & ND & _). destruct XP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ID).
    destruct ID as [LT _]. auto.
  Qed.

   
  Lemma inv_mi : forall m st d LBL fc g, INVC m st d LBL fc g -> mem_inv PS m.
  Proof. intros m st d LBL fc g (_ & CP & _). destruct CP as [DP _]. destruct DP as (MI & _). exact MI. Qed.

  Lemma inv_heap : forall m st d LBL fc g, INVC m st d LBL fc g -> RHEAPU st (LB ++ LBL) m.
  Proof. intros m st d LBL fc g (_ & CP & _). destruct CP as [DP _]. destruct DP as (_ & _ & _ & RH & _). exact RH. Qed.

  Lemma inv_ids : forall m st d LBL fc g, INVC m st d LBL fc g ->
    List.NoDup (map fst (DState.d_blocks d)) /\ Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d) (DState.d_blocks d).
  Proof. intros m st d LBL fc g (_ & CP & _). destruct CP as (_ & _ & ND & LT & _). auto. Qed.

  Lemma inv_lr : forall m st d LBL fc g, INVC m st d LBL fc g -> LibBlkMap.lbl_rel (DState.d_blocks d) LBL.
  Proof. intros m st d LBL fc g (_ & CP & _). destruct CP as [DP _]. destruct DP as (_ & _ & _ & _ & LR & _). exact LR. Qed.

  Lemma inv_pre : forall D T m st d LBL fc g ra', 0 <= D -> D + 48 <= Dz -> 0 <= T -> INVC m st d LBL fc g ->
    DState.d_alloc_n d + T < 2^31 -> bv_unsigned ra' mod 2 = 0 -> GzZrC0U.ZCPRE D T m st d LB LBL ra' spk tp fc lo B.
  Proof. intros D T m st d LBL fc g ra' HD0 HD HT0 (P1 & _) HT Hra. exact (P1 D T ra' HD0 HD HT0 HT Hra). Qed.

   
  Lemma inv_store : forall m m' st d LBL fc g g', INVC m st d LBL fc g -> Frame.wmono PS m m' -> mem_inv PS m' ->
    (forall x : word, ~ (p <= bv_unsigned x < p + 248) -> m' x = m x) ->
    gz_self g' = gz_self g -> gz_blks g' = gz_blks g -> INVC m' st d LBL fc g'.
  Proof.
    intros m m' st d LBL fc g g' INV WM MI Hout Es Eb.
    pose proof (inv_heap m st d LBL fc g INV) as RH.
    destruct INV as (P1 & CP & BK & LK & FP & FR & SB & AN).
    assert (SBb : forall a, p <= a < p + 248 -> a < bv_unsigned spk)
      by (intros a Ha; exact (heap_below st (LB ++ LBL) m a RH (in_blks_app_l LB LBL a (SB a Ha)))).
    refine (conj _ (conj _ (conj BK (conj LK (conj _ (conj _ (conj SB AN))))))).
    - intros D T ra' HD0 HD HT0 HT Hra.
      exact (GzZrC9aU.zpre_stores (Dz - 48) T D T m m' st d LB LBL ra' ra' spk tp fc lo B (fun a => p <= a < p + 248)
               (P1 (Dz - 48) T ra' ltac:(lia) ltac:(lia) HT0 HT Hra) ltac:(lia)
               (fun a Ha => in_blks_app_l LB LBL a (SB a Ha)) Hout WM MI ltac:(lia) Hra HT).
    - apply (GzZrC1bU.cpost_stores (Dz - 48) 0 m1 st0 d0 LB LBL0 ra1 spk tp fc0 lo B Xc m st d LBL fc m' PRE1 ltac:(lia)
               CP); [| exact WM| exact MI].
      intros x Hx. apply Hout. intros Hr. apply Hx. split.
      + left. unfold Xe, gzfp. left. exact Hr.
      + exact (in_blks_app_l LB LBL _ (SB _ Hr)).
    - intros a Ha. apply FP. exact (gzfp_ext _ p g g' a Eb Es Ha).
    - exact (frame_store m m' (fun a => p <= a < p + 248) WM Hout SBb FR).
  Qed.

   
  Lemma inv_store_in : forall m m' st d LBL fc g b s s' k, INVC m st d LBL fc g -> GzZrC0U.ZWH m d LBL p g ->
    gz_in g = Some (b, s) -> Lof d LBL b = Some k -> Frame.wmono PS m m' -> mem_inv PS m' ->
    (forall x : word, ~ (blk_addr k <= bv_unsigned x < blk_addr k + blk_size k) -> m' x = m x) ->
    INVC m' st d LBL fc (gz_set_in (Some (b, s')) g).
  Proof.
    intros m m' st d LBL fc g b s s' k INV HW Ein Ek WM MI Hout.
    pose proof (inv_heap m st d LBL fc g INV) as RH.
    destruct INV as (P1 & CP & BK & LK & FP & FR & SB & AN).
    assert (Ik : In k LBL) by exact (LibBlkMap.bmap_In _ _ _ _ Ek).
    assert (Win : forall a, blk_addr k <= a < blk_addr k + blk_size k -> GzCallP.gz_in_blks (LB ++ LBL) a)
      by (intros a Ha; exists k; split; [apply in_or_app; right; exact Ik| exact Ha]).
    assert (Wb : forall a, blk_addr k <= a < blk_addr k + blk_size k -> a < bv_unsigned spk)
      by (intros a Ha; exact (heap_below st (LB ++ LBL) m a RH (Win a Ha))).
    assert (Nself : b <> gz_self g).
    { destruct (GzZrC9hU.zwh_blks m d LBL p g HW) as (ND & _).
      change (gz_blks g) with (gz_self g :: gz_owned g) in ND. apply NoDup_cons_iff in ND. destruct ND as (NI & _).
      intros E. apply NI. rewrite <- E. exact (in_owned_in g b s Ein). }
    assert (Wfp : forall a, blk_addr k <= a < blk_addr k + blk_size k -> gzfp (Lof d LBL) p g a).
    { intros a Ha. right. exists b, k. split; [| split; [exact Nself| split; [exact Ek| exact Ha]]].
      change (gz_blks g) with (gz_self g :: gz_owned g). right. exact (in_owned_in g b s Ein). }
    refine (conj _ (conj _ (conj BK (conj LK (conj _ (conj _ (conj SB AN))))))).
    - intros D T ra' HD0 HD HT0 HT Hra.
      exact (GzZrC9aU.zpre_stores (Dz - 48) T D T m m' st d LB LBL ra' ra' spk tp fc lo B
               (fun a => blk_addr k <= a < blk_addr k + blk_size k)
               (P1 (Dz - 48) T ra' ltac:(lia) ltac:(lia) HT0 HT Hra) ltac:(lia) Win Hout WM MI ltac:(lia) Hra HT).
    - apply (GzZrC1bU.cpost_stores (Dz - 48) 0 m1 st0 d0 LB LBL0 ra1 spk tp fc0 lo B Xc m st d LBL fc m' PRE1 ltac:(lia)
               CP); [| exact WM| exact MI].
      intros x Hx. apply Hout. intros Hr. apply Hx. split; [| exact (Win _ Hr)].
      destruct (FP _ (Wfp _ Hr)) as [He|Hn]; [left; exact He| right].
      split.
      + exact (GzRpresFreshU.gz_rclient_freshU st (LB ++ LBL0) (LB ++ LBL) m (bv_unsigned spk) _ RH (Win _ Hr) Hn
                 (Wb _ Hr)).
      + intros HL. apply Hn. exact (in_blks_app_l LB LBL0 _ HL).
    - intros a Ha. apply FP.
      exact (gzfp_ext _ p g (gz_set_in (Some (b, s')) g) a (set_in_blks g b s s' Ein) eq_refl Ha).
    - exact (frame_store m m' (fun a => blk_addr k <= a < blk_addr k + blk_size k) WM Hout Wb FR).
  Qed.

   
  Lemma inv_post : forall m st d LBL fc m' st' d' LBL' fc' gc g2, INVC m st d LBL fc gc -> GzZrC0U.ZWH m d LBL p gc ->
    GzZrC1U.ZCPOSTC spk tp LB LBL (gzfp (Lof d LBL) p gc) lo m st' d' m' LBL' fc' B ->
    GzCallP.gz_bkeep d d' LBL (gzfp (Lof d LBL) p gc) -> GzCallP.gz_lkeep GzCallConcU.gzc_bmapU d d' LBL LBL' ->
    GzKeepSeqP.gz_oldkeep d d' ->
    GzZrC0U.ZWH m' d' LBL' p g2 -> gz_self g2 = gz_self gc ->
    (forall b, In b (gz_blks g2) -> In b (gz_blks gc) \/ DState.d_alloc_n d <= Z.of_N b) ->
    DState.d_sched32 d' = DState.d_sched32 d -> DState.d_cfg d' = DState.d_cfg d ->
    DState.d_alloc_n d <= DState.d_alloc_n d' ->
    INVC m' st' d' LBL' fc' g2.
  Proof.
    intros m st d LBL fc m' st' d' LBL' fc' gc g2 INV HWc CP BK LK OK HW2 Eself BREL Esc Ecf AM.
    pose proof (inv_heap m st d LBL fc gc INV) as RH.
    pose proof (inv_lr m st d LBL fc gc INV) as R1.
    destruct (inv_ids m st d LBL fc gc INV) as (ND1 & LT1).
    destruct ids0 as (_ & LT0 & R0).
    destruct INV as (P1 & CPc & BK0 & LK0 & FP & FR & SB & AN).
    set (X2 := gzfp (Lof d LBL) p gc) in *.
    assert (X2in : forall a, X2 a -> GzCallP.gz_in_blks (LB ++ LBL) a)
      by (intros a Ha; exact (in_blks_app_l LB LBL a (fp_listed d LBL gc a SB Ha))).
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
      - intros HL. apply Hn. exact (in_blks_app_l LB LBL0 a HL). }
    refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).
    -  
      intros D T ra' HD0 HD HT0 HT Hra.
      exact (GzZrC9aU.zpre_next (Dz - 48) 0 D T m st d LB LBL ra' ra' spk tp fc lo B X2 st' d' m' LBL' fc'
               (P1 (Dz - 48) 0 ra' ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hra) CP X2in ltac:(lia) Hra Esc Ecf AM HT).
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

   
  Lemma zwh_agree : forall (m m' : mem) (d : DS) (LBL : list block) (g : gzst), GzZrC0U.ZWH m d LBL p g ->
    Frame.wmono PS m m' -> (forall a, gzfp (Lof d LBL) p g a -> m' (wa a) = m (wa a)) -> GzZrC0U.ZWH m' d LBL p g.
  Proof.
    intros m m' d LBL g HW WM HA.
    destruct HW as (Hmd & Hrep & Hhv & Hwh & HIH).
    refine (conj Hmd (conj _ (conj Hhv (conj _ HIH)))).
    - exact (GzStateP.gzrep_agree PS U.GzRepsC.gz_defrepC U.GzRepsC.gz_infrepC m m' (Lof d LBL) (Lof d LBL) p g
               GzReadFrameHU.grfh_def_heap_frame_ok GzReadFrameHU.grfh_inf_heap_frame_ok Hrep WM (fun _ _ => eq_refl) HA).
    - destruct Hwh as [W Hs]. split; [exact W|].
      intros Hz. destruct (Hs Hz) as (b & s & k & Ein & Ek & RC).
      exists b, s, k. split; [exact Ein|]. split; [exact Ek|].
      apply (GzStateP.rw_cells_agree PS m m' _ _ RC WM).
      intros a Ha. apply HA. left. change (Z.of_nat (cells_size [GzStateP.c8 (GzStateP.gz_ptr_val (blk_addr k)
                                                                            (gz_next_in g))])) with 8 in Ha. lia.
  Qed.

   
  Hypothesis HTz : 0 <= Tz.
  Hypothesis MU1 : Frame.munch [(bv_unsigned sp - 48, bv_unsigned sp)] m0 m1.
  Hypothesis WM1 : Frame.wmono PS m0 m1.

  Lemma inv_init : GzZrC0U.ZWH m0 d0 LBL0 p g0 -> mem_inv PS m1 -> stk PS m1 lo (bv_unsigned sp + -48) ->
    rw_cells PS m1 (bv_unsigned sp + -48) (GzZrW2U.zfr j s3 s2 s1 s0 ra) ->
    INVC m1 st0 d0 LBL0 fc0 g0 /\ GzZrC0U.ZWH m1 d0 LBL0 p g0.
  Proof.
    intros HW0 MI1 ST1 FR1.
    pose proof PRE0 as [DP _]. destruct DP as (RH0 & _).
    destruct pre0_facts as (HAT & Hlo & _ & HS). pose proof spk_val as Ek.
    split.
    - refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj FR1 (conj (zwh_state_listed m0 d0 LBL0 g0 HW0) _))))))).
      + intros D T ra' HD0 HD HT0 HT Hra.
        exact (GzZrC9aU.zpre_push Dz Tz D T m0 m1 st0 d0 LB LBL0 ra ra' sp tp fc0 lo B PRE0 HD0 HD HTz HT Hra MU1 WM1 MI1
                 ST1).
      + exact (GzZrC1bU.cpost_refl (Dz - 48) 0 m1 st0 d0 LB LBL0 ra1 spk tp fc0 lo B Xc PRE1 ltac:(lia)).
      + intros x e L. left. exact L.
      + intros x e k _ _ Ekx. exact (LibBlkMap.bmap_In _ _ _ _ Ekx).
      + intros a Ha. left. exact Ha.
      + lia.
    - apply (zwh_agree m0 m1 d0 LBL0 g0 HW0 WM1).
      intros a Ha.
      destruct (fp_listed d0 LBL0 g0 a (zwh_state_listed m0 d0 LBL0 g0 HW0) Ha) as (k & Hk & Hka).
      destruct (GzCallConcU.gzc_rheap_belowU st0 (LB ++ LBL0) m0 k RH0 ltac:(apply in_or_app; right; exact Hk))
        as (H0 & _ & H2).
      pose proof (@ATOP_hi rc) as AH. pose proof (@ATOP_lo rc) as AL.
      apply MU1. rewrite (wa_val a ltac:(lia)). cbn [outside]. split; [lia| exact I].
  Qed.

   
  Variables (s4 s5 s6 s7 s8 s9 s10 s11 : word).
  Lemma inv_exit : forall (r : Z) (gF : gzst) (mF : mem) (stF : PState) (dF : DS) (LBLF : list block) (fcF : bv 32)
      (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2' s3' t3 t4 t5 t6 : word) (F' : bvmap 5 word),
    INVC mF stF dF LBLF fcF gF -> GzZrC0U.ZWH mF dF LBLF p gF -> (r = 0 \/ r = -1) ->
    evt PS (GzZrC0bU.ZWPOST5 GzZrC0U.ZWH ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL0 lo B p m0 g0 d0
              ((r, gF), dF) stF)
      (MS (mkR ra' spk gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 r) a0 a1 a2 a3 a4 a5 a6
               a7 s2' s3' s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F' (Z_to_bv 64 (AddrUS.f_gz_zero + 356)) fcF None mF (seg_rom PS)).
  Proof.
    intros r gF mF stF dF LBLF fcF ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2' s3' t3 t4 t5 t6 F' INV HW _.
    destruct INV as (_ & CP & BK & LK & _ & FR & _).
    exact (GzZrC9bU.zexit Dz Tz m0 st0 d0 LB LBL0 ra sp gp tp fc0 lo B p g0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j m1 Xe
             r gF mF stF dF LBLF fcF ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 p) s2' s3' t3 t4 t5 t6 F'
             PRE0 HDz MU1 WM1
             (GzZrC1U.cpost_shrink spk tp LB LBL0 LBLF Xe Fr lo B m1 mF stF dF fcF CP (fun a Ha => or_intror Ha))
             FR (fun a Ha => or_introl Ha) BK LK HW).
  Qed.
End ZeroConc.
