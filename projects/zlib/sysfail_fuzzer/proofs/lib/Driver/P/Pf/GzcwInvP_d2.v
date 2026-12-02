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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzCallConcP GzRepsC GzWriteS AddrPS RMalloc_iface
  GzRpresFreshP GzKeepSeqP GzFpResultP GzFpResultInstP GzBmapLawsInstP GzZrC0 GzZrC0b GzZrC1 GzZrC1b
  GzZrC9a GzZrC9h RMallocTree GzReadFrameP GzDpostSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PSpPres GzRpresLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzcwInvP_d1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation PS := GzCallConcP.gzc_psegs.
#[local] Notation Lof d LBL := (GzCallConcP.gzc_bmap (DState.d_blocks d) LBL).
#[local] Abbreviation RHEAPP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.RHEAP.
#[local] Abbreviation RCLP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.rclient_addr.

 
Definition cwfr (j : list byte) (s1o s0o rao : word) : list cell := [CB 8 j; C8 s1o; C8 s0o; C8 rao].

Lemma in_blks_app_lw : forall (L1 L2 : list block) a, GzCallP.gz_in_blks L2 a -> GzCallP.gz_in_blks (L1 ++ L2) a.
Proof. intros L1 L2 a (k & Hk & Ha). exists k. split; [apply in_or_app; right; exact Hk| exact Ha]. Qed.

 
Lemma bmap_surj : forall (bl : list (N * (bptr * Z))) (LBL : list block) k, LibBlkMap.lbl_rel bl LBL ->
  List.NoDup (map fst bl) -> In k LBL -> exists x, LibBlkMap.bmap bl LBL x = Some k /\ In x (map fst bl).
Proof.
  induction bl as [|[b [q n]] bl IH]; intros [|k0 LBL] k Hr ND Hk; cbn in Hr; try contradiction;
    try (exact (False_ind _ Hk)).
  destruct Hr as (_ & _ & Hr).
  cbn [map fst] in ND. apply NoDup_cons_iff in ND. destruct ND as [NI ND].
  destruct Hk as [<-|Hk].
  - exists b. cbn. rewrite N.eqb_refl. split; [reflexivity| left; reflexivity].
  - destruct (IH LBL k Hr ND Hk) as (x & Hx & Ix).
    exists x. cbn. destruct (N.eqb_spec b x) as [->|_]; [exfalso; exact (NI Ix)|].
    split; [exact Hx| right; exact Ix].
Qed.

 
Lemma bmap_inj : forall (bl : list (N * (bptr * Z))) (LBL : list block) x y k, LibBlkMap.lbl_rel bl LBL ->
  List.NoDup (map blk_id LBL) -> LibBlkMap.bmap bl LBL x = Some k -> LibBlkMap.bmap bl LBL y = Some k -> x = y.
Proof.
  induction bl as [|[b [q n]] bl IH]; intros [|k0 LBL] x y k Hr ND Hx Hy; cbn in Hr, Hx, Hy; try contradiction;
    try discriminate Hx.
  destruct Hr as (_ & _ & Hr). cbn [map] in ND. apply NoDup_cons_iff in ND. destruct ND as [NI ND].
  destruct (N.eqb_spec b x) as [Ebx|NEx]; destruct (N.eqb_spec b y) as [Eby|NEy].
  - rewrite <- Ebx, <- Eby. reflexivity.
  - exfalso. injection Hx as Ek. subst k0. apply NI. apply in_map. exact (LibBlkMap.bmap_In _ _ _ _ Hy).
  - exfalso. injection Hy as Ek. subst k0. apply NI. apply in_map. exact (LibBlkMap.bmap_In _ _ _ _ Hx).
  - exact (IH LBL x y k Hr ND Hx Hy).
Qed.

Section CloseWPre.
  Context {rc : runConstT}.

   
  Lemma zpre_push32 : forall (Dz Tz D T : Z) (m m1 : mem) (st : PState) (d : DS) (LB LBL : list block)
      (ra ra' sp tp : word) (fc : bv 32) (lo B : Z),
    GzZrC0.ZCPRE Dz Tz m st d LB LBL ra sp tp fc lo B ->
    0 <= D -> D + 32 <= Dz -> 0 <= Tz -> DState.d_alloc_n d + T < 2^31 -> bv_unsigned ra' mod 2 = 0 ->
    Frame.munch [(bv_unsigned sp - 32, bv_unsigned sp)] m m1 -> Frame.wmono PS m m1 -> mem_inv PS m1 ->
    stk PS m1 lo (bv_unsigned sp - 32) ->
    GzZrC0.ZCPRE D T m1 st d LB LBL ra' (Z_to_bv 64 (bv_unsigned sp - 32)) tp fc lo B.
  Proof.
    intros Dz Tz D T m m1 st d LB LBL ra ra' sp tp fc lo B PRE HD0 HD HTz HT Hra MU WM MI ST.
    destruct (GzZrC1b.zcpre_mem Dz Tz m st d LB LBL ra sp tp fc lo B PRE) as (_ & _ & Hlo).
    pose proof (GzDpostSeqP.gz_call_pre_push PS GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP GzCallConcP.gzc_lbl_rel
                  GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP
                  GzCallConcP.gzc_prelro0 GzCallConcP.gzc_rheap_frame GzCallConcP.gzc_rauxv_frame
                  GzCallConcP.gzc_sched_frame GzCallConcP.gzc_sched_below GzCallConcP.gzc_prelro_frame
                  GzRpresLawsP.gz_tls_belowP
                  Dz Tz D 0 m m1 st d LB LBL ra ra' sp tp fc (bv_unsigned sp - 32) lo B PRE HD0 ltac:(lia) ltac:(lia)
                  ltac:(lia) ltac:(replace (bv_unsigned sp - (bv_unsigned sp - 32)) with 32 by lia; reflexivity)
                  ltac:(lia) Hra MU WM MI ST) as P1.
    apply (GzZrC9a.zpre_next D 0 D T m1 st d LB LBL ra' ra' _ tp fc lo B (fun _ => False) st d m1 LBL fc P1
             (GzZrC1b.cpost_refl D 0 m1 st d LB LBL ra' _ tp fc lo B (fun _ => False) P1 HD0)
             (fun a H => False_ind _ H) (Z.le_refl D) Hra eq_refl eq_refl (Z.le_refl _) HT).
  Qed.
End CloseWPre.

Section CloseWConc.
  Context {rc : runConstT}.
  Variables (Dz Tz : Z).
  Variables (m0 : mem) (st0 : PState) (d0 : DS) (LB LBL0 : list block) (ra sp gp tp : word) (fc0 : bv 32) (lo B p : Z)
            (g0 : gzst) (s0 s1 : word) (j : list byte) (m1 : mem).
  Hypothesis PRE0 : GzZrC0.ZCPRE Dz Tz m0 st0 d0 LB LBL0 ra sp tp fc0 lo B.
  Hypothesis HDz : 32 <= Dz.

  #[local] Notation spk := (Z_to_bv 64 (bv_unsigned sp + -32)).
  Definition XeW (a : Z) : Prop := gzfp (Lof d0 LBL0) p g0 a.
  Definition FrW (a : Z) : Prop :=
    ~ RCLP (LB ++ LBL0) (bv_unsigned spk) a /\ ~ GzCallP.gz_in_blks LBL0 a.
  Definition XcW (a : Z) : Prop := XeW a \/ FrW a.

  Definition INVW (m : mem) (st : PState) (d : DS) (LBL : list block) (fc : bv 32) (g : gzst) : Prop :=
    (forall (D T : Z) (ra' : word), 0 <= D -> D + 32 <= Dz -> 0 <= T -> DState.d_alloc_n d + T < 2^31 ->
       bv_unsigned ra' mod 2 = 0 -> GzZrC0.ZCPRE D T m st d LB LBL ra' spk tp fc lo B)
    /\ GzZrC1.ZCPOSTC spk tp LB LBL0 XcW lo m1 st d m LBL fc B
    /\ GzCallP.gz_bkeep d0 d LBL0 XeW
    /\ GzCallP.gz_lkeep GzCallConcP.gzc_bmap d0 d LBL0 LBL
    /\ (forall a, gzfp (Lof d LBL) p g a -> XeW a \/ ~ GzCallP.gz_in_blks (LB ++ LBL0) a)
    /\ rw_cells PS m (bv_unsigned sp + -32) (cwfr j s1 s0 ra)
    /\ (forall a, p <= a < p + 248 -> GzCallP.gz_in_blks LBL a)
    /\ DState.d_alloc_n d0 <= DState.d_alloc_n d
     
    /\ GzKeepSeqP.gz_oldkeep d0 d
    /\ (forall x0 k, Lof d0 LBL0 x0 = Some k -> Lof d LBL x0 = Some k \/ In x0 (gz_blks g0))
    /\ Lof d LBL (gz_self g0) = Lof d0 LBL0 (gz_self g0)
    /\ (forall b, In b (gz_blks g) -> In b (gz_blks g0) \/ DState.d_alloc_n d0 <= Z.of_N b)
    /\ gz_self g = gz_self g0.

   
  Lemma pre0_factsW : ATOP <= lo /\ lo <= bv_unsigned sp - Dz /\ tp = Z_to_bv 64 GzCallConcP.gzc_RATP
                      /\ bv_unsigned sp <= 2^47.
  Proof.
    destruct (GzZrC1b.zcpre_mem Dz Tz m0 st0 d0 LB LBL0 ra sp tp fc0 lo B PRE0) as (_ & _ & Hlo).
    pose proof PRE0 as [DP XP].
    destruct DP as (_ & _ & _ & _ & HSPB & _ & _ & _ & HAT & _). destruct XP as (Etp & _ & _ & _ & HB47 & _).
    split; [exact HAT|]. split; [exact Hlo|]. split; [exact Etp| lia].
  Qed.

  Lemma spk_valW : bv_unsigned spk = bv_unsigned sp + -32.
  Proof.
    destruct pre0_factsW as (HAT & Hlo & _ & HS). pose proof (@ATOP_lo rc) as AL.
    apply unsigned_lit. lia.
  Qed.

  Lemma heap_belowW : forall st (LBx : list block) m a, RHEAPP st LBx m -> GzCallP.gz_in_blks LBx a ->
    a < bv_unsigned spk.
  Proof.
    intros st LBx m a RH (k & Hk & Ha).
    destruct (GzCallConcP.gzc_rheap_below st LBx m k RH Hk) as (_ & _ & H2).
    destruct pre0_factsW as (HAT & Hlo & _ & _). rewrite spk_valW. lia.
  Qed.

  Lemma xsys_belowW : forall a, GzCallP.gz_xsys GzCallConcP.gzc_SYS_B GzCallConcP.gzc_sched_fp tp a -> a < ATOP.
  Proof.
    intros a H. destruct pre0_factsW as (_ & _ & Etp & _).
    destruct H as [H|[H|H]].
    - apply (GzCallConcP.gzc_tsys_below a). left. exact H.
    - apply (GzCallConcP.gzc_tsys_below a). right. rewrite <- Etp. exact H.
    - exact (proj2 (GzCallConcP.gzc_sched_below a H)).
  Qed.

   
  Lemma frame_keptW : forall (LBx : list block) (X : Z -> Prop) (m m' : mem),
    PSpPres.rpres LBx (bv_unsigned spk) (fun a => X a \/ GzCallP.gz_xsys GzCallConcP.gzc_SYS_B GzCallConcP.gzc_sched_fp tp a)
      m m' ->
    (forall a, X a -> a < bv_unsigned spk) ->
    rw_cells PS m (bv_unsigned sp + -32) (cwfr j s1 s0 ra) ->
    rw_cells PS m' (bv_unsigned sp + -32) (cwfr j s1 s0 ra).
  Proof.
    intros LBx X m m' RP HX FR.
    destruct pre0_factsW as (HAT & Hlo & _ & HS). pose proof spk_valW as Ek.
    pose proof (@ATOP_lo rc) as AL.
    refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMallocTree.rpres_except_rw_cells (fun a => a < bv_unsigned spk)
              m m' _ _ _ FR _).
    - intros a Ha Hn.
      exact (RP a Ha ltac:(left; lia) ltac:(intros [Hx|Hx]; [pose proof (HX a Hx); lia| pose proof (xsys_belowW a Hx); lia])).
    - intros a Ha. change (Z.of_nat (cells_size (cwfr j s1 s0 ra))) with 32 in Ha. lia.
  Qed.

   
  Lemma zwh_state_listedW : forall m d (LBL : list block) g, GzZrC0.ZWH m d LBL p g ->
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

   
  Lemma fp_listedW : forall (d : DS) (LBL : list block) g a, (forall a, p <= a < p + 248 -> GzCallP.gz_in_blks LBL a) ->
    gzfp (Lof d LBL) p g a -> GzCallP.gz_in_blks LBL a.
  Proof.
    intros d LBL g a HS [Hp|(b & k & _ & _ & Ek & Ha)]; [exact (HS a Hp)|].
    exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Ek)| exact Ha].
  Qed.

  Lemma wa_valW : forall a, 0 <= a < 2^64 -> bv_unsigned (wa a) = a.
  Proof. intros a Ha. unfold wa. apply unsigned_lit. lia. Qed.

   
  Variable ra1 : word.
  Hypothesis PRE1 : GzZrC0.ZCPRE (Dz - 32) 0 m1 st0 d0 LB LBL0 ra1 spk tp fc0 lo B.

  Lemma ids0W : List.NoDup (map fst (DState.d_blocks d0)) /\
                Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d0) (DState.d_blocks d0)
                /\ LibBlkMap.lbl_rel (DState.d_blocks d0) LBL0.
  Proof.
    pose proof PRE0 as [DP XP]. destruct DP as (_ & LR & ND & _). destruct XP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ID).
    destruct ID as [LT _]. auto.
  Qed.

   
  Lemma invw_mi : forall m st d LBL fc g, INVW m st d LBL fc g -> mem_inv PS m.
  Proof. intros m st d LBL fc g (_ & CP & _). destruct CP as [DP _]. destruct DP as (MI & _). exact MI. Qed.

  Lemma invw_heap : forall m st d LBL fc g, INVW m st d LBL fc g -> RHEAPP st (LB ++ LBL) m.
  Proof. intros m st d LBL fc g (_ & CP & _). destruct CP as [DP _]. destruct DP as (_ & _ & _ & RH & _). exact RH. Qed.

  Lemma invw_ids : forall m st d LBL fc g, INVW m st d LBL fc g ->
    List.NoDup (map fst (DState.d_blocks d)) /\ Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d) (DState.d_blocks d).
  Proof. intros m st d LBL fc g (_ & CP & _). destruct CP as (_ & _ & ND & LT & _). auto. Qed.

  Lemma invw_lr : forall m st d LBL fc g, INVW m st d LBL fc g -> LibBlkMap.lbl_rel (DState.d_blocks d) LBL.
  Proof. intros m st d LBL fc g (_ & CP & _). destruct CP as [DP _]. destruct DP as (_ & _ & _ & _ & LR & _). exact LR. Qed.

  Lemma invw_pre : forall D T m st d LBL fc g ra', 0 <= D -> D + 32 <= Dz -> 0 <= T -> INVW m st d LBL fc g ->
    DState.d_alloc_n d + T < 2^31 -> bv_unsigned ra' mod 2 = 0 -> GzZrC0.ZCPRE D T m st d LB LBL ra' spk tp fc lo B.
  Proof. intros D T m st d LBL fc g ra' HD0 HD HT0 (P1 & _) HT Hra. exact (P1 D T ra' HD0 HD HT0 HT Hra). Qed.

   
  Lemma invw_post_g : forall m st d LBL fc m' st' d' LBL' fc' gc g2 (X2 : Z -> Prop), INVW m st d LBL fc gc ->
    (forall a, X2 a -> gzfp (Lof d LBL) p gc a) ->
    GzZrC1.ZCPOSTC spk tp LB LBL X2 lo m st' d' m' LBL' fc' B ->
    GzCallP.gz_bkeep d d' LBL X2 -> GzCallP.gz_lkeep GzCallConcP.gzc_bmap d d' LBL LBL' ->
    GzKeepSeqP.gz_oldkeep d d' ->
    (forall x, In x (map fst (DState.d_blocks d)) -> ~ In x (gz_blks gc) ->
       ZHooksD.blk_lookup x (DState.d_blocks d') = ZHooksD.blk_lookup x (DState.d_blocks d)) ->
    ZHooksD.blk_lookup (gz_self gc) (DState.d_blocks d') = ZHooksD.blk_lookup (gz_self gc) (DState.d_blocks d) ->
    (forall a, p <= a < p + 248 -> GzCallP.gz_in_blks LBL' a) -> gz_self g2 = gz_self gc ->
    (forall b, In b (gz_blks g2) -> In b (gz_blks gc) \/ DState.d_alloc_n d <= Z.of_N b) ->
    DState.d_sched32 d' = DState.d_sched32 d -> DState.d_cfg d' = DState.d_cfg d ->
    DState.d_alloc_n d <= DState.d_alloc_n d' ->
    INVW m' st' d' LBL' fc' g2.
  Proof.
    intros m st d LBL fc m' st' d' LBL' fc' gc g2 X2 INV X2fp CP BK LK OK REM SELFK SB2 Eself BREL Esc Ecf AM.
    pose proof (invw_heap m st d LBL fc gc INV) as RH.
    pose proof (invw_lr m st d LBL fc gc INV) as R1.
    destruct (invw_ids m st d LBL fc gc INV) as (ND1 & LT1).
    destruct ids0W as (ND0 & LT0 & R0).
    destruct INV as (P1 & CPc & BK0 & LK0 & FP & FR & SB & AN & OKE & MAP0 & SELF9 & BR0 & SG0).
    assert (X2in : forall a, X2 a -> GzCallP.gz_in_blks (LB ++ LBL) a)
      by (intros a Ha; exact (in_blks_app_lw LB LBL a (fp_listedW d LBL gc a SB (X2fp a Ha)))).
    assert (X2b : forall a, X2 a -> a < bv_unsigned spk)
      by (intros a Ha; exact (heap_belowW st (LB ++ LBL) m a RH (X2in a Ha))).
    pose proof CPc as CPc0. destruct CPc0 as [DPc _].
    destruct DPc as (_ & _ & _ & _ & _ & _ & _ & _ & _ & LVc).
    pose proof CP as CP0. destruct CP0 as [DP2 [_ [ND2 _]]].
    destruct DP2 as (_ & _ & _ & RH2 & LR2 & RP2 & _ & _ & _ & LV2).
    assert (X2Xc : forall a, X2 a -> XcW a).
    { intros a Ha. destruct (FP a (X2fp a Ha)) as [He|Hn]; [left; exact He| right].
      split.
      - exact (GzRpresFreshP.gz_rclient_freshP st (LB ++ LBL0) (LB ++ LBL) m (bv_unsigned spk) a RH (X2in a Ha) Hn (X2b a Ha)).
      - intros HL. apply Hn. exact (in_blks_app_lw LB LBL0 a HL). }
    assert (BKfp : GzCallP.gz_bkeep d d' LBL (gzfp (Lof d LBL) p gc)).
    { intros x e L0. destruct (BK x e L0) as [Ld'|HX2]; [left; exact Ld'| right].
      intros k Hk Eid a Ha. exact (X2fp a (HX2 k Hk Eid a Ha)). }
    assert (NDL2 : List.NoDup (map blk_id LBL')).
    { pose proof (GzBmapLawsInstP.rheap_nodup_P st' (LB ++ LBL') m' RH2) as NDA.
      rewrite map_app in NDA. exact (NoDup_app_remove_l _ _ NDA). }
    refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _
              (conj _ (conj _ (conj _ (conj _ _)))))))))))).
    -  
      intros D T ra' HD0 HD HT0 HT Hra.
      exact (GzZrC9a.zpre_next (Dz - 32) 0 D T m st d LB LBL ra' ra' spk tp fc lo B X2 st' d' m' LBL' fc'
               (P1 (Dz - 32) 0 ra' ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hra) CP X2in ltac:(lia) Hra Esc Ecf AM HT).
    -  
      apply (GzZrC1.cpost_shrink spk tp LB LBL0 LBL' XcW X2 lo B m1 m' st' d' fc'
               (GzZrC1.cpost_trans spk tp LB LBL0 LBL LBL' XcW X2 lo B m1 m m' st st' d d' fc fc' CPc CP)).
      intros a Ha. left. exact (X2Xc a Ha).
    -  
      intros x e L0. destruct (BK0 x e L0) as [Ld|HX]; [| right; exact HX].
      destruct (BK x e Ld) as [Ld'|HX2]; [left; exact Ld'| right].
      intros k Hk Eid a Ha.
      destruct (LVc k Hk) as [HkL|HXc].
      + destruct (FP a (X2fp a (HX2 k HkL Eid a Ha))) as [He|Hn]; [exact He|].
        exfalso. apply Hn. exists k. split; [apply in_or_app; right; exact Hk| exact Ha].
      + destruct (HXc a Ha) as [He|[_ HnL]]; [exact He|].
        exfalso. apply HnL. exists k. split; [exact Hk| exact Ha].
    -  
      assert (NDL1 : List.NoDup (map blk_id LBL)).
      { pose proof (GzBmapLawsInstP.rheap_nodup_P st (LB ++ LBL) m RH) as NDA.
        rewrite map_app in NDA. exact (NoDup_app_remove_l _ _ NDA). }
      exact (GzKeepSeqP.gz_lkeep_trans d0 d d' LBL0 LBL LBL' LK0 LK OK LT0 AN R0 R1 NDL1).
    -  
      intros a Ha.
      assert (LV2' : forall k, In k LBL -> In k LBL' \/
                       (forall a, blk_addr k <= a < blk_addr k + blk_size k -> gzfp (Lof d LBL) p gc a))
        by (intros k Hk; destruct (LV2 k Hk) as [H|H]; [left; exact H| right; intros a' Ha'; exact (X2fp a' (H a' Ha'))]).
      destruct (GzFpResultInstP.gz_fp_keepP st' d d' LB LBL LBL' m' p gc g2 (gzfp (Lof d LBL) p gc) RH2 R1 ND1 LR2 ND2
                  LV2' BKfp (conj LT1 ND1) Eself BREL a Ha) as [H1|[H1|H1]].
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
      exact (frame_keptW (LB ++ LBL) X2 m m' RP2 X2b FR).
    -  
      exact SB2.
    - lia.
    -  
      intros x e Hx Hl. exact (OKE x e Hx (OK x e ltac:(lia) Hl)).
    -  
      intros x0 k Hk0. destruct (MAP0 x0 k Hk0) as [Hd|Hg]; [| right; exact Hg].
      pose proof (LibBlkMapKeep.bmap_lookup _ _ _ _ R1 Hd) as Ld.
      assert (Hx0 : In x0 (map fst (DState.d_blocks d))) by exact (GzKeepSeqP.lookup_some_in_k _ x0 _ Ld).
      destruct (in_dec N.eq_dec x0 (gz_blks gc)) as [Hin|Hnin].
      + right. destruct (BR0 x0 Hin) as [H|H]; [exact H| exfalso].
        pose proof (LibBlkMapKeep.bmap_lookup _ _ _ _ R0 Hk0) as L0.
        pose proof (GzKeepSeqP.lookup_some_mem_k _ x0 _ L0) as M0.
        rewrite Forall_forall in LT0. pose proof (LT0 _ M0) as H0. cbn [fst] in H0. lia.
      + left. pose proof (REM x0 Hx0 Hnin) as Le.
        pose proof (LK x0 _ k Ld (eq_trans Le Ld) Hd) as Ik.
        exact (LibBlkMapKeep.bmap_keep _ _ _ _ x0 k R1 LR2 NDL2 Hd Le Ik).
    -  
      rewrite <- SELF9. rewrite SG0 in SELFK.
      destruct (Lof d LBL (gz_self g0)) as [k|] eqn:Ek.
      + pose proof (LibBlkMapKeep.bmap_lookup _ _ _ _ R1 Ek) as Ld.
        pose proof (LK _ _ k Ld (eq_trans SELFK Ld) Ek) as Ik.
        exact (LibBlkMapKeep.bmap_keep _ _ _ _ _ k R1 LR2 NDL2 Ek SELFK Ik).
      + destruct (Lof d' LBL' (gz_self g0)) as [k'|] eqn:Ek'; [exfalso| reflexivity].
        pose proof (LibBlkMapKeep.bmap_lookup _ _ _ _ LR2 Ek') as Ld'.
        rewrite SELFK in Ld'.
        destruct (LibBlkMapKeep.lookup_bmap _ _ _ _ R1 Ld') as (k0 & Ek0 & _).
        rewrite Ek in Ek0. discriminate Ek0.
    -  
      intros b Hb. destruct (BREL b Hb) as [H|H]; [exact (BR0 b H)| right; lia].
    -  
      rewrite Eself. exact SG0.
  Qed.

   
  Lemma invw_post : forall m st d LBL fc m' st' d' LBL' fc' gc g2, INVW m st d LBL fc gc ->
    GzZrC1.ZCPOSTC spk tp LB LBL (gzfp (Lof d LBL) p gc) lo m st' d' m' LBL' fc' B ->
    GzCallP.gz_bkeep d d' LBL (gzfp (Lof d LBL) p gc) -> GzCallP.gz_lkeep GzCallConcP.gzc_bmap d d' LBL LBL' ->
    GzKeepSeqP.gz_oldkeep d d' ->
    (forall x, In x (map fst (DState.d_blocks d)) -> ~ In x (gz_blks gc) ->
       ZHooksD.blk_lookup x (DState.d_blocks d') = ZHooksD.blk_lookup x (DState.d_blocks d)) ->
    ZHooksD.blk_lookup (gz_self gc) (DState.d_blocks d') = ZHooksD.blk_lookup (gz_self gc) (DState.d_blocks d) ->
    GzZrC0.ZWH m' d' LBL' p g2 -> gz_self g2 = gz_self gc ->
    (forall b, In b (gz_blks g2) -> In b (gz_blks gc) \/ DState.d_alloc_n d <= Z.of_N b) ->
    DState.d_sched32 d' = DState.d_sched32 d -> DState.d_cfg d' = DState.d_cfg d ->
    DState.d_alloc_n d <= DState.d_alloc_n d' ->
    INVW m' st' d' LBL' fc' g2.
  Proof.
    intros m st d LBL fc m' st' d' LBL' fc' gc g2 INV CP BK LK OK REM SELFK HW2 Eself BREL Esc Ecf AM.
    exact (invw_post_g m st d LBL fc m' st' d' LBL' fc' gc g2 (gzfp (Lof d LBL) p gc) INV (fun a H => H) CP BK LK OK
             REM SELFK (zwh_state_listedW m' d' LBL' g2 HW2) Eself BREL Esc Ecf AM).
  Qed.

   
  Lemma zwh_agreeW : forall (m m' : mem) (d : DS) (LBL : list block) (g : gzst), GzZrC0.ZWH m d LBL p g ->
    Frame.wmono PS m m' -> (forall a, gzfp (Lof d LBL) p g a -> m' (wa a) = m (wa a)) -> GzZrC0.ZWH m' d LBL p g.
  Proof.
    intros m m' d LBL g HW WM HA.
    destruct HW as (Hmd & Hrep & Hhv & Hwh & HIH).
    refine (conj Hmd (conj _ (conj Hhv (conj _ HIH)))).
    - exact (GzStateP.gzrep_agree PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m m' (Lof d LBL) (Lof d LBL) p g
               GzReadFrameP.grf_def_heap_frame_ok GzReadFrameP.grf_inf_heap_frame_ok Hrep WM (fun _ _ => eq_refl) HA).
    - destruct Hwh as [W Hs]. split; [exact W|].
      intros Hz. destruct (Hs Hz) as (b & s & k & Ein & Ek & RC).
      exists b, s, k. split; [exact Ein|]. split; [exact Ek|].
      apply (GzStateP.rw_cells_agree PS m m' _ _ RC WM).
      intros a Ha. apply HA. left. change (Z.of_nat (cells_size [GzStateP.c8 (GzStateP.gz_ptr_val (blk_addr k)
                                                                            (gz_next_in g))])) with 8 in Ha. lia.
  Qed.

   
  Hypothesis HTz : 0 <= Tz.
  Hypothesis MU1 : Frame.munch [(bv_unsigned sp - 32, bv_unsigned sp)] m0 m1.
  Hypothesis WM1 : Frame.wmono PS m0 m1.

  Lemma invw_init : GzZrC0.ZWH m0 d0 LBL0 p g0 -> mem_inv PS m1 -> stk PS m1 lo (bv_unsigned sp + -32) ->
    rw_cells PS m1 (bv_unsigned sp + -32) (cwfr j s1 s0 ra) ->
    INVW m1 st0 d0 LBL0 fc0 g0 /\ GzZrC0.ZWH m1 d0 LBL0 p g0.
  Proof.
    intros HW0 MI1 ST1 FR1.
    pose proof PRE0 as [DP _]. destruct DP as (RH0 & _).
    destruct pre0_factsW as (HAT & Hlo & _ & HS). pose proof spk_valW as Ek.
    assert (ST1' : stk PS m1 lo (bv_unsigned sp - 32)) by (replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) by lia; exact ST1).
    split.
    - refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj FR1 (conj (zwh_state_listedW m0 d0 LBL0 g0 HW0) _))))))).
      + intros D T ra' HD0 HD HT0 HT Hra.
        replace (bv_unsigned sp + -32) with (bv_unsigned sp - 32) by lia.
        exact (zpre_push32 Dz Tz D T m0 m1 st0 d0 LB LBL0 ra ra' sp tp fc0 lo B PRE0 HD0 HD HTz HT Hra MU1 WM1 MI1
                 ST1').
      + exact (GzZrC1b.cpost_refl (Dz - 32) 0 m1 st0 d0 LB LBL0 ra1 spk tp fc0 lo B XcW PRE1 ltac:(lia)).
      + intros x e L. left. exact L.
      + intros x e k _ _ Ekx. exact (LibBlkMap.bmap_In _ _ _ _ Ekx).
      + intros a Ha. left. exact Ha.
      + split; [lia|]. refine (conj _ (conj _ (conj eq_refl (conj _ eq_refl)))).
        * intros x e _ Hl. exact Hl.
        * intros x0 k Hk. left. exact Hk.
        * intros b Hb. left. exact Hb.
    - apply (zwh_agreeW m0 m1 d0 LBL0 g0 HW0 WM1).
      intros a Ha.
      destruct (fp_listedW d0 LBL0 g0 a (zwh_state_listedW m0 d0 LBL0 g0 HW0) Ha) as (k & Hk & Hka).
      destruct (GzCallConcP.gzc_rheap_below st0 (LB ++ LBL0) m0 k RH0 ltac:(apply in_or_app; right; exact Hk))
        as (H0 & _ & H2).
      pose proof (@ATOP_hi rc) as AH. pose proof (@ATOP_lo rc) as AL.
      apply MU1. rewrite (wa_valW a ltac:(lia)). cbn [outside]. split; [lia| exact I].
  Qed.

   
  Lemma invw_entry : forall m st d LBL fc g, INVW m st d LBL fc g ->
    Lof d0 LBL0 (gz_self g0) = Lof d LBL (gz_self g)
    /\ (forall b k, In b (gz_blks g) -> Lof d LBL b = Some k -> In k LBL0 ->
          exists b0, In b0 (gz_blks g0) /\ Lof d0 LBL0 b0 = Some k)
    /\ (forall k, In k LBL0 -> In k LBL \/ exists b0, In b0 (gz_blks g0) /\ Lof d0 LBL0 b0 = Some k).
  Proof.
    intros m st d LBL fc g INV.
    pose proof (invw_heap m st d LBL fc g INV) as RH.
    pose proof (invw_lr m st d LBL fc g INV) as R1.
    destruct ids0W as (ND0 & LT0 & R0).
    assert (NDL : List.NoDup (map blk_id LBL)).
    { pose proof (GzBmapLawsInstP.rheap_nodup_P st (LB ++ LBL) m RH) as NDA.
      rewrite map_app in NDA. exact (NoDup_app_remove_l _ _ NDA). }
    destruct INV as (_ & _ & _ & _ & _ & _ & _ & AN & _ & MAP0 & SELF9 & BR0 & SG0).
    refine (conj _ (conj _ _)).
    - rewrite SG0. symmetry. exact SELF9.
    - intros b k Hb Hk Ik.
      destruct (bmap_surj _ _ k R0 ND0 Ik) as (x0 & Hx0 & Ix0).
      exists x0. split; [| exact Hx0].
      destruct (MAP0 x0 k Hx0) as [Hd|Hg]; [| exact Hg].
      pose proof (bmap_inj _ _ x0 b k R1 NDL Hd Hk) as Exb. subst b.
      destruct (BR0 x0 Hb) as [H|H]; [exact H| exfalso].
      apply in_map_iff in Ix0. destruct Ix0 as ([x' e] & Ex & Hin). cbn [fst] in Ex. subst x'.
      rewrite Forall_forall in LT0. pose proof (LT0 _ Hin) as Hlt. cbn [fst] in Hlt. lia.
    - intros k Ik.
      destruct (bmap_surj _ _ k R0 ND0 Ik) as (x0 & Hx0 & _).
      destruct (MAP0 x0 k Hx0) as [Hd|Hg].
      + left. exact (LibBlkMap.bmap_In _ _ _ _ Hd).
      + right. exists x0. split; [exact Hg| exact Hx0].
  Qed.

   
  Lemma invw_d1 : forall m st d LBL fc g, INVW m st d LBL fc g ->
    GzcwInvP_d1.INVW Dz d0 LB LBL0 ra sp tp lo B p g0 s0 s1 j m1 m st d LBL fc g.
  Proof.
    intros m st d LBL fc g (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & _).
    exact (conj A1 (conj A2 (conj A3 (conj A4 (conj A5 (conj A6 (conj A7 A8))))))).
  Qed.
End CloseWConc.
