(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS StrError GzErrorS GzReadM GzReadFuel
  GzReadRun GzBoundS GzRunFacts GzRdSFuel GzReadFuelSPf GzSeekM LibBlkMap GzEAKeepLoad GzReadSkipNx GzReadCP0
  GzReadRunPd GzReadRunW2 GzReadLfrS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzCallConcP GzRepsC GzReadP GzReadPW2 GzReadPW2C
  GzZrC0 GzZrC1 GzZrC5 GzRocDS AddrPS GzWriteDS TrampSysStmt GzStateRebuildP GzReadFrameP ZliftSKitP RMalloc_iface
  RMalloc_ifaceP GzReadRunW2Pf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzReadSegP GzReadSegGP GzReadBridgeP GzReadLoopInvP
  GzReadLoopInv1bP GzReadCurViewP GzReadFetchStepP GzReadErrStepP GzReadEofMsgP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation PS := GzCallConcP.gzc_psegs.
#[local] Abbreviation Lof d LBL := (GzCallConcP.gzc_bmap (DState.d_blocks d) LBL).
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).
#[local] Abbreviation strerr := StrError.strerror_m.
#[local] Abbreviation gzerr := (@GzErrorS.gz_error_h).
#[local] Abbreviation H0G := (ZHooksS.hooksS ZHooksD.G0).

 
Lemma sk_fetch_loop_rc : forall (c fuel : nat) (g : gzst) (gh : ZHooksS.zgS) (r : Z * gzst) (gh' : ZHooksS.zgS),
  GzReadM.gz_fetch_loop strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr c) H0G fuel g gh
    = Prog.MRet (r, gh') -> fst r = 0 \/ fst r = -1.
Proof.
  intros c. induction fuel as [|f0 IH]; intros g gh r gh' H; cbn [GzReadM.gz_fetch_loop] in H.
  { apply GzReadCP0.sret_mret in H as (-> & _). right. reflexivity. }
  cbv beta iota zeta in H.
  destruct (gz_how g =? LOOK).
  - apply GzReadCP0.sbind_mret in H as ([rc g1] & gh1 & E1 & H). cbv beta iota in H.
    destruct (rc =? -1); [apply GzReadCP0.sret_mret in H as (-> & _); right; reflexivity|].
    destruct (gz_how g1 =? LOOK); [apply GzReadCP0.sret_mret in H as (-> & _); left; reflexivity|].
    match type of H with context [if ?c then _ else _] => destruct c end;
      [exact (IH _ _ _ _ H) | apply GzReadCP0.sret_mret in H as (-> & _); left; reflexivity].
  - destruct (gz_how g =? COPY).
    + destruct (gz_out g) as [[bo oo]|]; [|apply GzReadCP0.sret_mret in H as (-> & _); right; reflexivity].
      apply GzReadCP0.sbind_mret in H as ([[rc bytes] g1] & gh1 & E1 & H). cbv beta iota zeta in H.
      destruct (rc =? -1); apply GzReadCP0.sret_mret in H as (-> & _); [right | left]; reflexivity.
    + destruct (gz_how g =? GZIP).
      * apply GzReadCP0.sbind_mret in H as ([[rc bytes] g1] & gh1 & E1 & H). cbv beta iota in H.
        destruct (rc =? -1); [apply GzReadCP0.sret_mret in H as (-> & _); right; reflexivity|].
        match type of H with context [if ?c then _ else _] => destruct c end;
          [exact (IH _ _ _ _ H) | apply GzReadCP0.sret_mret in H as (-> & _); left; reflexivity].
      * apply GzReadCP0.sbind_mret in H as (g1 & gh1 & E1 & H). apply GzReadCP0.sret_mret in H as (-> & _).
        right. reflexivity.
Qed.

Lemma sk_fetch_rc : forall (c fuel : nat) (g : gzst) (gh : ZHooksS.zgS) (r : Z * gzst) (gh' : ZHooksS.zgS),
  GzReadM.gz_fetch_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr c) H0G fuel g gh
    = Prog.MRet (r, gh') -> fst r = 0 \/ fst r = -1.
Proof.
  intros c fuel g gh r gh' H. unfold GzReadM.gz_fetch_m in H.
  destruct (GzReadM.gz_serious g && (gz_again g =? 0));
    [apply GzReadCP0.sret_mret in H as (-> & _); right; reflexivity|].
  exact (sk_fetch_loop_rc c fuel g gh r gh' H).
Qed.

 
Lemma sk_error_m_have : forall (g : gzst) (err : Z) (s : list Z) (alloc : option N),
  gz_have (gz_error_m g err (Some s) alloc) = gz_have g.
Proof.
  intros g err s alloc. unfold gz_error_m. destruct (err =? Z_MEM_ERROR); [reflexivity|].
  destruct alloc; reflexivity.
Qed.

 
Lemma sk_fj_sys : forall (g : gzst) (gh gh' : ZHooksS.zgS), ZHooksS.gs_sys gh' = ZHooksS.gs_sys gh ->
  GzReadFuelSPf.fj g gh -> GzReadFuelSPf.fj g gh'.
Proof. intros g gh gh' E J. unfold GzReadFuelSPf.fj, GzReadFuelSPf.qm in *. rewrite E. exact J. Qed.

Lemma sk_sphi_sys : forall (g : gzst) (gh gh' : ZHooksS.zgS), ZHooksS.gs_sys gh' = ZHooksS.gs_sys gh ->
  GzReadFuelSPf.sphi g gh' = GzReadFuelSPf.sphi g gh.
Proof.
  intros g gh gh' E. unfold GzReadFuelSPf.sphi, GzReadFuelSPf.fm, GzReadFuelSPf.qm. rewrite E. reflexivity.
Qed.

Section ReadSkip.
  Context {rc : runConstT}.
  Variables (Dr : Z) (d0 : DS) (LB LBL0 : list block) (ra sp gp tp : word) (lo B p : Z) (g0 : gzst) (b len : Z)
            (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (m1 : mem) (f : nat).
  #[local] Abbreviation spk := (Z_to_bv 64 (bv_unsigned sp + -112)).
  #[local] Abbreviation INVR := (@GzReadLoopInvP.INVR rc Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                                   s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1).
  #[local] Abbreviation INVK := (@GzReadLoopInvP.INVK rc Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                                   s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1).
  #[local] Abbreviation RHND := (GzReadLoopInvP.RHND LB p).
  #[local] Abbreviation BUFR := (GzReadLoopInvP.BUFR b len).
  #[local] Abbreviation SKIPMS := (GzReadLoopInvP.SKIPMS sp gp tp p b len).
  #[local] Abbreviation MAINMS := (GzReadLoopInvP.MAINMS sp gp tp p).
  #[local] Abbreviation RETMS := (GzReadLoopInvP.RETMS ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).

  Hypothesis H_ENTRY : GzReadLoopInvP.ENTRYF Dr d0 LB LBL0 sp tp lo B p g0 b len f.
  Hypothesis H_STORE : @GzReadLoopInvP.INV_STORE_stmt rc Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                         s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1.
  Hypothesis H_FETCH : @GzReadLoopInvP.FETCH_HYP rc.
  Hypothesis H_GZERR : @GzReadErrStepP.GZERR_HYP rc.
  Hypothesis H_CALLEE : @GzReadLoopInvP.INV_CALLEE_stmt rc Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                          s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1.
  Hypothesis H_BAPART : @GzReadLoopInvP.BAPART_CALLEE_stmt rc Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                          s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1.
   
  Hypothesis H_BUFKEEP : forall (m : mem) (st : PState) (d : DS) (LBL : list block) (fc : bv 32) (g : gzst)
      (m' : mem) (st' : PState) (d' : DS) (LBL' : list block) (fc' : bv 32) (Wc : Z -> Prop),
    INVK m st d LBL fc g -> RHND m d LBL g -> GzReadLoopInvP.BAPART p b len d LBL g ->
    (forall a, Wc a -> gzfp (Lof d LBL) p g a) ->
    GzZrC1.ZCPOSTC spk tp LB LBL Wc lo m st' d' m' LBL' fc' B ->
    DrvAgree.magree PS (GzReadP.in_buf b len) m m'.
  #[local] Abbreviation FETCHM hk g :=
    (GzReadM.gz_fetch_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk f g).

   
  Lemma sk_entry : 0 < p /\ p + 248 <= lo /\ lo <= bv_unsigned sp - 112 /\ bv_unsigned sp < 2^63
    /\ 0 <= len /\ 0 < b /\ b + len < 2^64 /\ (forall a, GzReadP.in_buf b len a -> ~ (p <= a < p + 248)).
  Proof using H_ENTRY.
    destruct H_ENTRY as (H1 & H2 & _ & H4 & H5 & (H6 & _) & H7 & H8 & H9 & _).
    exact (conj H1 (conj H2 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 H9))))))).
  Qed.

  Lemma sk_spk : bv_unsigned spk = bv_unsigned sp + -112.
  Proof using H_ENTRY.
    destruct sk_entry as (Hp0 & Hp248 & Hlo & Hsp & _). apply unsigned_lit. lia.
  Qed.

   
  Lemma sk_inv_mach : forall m st d LBL fc g, INVK m st d LBL fc g ->
    mem_inv PS m /\ stk PS m lo (bv_unsigned sp + -112)
    /\ GzReadSegP.grd_frame m sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11.
  Proof using H_ENTRY.
    intros m st d LBL fc g IK.
    destruct (GzReadLoopInv1bP.rl1_inv_mem Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 m st d LBL fc g IK) as (MI & _ & _ & STK).
    rewrite sk_spk in STK.
    exact (conj MI (conj STK (GzReadLoopInv1bP.rl1_inv_frame Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                                s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 m st d LBL fc g IK))).
  Qed.

   
  Lemma sk_heap_range : forall m st d LBL fc g k, INVK m st d LBL fc g -> In k (LB ++ LBL) ->
    0 < blk_addr k /\ blk_addr k + blk_size k <= ATOP.
  Proof using Type.
    intros m st d LBL fc g k IK Hk.
    destruct (GzReadLoopInv1bP.rl1_inv_mem Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 m st d LBL fc g IK) as (_ & RH & _).
    destruct (GzCallConcP.gzc_rheap_below st (LB ++ LBL) m k RH Hk) as (_ & _ & H2).
    exact (conj (GzCallConcP.gzc_rheap_pos st (LB ++ LBL) m k RH Hk) H2).
  Qed.

   
  Lemma sk_owned_range : forall m st d LBL fc g a, INVK m st d LBL fc g ->
    GzStateP.gz_in_heap (Lof d LBL) g (LB ++ LBL) -> GzStateP.gz_blks_fp (Lof d LBL) (GzStateP.gz_owned g) a ->
    0 < a < ATOP.
  Proof using Type.
    intros m st d LBL fc g a IK (_ & HIN & _) (b0 & k & Hb0 & Lk & Ha).
    assert (IB : In b0 (gz_blks g)).
    { unfold GzStateP.gz_owned in Hb0. revert Hb0.
      destruct (gz_blks g) as [|x l]; cbn [tl]; [intros []| intros Hb0; right; exact Hb0]. }
    destruct (HIN b0 IB) as (k' & Lk' & Ik'). rewrite Lk in Lk'. injection Lk' as <-.
    destruct (sk_heap_range m st d LBL fc g k IK Ik') as (B0 & B1). lia.
  Qed.

   
  Lemma sk_bufr_keep : forall (m m' : mem) acc, BUFR m acc -> Frame.wmono PS m m' ->
    (forall x : word, b <= bv_unsigned x < b + len -> m' x = m x) -> BUFR m' acc.
  Proof using H_ENTRY.
    intros m m' acc (BB & (junk & JR) & LE) WM HX.
    destruct sk_entry as (_ & _ & _ & _ & Hl0 & Hb0 & Hb64 & _).
    split; [| split; [exists junk| exact LE]].
    - apply (GzStateP.rw_cells_agree PS m m' _ _ BB WM). intros a Ha.
      cbn in Ha. apply HX. rewrite (GzReadLoopInv1bP.rl1_wa_val a) by lia. lia.
    - apply (GzStateP.rw_cells_agree PS m m' _ _ JR WM). intros a Ha.
      cbn in Ha. apply HX. rewrite (GzReadLoopInv1bP.rl1_wa_val a) by lia. lia.
  Qed.

   
  Lemma sk_same_mem : forall (m m' : mem) st d LBL fc g acc,
    INVR m st d LBL fc g acc -> Frame.wmono PS m m' -> mem_inv PS m' -> stk PS m' lo (bv_unsigned sp + -112) ->
    (forall x : word, m' x = m x) -> INVR m' st d LBL fc g acc.
  Proof using H_ENTRY H_STORE.
    intros m m' st d LBL fc g acc (IK & RH & BU & PO & BA) WM MI STK EQ.
    pose proof RH as (REP & RH').
    split; [exact (H_STORE m m' st d LBL fc g g IK RH WM MI STK (fun x _ => EQ x) eq_refl eq_refl)|].
    split; [split; [|exact RH']|].
    { exact (GzStateP.gzrep_agree PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m m' (Lof d LBL) (Lof d LBL) p g
               GzReadFrameP.gz_defrepC_heap_frame GzReadFrameP.gz_infrepC_heap_frame REP WM
               (fun _ _ => eq_refl) (fun a _ => EQ (wa a))). }
    split; [exact (sk_bufr_keep m m' acc BU WM (fun x _ => EQ x))|].
    split; [exact PO | exact BA].
  Qed.

   
  Lemma sk_have_done : forall m st d LBL fc g ms,
    INVR m st d LBL fc g [] -> 0 < gz_skip g -> gz_skip g <= gz_have g ->
    SKIPMS ms (gz_skip g) m fc ->
    evt PS (fun ms' => exists m', INVR m' st d LBL fc (GzReadM.gz_skip_have_m g) [] /\ MAINMS ms' len b 0 m' fc) ms.
  Proof using H_ENTRY H_STORE.
    intros m st d LBL fc g ms (IK & RH & BU & PO & BA) HS0 HSH
      (F' & ra' & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & x20 & x21 & x22 & x23 & x24 & x25 & x26 & x27 &
       t3 & t4 & t5 & t6 & ->).
    destruct sk_entry as (Hp0 & Hp248 & Hlo & Hsp & Hl0 & Hb0 & Hb64 & Hbp).
    destruct (sk_inv_mach m st d LBL fc g IK) as (MI & STK & FR).
    pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
    pose proof RH as (REP & HEAP & RHE & RW & CPY & F2 & EA & HSZ).
    pose proof REP as (pa & ma & ia & oa & nx & st' & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                       Hs & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hb & Hm & Hap).
    destruct (GzReadBridgeP.gz_cells_view m p g pa ma ia oa nx st' jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 L1 L2 Hc)
      as [HV ZV].
    destruct RHE as (RHI & MOK).
    pose proof RHI as (RM & _ & RBF & RH0 & RNX & _).
    pose proof (GzReadFuelSPf.size_bound g RHI) as SZ. unfold GzReadM.GZ_RD_BUF_MAX in SZ.
    destruct (RNX ltac:(lia)) as (RN0 & RN1).
    pose proof Hr as (RHu & RPs & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RSs & _ & _ & _ & _ &
                      ((RK0 & RPH0) & RSUM)).
    unfold gz_u32, gz_s64, GZ_OFF_MAX in RHu, RPs, RSs, RSUM.
     
    assert (OB : 0 < oa /\ oa + 2 * gz_size g <= ATOP).
    { assert (SZ0 : 0 < gz_size g) by lia.
      destruct RBF as [(Z0 & _)|(_ & bi & ii & bo & oo & EI & LI & EO & LO)]; [lia|].
      pose proof Hrest as (_ & _ & _ & Hbufs & _).
      assert (BT : GzStateP.gz_bufs g = true) by (unfold GzStateP.gz_bufs; apply negb_true_iff, Z.eqb_neq; lia).
      destruct (Hbufs BT) as [_ BO]. rewrite EO in BO. destruct BO as ((k & Lk & Ak & Sk) & _).
      assert (IB : In bo (gz_blks g)).
      { pose proof (GzStateP.in_owned_out g bo oo EO) as IO. unfold GzStateP.gz_owned in IO. revert IO.
        destruct (gz_blks g) as [|x l]; cbn [tl]; [intros []| intros IO; right; exact IO]. }
      pose proof HEAP as (_ & HIN & _). destruct (HIN bo IB) as (k' & Lk' & Ik').
      rewrite Lk in Lk'. injection Lk' as <-.
      destruct (sk_heap_range m st d LBL fc g k IK Ik') as (A0 & A1). lia. }
    assert (NL : GzStateP.gz_next_live g = true).
    { unfold GzStateP.gz_next_live, GzStateP.gz_rd. rewrite RM, Z.eqb_refl. apply Z.ltb_lt. lia. }
    rewrite NL in HV.
    eapply evt_mono.
    { exact (GzReadSegP.grs_done p lo (gz_mode g) (gz_fd g) pa (gz_size g) (gz_want g) ia oa (gz_direct g)
               (GzStateP.pick (GzStateP.gz_rd g) (gz_how g) hw) (GzStateP.pick (GzStateP.gz_rd g) (gz_start g) st')
               (gz_level g) (gz_strategy g) (GzStateP.pick (negb (GzStateP.gz_rd g)) (gz_reset g) rs) 0 ma
               (GzReadBridgeP.pad0_of pad1 (GzStateP.pick (GzStateP.gz_rd g) (gz_junk g) jk) (gz_again g) pad2)
               (le4 (wz (GzStateP.pick (negb (GzStateP.gz_rd g)) (gz_finish g) fn)))
               ltac:(unfold GzReadSegP.GZ_STATE_SIZE; lia)
               len b (gz_skip g) (gz_have g) (oa + gz_next g) (gz_pos g)
               (GzStateP.pick (GzStateP.gz_rd g) (gz_eof g) ef) (gz_past g) (gz_err g)
               ra' ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               x20 x21 x22 x23 x24 x25 x26 x27 F' fc m FR STK ltac:(lia) Hsp HV
               ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) MI). }
    intros ms' (ra'' & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & x20' & x25' & x26' & x27' &
                t3' & t4' & t5' & t6' & m' & -> & FR' & STK' & HP' & MU & WM & MI').
    exists m'. split;
      [| exists F', ra'', t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', x20', x25', x26', x27', t3', t4', t5', t6';
         reflexivity].
     
    assert (EMIN : Z.min (gz_have g) (gz_skip g) = gz_skip g) by lia.
    assert (EH : gz_have (GzReadM.gz_skip_have_m g) = gz_have g - gz_skip g).
    { change (gz_have g - Z.min (gz_have g) (gz_skip g) = gz_have g - gz_skip g). rewrite EMIN. reflexivity. }
    assert (EN : gz_next (GzReadM.gz_skip_have_m g) = gz_next g + gz_skip g).
    { change (gz_next g + Z.min (gz_have g) (gz_skip g) = gz_next g + gz_skip g). rewrite EMIN. reflexivity. }
    assert (EP : gz_pos (GzReadM.gz_skip_have_m g) = gz_pos g + gz_skip g).
    { change (SysState.s64 (gz_pos g + Z.min (gz_have g) (gz_skip g)) = gz_pos g + gz_skip g). rewrite EMIN.
      apply GzSeekM.s64_id. lia. }
    assert (ES : gz_skip (GzReadM.gz_skip_have_m g) = 0).
    { change (gz_skip g - Z.min (gz_have g) (gz_skip g) = 0). rewrite EMIN. lia. }
     
    assert (ZV' : rw_cells PS m' (p + 136)
                    (GzReadBridgeP.zs_cur (if gz_avail_in g =? 0 then ni else GzStateP.gz_ptr_val ia (gz_next_in g))
                       (gz_avail_in g) (if GzStateP.gz_has_def g then GzStateP.gz_ptr_val oa (gz_next_out g) else no)
                       (GzStateP.pick (GzStateP.gz_has_def g) (gz_avail_out g) ao) zr1 zr2)).
    { apply (GzStateP.rw_cells_agree PS m m' _ _ ZV WM). intros a Ha. cbn in Ha.
      apply MU. rewrite (GzReadLoopInv1bP.rl1_wa_val a) by lia. cbn [outside]. split; [lia| exact I]. }
    pose proof (GzReadBridgeP.gz_cells_unview m' p (gz_have g - gz_skip g) (oa + gz_next g + gz_skip g)
                  (gz_pos g + gz_skip g) (gz_mode g) (gz_fd g) pa (gz_size g) (gz_want g) ia oa (gz_direct g)
                  (GzStateP.pick (GzStateP.gz_rd g) (gz_how g) hw) (GzStateP.pick (GzStateP.gz_rd g) (gz_start g) st')
                  (GzStateP.pick (GzStateP.gz_rd g) (gz_eof g) ef) (gz_past g) (gz_level g) (gz_strategy g)
                  (GzStateP.pick (negb (GzStateP.gz_rd g)) (gz_reset g) rs) 0 (gz_err g) ma
                  (GzStateP.pick (GzStateP.gz_rd g) (gz_junk g) jk) (gz_again g)
                  (GzStateP.pick (negb (GzStateP.gz_rd g)) (gz_finish g) fn) pad1 pad2 _ L1 L2 HP' ZV') as UV.
    assert (CELLS : rw_cells PS m' p
                      (GzStateP.gz_cells (GzReadM.gz_skip_have_m g) pa ma ia oa (oa + gz_next g + gz_skip g) st' jk hw ef rs
                         fn ni no ao pad1 pad2 zr1 zr2)).
    { unfold GzStateP.gz_cells. rewrite EH, EP, ES.
      assert (ENX : (if GzStateP.gz_next_live (GzReadM.gz_skip_have_m g) then oa + gz_next (GzReadM.gz_skip_have_m g)
                     else oa + gz_next g + gz_skip g) = oa + gz_next g + gz_skip g).
      { rewrite EN. destruct (GzStateP.gz_next_live (GzReadM.gz_skip_have_m g)); lia. }
      rewrite ENX. exact UV. }
    assert (REP' : GzReadP.rep PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m' (Lof d LBL) p (GzReadM.gz_skip_have_m g)).
    { apply (GzStateRebuildP.gzrep_rebuild PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m m' (Lof d LBL) p g
               (GzReadM.gz_skip_have_m g) pa ma ia oa (oa + gz_next g + gz_skip g) st' jk hw ef rs fn ni no ao
               pad1 pad2 zr1 zr2 GzReadFrameP.gz_defrepC_heap_frame GzReadFrameP.gz_infrepC_heap_frame REP);
        [ | | | exact Hb | exact Hm | exact L1 | exact L2 | exact L3 | exact L4 | exact WM | | exact CELLS].
      - unfold GzStateRebuildP.gz_same_blocks. repeat split; try reflexivity. left. reflexivity.
      - apply (GzStateP.gzrest_rewin_out PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m (Lof d LBL) p g
                 (GzReadM.gz_skip_have_m g) pa ma ia oa Hrest); try reflexivity.
        unfold GzStateP.gz_win_in, gz_out_live. rewrite EH, EN.
        change (gz_mode (GzReadM.gz_skip_have_m g)) with (gz_mode g). rewrite RM, Z.eqb_refl. cbv beta iota.
        destruct (0 <? gz_have g) eqn:E1; [| apply Z.ltb_ge in E1; lia].
        destruct (0 <? gz_have g - gz_skip g) eqn:E2; [right; cbn [fst snd]; lia | left; reflexivity].
      - pose proof Hr as Hr0. unfold gz_ranges, gz_posbound in Hr0 |- *. rewrite EH, EP, ES.
        unfold gz_u32, gz_s64, GZ_OFF_MAX in Hr0 |- *.
        destruct Hr0 as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 &
                         R18 & R19 & R20 & R21 & R22 & R23).
        refine (conj _ (conj _ (conj R3 (conj R4 (conj R5 (conj R6 (conj R7 (conj R8 (conj R9 (conj R10 (conj R11
                  (conj R12 (conj R13 (conj R14 (conj R15 (conj R16 (conj R17 (conj _ (conj R19 (conj R20 (conj R21
                  (conj R22 _)))))))))))))))))))))); lia.
      - intros a Ha Hw.
        assert (A0 : 0 <= a < 2^64).
        { destruct Ha as [Ha|Ha]; [lia|].
          pose proof (sk_owned_range m st d LBL fc g a IK HEAP Ha). lia. }
        apply MU. rewrite (GzReadLoopInv1bP.rl1_wa_val a A0). cbn [outside]. split; [| exact I].
        intros Hin. apply Hw. unfold GzStateP.gz_state_w. left. lia. }
    assert (RH' : RHND m' d LBL (GzReadM.gz_skip_have_m g)).
    { exact (conj REP' (conj HEAP (conj (conj (GzReadFuelSPf.skip_have_rhinv g RHI ltac:(lia)) MOK)
               (conj RW (conj CPY (conj F2 (conj EA HSZ))))))). }
    refine (conj (H_STORE m m' st d LBL fc g (GzReadM.gz_skip_have_m g) IK RH WM MI' STK' _ eq_refl eq_refl)
              (conj RH' (conj (sk_bufr_keep m m' [] BU WM _) (conj _ _)))).
    - intros x Hx. apply MU. cbn [outside]. split; [lia| exact I].
    - intros x Hx. apply MU. cbn [outside]. split; [| exact I]. intros Hin.
      apply (Hbp (bv_unsigned x)); [unfold GzReadP.in_buf; lia | lia].
    - destruct PO as ((PL1 & PL2) & PS0). unfold GzReadLoopInvP.POSR, GzBoundS.gz_lowU. rewrite EH, EP, ES.
      cbn [length Z.of_nat] in PS0 |- *. split; [split|]; lia.
    - intros a Ha Hf. apply (BA a Ha). exact (GzReadLoopInv1bP.rl1_gzfp_ext _ p g _ a eq_refl eq_refl Hf).
  Qed.

   
  Lemma sk_have_more : forall m st d LBL fc g ms,
    INVR m st d LBL fc g [] -> 0 < gz_have g -> gz_have g < gz_skip g ->
    SKIPMS ms (gz_skip g) m fc ->
    evt PS (fun ms' => exists m', INVR m' st d LBL fc (GzReadM.gz_skip_have_m g) []
                                 /\ SKIPMS ms' (gz_skip (GzReadM.gz_skip_have_m g)) m' fc) ms.
  Proof using H_ENTRY H_STORE.
    intros m st d LBL fc g ms (IK & RH & BU & PO & BA) HH0 HSH
      (F' & ra' & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & x20 & x21 & x22 & x23 & x24 & x25 & x26 & x27 &
       t3 & t4 & t5 & t6 & ->).
    destruct sk_entry as (Hp0 & Hp248 & Hlo & Hsp & Hl0 & Hb0 & Hb64 & Hbp).
    destruct (sk_inv_mach m st d LBL fc g IK) as (MI & STK & FR).
    pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
    pose proof RH as (REP & HEAP & RHE & RW & CPY & F2 & EA & HSZ).
    pose proof REP as (pa & ma & ia & oa & nx & st' & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                       Hs & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hb & Hm & Hap).
    destruct (GzReadBridgeP.gz_cells_view m p g pa ma ia oa nx st' jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 L1 L2 Hc)
      as [HV ZV].
    destruct RHE as (RHI & MOK).
    pose proof RHI as (RM & _ & RBF & RH0 & RNX & _).
    pose proof (GzReadFuelSPf.size_bound g RHI) as SZ. unfold GzReadM.GZ_RD_BUF_MAX in SZ.
    destruct (RNX HH0) as (RN0 & RN1).
    pose proof Hr as (RHu & RPs & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RSs & _ & _ & _ & _ &
                      ((RK0 & RPH0) & RSUM)).
    unfold gz_u32, gz_s64, GZ_OFF_MAX in RHu, RPs, RSs, RSUM.
    assert (OB : 0 < oa /\ oa + 2 * gz_size g <= ATOP).
    { assert (SZ0 : 0 < gz_size g) by lia.
      destruct RBF as [(Z0 & _)|(_ & bi & ii & bo & oo & EI & LI & EO & LO)]; [lia|].
      pose proof Hrest as (_ & _ & _ & Hbufs & _).
      assert (BT : GzStateP.gz_bufs g = true) by (unfold GzStateP.gz_bufs; apply negb_true_iff, Z.eqb_neq; lia).
      destruct (Hbufs BT) as [_ BO]. rewrite EO in BO. destruct BO as ((k & Lk & Ak & Sk) & _).
      assert (IB : In bo (gz_blks g)).
      { pose proof (GzStateP.in_owned_out g bo oo EO) as IO. unfold GzStateP.gz_owned in IO. revert IO.
        destruct (gz_blks g) as [|x l]; cbn [tl]; [intros []| intros IO; right; exact IO]. }
      pose proof HEAP as (_ & HIN & _). destruct (HIN bo IB) as (k' & Lk' & Ik').
      rewrite Lk in Lk'. injection Lk' as <-.
      destruct (sk_heap_range m st d LBL fc g k IK Ik') as (A0 & A1). lia. }
    assert (NL : GzStateP.gz_next_live g = true).
    { unfold GzStateP.gz_next_live, GzStateP.gz_rd. rewrite RM, Z.eqb_refl. apply Z.ltb_lt. lia. }
    rewrite NL in HV.
    eapply evt_mono.
    { exact (GzReadSegP.grs_more p lo (gz_mode g) (gz_fd g) pa (gz_size g) (gz_want g) ia oa (gz_direct g)
               (GzStateP.pick (GzStateP.gz_rd g) (gz_how g) hw) (GzStateP.pick (GzStateP.gz_rd g) (gz_start g) st')
               (gz_level g) (gz_strategy g) (GzStateP.pick (negb (GzStateP.gz_rd g)) (gz_reset g) rs) 0 ma
               (GzReadBridgeP.pad0_of pad1 (GzStateP.pick (GzStateP.gz_rd g) (gz_junk g) jk) (gz_again g) pad2)
               (le4 (wz (GzStateP.pick (negb (GzStateP.gz_rd g)) (gz_finish g) fn)))
               ltac:(unfold GzReadSegP.GZ_STATE_SIZE; lia)
               len b (gz_skip g) (gz_have g) (oa + gz_next g) (gz_pos g)
               (GzStateP.pick (GzStateP.gz_rd g) (gz_eof g) ef) (gz_past g) (gz_err g)
               ra' ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               x20 x21 x22 x23 x24 x25 x26 x27 F' fc m FR STK ltac:(lia) Hsp HV
               ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) MI). }
    intros ms' (ra'' & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & x20' & x21' & x22' & x23' & x24' &
                x25' & x26' & x27' & t3' & t4' & t5' & t6' & m' & -> & FR' & STK' & HP' & MU & WM & MI').
    assert (EMIN : Z.min (gz_have g) (gz_skip g) = gz_have g) by lia.
    assert (EH : gz_have (GzReadM.gz_skip_have_m g) = gz_have g - gz_have g).
    { change (gz_have g - Z.min (gz_have g) (gz_skip g) = gz_have g - gz_have g). rewrite EMIN. reflexivity. }
    assert (EN : gz_next (GzReadM.gz_skip_have_m g) = gz_next g + gz_have g).
    { change (gz_next g + Z.min (gz_have g) (gz_skip g) = gz_next g + gz_have g). rewrite EMIN. reflexivity. }
    assert (EP : gz_pos (GzReadM.gz_skip_have_m g) = gz_pos g + gz_have g).
    { change (SysState.s64 (gz_pos g + Z.min (gz_have g) (gz_skip g)) = gz_pos g + gz_have g). rewrite EMIN.
      apply GzSeekM.s64_id. lia. }
    assert (ES : gz_skip (GzReadM.gz_skip_have_m g) = gz_skip g - gz_have g).
    { change (gz_skip g - Z.min (gz_have g) (gz_skip g) = gz_skip g - gz_have g). rewrite EMIN. reflexivity. }
    exists m'. split;
      [| rewrite ES; exists F', ra'', t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', x20', x21', x22', x23', x24',
           x25', x26', x27', t3', t4', t5', t6'; reflexivity].
    assert (ZV' : rw_cells PS m' (p + 136)
                    (GzReadBridgeP.zs_cur (if gz_avail_in g =? 0 then ni else GzStateP.gz_ptr_val ia (gz_next_in g))
                       (gz_avail_in g) (if GzStateP.gz_has_def g then GzStateP.gz_ptr_val oa (gz_next_out g) else no)
                       (GzStateP.pick (GzStateP.gz_has_def g) (gz_avail_out g) ao) zr1 zr2)).
    { apply (GzStateP.rw_cells_agree PS m m' _ _ ZV WM). intros a Ha. cbn in Ha.
      apply MU. rewrite (GzReadLoopInv1bP.rl1_wa_val a) by lia. cbn [outside]. split; [lia| exact I]. }
    pose proof (GzReadBridgeP.gz_cells_unview m' p (gz_have g - gz_have g) (oa + gz_next g + gz_have g)
                  (gz_pos g + gz_have g) (gz_mode g) (gz_fd g) pa (gz_size g) (gz_want g) ia oa (gz_direct g)
                  (GzStateP.pick (GzStateP.gz_rd g) (gz_how g) hw) (GzStateP.pick (GzStateP.gz_rd g) (gz_start g) st')
                  (GzStateP.pick (GzStateP.gz_rd g) (gz_eof g) ef) (gz_past g) (gz_level g) (gz_strategy g)
                  (GzStateP.pick (negb (GzStateP.gz_rd g)) (gz_reset g) rs) (gz_skip g - gz_have g) (gz_err g) ma
                  (GzStateP.pick (GzStateP.gz_rd g) (gz_junk g) jk) (gz_again g)
                  (GzStateP.pick (negb (GzStateP.gz_rd g)) (gz_finish g) fn) pad1 pad2 _ L1 L2 HP' ZV') as UV.
    assert (CELLS : rw_cells PS m' p
                      (GzStateP.gz_cells (GzReadM.gz_skip_have_m g) pa ma ia oa (oa + gz_next g + gz_have g) st' jk hw ef
                         rs fn ni no ao pad1 pad2 zr1 zr2)).
    { unfold GzStateP.gz_cells. rewrite EH, EP, ES.
      assert (ENX : (if GzStateP.gz_next_live (GzReadM.gz_skip_have_m g) then oa + gz_next (GzReadM.gz_skip_have_m g)
                     else oa + gz_next g + gz_have g) = oa + gz_next g + gz_have g).
      { rewrite EN. destruct (GzStateP.gz_next_live (GzReadM.gz_skip_have_m g)); lia. }
      rewrite ENX. exact UV. }
    assert (REP' : GzReadP.rep PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m' (Lof d LBL) p (GzReadM.gz_skip_have_m g)).
    { apply (GzStateRebuildP.gzrep_rebuild PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m m' (Lof d LBL) p g
               (GzReadM.gz_skip_have_m g) pa ma ia oa (oa + gz_next g + gz_have g) st' jk hw ef rs fn ni no ao
               pad1 pad2 zr1 zr2 GzReadFrameP.gz_defrepC_heap_frame GzReadFrameP.gz_infrepC_heap_frame REP);
        [ | | | exact Hb | exact Hm | exact L1 | exact L2 | exact L3 | exact L4 | exact WM | | exact CELLS].
      - unfold GzStateRebuildP.gz_same_blocks. repeat split; try reflexivity. left. reflexivity.
      - apply (GzStateP.gzrest_rewin_out PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m (Lof d LBL) p g
                 (GzReadM.gz_skip_have_m g) pa ma ia oa Hrest); try reflexivity.
        unfold GzStateP.gz_win_in, gz_out_live. rewrite EH, EN.
        change (gz_mode (GzReadM.gz_skip_have_m g)) with (gz_mode g). rewrite RM, Z.eqb_refl. cbv beta iota.
        rewrite Z.sub_diag. left. reflexivity.
      - pose proof Hr as Hr0. unfold gz_ranges, gz_posbound in Hr0 |- *. rewrite EH, EP, ES.
        unfold gz_u32, gz_s64, GZ_OFF_MAX in Hr0 |- *.
        destruct Hr0 as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 &
                         R18 & R19 & R20 & R21 & R22 & R23).
        refine (conj _ (conj _ (conj R3 (conj R4 (conj R5 (conj R6 (conj R7 (conj R8 (conj R9 (conj R10 (conj R11
                  (conj R12 (conj R13 (conj R14 (conj R15 (conj R16 (conj R17 (conj _ (conj R19 (conj R20 (conj R21
                  (conj R22 _)))))))))))))))))))))); lia.
      - intros a Ha Hw.
        assert (A0 : 0 <= a < 2^64).
        { destruct Ha as [Ha|Ha]; [lia|].
          pose proof (sk_owned_range m st d LBL fc g a IK HEAP Ha). lia. }
        apply MU. rewrite (GzReadLoopInv1bP.rl1_wa_val a A0). cbn [outside]. split; [| exact I].
        intros Hin. apply Hw. unfold GzStateP.gz_state_w. left. lia. }
    assert (RH' : RHND m' d LBL (GzReadM.gz_skip_have_m g)).
    { exact (conj REP' (conj HEAP (conj (conj (GzReadFuelSPf.skip_have_rhinv g RHI ltac:(lia)) MOK)
               (conj RW (conj CPY (conj F2 (conj EA HSZ))))))). }
    refine (conj (H_STORE m m' st d LBL fc g (GzReadM.gz_skip_have_m g) IK RH WM MI' STK' _ eq_refl eq_refl)
              (conj RH' (conj (sk_bufr_keep m m' [] BU WM _) (conj _ _)))).
    - intros x Hx. apply MU. cbn [outside]. split; [lia| exact I].
    - intros x Hx. apply MU. cbn [outside]. split; [| exact I]. intros Hin.
      apply (Hbp (bv_unsigned x)); [unfold GzReadP.in_buf; lia | lia].
    - destruct PO as ((PL1 & PL2) & PS0). unfold GzReadLoopInvP.POSR, GzBoundS.gz_lowU. rewrite EH, EP, ES.
      cbn [length Z.of_nat] in PS0 |- *. split; [split|]; lia.
    - intros a Ha Hf. apply (BA a Ha). exact (GzReadLoopInv1bP.rl1_gzfp_ext _ p g _ a eq_refl eq_refl Hf).
  Qed.

  Lemma sk_imghi : AddrPS.img_hi <= lo.
  Proof using H_ENTRY. destruct H_ENTRY as (_ & _ & H3 & _). exact H3. Qed.

  Lemma sk_gzfetch : GzReadSegP.GZ_FETCH = AddrPS.f_gz_fetch.
  Proof using Type. reflexivity. Qed.

   
  Lemma sk_sfetch_pc : 0 <= GzReadSegP.PC_GRD_SFETCH < 2^64 /\ GzReadSegP.PC_GRD_SFETCH mod 2 = 0.
  Proof using Type.
    split; [split; [apply Z.leb_le | apply Z.ltb_lt]; vm_compute; reflexivity | vm_compute; reflexivity].
  Qed.

   
  Definition FCALLMS (ms : machine_state) (m : mem) (fc : bv 32) : Prop :=
    exists (F' : bvmap 5 word) t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6,
      ms = MS (mkR (wz GzReadSegP.PC_GRD_SFETCH) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz p) (wz len) (wz p)
                   a1 a2 a3 a4 a5 a6 a7 (wz b) (wz (-1)) x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
              F' (wz GzReadSegP.GZ_FETCH) fc None m (seg_rom PS).

   
  Lemma sk_to_fetch : forall m st d LBL fc g ms,
    INVR m st d LBL fc g [] -> gz_have g = 0 -> ~ (gz_eof g <> 0 /\ gz_avail_in g = 0) ->
    SKIPMS ms (gz_skip g) m fc -> evt PS (fun ms' => FCALLMS ms' m fc) ms.
  Proof using H_ENTRY.
    intros m st d LBL fc g ms (IK & RH & BU & PO & BA) H0 NE
      (F' & ra' & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & x20 & x21 & x22 & x23 & x24 & x25 & x26 & x27 &
       t3 & t4 & t5 & t6 & ->).
    destruct sk_entry as (Hp0 & Hp248 & Hlo & Hsp & _). pose proof sk_imghi as HIH.
    pose proof RH as (REP & _ & ((RM & _ & _ & _ & _ & RAV & _ & _ & _ & RE01 & _) & _) & _).
    pose proof REP as (pa & ma & ia & oa & nx & st' & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                       Hs & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hb & Hm & Hap).
    destruct (GzReadBridgeP.gz_cells_view m p g pa ma ia oa nx st' jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 L1 L2 Hc)
      as [HV ZV].
    pose proof (GzReadFuelSPf.size_bound g (proj1 (proj1 (proj2 (proj2 RH))))) as SZ. unfold GzReadM.GZ_RD_BUF_MAX in SZ.
    assert (RD : GzStateP.gz_rd g = true) by (unfold GzStateP.gz_rd; rewrite RM; apply Z.eqb_refl).
    unfold GzReadBridgeP.rd_head in HV. rewrite H0 in HV.
    destruct (Z.eq_dec (gz_eof g) 0) as [E0|E0].
    - assert (EP0 : GzStateP.pick (GzStateP.gz_rd g) (gz_eof g) ef = 0) by (rewrite RD; exact E0).
      rewrite EP0 in HV.
      eapply evt_mono; [eapply GzReadSegP.grs_to_fetch; exact HV|].
      intros ms' (a1' & ->).
      exists F', t0, t1, t2, a1', a2, a3, a4, a5, a6, a7, x20, x21, x22, x23, x24, x25, x26, x27, t3, t4, t5, t6.
      reflexivity.
    - assert (AV : gz_avail_in g <> 0) by (intros A0; apply NE; split; assumption).
      destruct (GzReadCurViewP.zs_cur_to_head m (p + 136) _ _ _ _ zr1 zr2 L3 L4 ZV) as (HZS & _).
      eapply evt_mono.
      { eapply (GzReadSegGP.grsg_to_fetch_ok p lo); [ lia | unfold GzReadSegP.GZ_STATE_SIZE; lia | exact HIH | exact HV
                                              | exact HZS | | exact AV | | lia ].
        - unfold GzStateP.pick. rewrite RD. exact E0.
        - unfold GzStateP.pick. rewrite RD. destruct RE01 as [X|X]; rewrite X; lia. }
      intros ms' (a1' & ->).
      exists F', t0, t1, t2, a1', a2, a3, a4, a5, a6, a7, x20, x21, x22, x23, x24, x25, x26, x27, t3, t4, t5, t6.
      reflexivity.
  Qed.

   
  #[local] Abbreviation sk_eofh g := (gz_set_past 1 (GzReadM.gz_set_xfer (gz_have g) (gz_next g) (gz_pos g) 0 g)).

  

  Lemma sk_eofh_have : forall g, gz_have (sk_eofh g) = gz_have g.
  Proof using Type. intros g. reflexivity. Qed.
  Lemma sk_eofh_pos : forall g, gz_pos (sk_eofh g) = gz_pos g.
  Proof using Type. intros g. reflexivity. Qed.
  Lemma sk_eofh_skip : forall g, gz_skip (sk_eofh g) = 0.
  Proof using Type. intros g. reflexivity. Qed.
  Lemma sk_eofh_past : forall g, gz_past (sk_eofh g) = 1.
  Proof using Type. intros g. reflexivity. Qed.
  Lemma sk_eofh_mode : forall g, gz_mode (sk_eofh g) = gz_mode g.
  Proof using Type. intros g. reflexivity. Qed.
  Lemma sk_eofh_nl : forall g, GzStateP.gz_next_live (sk_eofh g) = GzStateP.gz_next_live g.
  Proof using Type. intros g. reflexivity. Qed.

  Lemma sk_eofh_rhinvE : forall g, GzReadRun.gz_rhinvE g -> GzReadRun.gz_rhinvE (sk_eofh g).
  Proof using Type.
    intros g ((R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & RR) & MO).
    split; [|exact MO].
    split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|]. split; [exact R5|].
    split; [exact R6|]. split; [exact R7|]. split; [cbn; lia|]. split; [exact R9|]. split; [exact R10|].
    split; [cbn; right; reflexivity | exact RR].
  Qed.

   
  Definition SERRMS (ms : machine_state) (m : mem) (fc : bv 32) : Prop :=
    exists (F' : bvmap 5 word) ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6,
      ms = MS (mkR ra' (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz p) (wz len) a0 a1 a2 a3 a4 a5 a6 a7
                   (wz b) x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
              F' (wz GzReadSegP.PC_GRD_SERR) fc None m (seg_rom PS).

   
  Lemma sk_eof_skip : forall m st d LBL fc g ms,
    INVR m st d LBL fc g [] -> gz_have g = 0 -> gz_eof g <> 0 -> gz_avail_in g = 0 ->
    ~ (gz_how g = GZIP /\ gz_err g = Z_OK) -> SKIPMS ms (gz_skip g) m fc ->
    evt PS (fun ms' => SERRMS ms' m fc) ms.
  Proof using Type.
    intros m st d LBL fc g ms (IK & RH & BU & PO & BA) H0 E0 A0 NG
      (F' & ra' & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & x20 & x21 & x22 & x23 & x24 & x25 & x26 & x27 &
       t3 & t4 & t5 & t6 & ->).
    pose proof RH as (REP & _ & ((RM & _) & _) & _).
    pose proof REP as (pa & ma & ia & oa & nx & st' & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                       Hs & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hb & Hm & Hap).
    destruct (GzReadBridgeP.gz_cells_view m p g pa ma ia oa nx st' jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 L1 L2 Hc)
      as [HV ZV].
    pose proof Hr as (_ & _ & _ & _ & _ & _ & _ & _ & R9 & _ & _ & R12 & _ & _ & _ & _ & _ & _ & R19 & _).
    unfold gz_s32 in R9, R12, R19.
    assert (RD : GzStateP.gz_rd g = true) by (unfold GzStateP.gz_rd; rewrite RM; apply Z.eqb_refl).
    unfold GzReadBridgeP.rd_head in HV. rewrite H0 in HV.
    destruct (GzReadCurViewP.zs_cur_to_head m (p + 136) _ _ _ _ zr1 zr2 L3 L4 ZV) as (HZS & _).
    rewrite A0 in HZS.
    eapply evt_mono.
    { eapply GzReadSegP.grs_eof_skip; [ exact HV | exact HZS | | | | | ].
      - unfold GzStateP.pick. rewrite RD. unfold GZIP, Z_OK in NG. lia.
      - unfold GzStateP.pick. rewrite RD. lia.
      - lia.
      - unfold GzStateP.pick. rewrite RD. exact E0.
      - unfold GzStateP.pick. rewrite RD. lia. }
    intros ms1 (a0' & a1' & ->).
    exists F', ra', t0, t1, t2, a0', a1', a2, a3, a4, a5, a6, a7, (wz (-1)), x20, x21, x22, x23, x24, x25, x26, x27,
      t3, t4, t5, t6.
    reflexivity.
  Qed.

  

  Lemma sk_heap_not_ro : forall (st : PState) (LBs : list block) (m : mem) (k : block) (x : Z),
    GzCallConcP.gzc_RHEAP st LBs m -> In k LBs -> blk_addr k <= x < blk_addr k + blk_size k ->
    Mem.ro_addr PS (Z_to_bv 64 x) = false.
  Proof using Type.
    intros st LBs m k x HR Hk Hx.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof st LBs m k HR Hk) as (A0 & _ & N0 & AT & IM).
    pose proof (@ATOP_hi rc) as AH.
    rewrite DPSImg.p_ro_addr, unsigned_lit by lia.
    destruct IM as [IM|IM].
    - destruct (Z.leb_spec AddrPS.img_lo x); [lia | reflexivity].
    - destruct (Z.leb_spec AddrPS.img_lo x); cbn [andb]; [| reflexivity].
      destruct (Z.ltb_spec x AddrPS.seg2_lo); [lia | reflexivity].
  Qed.

  Lemma sk_gzerrfn : GzReadSegP.GZ_ERROR_FN = AddrPS.f_gz_error.
  Proof using Type. reflexivity. Qed.

   
  Lemma sk_serr_pc : 0 <= GzReadSegP.PC_GRD_SERR < 2^64 /\ GzReadSegP.PC_GRD_SERR mod 2 = 0.
  Proof using Type.
    split; [split; [apply Z.leb_le | apply Z.ltb_lt]; vm_compute; reflexivity | vm_compute; reflexivity].
  Qed.

   
  Definition ECALLMS (ms : machine_state) (m : mem) (fc : bv 32) : Prop :=
    exists (F' : bvmap 5 word) t0 t1 t2 a3 a4 a5 a6 a7 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6,
      ms = MS (mkR (wz GzReadSegP.PC_GRD_SERR) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz p) (wz len) (wz p)
                   (wz (-5)) (wz GzReadSegP.GDC_MSG_EOF) a3 a4 a5 a6 a7 (wz b) (wz (-1)) x20 x21 x22 x23 x24 x25 x26 x27
                   t3 t4 t5 t6)
              F' (wz GzReadSegP.GZ_ERROR_FN) fc None m (seg_rom PS).

   
  Lemma sk_eof_err : forall m st d LBL fc g ms,
    INVR m st d LBL fc g [] -> gz_have g = 0 -> gz_eof g <> 0 -> gz_avail_in g = 0 ->
    gz_how g = GZIP -> gz_err g = Z_OK -> SKIPMS ms (gz_skip g) m fc ->
    evt PS (fun ms' => ECALLMS ms' m fc) ms.
  Proof using Type.
    intros m st d LBL fc g ms (IK & RH & BU & PO & BA) H0 E0 A0 HG HE
      (F' & ra' & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & x20 & x21 & x22 & x23 & x24 & x25 & x26 & x27 &
       t3 & t4 & t5 & t6 & ->).
    pose proof RH as (REP & _ & ((RM & _) & _) & _).
    pose proof REP as (pa & ma & ia & oa & nx & st' & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                       Hs & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hb & Hm & Hap).
    destruct (GzReadBridgeP.gz_cells_view m p g pa ma ia oa nx st' jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 L1 L2 Hc)
      as [HV ZV].
    pose proof Hr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & R12 & _).
    unfold gz_s32 in R12.
    assert (RD : GzStateP.gz_rd g = true) by (unfold GzStateP.gz_rd; rewrite RM; apply Z.eqb_refl).
    unfold GzReadBridgeP.rd_head in HV. rewrite H0, HE in HV.
    destruct (GzReadCurViewP.zs_cur_to_head m (p + 136) _ _ _ _ zr1 zr2 L3 L4 ZV) as (HZS & _).
    rewrite A0 in HZS.
    eapply evt_mono.
    { eapply GzReadSegP.grs_eof_err; [ exact HV | exact HZS | | | ].
      - unfold GzStateP.pick. rewrite RD. exact HG.
      - unfold GzStateP.pick. rewrite RD. exact E0.
      - unfold GzStateP.pick. rewrite RD. lia. }
    intros ms1 (t0' & t1' & t2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & ->).
    exists F', t0', t1', t2', a3', a4', a5', a6', a7', x20, x21, x22, x23, x24, x25, x26, x27, t3', t4', t5', t6'.
    reflexivity.
  Qed.

  Lemma sk_eofh_same : forall g, GzStateRebuildP.gz_same_blocks g (sk_eofh g).
  Proof using Type. intros g. unfold GzStateRebuildP.gz_same_blocks. repeat split; try reflexivity. left. reflexivity. Qed.

  Lemma sk_eofh_rest : forall (m : mem) L g pa ma ia oa, gz_mode g = GZ_READ -> gz_have g = 0 ->
    GzStateP.gzrest PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m L p g pa ma ia oa ->
    GzStateP.gzrest PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m L p (sk_eofh g) pa ma ia oa.
  Proof using Type.
    intros m L g pa ma ia oa RM H0 Hrest.
    assert (E : gz_out_live (sk_eofh g) = (0, 0)).
    { unfold gz_out_live. rewrite sk_eofh_mode, sk_eofh_have, RM, H0. reflexivity. }
    apply (GzStateP.gzrest_rewin_out PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m L p g
             (sk_eofh g) pa ma ia oa Hrest); try reflexivity.
    unfold GzStateP.gz_win_in. rewrite E. left. reflexivity.
  Qed.

  Lemma sk_eofh_ranges : forall g, gz_ranges g -> gz_ranges (sk_eofh g).
  Proof using Type.
    intros g Hr. pose proof Hr as Hr0. unfold gz_ranges, gz_posbound in Hr0 |- *.
    rewrite sk_eofh_skip, sk_eofh_past, sk_eofh_have, sk_eofh_pos.
    destruct Hr0 as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9' & R10 & R11 & R12' & R13 & R14 & R15 & R16 & R17 &
                     R18 & R19' & R20 & R21 & R22 & R23).
    refine (conj R1 (conj R2 (conj R3 (conj R4 (conj R5 (conj R6 (conj R7 (conj R8 (conj R9' (conj R10 (conj R11
              (conj R12' (conj _ (conj R14 (conj R15 (conj R16 (conj R17 (conj _ (conj R19' (conj R20 (conj R21
              (conj R22 _))))))))))))))))))))));
      unfold gz_s32, gz_s64, GZ_OFF_MAX in *; lia.
  Qed.

   
  Lemma sk_past_rep : forall (m m' : mem) L g pa ma ia oa nx st' jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
    GzReadP.rep PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m L p g -> gz_mode g = GZ_READ -> gz_have g = 0 ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    gz_ranges g -> GzStateP.gzrest PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m L p g pa ma ia oa ->
    (GzStateP.gz_bufs g = false -> gz_in g = None /\ gz_out g = None) ->
    (gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE) -> Frame.wmono PS m m' ->
    (forall a, (p <= a < p + 248 \/ GzStateP.gz_blks_fp L (GzStateP.gz_owned g) a) -> ~ GzStateP.gz_state_w p a ->
       m' (wa a) = m (wa a)) ->
    rw_cells PS m' p (GzStateP.gz_cells (sk_eofh g) pa ma ia oa nx st' jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    GzReadP.rep PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m' L p (sk_eofh g).
  Proof using Type.
    intros m m' L g pa ma ia oa nx st' jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 REP RM H0 L1 L2 L3 L4 Hr Hrest Hb Hm
      WM HMEQ CELLS.
    apply (GzStateRebuildP.gzrep_rebuild PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m m' L p g
             (sk_eofh g) pa ma ia oa nx st' jk hw ef rs fn ni no ao
             pad1 pad2 zr1 zr2 GzReadFrameP.gz_defrepC_heap_frame GzReadFrameP.gz_infrepC_heap_frame REP);
      [ exact (sk_eofh_same g) | exact (sk_eofh_rest m L g pa ma ia oa RM H0 Hrest) | exact (sk_eofh_ranges g Hr)
      | exact Hb | exact Hm | exact L1 | exact L2 | exact L3 | exact L4 | exact WM | exact HMEQ | exact CELLS].
  Qed.

   
  Lemma sk_past : forall m st d LBL fc g ms,
    INVR m st d LBL fc g [] -> gz_have g = 0 -> GzReadRun.gz_rdW (sk_eofh g) -> SERRMS ms m fc ->
    evt PS (fun ms' => exists m', INVR m' st d LBL fc (sk_eofh g) [] /\ MAINMS ms' len b 0 m' fc) ms.
  Proof using H_ENTRY H_STORE.
    intros m st d LBL fc g ms (IK & RH & BU & PO & BA) H0 RW'
      (F' & ra' & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & x19 & x20 & x21 & x22 & x23 & x24 & x25 & x26 &
       x27 & t3 & t4 & t5 & t6 & ->).
    destruct sk_entry as (Hp0 & Hp248 & Hlo & Hsp & Hl0 & Hb0 & Hb64 & Hbp).
    destruct (sk_inv_mach m st d LBL fc g IK) as (MI & STK & FR).
    pose proof RH as (REP & HEAP & RHE & RW & CPY & F2 & EA & HSZ).
    pose proof REP as (pa & ma & ia & oa & nx & st' & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                       Hs & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hb & Hm & Hap).
    destruct (GzReadBridgeP.gz_cells_view m p g pa ma ia oa nx st' jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 L1 L2 Hc)
      as [HV ZV].
    pose proof RHE as ((RM & _) & _).
    assert (RD : GzStateP.gz_rd g = true) by (unfold GzStateP.gz_rd; rewrite RM; apply Z.eqb_refl).
    assert (NL : GzStateP.gz_next_live g = false).
    { unfold GzStateP.gz_next_live. rewrite RD, H0. reflexivity. }
    rewrite NL in HV. unfold GzReadBridgeP.rd_head in HV. rewrite H0 in HV.
    eapply evt_mono.
    { exact (GzReadSegP.grs_past p lo _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ltac:(unfold GzReadSegP.GZ_STATE_SIZE; lia)
               len b 0 _ _ _ _ _ _ ra' ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
               s11 t3 t4 t5 t6 x19 x20 x21 x22 x23 x24 x25 x26 x27 F' fc m FR STK ltac:(lia) Hsp HV MI). }
    intros ms' (ra'' & t0' & t1' & t2' & a0'' & a1'' & a2' & a3' & a4' & a5' & a6' & a7' & x20' & x25' & x26' & x27' &
                t3' & t4' & t5' & t6' & m' & -> & FR' & STK' & HP' & MU & WM & MI').
    exists m'. split;
      [| exists F', ra'', t0', t1', t2', a0'', a1'', a2', a3', a4', a5', a6', a7', x20', x25', x26', x27', t3', t4', t5', t6';
         reflexivity].
    assert (ZV' : rw_cells PS m' (p + 136)
                    (GzReadBridgeP.zs_cur (if gz_avail_in g =? 0 then ni else GzStateP.gz_ptr_val ia (gz_next_in g))
                       (gz_avail_in g) (if GzStateP.gz_has_def g then GzStateP.gz_ptr_val oa (gz_next_out g) else no)
                       (GzStateP.pick (GzStateP.gz_has_def g) (gz_avail_out g) ao) zr1 zr2)).
    { apply (GzStateP.rw_cells_agree PS m m' _ _ ZV WM). intros a Ha. cbn in Ha.
      apply MU. rewrite (GzReadLoopInv1bP.rl1_wa_val a) by lia. cbn [outside]. split; [lia| exact I]. }
    pose proof (GzReadBridgeP.gz_cells_unview m' p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pad1 pad2 _ L1 L2 HP' ZV')
      as UV.
    assert (CELLS : rw_cells PS m' p
                      (GzStateP.gz_cells (sk_eofh g) pa ma ia oa nx st' jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)).
    { unfold GzStateP.gz_cells. rewrite sk_eofh_nl, NL, sk_eofh_have, H0. exact UV. }
    assert (HMEQ : forall a, (p <= a < p + 248 \/ GzStateP.gz_blks_fp (Lof d LBL) (GzStateP.gz_owned g) a) ->
                     ~ GzStateP.gz_state_w p a -> m' (wa a) = m (wa a)).
    { intros a Ha Hw.
      assert (A0' : 0 <= a < 2^64).
      { destruct Ha as [Ha|Ha]; [lia|].
        pose proof (sk_owned_range m st d LBL fc g a IK HEAP Ha). pose proof (@ATOP_range rc) as AR.
        unfold ATOP_MIN, ATOP_MAX in AR. lia. }
      apply MU. rewrite (GzReadLoopInv1bP.rl1_wa_val a A0'). cbn [outside]. split; [| exact I].
      intros Hin. apply Hw. unfold GzStateP.gz_state_w. left. lia. }
    pose proof (sk_past_rep m m' (Lof d LBL) g pa ma ia oa nx st' jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 REP RM H0
                  L1 L2 L3 L4 Hr Hrest Hb Hm WM HMEQ CELLS) as REP'.
    pose proof (sk_eofh_rhinvE g RHE) as RHE'.
    assert (RH' : RHND m' d LBL (sk_eofh g)).
    { split; [exact REP'|]. split; [exact HEAP|]. split; [exact RHE'|]. split; [exact RW'|].
      split; [exact CPY|]. split; [exact F2|]. split; [exact EA|]. exact HSZ. }
    refine (conj (H_STORE m m' st d LBL fc g (sk_eofh g) IK RH WM MI' STK' _ eq_refl eq_refl)
              (conj RH' (conj (sk_bufr_keep m m' [] BU WM _) (conj _ _)))).
    - intros x Hx. apply MU. cbn [outside]. split; [lia| exact I].
    - intros x Hx. apply MU. cbn [outside]. split; [| exact I]. intros Hin.
      apply (Hbp (bv_unsigned x)); [unfold GzReadP.in_buf; lia | lia].
    - destruct PO as ((PL1 & PL2) & PS0). unfold GzReadLoopInvP.POSR, GzBoundS.gz_lowU.
      rewrite sk_eofh_skip, sk_eofh_have, sk_eofh_pos. cbn [length Z.of_nat] in PS0 |- *. split; [split|]; lia.
    - intros a Ha Hf. apply (BA a Ha). exact (GzReadLoopInv1bP.rl1_gzfp_ext _ p g _ a eq_refl eq_refl Hf).
  Qed.

   
  Section Loop.
    Variables (Bt : Type) (K : (Z * gzst) -> GH -> SMG Bt) (Q : Bt * DS -> PState -> machine_state -> Prop)
              (n2 j2 : Z) (own2 : (Z * gzst) -> list N) (R2 : (Z * gzst) -> Bt -> list N -> Prop).
     
    Hypothesis HKrun : forall r1, GzReadRun.gz_rhinvE (snd r1) /\ GzReadRun.gz_rdW (snd r1) ->
      GzRunFacts.gz_runL n2 j2 ZHooksD.G0 (K r1) (own2 r1) (R2 r1).
    Hypothesis HKlfr : forall r1, GzRunFacts.gz_lfr ZHooksD.G0 (K r1).
    Hypothesis HN2 : n2 <= 2^30.
    Hypothesis HMAIN : forall g1 d1 st1 LBL1 fc1 m' ms1,
      INVR m' st1 d1 LBL1 fc1 g1 [] -> gz_skip g1 = 0 -> MAINMS ms1 len b 0 m' fc1 ->
      GzReadLoopInvP.TICKB d0 (K (0, g1)) d1 ->
      implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (K (0, g1)) d1) st1 Q ms1.
    Hypothesis HRET : forall rc1 g1 d1 st1 LBL1 fc1 m' ms1,
      rc1 = -1 -> INVR m' st1 d1 LBL1 fc1 g1 [] -> RETMS ms1 0 m' fc1 ->
      GzReadLoopInvP.TICKB d0 (K (rc1, g1)) d1 ->
      implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (K (rc1, g1)) d1) st1 Q ms1.

    #[local] Abbreviation SK n g := (fun hk => ZIface.sbind (GzReadM.gz_skip_m strerr gzerr (@GzReadFuel.rd_look strerr)
                                              (@GzReadFuel.rd_decomp strerr f) hk n f g) (fun r => K r hk)).

     
    Definition SKIPH (n : nat) : Prop := forall g d st LBL fc m ms,
      INVR m st d LBL fc g [] -> 0 < gz_skip g -> GzReadFuelSPf.fj g (ZHooksS.gs0 d) ->
      GzReadFuelSPf.sphi g (ZHooksS.gs0 d) < Z.of_nat n -> SKIPMS ms (gz_skip g) m fc ->
      GzReadLoopInvP.TICKB d0 (SK n g) d ->
      implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (SK n g) d) st Q ms.

    

    Lemma sk_eoferr_run_eq : forall n g gh g1 gh1, gz_have g = 0 -> gz_eof g <> 0 -> gz_avail_in g = 0 ->
      gz_how g = GZIP -> gz_err g = Z_OK ->
      GzErrorS.gz_error_h H0G g ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof) gh = Prog.MRet (g1, gh1) ->
      SK (S n) g H0G gh
      = ZIface.sbind (GzErrorS.gz_error_h H0G g ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof))
          (fun g2 => K (0, sk_eofh g2) H0G) gh.
    Proof using Type.
      intros n g gh g1 gh1 H0 E0 A0 HG HE E1.
      assert (B1 : negb (gz_have g =? 0) = false) by (rewrite H0; reflexivity).
      assert (B2 : (negb (gz_eof g =? 0)) && (gz_avail_in g =? 0) = true).
      { rewrite A0, (proj2 (Z.eqb_neq _ _) E0). reflexivity. }
      assert (B3 : (gz_how g =? GZIP) && (gz_err g =? Z_OK) = true) by (rewrite HG, HE; reflexivity).
      cbv beta. unfold GzReadM.gz_skip_m. cbn [GzReadM.gz_skip_loop]. rewrite B1, B2, B3. cbv beta iota zeta.
      unfold ZIface.sbind. rewrite E1. cbn [Prog.mbind fst snd]. reflexivity.
    Qed.

    

    Lemma sk_eoferr_turn : forall n g d st LBL fc m ms, INVR m st d LBL fc g [] -> gz_have g = 0 ->
      gz_eof g <> 0 -> gz_avail_in g = 0 -> gz_how g = GZIP -> gz_err g = Z_OK -> SKIPMS ms (gz_skip g) m fc ->
      GzReadLoopInvP.TICKB d0 (SK (S n) g) d ->
      implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (SK (S n) g) d) st Q ms.
    Proof using H_ENTRY H_STORE H_GZERR H_CALLEE H_BAPART H_BUFKEEP HKrun HKlfr HN2 HMAIN.
      intros n g d st LBL fc m ms INV H0 E0 A0 HG HE MS TB.
       
      pose proof TB as TB0.
      assert (B1 : negb (gz_have g =? 0) = false) by (rewrite H0; reflexivity).
      assert (B2 : (negb (gz_eof g =? 0)) && (gz_avail_in g =? 0) = true).
      { rewrite A0, (proj2 (Z.eqb_neq _ _) E0). reflexivity. }
      assert (B3 : (gz_how g =? GZIP) && (gz_err g =? Z_OK) = true) by (rewrite HG, HE; reflexivity).
      unfold GzReadLoopInvP.TICKB, GzReadM.gz_skip_m in TB0. cbn [GzReadM.gz_skip_loop] in TB0.
      rewrite B1, B2, B3 in TB0. cbv beta iota zeta in TB0.
      destruct TB0 as (rF & ghF & EF & _).
      apply GzReadCP0.sbind_mret in EF as (x1 & ghx & EX1 & _).
      apply GzReadCP0.sbind_mret in EX1 as (g1 & gh1 & E1 & _).
      pose proof (sk_eoferr_run_eq n g (ZHooksS.gs0 d) g1 gh1 H0 E0 A0 HG HE E1) as EQ.
      apply (GzZrC5.zliftS_run_eq (SK (S n) g)
               (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof))
                            (fun g2 => K (0, sk_eofh g2) hk)) d st Q ms EQ).
      assert (TB' : GzReadLoopInvP.TICKB d0
                      (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof))
                                   (fun g2 => K (0, sk_eofh g2) hk)) d).
      { destruct TB as (r & gh & ER & TT). exists r, gh. split; [exact (eq_trans (eq_sym EQ) ER) | exact TT]. }
       
      eapply implM_evt; [exact (sk_eof_err m st d LBL fc g ms INV H0 E0 A0 HG HE MS)|].
      intros ms1 (F' & t0 & t1 & t2 & a3 & a4 & a5 & a6 & a7 & x20 & x21 & x22 & x23 & x24 & x25 & x26 & x27 &
                  t3 & t4 & t5 & t6 & ->).
      rewrite sk_gzerrfn.
      pose proof sk_serr_pc as (PCB & PCE).
      destruct sk_entry as (Hp0 & Hp248 & Hlo & Hsp & Hl0 & Hb0 & Hb64 & Hbp).
      pose proof INV as (IK & (REP & _) & _).
      destruct (GzReadLoopInv1bP.rl1_inv_mem Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                  s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 m st d LBL fc g IK) as (MI & RHP & _).
       
      assert (MSGA : bv_unsigned (wz GzReadSegP.GDC_MSG_EOF) = GzReadEofMsgP.rd_eof_msg_addr).
      { pose proof GzReadEofMsgP.rd_eof_msg_bounds as (MB0 & MB47 & _).
        pose proof (Nat2Z.is_nonneg (length GzReadEofMsgP.rd_eof_msg_slack)) as MBN.
        assert (GE : GzReadSegP.GDC_MSG_EOF = GzReadEofMsgP.rd_eof_msg_addr) by reflexivity.
        rewrite GE. apply unsigned_lit. lia. }
      assert (RMSG : GzReadErrStepP.RES_MSG m (LB ++ LBL) spk tp (Lof d LBL) p g (wz GzReadSegP.GDC_MSG_EOF)
                       (Some GzReadM.msg_unexpected_eof)).
      { unfold GzReadErrStepP.RES_MSG. cbv beta iota. rewrite MSGA.
        apply (GzReadEofMsgP.rd_eof_msg_ok GzCallConcP.gzc_SYS_B GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rclient
                 GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzReadLoopInvP.ROSTR m (LB ++ LBL) spk tp (Lof d LBL) p g MI).
        - intros i Hi. apply GzReadEofMsgP.rd_eof_range_ro.
          pose proof (Nat2Z.is_nonneg (length GzReadEofMsgP.rd_eof_msg_slack)). lia.
        - exact REP.
        - intros b0 k x Lk Hx.
          exact (sk_heap_not_ro st (LB ++ LBL) m k x RHP
                   (in_or_app _ _ _ (or_intror (LibBlkMap.bmap_In _ _ _ _ Lk))) Hx). }
      apply (GzReadErrStepP.gz_read_err_stepP Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len
               s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f H_ENTRY H_GZERR H_CALLEE H_BAPART H_BUFKEEP Bt
               (fun g2 hk => K (0, sk_eofh g2) hk) Q n2 j2 (fun g2 => own2 (0, sk_eofh g2))
               (fun g2 => R2 (0, sk_eofh g2))
               (fun g2 HG2 => HKrun (0, sk_eofh g2) (conj (sk_eofh_rhinvE g2 (proj1 HG2)) (proj2 HG2)))
               (fun g2 => HKlfr (0, sk_eofh g2))
               ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof) [] g d st LBL fc m);
        [ exact INV | right; left; reflexivity | apply unsigned_lit; lia | vm_compute; reflexivity
        | rewrite unsigned_lit by exact PCB; exact PCE | exact RMSG | lia | exact TB' | ].
       
      intros alloc d1 st1 LBL1 fc1 m' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F1 INV1 TB1.
      rewrite (MState.ret_pc_even _ PCB PCE).
      pose proof INV1 as (_ & (_ & _ & _ & RW1 & _) & _).
      assert (H01 : gz_have (gz_error_m g ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof) alloc) = 0).
      { rewrite sk_error_m_have. exact H0. }
      eapply implM_evt.
      { apply (sk_past m' st1 d1 LBL1 fc1 _ _ INV1 H01 RW1).
        exists F1, (wz GzReadSegP.PC_GRD_SERR), t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', (wz (-1)),
          x20, x21, x22, x23, x24, x25, x26, x27, t3', t4', t5', t6'.
        reflexivity. }
      intros ms' (m'' & INV' & MS').
      exact (HMAIN _ d1 st1 LBL1 fc1 m'' ms' INV' (sk_eofh_skip _) MS' TB1).
    Qed.

    

    Definition sk_rest (n : nat) (r : Z * gzst) : GH -> SMG Bt :=
      fun hk => ZIface.sbind
        (let '(rc1, g1) := r in
         if (rc1 =? -1) && (gz_have g1 =? 0) then ZIface.sret (-1, g1)
         else if gz_skip g1 =? 0 then ZIface.sret (0, g1)
         else GzReadM.gz_skip_loop strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk n f g1)
        (fun r' => K r' hk).

    Lemma sk_rest_run : forall n r, GzReadRun.gz_rhinvE (snd r) /\ GzReadRun.gz_rdW (snd r) ->
      GzReadFetchStepP.fs_krun (6 + n2) (sk_rest n r).
    Proof using HKrun.
      intros n [rc1 g1] (RH1 & RW1). cbn [snd] in RH1, RW1. unfold sk_rest. cbv beta iota zeta.
      destruct ((rc1 =? -1) && (gz_have g1 =? 0)).
      - apply (GzReadFetchStepP.fs_krun_weaken n2); [lia|].
        exact (GzReadFetchStepP.fs_krun_of_runL n2 j2 _ _ _ (HKrun (-1, g1) (conj RH1 RW1))).
      - destruct (gz_skip g1 =? 0).
        + apply (GzReadFetchStepP.fs_krun_weaken n2); [lia|].
          exact (GzReadFetchStepP.fs_krun_of_runL n2 j2 _ _ _ (HKrun (0, g1) (conj RH1 RW1))).
        + exact (GzReadFetchStepP.fs_krun_bind 6 6 n2 _ (fun r' hk => K r' hk) (gz_blks g1) (GzReadRun.rrelW g1)
                   (GzReadRunW2Pf.gz_skip_runW2 g1 f n RH1 RW1)
                   (fun a kept HR => GzReadFetchStepP.fs_krun_of_runL n2 j2 _ _ _
                                        (HKrun a (conj (proj1 (proj1 HR)) (proj2 HR))))).
    Qed.

    Lemma sk_rest_lfr : forall n r, GzRunFacts.gz_lfr ZHooksD.G0 (sk_rest n r).
    Proof using HKlfr.
      intros n [rc1 g1]. unfold sk_rest. cbv beta iota zeta.
      apply GzRunFacts.gz_lfr_bind; [| intros a; exact (HKlfr a)].
      destruct ((rc1 =? -1) && (gz_have g1 =? 0)); [apply GzRunFacts.gz_lfr_ret|].
      destruct (gz_skip g1 =? 0); [apply GzRunFacts.gz_lfr_ret|].
      exact (GzReadLfrS.gz_skip_m_lfr_rd strerr f ZHooksD.G0 n f g1).
    Qed.

     
    Lemma sk_fetch_run_eq : forall n g gh x gh1, gz_have g = 0 -> ~ (gz_eof g <> 0 /\ gz_avail_in g = 0) ->
      FETCHM H0G g gh = Prog.MRet (x, gh1) ->
      SK (S n) g H0G gh = ZIface.sbind (FETCHM H0G g) (fun r => sk_rest n r H0G) gh.
    Proof using Type.
      intros n g gh x gh1 H0 NE E1.
      assert (B1 : negb (gz_have g =? 0) = false) by (rewrite H0; reflexivity).
      assert (B2 : (negb (gz_eof g =? 0)) && (gz_avail_in g =? 0) = false).
      { destruct (Z.eqb_spec (gz_eof g) 0) as [X|X]; [reflexivity|].
        destruct (Z.eqb_spec (gz_avail_in g) 0) as [Y|Y]; [exfalso; exact (NE (conj X Y))| reflexivity]. }
      cbv beta. unfold GzReadM.gz_skip_m. cbn [GzReadM.gz_skip_loop]. rewrite B1, B2. cbv beta iota zeta.
      unfold ZIface.sbind. rewrite E1. cbn [Prog.mbind fst snd]. destruct x as [rc1 g1]. reflexivity.
    Qed.

    

    Lemma sk_fetch_turn : forall n, SKIPH n -> forall g d st LBL fc m ms,
      INVR m st d LBL fc g [] -> 0 < gz_skip g -> GzReadFuelSPf.fj g (ZHooksS.gs0 d) ->
      GzReadFuelSPf.sphi g (ZHooksS.gs0 d) < Z.of_nat (S n) -> gz_have g = 0 ->
      ~ (gz_eof g <> 0 /\ gz_avail_in g = 0) -> SKIPMS ms (gz_skip g) m fc ->
      GzReadLoopInvP.TICKB d0 (SK (S n) g) d ->
      implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (SK (S n) g) d) st Q ms.
    Proof using H_ENTRY H_STORE H_FETCH H_CALLEE H_BAPART H_BUFKEEP HKrun HKlfr HN2 HRET.
      intros n IH g d st LBL fc m ms INV HS0 FJ SPH H0 NE MS TB.
      pose proof INV as (_ & (REP & _ & (RHI & MOK) & RW & _ & (_ & SW & _) & EA & _) & _).
      pose proof H_ENTRY as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HFU & _).
      destruct sk_entry as (Hp0 & Hp248 & Hlo & Hsp & Hl0 & Hb0 & Hb64 & Hbp).
      pose proof REP as (pa & ma & ia & oa & nx & st' & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                         Hs & Hc & L1 & L2 & L3 & L4 & Hr & _).
      pose proof Hr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RSs & _).
      unfold gz_s64 in RSs.
       
      destruct (GzReadRunPd.gz_fetch_runW g f (conj (conj RHI H0) MOK) RW (ZHooksS.gs0 d) SW)
        as ([rc0 g10] & gh10 & es0 & E0 & _).
      pose proof (sk_fetch_run_eq n g (ZHooksS.gs0 d) (rc0, g10) gh10 H0 NE E0) as EQ.
      apply (GzZrC5.zliftS_run_eq (SK (S n) g) (fun hk => ZIface.sbind (FETCHM hk g) (fun r => sk_rest n r hk))
               d st Q ms EQ).
      assert (TB' : GzReadLoopInvP.TICKB d0 (fun hk => ZIface.sbind (FETCHM hk g) (fun r => sk_rest n r hk)) d).
      { destruct TB as (r & gh & ER & TT). exists r, gh. split; [exact (eq_trans (eq_sym EQ) ER) | exact TT]. }
       
      eapply implM_evt; [exact (sk_to_fetch m st d LBL fc g ms INV H0 NE MS)|].
      intros ms1 (F' & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & x20 & x21 & x22 & x23 & x24 & x25 & x26 & x27 &
                  t3 & t4 & t5 & t6 & ->).
      rewrite sk_gzfetch.
      pose proof sk_sfetch_pc as (PCB & PCE).
      apply (GzReadFetchStepP.gz_read_fetch_stepW Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len
               s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f H_ENTRY H_FETCH H_CALLEE H_BAPART H_BUFKEEP Bt
               (sk_rest n) Q (6 + n2) (sk_rest_run n) (sk_rest_lfr n) ltac:(lia) [] g d st LBL fc m);
        [ exact INV | exact H0 | apply unsigned_lit; lia | rewrite unsigned_lit by exact PCB; exact PCE | exact TB' | ].
       
      intros rc1 g1 gh1 d1 st1 LBL1 fc1 m' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F1 E1 LY INV1 TB1.
      rewrite (MState.ret_pc_even _ PCB PCE).
      pose proof (GzReadFuelSPf.gz_fetch_m_skip ZHooksD.G0 f f g (ZHooksS.gs0 d) (rc1, g1) gh1 E1) as ES1.
      cbn [snd] in ES1.
      pose proof (sk_fetch_rc f f g (ZHooksS.gs0 d) (rc1, g1) gh1 E1) as RC1. cbn [fst] in RC1.
      pose proof INV1 as (IK1 & RH1 & _).
      pose proof RH1 as (REP1 & _ & (RHI1 & _) & _).
      destruct (sk_inv_mach m' st1 d1 LBL1 fc1 g1 IK1) as (MI1 & STK1 & FR1).
      pose proof REP1 as (pa1 & ma1 & ia1 & oa1 & nx1 & st1' & jk1 & hw1 & ef1 & rs1 & fn1 & ni1 & no1 & ao1 & pad11 &
                          pad21 & zr11 & zr21 & Hs1 & Hc1 & L11 & L21 & _).
      destruct (GzReadBridgeP.gz_cells_view m' p g1 pa1 ma1 ia1 oa1 nx1 st1' jk1 hw1 ef1 rs1 fn1 ni1 no1 ao1 pad11 pad21
                  zr11 zr21 L11 L21 Hc1) as [HV1 _].
      unfold GzReadBridgeP.rd_head in HV1.
      pose proof (GzReadFuelSPf.size_bound g1 RHI1) as SZ1. unfold GzReadM.GZ_RD_BUF_MAX in SZ1.
      pose proof RHI1 as (_ & _ & _ & RH01 & RNX1 & _).
      assert (HHB : 0 <= gz_have g1 < 2^31).
      { destruct (Z_lt_le_dec 0 (gz_have g1)) as [Hp|Hn]; [destruct (RNX1 Hp); lia | lia]. }
      assert (SYS : ZHooksS.gs_sys (ZHooksS.gs0 d1) = ZHooksS.gs_sys gh1) by (rewrite <- LY; reflexivity).
      match goal with |- ?G => assert (LOOP : rc1 = 0 \/ (rc1 = -1 /\ gz_have g1 <> 0) -> G) end.
      {  
        intros HR2.
        assert (NR : ~ (rc1 = -1 /\ gz_have g1 = 0)) by (intros (X & Y); destruct HR2 as [Z0|(_ & Z1)]; lia).
        assert (BR : ((rc1 =? -1) && (gz_have g1 =? 0)) = false).
        { destruct (Z.eqb_spec rc1 (-1)) as [X|X]; [|reflexivity].
          destruct (Z.eqb_spec (gz_have g1) 0) as [Y|Y]; [exfalso; exact (NR (conj X Y)) | reflexivity]. }
        assert (BS : (gz_skip g1 =? 0) = false) by (apply Z.eqb_neq; lia).
        assert (RUN : forall gh, sk_rest n (rc1, g1) H0G gh = SK n g1 H0G gh).
        { intros gh. unfold sk_rest. cbv beta iota zeta. rewrite BR, BS. reflexivity. }
        eapply implM_evt.
        { eapply (GzReadSegP.grs_fetch_loop p lo);
            [exact FR1 | exact STK1 | lia | exact Hsp | exact HV1 | exact HR2 | lia | lia | exact MI1]. }
        intros ms2 (ra2 & t02 & t12 & t22 & a12 & a22 & a32 & a42 & a52 & a62 & a72 & x202 & x212 & x222 & x232 & x242 &
                    x252 & x262 & x272 & t32 & t42 & t52 & t62 & m'' & -> & _ & STK2 & _ & MU & WM & MI2).
        apply (GzZrC5.zliftS_run_eq (sk_rest n (rc1, g1)) (SK n g1) d1 st1 Q _ (RUN _)).
        destruct (GzReadSkipNx.skip_turn_fetch f g (ZHooksS.gs0 d) rc1 g1 gh1 FJ EA H0 NE HFU E1 NR ltac:(lia))
          as (FJ1 & _ & SPH1).
        apply (IH g1 d1 st1 LBL1 fc1 m'' _ (sk_same_mem m' m'' st1 d1 LBL1 fc1 g1 [] INV1 WM MI2 STK2 (fun x => MU x I))).
        - lia.
        - exact (sk_fj_sys g1 gh1 _ SYS FJ1).
        - rewrite (sk_sphi_sys g1 gh1 _ SYS). lia.
        - exists F1, ra2, t02, t12, t22, a12, a22, a32, a42, a52, a62, a72, x202, x212, x222, x232, x242, x252, x262,
            x272, t32, t42, t52, t62. reflexivity.
        - destruct TB1 as (r & gh & ER & TT). exists r, gh. rewrite RUN in ER. split; [exact ER | exact TT]. }
      destruct (Z.eq_dec rc1 (-1)) as [Rm|Rm]; [destruct (Z.eq_dec (gz_have g1) 0) as [Hz|Hz]|].
      -  
        subst rc1.
        assert (BR : ((-1 =? -1) && (gz_have g1 =? 0)) = true) by (rewrite Hz; reflexivity).
        assert (RUN : forall gh, sk_rest n (-1, g1) H0G gh = K (-1, g1) H0G gh).
        { intros gh. unfold sk_rest. cbv beta iota zeta. rewrite BR. reflexivity. }
        rewrite Hz in HV1.
        eapply implM_evt.
        { eapply (GzReadSegP.grs_fetch_m1 p lo); [exact FR1 | exact STK1 | lia | exact Hsp | exact HV1 | exact MI1]. }
        intros ms2 (t02 & t12 & t22 & a12 & a22 & a32 & a42 & a52 & a62 & a72 & t32 & t42 & t52 & t62 & m'' & -> & MU &
                    WM & MI2 & STK2 & _).
        apply (GzZrC5.zliftS_run_eq (sk_rest n (-1, g1)) (K (-1, g1)) d1 st1 Q _ (RUN _)).
        pose proof (proj1 (Frame.stk_split PS m'' lo (bv_unsigned sp + -112) (bv_unsigned sp) STK2 ltac:(lia)))
          as STK2'.
        apply (HRET (-1) g1 d1 st1 LBL1 fc1 m'' _ eq_refl
                 (sk_same_mem m' m'' st1 d1 LBL1 fc1 g1 [] INV1 WM MI2 STK2' (fun x => MU x I))).
        + exists F1, t02, t12, t22, a12, a22, a32, a42, a52, a62, a72, t32, t42, t52, t62. reflexivity.
        + destruct TB1 as (r & gh & ER & TT). exists r, gh. rewrite RUN in ER. split; [exact ER | exact TT].
      - apply LOOP. right. split; [exact Rm | exact Hz].
      - apply LOOP. left. destruct RC1 as [X|X]; [exact X | contradiction].
    Qed.

     
    Lemma sk_eof_turn_pure : forall n g d st LBL fc m ms, INVR m st d LBL fc g [] -> gz_have g = 0 ->
      gz_eof g <> 0 -> gz_avail_in g = 0 -> ~ (gz_how g = GZIP /\ gz_err g = Z_OK) -> SKIPMS ms (gz_skip g) m fc ->
      GzReadLoopInvP.TICKB d0 (SK (S n) g) d ->
      implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (SK (S n) g) d) st Q ms.
    Proof using H_ENTRY H_STORE HMAIN.
      intros n g d st LBL fc m ms INV H0 E0 A0 NG MS TB.
      pose proof INV as (_ & (_ & _ & _ & RW & _) & _).
      assert (B1 : negb (gz_have g =? 0) = false) by (rewrite H0; reflexivity).
      assert (B2 : (negb (gz_eof g =? 0)) && (gz_avail_in g =? 0) = true).
      { rewrite A0, (proj2 (Z.eqb_neq _ _) E0). reflexivity. }
      assert (B3 : (gz_how g =? GZIP) && (gz_err g =? Z_OK) = false).
      { destruct (Z.eqb_spec (gz_how g) GZIP) as [X|X]; [|reflexivity].
        destruct (Z.eqb_spec (gz_err g) Z_OK) as [Y|Y]; [exfalso; exact (NG (conj X Y))| reflexivity]. }
      unfold GzReadLoopInvP.TICKB, GzReadM.gz_skip_m in TB. unfold GzReadM.gz_skip_m.
      cbn [GzReadM.gz_skip_loop] in TB |- *. rewrite B1, B2, B3 in TB. rewrite B1, B2, B3.
      cbv beta iota zeta in TB |- *.
      eapply implM_evt; [exact (sk_eof_skip m st d LBL fc g ms INV H0 E0 A0 NG MS)|]. intros ms1 MS1.
      eapply implM_evt; [exact (sk_past m st d LBL fc g ms1 INV H0 RW MS1)|]. intros ms' (m' & INV' & MS').
      exact (HMAIN _ d st LBL fc m' ms' INV' (sk_eofh_skip g) MS' TB).
    Qed.

    Lemma sk_loop : forall n, SKIPH n.
    Proof using H_ENTRY H_STORE H_FETCH H_GZERR H_CALLEE H_BAPART H_BUFKEEP HKrun HKlfr HN2 HMAIN HRET.
      induction n as [|n IH]; intros g d st LBL fc m ms INV HS0 FJ SPH MS TB.
      { exfalso. pose proof (GzReadFuelSPf.sphi_nonneg g _ FJ). lia. }
      destruct (Z.eq_dec (gz_have g) 0) as [H0|H0].
      - destruct (Z.eq_dec (gz_eof g) 0) as [E0|E0].
        + apply (sk_fetch_turn n IH g d st LBL fc m ms INV HS0 FJ SPH H0); [intros (X & _); contradiction | exact MS | exact TB].
        + destruct (Z.eq_dec (gz_avail_in g) 0) as [A0|A0].
          * destruct (Z.eq_dec (gz_how g) GZIP) as [HG|HG].
            -- destruct (Z.eq_dec (gz_err g) Z_OK) as [HE|HE].
               ++ exact (sk_eoferr_turn n g d st LBL fc m ms INV H0 E0 A0 HG HE MS TB).
               ++ exact (sk_eof_turn_pure n g d st LBL fc m ms INV H0 E0 A0 (fun X => HE (proj2 X)) MS TB).
            -- exact (sk_eof_turn_pure n g d st LBL fc m ms INV H0 E0 A0 (fun X => HG (proj1 X)) MS TB).
          * apply (sk_fetch_turn n IH g d st LBL fc m ms INV HS0 FJ SPH H0); [intros (_ & X); contradiction | exact MS | exact TB].
      -  
        assert (HH : negb (gz_have g =? 0) = true) by (apply negb_true_iff, Z.eqb_neq; exact H0).
        unfold GzReadLoopInvP.TICKB, GzReadM.gz_skip_m in TB. unfold GzReadM.gz_skip_m.
        cbn [GzReadM.gz_skip_loop] in TB |- *. rewrite HH in TB. rewrite HH. cbv beta iota zeta in TB |- *.
        pose proof INV as (_ & (_ & _ & _ & _ & _ & _ & EA & _) & _).
        pose proof INV as (_ & (_ & _ & ((_ & _ & _ & HHN & _) & _) & _) & _).
        destruct (Z_le_gt_dec (gz_skip g) (gz_have g)) as [SL|SL].
        + assert (ES : (gz_skip (GzReadM.gz_skip_have_m g) =? 0) = true).
          { apply Z.eqb_eq. change (gz_skip g - Z.min (gz_have g) (gz_skip g) = 0). lia. }
          rewrite ES in TB. rewrite ES. cbv beta iota in TB |- *.
          eapply implM_evt; [exact (sk_have_done m st d LBL fc g ms INV HS0 SL MS)|].
          intros ms' (m' & INV' & MS').
          exact (HMAIN _ d st LBL fc m' ms' INV' (proj1 (Z.eqb_eq _ _) ES) MS' TB).
        + assert (ES : (gz_skip (GzReadM.gz_skip_have_m g) =? 0) = false).
          { apply Z.eqb_neq. change (gz_skip g - Z.min (gz_have g) (gz_skip g) <> 0). lia. }
          rewrite ES in TB. rewrite ES. cbv beta iota in TB |- *.
          eapply implM_evt; [exact (sk_have_more m st d LBL fc g ms INV ltac:(lia) ltac:(lia) MS)|].
          intros ms' (m' & INV' & MS').
          destruct (GzReadSkipNx.skip_turn_have g (ZHooksS.gs0 d) FJ EA H0 (proj1 (Z.eqb_neq _ _) ES))
            as (FJ' & _ & SPH').
          apply (IH (GzReadM.gz_skip_have_m g) d st LBL fc m' ms' INV'); [| exact FJ' | lia | exact MS' | exact TB].
          change (0 < gz_skip g - Z.min (gz_have g) (gz_skip g)). lia.
    Qed.
  End Loop.

   
  Theorem skip_ok : @GzReadLoopInvP.SKIP_OK_stmt rc Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len
                      s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f.
  Proof using H_ENTRY H_STORE H_FETCH H_GZERR H_CALLEE H_BAPART H_BUFKEEP.
    intros Bt K Q n2 j2 own2 R2 HKrun HKlfr HN2 HMAIN HRET sfuel g d st LBL fc m ms INV HS0 HSF FJ MS TB.
    pose proof (GzReadFuelSPf.sphi_lt_sfuel g (ZHooksS.gs0 d) FJ) as SPH.
    apply (sk_loop Bt K Q n2 j2 own2 R2 HKrun HKlfr HN2 HMAIN HRET sfuel g d st LBL fc m ms INV HS0 FJ);
      [lia | exact MS | exact TB].
  Qed.
End ReadSkip.
