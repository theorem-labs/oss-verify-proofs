(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzReadM GzReadRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzCallConcP GzRepsC AddrPS GzZrC0 GzZrC1 GzZrC1b GzZrC5
  ZliftSKitP RMalloc_iface GzDcL0 GzDcL GzDcV GzDcX GzDcY.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation PS := GzCallConcP.gzc_psegs.
#[local] Notation Lof d LBL := (GzCallConcP.gzc_bmap (DState.d_blocks d) LBL).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

 
Lemma dtail_user : forall ret acc g,
  GzDcL0.dtail GzReadM.GzToUser (ret, acc, g) = ZIface.sret (GzDcX.xres ret, acc, GzDcY.guser ret acc g).
Proof.
  intros ret acc g. unfold GzDcL0.dtail, GzDcX.xres, GzDcY.guser, ZIface.Z_STREAM_END, ZIface.Z_OK.
  destruct (ret =? 1); reflexivity.
Qed.

 
Lemma dtail_out : forall ret acc g,
  GzDcL0.dtail GzReadM.GzToOut (ret, acc, g) = ZIface.sret (GzDcX.xres ret, acc, GzDcY.gout ret acc g).
Proof.
  intros ret acc g. unfold GzDcL0.dtail, GzDcX.xres, GzDcY.gout, ZIface.Z_STREAM_END, ZIface.Z_OK.
  destruct (ret =? 1); reflexivity.
Qed.

 
Lemma blks_guser : forall ret acc g, gz_blks (GzDcY.guser ret acc g) = gz_blks g.
Proof. intros ret acc g. unfold GzDcY.guser. destruct (ret =? 1); reflexivity. Qed.
Lemma blks_gout : forall ret acc g, gz_blks (GzDcY.gout ret acc g) = gz_blks g.
Proof.
  intros ret acc g. unfold GzDcY.gout, gz_blks. destruct (gz_out g) as [[bo oo]|] eqn:EO; destruct (ret =? 1); cbn;
    rewrite ?EO; reflexivity.
Qed.

Lemma in_owned_blks : forall g b, In b (gz_owned g) -> In b (gz_blks g).
Proof. intros g b H. unfold gz_owned in H. destruct (gz_blks g) as [|x l]; [contradiction| right; exact H]. Qed.

Section DcK.
  Context {rc : runConstT}.
  Variables (Dz Tz : Z) (m0 : mem) (st0 : PState) (d0 : DS) (LB LBL0 : list block) (ra sp gp tp : word) (fc0 : bv 32)
            (lo B p : Z) (g0 : gzst) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (j : list byte) (m1 : mem) (b0 : Z)
            (W : Z -> Prop) (POUT : Z -> Z -> Prop).
  Hypothesis PRE0 : GzZrC0.ZCPRE Dz Tz m0 st0 d0 LB LBL0 ra sp tp fc0 lo B.
  Hypothesis HDz : 96 <= Dz.
  Hypothesis HPB : 0 < p /\ p + 248 <= 2^47.
  Hypothesis MU1 : Frame.munch [(bv_unsigned sp - 96, bv_unsigned sp)] m0 m1.
  Hypothesis WM1 : Frame.wmono PS m0 m1.
  #[local] Notation spk := (Z_to_bv 64 (bv_unsigned sp + -96)).
  #[local] Notation INV := (GzDcV.INVC Dz d0 LB LBL0 ra sp tp lo B p g0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 j m1 b0 W POUT).

  

  Definition QX (Q' : Z * list Z * gzst -> (N -> option block) -> mem -> (N -> option block) -> Prop)
      : (Z * list Z * gzst) * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' => let '(res, d') := r in
      exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32) (m' : mem)
             (LBL' : list block),
        ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (wz (fst (fst res))) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8
                      s9 s10 s11 t3' t4' t5' t6')
                 F' (ret_pc ra) fc' None m' (seg_rom PS)
        /\ GzZrC1.ZCPOSTC sp tp LB LBL0 (fun a => gzfp (Lof d0 LBL0) p g0 a \/ W a) lo m0 st' d' m' LBL' fc' B
        /\ GzCallP.gz_lkeep GzCallConcP.gzc_bmap d0 d' LBL0 LBL'
        /\ gz_in_heap (Lof d' LBL') (snd res) (LB ++ LBL')
        /\ Q' res (Lof d0 LBL0) m' (Lof d' LBL').

   
  Definition QU (b n : Z) (r : Z * list Z * gzst) (L : N -> option block) (m' : mem) (L' : N -> option block) : Prop :=
    let '(_, bytes, g') := r in
      GzDcY.rep_hnX p m' L' g' (Z.of_nat (length bytes)) b /\ GzReadM.gz_rhinv (gz_set_have 0 g')
      /\ GzReadRun.gz_wq g' /\ GzReadRun.gz_ui g' /\ gz_have g' = Z.of_nat (length bytes)
      /\ rw_cells PS m' b [CB (length bytes) (map (Z_to_bv 8) bytes)]
      /\ (gz_how g' = COPY -> gz_avail_in g' = 0)
      /\ (forall b1, In b1 (gz_blks g0) -> In b1 (gz_blks g') -> L' b1 = L b1)
      /\ GzReadRun.gz_msgok g' /\ GzReadRun.gz_rdWB g'
      /\ (exists junk, rw_cells PS m' b [CB (Z.to_nat n) junk]).

   
  Lemma pre0_atop : ATOP <= lo /\ lo <= bv_unsigned sp - Dz /\ bv_unsigned sp <= 2^47.
  Proof.
    destruct (GzZrC1b.zcpre_mem Dz Tz m0 st0 d0 LB LBL0 ra sp tp fc0 lo B PRE0) as (_ & _ & Hlo).
    pose proof PRE0 as [DP XP]. destruct DP as (_ & _ & _ & _ & HSPB & _ & _ & _ & HAT & _).
    destruct XP as (_ & _ & _ & _ & HB47 & _).
    split; [exact HAT|]. split; [exact Hlo| lia].
  Qed.

   
  Lemma kexit_user : forall (had ret : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32) (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word),
    INV m st d LBL fc g had acc -> gz_s32 ret ->
    implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzDcL0.dtail GzReadM.GzToUser (ret, acc, g)) d) st
      (QX (QU b0 had))
      (GzDcL.head_ms p spk gp tp s10 s11 had ret ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m 312).
  Proof.
    intros had ret acc g m st d LBL fc ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F INV0 RT.
    pose proof INV0 as (I1 & CP & LV0 & LK & FP & FR & SB & ALC & REP & HEAP & OUT & OAP & LEN & HB0 & HBH & RH & JR & WQ
                        & UI & MO & RWB & SW & CL & MA & SZ & HW & OB & OF & HV & RCL & MK).
    destruct REP as (pa & ma & ia & oa & nx & st' & jk & hw & ef & rs & fn & ni & pad1 & pad2 & zr1 & zr2 & BI & Hc & L1 & L2
                     & L3 & L4 & RG & RS & BF & MD & AP).
    destruct OF as (H31 & _).
    destruct pre0_atop as (HAT & Hlo & HSP).
    pose proof (GzDcV.inv_heap Dz d0 LB LBL0 ra sp tp lo B p g0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 j m1 b0 W POUT m st d LBL fc g had acc
                  INV0) as RHm.
    apply (GzZrC5.zliftS_run_eq _ (fun _ => ZIface.sret (GzDcX.xres ret, acc, GzDcY.guser ret acc g))).
    { cbv beta. rewrite dtail_user. reflexivity. }
    apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free PS _ ZHooksD.G0 _ d st _ _)). apply implM_ret.
    unfold GzDcL.head_ms.
    apply (GzDcX.dexit Dz Tz m0 st0 d0 LB LBL0 ra sp gp tp fc0 lo B p g0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j m1 W
             PRE0 HDz HPB MU1 WM1 ret had b0 acc g m st d LBL fc _ pa ma ia oa nx st' jk hw ef rs fn ni pad1 pad2 zr1 zr2
             ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F _ CP).
    - intros a Ha. unfold GzDcX.XW, GzDcV.Xc, GzDcV.Xe, GzDcV.Fr in *. tauto.
    - exact FR.
    - exact Hc.
    - exact L1.
    - exact L2.
    - exact L3.
    - exact L4.
    - exact (GzDcV.rhinv_hasdef g RH).
    - exact (GzDcV.rhinv_rd g RH).
    - lia.
    - exact H31.
    - exact RT.
    - exact SB.
    - intros m' a1' a2' CP' HM WM' Hc'.
      unfold QX. exists t0, t1, t2, a1', a2', a3, a4, a5, a6, a7, t3, t4, t5, t6, F, fc, m', LBL.
      split; [reflexivity|].
      split; [exact CP'|].
      split; [exact LK|].
      split.
      { cbn [snd]. unfold GzDcY.guser. destruct (ret =? 1); exact (GzDcV.heap_widen _ _ LB LBL HEAP). }
      assert (BND : forall b k, In b (gz_owned g) -> Lof d LBL b = Some k -> 0 <= blk_addr k /\ blk_addr k + blk_size k <= 2^64).
      { intros b k Hb Hk. destruct HEAP as (_ & HIN & _).
        destruct (HIN b (in_owned_blks g b Hb)) as (k' & Ek' & Hk'). rewrite Hk in Ek'. injection Ek' as <-.
        destruct (GzCallConcP.gzc_rheap_below st (LB ++ LBL) m k RHm (in_or_app _ _ _ (or_intror Hk'))) as (B1 & B2 & B3).
        lia. }
      destruct (GzDcY.user_post p HPB ret had b0 acc g m m' (Lof d LBL) pa ma ia oa nx st' jk hw ef rs fn ni pad1 pad2 zr1
                  zr2 BI Hc L1 L2 L3 L4 RG RS BF MD AP BND HV RH WQ UI MO RWB HW OUT OAP ltac:(lia) HB0 HBH WM' HM Hc')
        as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10).
      unfold QU. cbn [fst snd].
      refine (conj R1 (conj R2 (conj R3 (conj R4 (conj R5 (conj R6 (conj R7 (conj _ (conj R8 (conj R9 R10)))))))))).
      intros b1 H1 H2. apply (MK b1 H1). unfold GzDcY.guser in H2. destruct (ret =? 1); exact H2.
  Qed.

  

  Variables (bo0 : N) (oo0 : list Z) (k0 : block).
  Hypothesis HO0 : gz_out g0 = Some (bo0, oo0).
  Hypothesis HK0 : Lof d0 LBL0 bo0 = Some k0.
  Hypothesis HA0 : blk_addr k0 = b0.
  Hypothesis HL0 : 0 <= gz_skip g0 /\ 0 <= gz_pos g0.
  Hypothesis HS0 : gz_pos g0 + gz_skip g0 <= GzBoundS.GZ_BND + GzBoundS.GZ_STEP.
  Hypothesis HW0 : forall a, W a -> b0 <= a < b0 + 2 * gz_size g0.

   
  Definition XFO (r : Z * list Z * gzst) : Prop :=
    Forall (fun c => 0 <= c < 256) (snd (fst r))
    /\ (gz_pos (snd r) = gz_pos g0 /\ gz_skip (snd r) = gz_skip g0)
    /\ gz_size (snd r) = gz_size g0
    /\ (exists oo', gz_out (snd r) = Some (bo0, oo')).

   
  Definition QO (r : Z * list Z * gzst) (L : N -> option block) (m' : mem) (L' : N -> option block) : Prop :=
    ((gzrep PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m' L' p (snd r) /\ GzReadM.gz_rhinv (snd r))
     /\ GzReadRun.gz_wq (snd r) /\ GzReadRun.gz_ui (snd r) /\ (gz_how (snd r) = COPY -> gz_avail_in (snd r) = 0))
    /\ (forall b1, In b1 (gz_blks g0) -> In b1 (gz_blks (snd r)) -> L' b1 = L b1)
    /\ GzReadRun.gz_msgok (snd r) /\ GzReadRun.gz_rdWB (snd r).

  Lemma kexit_out : forall (had ret : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32) (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word),
    INV m st d LBL fc g had acc -> gz_s32 ret ->
    implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzDcL0.dtail GzReadM.GzToOut (ret, acc, g)) d) st
      (QX (fun r L m' L' => XFO r -> QO r L m' L'))
      (GzDcL.head_ms p spk gp tp s10 s11 had ret ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m 312).
  Proof.
    intros had ret acc g m st d LBL fc ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F INV0 RT.
    pose proof INV0 as (I1 & CP & LV0 & LK & FP & FR & SB & ALC & REP & HEAP & OUT & OAP & LEN & HB0 & HBH & RH & JR & WQ
                        & UI & MO & RWB & SW & CL & MA & SZ & HW & OB & OF & HV & RCL & MK).
    destruct REP as (pa & ma & ia & oa & nx & st' & jk & hw & ef & rs & fn & ni & pad1 & pad2 & zr1 & zr2 & BI & Hc & L1 & L2
                     & L3 & L4 & RG & RS & BF & MD & AP).
    destruct OF as (H31 & _ & _ & _ & HWIN & _).
    destruct pre0_atop as (HAT & Hlo & HSP).
    pose proof (GzDcV.inv_heap Dz d0 LB LBL0 ra sp tp lo B p g0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 j m1 b0 W POUT m st d LBL fc g had acc
                  INV0) as RHm.
    apply (GzZrC5.zliftS_run_eq _ (fun _ => ZIface.sret (GzDcX.xres ret, acc, GzDcY.gout ret acc g))).
    { cbv beta. rewrite dtail_out. reflexivity. }
    apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free PS _ ZHooksD.G0 _ d st _ _)). apply implM_ret.
    unfold GzDcL.head_ms.
    apply (GzDcX.dexit Dz Tz m0 st0 d0 LB LBL0 ra sp gp tp fc0 lo B p g0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j m1 W
             PRE0 HDz HPB MU1 WM1 ret had b0 acc g m st d LBL fc _ pa ma ia oa nx st' jk hw ef rs fn ni pad1 pad2 zr1 zr2
             ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F _ CP).
    - intros a Ha. unfold GzDcX.XW, GzDcV.Xc, GzDcV.Xe, GzDcV.Fr in *. tauto.
    - exact FR.
    - exact Hc.
    - exact L1.
    - exact L2.
    - exact L3.
    - exact L4.
    - exact (GzDcV.rhinv_hasdef g RH).
    - exact (GzDcV.rhinv_rd g RH).
    - lia.
    - exact H31.
    - exact RT.
    - exact SB.
    - intros m' a1' a2' CP' HM WM' Hc'.
      unfold QX. exists t0, t1, t2, a1', a2', a3, a4, a5, a6, a7, t3, t4, t5, t6, F, fc, m', LBL.
      split; [reflexivity|].
      split; [exact CP'|].
      split; [exact LK|].
      split.
      { cbn [snd]. unfold gz_in_heap. rewrite blks_gout. exact (GzDcV.heap_widen _ _ LB LBL HEAP). }
      cbn [fst snd]. intros (BY & (EP & ES) & ESZ & (oo' & EOU)).
       
      assert (EOg : exists oo, gz_out g = Some (bo0, oo)).
      { unfold GzDcY.gout in EOU. revert EOU.
        destruct (gz_out g) as [[bo oo]|] eqn:EO; destruct (ret =? 1); cbn; intros EOU.
        - injection EOU as -> _. exists oo. reflexivity.
        - injection EOU as -> _. exists oo. reflexivity.
        - rewrite EO in EOU. discriminate EOU.
        - rewrite EO in EOU. discriminate EOU. }
      destruct EOg as (oo & EO).
      assert (EPg : gz_pos g = gz_pos g0 /\ gz_skip g = gz_skip g0 /\ gz_size g = gz_size g0).
      { unfold GzDcY.gout in EP, ES, ESZ. rewrite EO in EP, ES, ESZ.
        destruct (ret =? 1); cbn in EP, ES, ESZ; (split; [exact EP| split; [exact ES| exact ESZ]]). }
      destruct EPg as (EPp & ESk & ESz).
      assert (LOO : Z.of_nat (length oo) = 2 * gz_size g).
      { destruct RH as (_ & _ & R3 & _).
        destruct R3 as [(_ & _ & EN) | (_ & bi & ii & bo' & oo'' & _ & _ & EO' & LO)].
        - rewrite EO in EN. discriminate EN.
        - rewrite EO in EO'. injection EO' as <- <-. exact LO. }
      assert (HLO : had <= Z.of_nat (length oo)).
      { destruct (Z_le_gt_dec had 0) as [H0|H0]; [lia|].
        pose proof (HW0 (b0 + had - 1) (HWIN (b0 + had - 1) ltac:(lia))). lia. }
      assert (EKB : Lof d LBL bo0 = Some k0).
      { rewrite (MK bo0 (GzDcV.out_in_blks g0 bo0 oo0 HO0) (GzDcV.out_in_blks g bo0 oo EO)). exact HK0. }
      assert (BND : forall b k, In b (gz_owned g) -> Lof d LBL b = Some k -> 0 <= blk_addr k /\ blk_addr k + blk_size k <= 2^64).
      { intros b k Hb Hk. destruct HEAP as (_ & HIN & _).
        destruct (HIN b (in_owned_blks g b Hb)) as (k' & Ek' & Hk'). rewrite Hk in Ek'. injection Ek' as <-.
        destruct (GzCallConcP.gzc_rheap_below st (LB ++ LBL) m k RHm (in_or_app _ _ _ (or_intror Hk'))) as (B1 & B2 & B3).
        lia. }
      destruct (GzDcY.out_post p HPB ret had b0 acc g m m' (Lof d LBL) pa ma ia oa nx st' jk hw ef rs fn ni pad1 pad2 zr1
                  zr2 bo0 oo k0 BI Hc L1 L2 L3 L4 RG RS MD AP BND HV RH WQ UI MO RWB HW OUT ltac:(lia) EO EKB HA0 HLO LOO
                  SZ H31 BY ltac:(lia)
                  ltac:(unfold GzBoundS.GZ_BND, GzBoundS.GZ_STEP, GZ_OFF_MAX in *; lia) WM' HM Hc')
        as (R1 & R2 & R3 & R4 & R5 & R6 & R7).
      unfold QO. cbn [fst snd].
      refine (conj (conj (conj R1 R2) (conj R3 (conj R4 R5))) (conj _ (conj R6 R7))).
      intros b1 H1 H2. rewrite blks_gout in H2. exact (MK b1 H1 H2).
  Qed.
End DcK.
