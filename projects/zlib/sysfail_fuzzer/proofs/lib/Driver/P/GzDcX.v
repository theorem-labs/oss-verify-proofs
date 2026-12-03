(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzCallConcP AddrPS RMalloc_iface GzZrC0 GzZrC1 GzZrC1b
  GzZrC9a GzDcW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation PS := GzCallConcP.gzc_psegs.
#[local] Notation Lof d LBL := (GzCallConcP.gzc_bmap (DState.d_blocks d) LBL).
#[local] Abbreviation RCLP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.rclient_addr.
#[local] Abbreviation wz z := (Z_to_bv 64 z).

 
Lemma cpost_wid : forall {rc : runConstT} (spx tpx : word) (LB LBL : list block) (X Y : Z -> Prop) (lo : Z) (m : mem)
    (st' : PState) (d' : DS) (m' : mem) (LBL' : list block) (fc' : bv 32) (B : Z),
  GzZrC1.ZCPOSTC spx tpx LB LBL X lo m st' d' m' LBL' fc' B -> (forall a, X a -> Y a) ->
  GzZrC1.ZCPOSTC spx tpx LB LBL Y lo m st' d' m' LBL' fc' B.
Proof.
  intros rc spx tpx LB LBL X Y lo m st' d' m' LBL' fc' B H HXY.
  destruct H as [DP [XP [ND IDS]]].
  destruct DP as (MI & STK & AUX & RH & LR & RP & SC & ER & SR & LV).
  refine (conj (conj MI (conj STK (conj AUX (conj RH (conj LR (conj _ (conj SC (conj ER (conj SR _)))))))))
            (conj XP (conj ND IDS))).
  - exact (PSpPres.rpres_weaken _ _ _ _ _ _ m m' RP (Z.le_refl _) (fun b Hb => Hb)
             (fun a Ha => match Ha with or_introl Hx => or_introl (HXY a Hx) | or_intror Hs => or_intror Hs end)).
  - intros k Hk. destruct (LV k Hk) as [Hk'|HX]; [left; exact Hk'| right; intros a Ha; exact (HXY a (HX a Ha))].
Qed.

Lemma in_blks_r : forall (L1 L2 : list block) a, GzCallP.gz_in_blks L2 a -> GzCallP.gz_in_blks (L1 ++ L2) a.
Proof. intros L1 L2 a (k & Hk & Ha). exists k. split; [apply in_or_app; right; exact Hk| exact Ha]. Qed.

Section DcExit.
  Context {rc : runConstT}.
  Variables (Dz Tz : Z) (m0 : mem) (st0 : PState) (d0 : DS) (LB LBL0 : list block) (ra sp gp tp : word) (fc0 : bv 32)
            (lo B p : Z) (g0 : gzst) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (j : list byte) (m1 : mem)
            (W : Z -> Prop).
  Hypothesis PRE0 : GzZrC0.ZCPRE Dz Tz m0 st0 d0 LB LBL0 ra sp tp fc0 lo B.
  Hypothesis HDz : 96 <= Dz.
  Hypothesis HPB : 0 < p /\ p + 248 <= 2^47.
   
  Hypothesis MU1 : Frame.munch [(bv_unsigned sp - 96, bv_unsigned sp)] m0 m1.
  Hypothesis WM1 : Frame.wmono PS m0 m1.

  #[local] Notation spk := (Z_to_bv 64 (bv_unsigned sp + -96)).
   
  Definition frx : list cell :=
    [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].
   
  Definition XW (a : Z) : Prop := gzfp (Lof d0 LBL0) p g0 a \/ W a.
   
  Definition xres (ret : Z) : Z := if ret =? 1 then 0 else if ret =? 0 then 0 else -1.
   
  Definition xg (ret : Z) (g : gzst) : gzst := if ret =? 1 then gz_set_how LOOK (gz_set_junk 0 g) else g.

  Lemma spk_v : bv_unsigned spk = bv_unsigned sp + -96 /\ ATOP <= lo /\ lo <= bv_unsigned sp - Dz.
  Proof.
    destruct (GzZrC1b.zcpre_mem Dz Tz m0 st0 d0 LB LBL0 ra sp tp fc0 lo B PRE0) as (_ & ST0 & Hlo).
    pose proof PRE0 as [DP XP]. destruct DP as (_ & _ & _ & _ & HSPB & _ & _ & _ & HAT & _).
    destruct XP as (_ & _ & _ & _ & HB47 & _).
    pose proof (@ATOP_lo rc) as AL.
    split; [apply unsigned_lit; lia|]. split; [exact HAT| exact Hlo].
  Qed.

  

  Lemma dexit : forall (ret had b0 : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32) (Xk : Z -> Prop) (pa ma ia oa nx st' jk hw ef rs fn ni : Z) (pad1 pad2 zr1 zr2 : list byte)
      (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (P : machine_state -> Prop),
    GzZrC1.ZCPOSTC spk tp LB LBL0 Xk lo m1 st d m LBL fc B ->
    (forall a, Xk a -> XW a \/ (~ RCLP (LB ++ LBL0) (bv_unsigned spk) a /\ ~ GzCallP.gz_in_blks LBL0 a)) ->
    rw_cells PS m (bv_unsigned sp + -96) frx ->
    rw_cells PS m p (gz_cells g pa ma ia oa nx st' jk hw ef rs fn ni (b0 + Z.of_nat (length acc))
                       (had - Z.of_nat (length acc)) pad1 pad2 zr1 zr2) ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    gz_has_def g = false -> gz_rd g = true ->
    0 <= Z.of_nat (length acc) <= had -> had < 2^31 -> -2^31 <= ret < 2^31 ->
    (forall a, p <= a < p + 248 -> GzCallP.gz_in_blks LBL a) ->
    (forall (m' : mem) (a1' a2' : word),
       GzZrC1.ZCPOSTC sp tp LB LBL0 XW lo m0 st d m' LBL fc B ->
       (forall x : word, ~ (p <= bv_unsigned x < p + 76) -> m' x = m x) -> Frame.wmono PS m m' ->
       rw_cells PS m' p (C4 (wz (Z.of_nat (length acc))) :: CB 4 pad1 :: C8 (wz b0)
                         :: skipn 3 (gz_cells (xg ret g) pa ma ia oa nx st' jk hw ef rs fn ni (b0 + Z.of_nat (length acc))
                                       (had - Z.of_nat (length acc)) pad1 pad2 zr1 zr2)) ->
       P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (xres ret)) a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom PS))) ->
    evt PS P (MS (mkR ra' spk gp tp t0 t1 t2 (wz p) (wz ret) a0 a1 a2 a3 a4 a5 a6 a7 (wz (p + 136)) (sx32 (wz had))
                      (wz (-1)) (wz (-3)) (wz (-4)) (wz 1) (wz 2) (wz (-2)) s10 s11 t3 t4 t5 t6)
                 F (wz (AddrPS.f_gz_decomp + 312)) fc None m (seg_rom PS)).
  Proof.
    intros ret had b0 acc g m st d LBL fc Xk pa ma ia oa nx st' jk hw ef rs fn ni pad1 pad2 zr1 zr2 ra' t0 t1 t2 a0 a1 a2
      a3 a4 a5 a6 a7 t3 t4 t5 t6 F P CP HXk FR Hc L1 L2 L3 L4 HD HRD HA HH HR SB HP.
    destruct spk_v as (Espk & HAT & Hlo).
    pose proof (@ATOP_lo rc) as AL.
    pose proof CP as CP0. destruct CP0 as [DPF _]. destruct DPF as (MIF & STF & _ & RHF & _).
    rewrite (sx32_small had) by lia.
     
    assert (PSP : p + 248 <= bv_unsigned spk \/ bv_unsigned spk + 96 <= p).
    { left. destruct (in_blks_r LB LBL (p + 247) (SB (p + 247) ltac:(lia))) as (k & Hk & Ha).
      destruct (GzCallConcP.gzc_rheap_below st (LB ++ LBL) m k RHF Hk) as (_ & _ & H2). rewrite Espk. lia. }
    rewrite <- Espk in FR.
     
    assert (POST : forall m' : mem, (forall x : word, ~ (p <= bv_unsigned x < p + 76) -> m' x = m x) ->
                   Frame.wmono PS m m' -> mem_inv PS m' -> rw_cells PS m' (bv_unsigned spk) frx ->
                   GzZrC1.ZCPOSTC sp tp LB LBL0 XW lo m0 st d m' LBL fc B).
    { intros m' HM WM MI' FR'.
      apply (GzZrC9a.zpost_wf Dz Tz m0 st0 d0 LB LBL0 ra sp spk tp fc0 fc lo B m1 m m' XW XW st d LBL PRE0).
      - rewrite Espk. lia.
      - intros x Hx _. apply MU1. cbn [outside]. rewrite Espk in Hx. split; [lia| exact I].
      - exact WM1.
      - apply (GzZrC1.cpost_shrink spk tp LB LBL0 LBL XW
                 (fun a => ~ RCLP (LB ++ LBL0) (bv_unsigned spk) a /\ ~ GzCallP.gz_in_blks LBL0 a) lo B m1 m st d fc).
        + exact (cpost_wid spk tp LB LBL0 Xk _ lo m1 st d m LBL fc B CP HXk).
        + intros a Ha. right. exact Ha.
      - intros x _ Hn. apply HM. intros Hx. apply Hn. split.
        + unfold XW, gzfp. left. left. lia.
        + apply in_blks_r. apply SB. lia.
      - exact WM.
      - exact MI'.
      - pose proof (Frame.stk_of_rw_cells _ _ _ _ FR') as STK.
        rewrite Espk in STK |- *.
        replace (bv_unsigned sp + -96 + Z.of_nat (cells_size frx)) with (bv_unsigned sp) in STK
          by (unfold frx; cbn [cells_size csize]; lia).
        exact STK.
      - intros a Ha. left. exact Ha. }
    destruct (Z.eq_dec ret 1) as [E1 | N1].
    -  
      subst ret.
      apply (GzDcW.decomp_exit_end ra' gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz (p + 136)) (wz (-1)) (wz (-3)) (wz (-4))
               (wz 1) (wz 2) (wz (-2)) s10 s11 t3 t4 t5 t6 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 spk j F fc m p g
               pa ma ia oa nx st' jk hw ef rs fn ni (b0 + Z.of_nat (length acc)) (had - Z.of_nat (length acc))
               pad1 pad2 zr1 zr2 had P); try lia; try assumption.
      intros m' a1' a2' MU WM MI' HC' FR'.
      rewrite Espk. replace (bv_unsigned sp + -96 + 96) with (bv_unsigned sp) by lia. rewrite Z_to_bv_bv_unsigned.
      assert (HM : forall x : word, ~ (p <= bv_unsigned x < p + 76) -> m' x = m x).
      { intros x Hx. apply MU. cbn [outside]. split; [exact Hx| exact I]. }
      replace (had - (had - Z.of_nat (length acc))) with (Z.of_nat (length acc)) in HC' by lia.
      replace (b0 + Z.of_nat (length acc) - Z.of_nat (length acc)) with b0 in HC' by lia.
      pose proof (HP m' a1' a2' (POST m' HM WM MI' FR') HM WM) as HP'.
      unfold xres, xg in HP'. rewrite Z.eqb_refl in HP'.
      apply HP'. exact HC'.
    -  
      apply (GzDcW.decomp_exit_other ra' gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz (p + 136)) (wz (-1)) (wz (-3))
               (wz (-4)) (wz 1) (wz 2) (wz (-2)) s10 s11 t3 t4 t5 t6 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 spk j F fc m p g
               pa ma ia oa nx st' jk hw ef rs fn ni (b0 + Z.of_nat (length acc)) (had - Z.of_nat (length acc))
               pad1 pad2 zr1 zr2 ret had P); try lia; try assumption.
      intros m' a1' a2' MU WM MI' HC' FR'.
      rewrite Espk. replace (bv_unsigned sp + -96 + 96) with (bv_unsigned sp) by lia. rewrite Z_to_bv_bv_unsigned.
      assert (HM : forall x : word, ~ (p <= bv_unsigned x < p + 76) -> m' x = m x).
      { intros x Hx. apply MU. cbn [outside]. split; [| exact I]. intros Hx'. apply Hx. lia. }
      replace (had - (had - Z.of_nat (length acc))) with (Z.of_nat (length acc)) in HC' by lia.
      replace (b0 + Z.of_nat (length acc) - Z.of_nat (length acc)) with b0 in HC' by lia.
      pose proof (HP m' a1' a2' (POST m' HM WM MI' FR') HM WM) as HP'.
      unfold xres, xg in HP'. rewrite (proj2 (Z.eqb_neq ret 1) N1) in HP'.
      apply HP'. exact HC'.
  Qed.
End DcExit.
