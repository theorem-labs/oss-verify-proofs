(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS LibBlkMap StrError GzErrorS GzReadM
  GzReadFuel GzReadRun GzBoundS GzSeekM GzReadFuelSPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzCallConcP GzRepsC GzReadP GzReadPW2 GzZrC0 GzZrC1
  GzStateRebuildP GzReadFrameP AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzReadSegP GzReadSegGP GzReadBridgeP GzReadLen0P GzReadLoopInvP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation wz := (Z_to_bv 64).

 
Definition rpg_g2 (k : Z) (g : gzst) : gzst :=
  GzReadM.gz_set_xfer (gz_have g) (gz_next g) (gz_pos g + k) (gz_skip g) g.

Lemma rpg_g2_have : forall k g, gz_have (rpg_g2 k g) = gz_have g.
Proof. reflexivity. Qed.
Lemma rpg_g2_pos : forall k g, gz_pos (rpg_g2 k g) = gz_pos g + k.
Proof. reflexivity. Qed.
Lemma rpg_g2_skip : forall k g, gz_skip (rpg_g2 k g) = gz_skip g.
Proof. reflexivity. Qed.

Lemma rpg_ranges_sel : forall g, gz_ranges g -> gz_s64 (gz_pos g).
Proof. intros g H. unfold gz_ranges in H. tauto. Qed.

Lemma rpg_ranges2 : forall k g, gz_ranges g -> - 2^63 <= gz_pos g + k < 2^63 ->
  gz_pos g + k + gz_skip g + gz_have g <= GZ_OFF_MAX -> 0 <= gz_pos g + k + gz_have g -> gz_ranges (rpg_g2 k g).
Proof.
  intros k g H HR HS HL. unfold gz_ranges in H.
  destruct H as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & A15 & A16 & A17 & A18 & A19
                 & A20 & A21 & A22 & A23).
  unfold gz_ranges.
  split; [exact A1|].
  split; [rewrite rpg_g2_pos; unfold gz_s64; exact HR|].
  split; [exact A3|]. split; [exact A4|]. split; [exact A5|]. split; [exact A6|]. split; [exact A7|].
  split; [exact A8|]. split; [exact A9|]. split; [exact A10|]. split; [exact A11|]. split; [exact A12|].
  split; [exact A13|]. split; [exact A14|]. split; [exact A15|]. split; [exact A16|]. split; [exact A17|].
  split; [exact A18|]. split; [exact A19|]. split; [exact A20|]. split; [exact A21|]. split; [exact A22|].
  unfold gz_posbound in A23 |- *. rewrite rpg_g2_have, rpg_g2_pos, rpg_g2_skip.
  destruct A23 as ((S0 & _) & _). clear - S0 HS HL. lia.
Qed.

Lemma rpg_rhinv2 : forall k g, GzReadM.gz_rhinv g -> GzReadM.gz_rhinv (rpg_g2 k g).
Proof.
  intros k g RH. pose proof RH as (_ & _ & _ & R4 & _).
  pose proof (GzReadFuelSPf.xfer_rhinv g 0 (gz_pos g + k) RH (conj (Z.le_refl 0) R4)) as X.
  rewrite Z.sub_0_r, Z.add_0_r in X. exact X.
Qed.

Section ReadPgrp.
  Context {rc : runConstT}.
   
  Variables (Dr : Z) (d0 : DS) (LB LBL0 : list block) (ra sp gp tp : word) (lo B p : Z) (g0 : gzst) (b len : Z)
            (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (m1 : mem) (f : nat).
  #[local] Abbreviation INVR :=
    (@GzReadLoopInvP.INVR rc Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1).
  #[local] Abbreviation INVK :=
    (@GzReadLoopInvP.INVK rc Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1).
  #[local] Abbreviation PGRPINV :=
    (@GzReadLoopInvP.PGRPINV rc Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1).
  #[local] Abbreviation MAINMS := (GzReadLoopInvP.MAINMS sp gp tp p).
  #[local] Abbreviation EXITMS := (GzReadLoopInvP.EXITMS sp gp tp p).
  #[local] Abbreviation PGRPMS := (GzReadLoopInvP.PGRPMS sp gp tp p).
  #[local] Abbreviation LL acc := (len - Z.of_nat (length acc)).
  #[local] Abbreviation KB bytes := (Z.of_nat (length bytes)).

  

  Hypothesis H_ENTRY : GzReadLoopInvP.ENTRYF Dr d0 LB LBL0 sp tp lo B p g0 b len f.
  Hypothesis H_STORE :
    @GzReadLoopInvP.INV_STORE_stmt rc Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1.
  Hypothesis H_MEM : forall (m : mem) (st : PState) (d : DS) (LBL : list block) (fc : bv 32) (g : gzst),
    INVK m st d LBL fc g ->
    mem_inv psegsS m /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.RHEAP st (LB ++ LBL) m
    /\ LibBlkMap.lbl_rel (DState.d_blocks d) LBL /\ stk psegsS m lo (bv_unsigned (wz (bv_unsigned sp + -112))).
  Hypothesis H_FRAME : forall (m : mem) (st : PState) (d : DS) (LBL : list block) (fc : bv 32) (g : gzst),
    INVK m st d LBL fc g -> GzReadSegP.grd_frame m sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11.

   
  Lemma rpg_facts : forall (m : mem) (st : PState) (d : DS) (LBL : list block) (fc : bv 32) (g1 : gzst)
      (acc bytes : list Z),
    PGRPINV m st d LBL fc g1 acc bytes ->
    0 <= KB bytes <= LL acc
    /\ - 2^63 <= gz_pos g1
    /\ - 2^63 <= gz_pos g1 + KB bytes < 2^63
    /\ gz_pos g1 + KB bytes + gz_skip g1 + gz_have g1 <= GZ_OFF_MAX
    /\ 0 <= gz_pos g1 + KB bytes + gz_have g1.
  Proof using H_ENTRY.
    intros m st d LBL fc g1 acc bytes HI.
    destruct H_ENTRY as (_ & _ & _ & _ & _ & Elen & _). unfold GzReadM.GZ_RD_LEN_MAX in Elen.
    destruct HI as (_ & HR & HB & HP & _).
    destruct HR as (Hrep & _ & (RH & _) & _).
    destruct HB as (_ & _ & HBl).
    destruct HP as ((LU1 & LU2) & HPB).
    unfold GzBoundS.GZ_BND in HPB. rewrite length_app, Nat2Z.inj_add in HBl.
    pose proof RH as (_ & _ & _ & R4 & R5 & _).
    pose proof (GzReadFuelSPf.size_bound g1 RH) as Hsz. unfold GzReadM.GZ_RD_BUF_MAX in Hsz.
    assert (Hhv : 0 <= gz_have g1 <= 131072).
    { destruct (Z_le_gt_dec (gz_have g1) 0) as [G|G]; [clear - G R4; lia|].
      assert (G' : 0 < gz_have g1) by (clear - G; lia). destruct (R5 G') as (Rn0 & Rn1).
      clear - G Rn0 Rn1 Hsz. lia. }
    unfold GzReadP.rep, gzrep in Hrep.
    destruct Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                      & _ & _ & _ & _ & _ & _ & Hrg & _).
    pose proof (rpg_ranges_sel g1 Hrg) as RGpos. unfold gz_s64 in RGpos. unfold GZ_OFF_MAX.
    clear - Elen HBl LU1 LU2 HPB Hhv RGpos. lia.
  Qed.

  

  Lemma rpg_machine : forall (acc bytes : list Z) (rc1 : Z) (g1 : gzst) (d : DS) (st : PState) (LBL : list block)
      (fc : bv 32) (m : mem) (ms : machine_state),
    PGRPINV m st d LBL fc g1 acc bytes -> 0 < LL acc -> (rc1 = 0 \/ rc1 = -1) ->
    PGRPMS ms (LL acc) (b + Z.of_nat (length acc)) (Z.of_nat (length acc)) (KB bytes) rc1 m fc ->
    evt psegsS (fun ms' => exists m' : mem,
        INVR m' st d LBL fc (rpg_g2 (KB bytes) g1) (acc ++ bytes)
        /\ (if (LL acc - KB bytes =? 0) || (rc1 =? -1)
            then EXITMS ms' (LL acc - KB bytes) (b + Z.of_nat (length acc) + KB bytes)
                   (Z.of_nat (length acc) + KB bytes) m' fc
            else MAINMS ms' (LL acc - KB bytes) (b + Z.of_nat (length acc) + KB bytes)
                   (Z.of_nat (length acc) + KB bytes) m' fc)) ms.
  Proof using H_ENTRY H_STORE H_MEM H_FRAME.
    intros acc bytes rc1 g1 d st LBL fc m ms HI Hlen Hrc HMS.
    destruct (rpg_facts m st d LBL fc g1 acc bytes HI) as (N1 & N7 & NR1 & NR2 & NR3).
    destruct H_ENTRY as (Ep & Eplo & Eimg & Elo & Esp & Elen & Eb & Ebl & Ebp & _).
    unfold GzReadM.GZ_RD_LEN_MAX in Elen.
    destruct HI as (HK & HR & HB & HP & HA).
    pose proof HR as (Hrep & Hheap & (RH & MO) & HrdW & Hcp & Hf2s & HEA).
    destruct HB as (HBb & (junk & HBj) & HBl).
    destruct HP as ((LU1 & LU2) & HPB).
    unfold GzReadP.buf_bytes in HBb. unfold GzBoundS.GZ_BND in HPB.
    set (lenl := len - Z.of_nat (length acc)) in *.
    set (bufc := b + Z.of_nat (length acc)) in *.
    set (k := Z.of_nat (length bytes)) in *.
    set (L := LibBlkMap.bmap (DState.d_blocks d) LBL) in *.
    assert (Ebufc : bufc = b + Z.of_nat (length acc)) by reflexivity.
    assert (Elenl : lenl = len - Z.of_nat (length acc)) by reflexivity.
    assert (Ek : k = Z.of_nat (length bytes)) by reflexivity.
    assert (HBl' : Z.of_nat (length acc) + k <= len) by (clear - N1 Elenl; lia).
    assert (N3l : lenl < 2^31) by (clear - Elenl Elen; lia).
    assert (N8 : gz_pos g1 + k < 2^63) by (clear - NR1; lia).
    assert (N9 : 0 <= bufc) by (clear - Ebufc Eb; lia).
    assert (N10 : bufc + lenl < 2^64) by (clear - Ebufc Elenl Ebl; lia).
    assert (N11 : 0 <= Z.of_nat (length acc) < 2^31) by (clear - Hlen Elenl Elen; lia).
    assert (Nrc : - 2^63 <= rc1 < 2^63) by (clear - Hrc; lia).
    assert (Csp : 0 <= bv_unsigned sp + -112 < 2^64) by (clear - Ep Eplo Elo Esp; lia).
    assert (Dp : p + 248 <= b \/ b + len <= p).
    { destruct (Z_le_gt_dec (p + 248) b) as [|G1]; [left; assumption|].
      destruct (Z_le_gt_dec (b + len) p) as [|G2]; [right; assumption|]. exfalso.
      destruct (Z_le_gt_dec b p) as [G3|G3].
      - apply (Ebp p); [unfold GzReadP.in_buf|]; clear - G2 G3; lia.
      - apply (Ebp b); [unfold GzReadP.in_buf|]; clear - G1 G3 Hlen Elenl; lia. }
     
    pose proof RH as (R1 & _).
    assert (Erd : gz_rd g1 = true) by (unfold gz_rd; rewrite R1; apply Z.eqb_refl).
    pose proof Hrep as Hrep0. unfold GzReadP.rep, gzrep in Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hself & Hcells & L1 & L2 & L3 & L4 & Hrg & Hrest & Hnb & Hmode & Hap).
     
    destruct (H_MEM m st d LBL fc g1 HK) as (HMI & HRH & _ & HSTK).
    assert (Espk : bv_unsigned (wz (bv_unsigned sp + -112)) = bv_unsigned sp + -112)
      by (apply unsigned_lit; exact Csp).
    rewrite Espk in HSTK.
    pose proof (H_FRAME m st d LBL fc g1 HK) as HFR.
     
    destruct (GzReadBridgeP.gz_cells_view m p g1 pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 L1 L2
                Hcells) as (Hhead & Hcur).
    rewrite Erd in Hhead. cbn [negb pick] in Hhead. unfold GzReadBridgeP.rd_head in Hhead.
     
    destruct HMS as (F' & ra' & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & x20 & x26 & x27 & t3 & t4 & t5 & t6
                     & Ems).
    subst ms.
    apply evt_cut with (P := fun ms' => exists m2 : mem,
        (if (lenl - k =? 0) || (rc1 =? -1)
         then EXITMS ms' (lenl - k) (bufc + k) (Z.of_nat (length acc) + k) m2 fc
         else MAINMS ms' (lenl - k) (bufc + k) (Z.of_nat (length acc) + k) m2 fc)
        /\ GzReadSegP.grd_frame m2 sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
        /\ stk psegsS m2 lo (bv_unsigned sp + -112)
        /\ rw_cells psegsS m2 p
             (GzReadSegP.gz_head (gz_have g1) (if gz_next_live g1 then oa + gz_next g1 else nx) (gz_pos g1 + k)
                (gz_mode g1) (gz_fd g1) pa (gz_size g1) (gz_want g1) ia oa (gz_direct g1) (gz_how g1) (gz_start g1)
                (gz_eof g1) (gz_past g1) (gz_level g1) (gz_strategy g1) rs (gz_skip g1) 0 (gz_err g1) ma
                (GzReadBridgeP.pad0_of pad1 (gz_junk g1) (gz_again g1) pad2) (le4 (wz fn)))
        /\ munch [(p, p + 136)] m m2 /\ wmono psegsS m m2 /\ mem_inv psegsS m2).
    { destruct ((lenl - k =? 0) || (rc1 =? -1)) eqn:Ec.
      - assert (HX : lenl - k = 0 \/ rc1 <> 0).
        { apply orb_true_iff in Ec. destruct Ec as [E|E]; [left; apply Z.eqb_eq; exact E|].
          right. apply Z.eqb_eq in E. clear - E. lia. }
        eapply evt_mono.
        { exact (GzReadSegGP.grp_exit_ok p lo (gz_mode g1) (gz_fd g1) pa (gz_size g1) (gz_want g1) ia oa (gz_direct g1)
                   (gz_how g1) (gz_start g1) (gz_level g1) (gz_strategy g1) rs 0 ma (le4 (wz fn)) Ep Eplo Eimg
                   (GzReadBridgeP.pad0_of pad1 (gz_junk g1) (gz_again g1) pad2)
                   lenl bufc (Z.of_nat (length acc)) k rc1 (gz_have g1) (if gz_next_live g1 then oa + gz_next g1 else nx)
                   (gz_pos g1) (gz_eof g1) (gz_past g1) (gz_skip g1) (gz_err g1)
                   ra ra' sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                   x20 x26 x27 F' fc m HFR HSTK Elo Esp Hhead N1 N3l HX Nrc N7 N8 N9 N10 N11 HMI). }
        intros ms' (ra2 & u0 & u1 & u2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & y20 & y21 & y22 & y23 & y24 & y25 & y26
                    & y27 & u3 & u4 & u5 & u6 & m2 & E & FR2 & ST2 & HH2 & MU2 & WM2 & MI2).
        exists m2.
        split; [exists F', ra2, u0, u1, u2, c0, c1, c2, c3, c4, c5, c6, c7, y20, y21, y22, y23, y24, y25, y26, y27, u3,
                  u4, u5, u6; exact E|].
        split; [exact FR2|]. split; [exact ST2|]. split; [exact HH2|]. split; [exact MU2|]. split; [exact WM2| exact MI2].
      - apply orb_false_iff in Ec. destruct Ec as (Ec1 & Ec2). apply Z.eqb_neq in Ec1. apply Z.eqb_neq in Ec2.
        assert (E0 : rc1 = 0) by (clear - Hrc Ec2; lia).
        assert (N1m : 0 <= k < lenl) by (clear - N1 Ec1; lia).
        rewrite E0.
        eapply evt_mono.
        { exact (GzReadSegGP.grp_more_ok p lo (gz_mode g1) (gz_fd g1) pa (gz_size g1) (gz_want g1) ia oa (gz_direct g1)
                   (gz_how g1) (gz_start g1) (gz_level g1) (gz_strategy g1) rs 0 ma (le4 (wz fn)) Ep Eplo Eimg
                   (GzReadBridgeP.pad0_of pad1 (gz_junk g1) (gz_again g1) pad2)
                   lenl bufc (Z.of_nat (length acc)) k (gz_have g1) (if gz_next_live g1 then oa + gz_next g1 else nx)
                   (gz_pos g1) (gz_eof g1) (gz_past g1) (gz_skip g1) (gz_err g1)
                   ra ra' sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                   x20 x26 x27 F' fc m HFR HSTK Elo Esp Hhead N1m N3l N7 N8 N9 N10 N11 HMI). }
        intros ms' (ra2 & u0 & u1 & u2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & y20 & y25 & y26 & y27 & u3 & u4 & u5
                    & u6 & m2 & E & FR2 & ST2 & HH2 & MU2 & WM2 & MI2).
        exists m2.
        split; [exists F', ra2, u0, u1, u2, c0, c1, c2, c3, c4, c5, c6, c7, y20, y25, y26, y27, u3, u4, u5, u6;
                exact E|].
        split; [exact FR2|]. split; [exact ST2|]. split; [exact HH2|]. split; [exact MU2|]. split; [exact WM2| exact MI2]. }
     
    intros ms' (m2 & HX & FR2 & ST2 & HH2 & MU2 & WM2 & MI2). apply evt_done. exists m2.
    split; [| exact HX].
    set (g2 := rpg_g2 k g1).
    assert (U2 : forall x : word, bv_unsigned x < p \/ p + 136 <= bv_unsigned x -> m2 x = m x)
      by (intros x Hx; exact (GzReadLen0P.rl0_munch1_word m m2 p (p + 136) x MU2 Hx)).
    assert (Keep2 : forall A cs, rw_cells psegsS m A cs -> A + Z.of_nat (cells_size cs) <= p \/ p + 136 <= A ->
                    rw_cells psegsS m2 A cs).
    { intros A cs Hc Hd. pose proof (rw_cells_bound psegsS m A cs Hc) as Bd.
      apply (rw_cells_agree psegsS m m2 A cs Hc WM2). intros a Ha. apply U2.
      rewrite wa_unsigned by (clear - Bd Ha; lia). clear - Hd Ha. lia. }
    assert (FPR : forall a, gzfp L p g1 a -> 0 <= a < 2^64).
    { intros a [Ha | (b1 & k1 & Hb1 & _ & Hk1 & Ha)]; [clear - Ha Ep Eplo Elo Esp; lia|].
      destruct Hheap as (_ & HIN & _). destruct (HIN b1 Hb1) as (k' & Hk' & Hin'). rewrite Hk1 in Hk'.
      injection Hk' as <-.
      pose proof (GzCallConcP.gzc_rheap_below st (LB ++ LBL) m k1 HRH Hin') as (A0 & A1 & A2).
      pose proof (@ATOP_hi rc) as AH. clear - A0 A1 A2 AH Ha. lia. }
    assert (OFP : forall a, gz_blks_fp L (gz_owned g1) a -> gzfp L p g1 a).
    { intros a (b1 & k1 & Hb1 & Hk1 & Hr). right. exists b1, k1.
      split; [pose proof Hb1 as X; unfold gz_owned in X; destruct (gz_blks g1); [exact X | right; exact X]|].
      split; [exact (owned_not_self L g1 p b1 Hap Hself Hb1)|]. split; [exact Hk1 | exact Hr]. }
    assert (Hrep2 : gzrep psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m2 L p g2).
    { apply (GzStateRebuildP.gzrep_rebuild psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m m2 L p g1 g2 pa ma ia oa
               nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
               GzReadFrameP.gz_defrepC_heap_frame GzReadFrameP.gz_infrepC_heap_frame Hrep).
      - unfold GzStateRebuildP.gz_same_blocks. repeat (split; [reflexivity|]). left; reflexivity.
      - exact Hrest.
      - exact (rpg_ranges2 k g1 Hrg NR1 NR2 NR3).
      - exact Hnb.
      - exact Hmode.
      - exact L1.
      - exact L2.
      - exact L3.
      - exact L4.
      - exact WM2.
      - intros a Ha Hw.
        assert (Hfp : gzfp L p g1 a) by (destruct Ha as [Ha|Ha]; [left; exact Ha | exact (OFP a Ha)]).
        pose proof (FPR a Hfp) as Hr. apply U2. rewrite wa_unsigned by exact Hr.
        destruct Ha as [Ha | (b1 & k1 & Hb1 & Hk1 & Hr1)]; [unfold gz_state_w in Hw; clear - Ha Hw; lia|].
        pose proof (Hap b1 k1 Hb1 Hk1) as Hq. clear - Hq Hr1. lia.
      - pose proof (Keep2 (p + 136) _ Hcur (or_intror (Z.le_refl _))) as Hcur2.
        pose proof (GzReadBridgeP.gz_cells_unview m2 p (gz_have g1) (if gz_next_live g1 then oa + gz_next g1 else nx)
                      (gz_pos g1 + k) (gz_mode g1) (gz_fd g1) pa (gz_size g1) (gz_want g1) ia oa (gz_direct g1)
                      (gz_how g1) (gz_start g1) (gz_eof g1) (gz_past g1) (gz_level g1) (gz_strategy g1) rs (gz_skip g1)
                      (gz_err g1) ma (gz_junk g1) (gz_again g1) fn pad1 pad2 _ L1 L2 HH2 Hcur2) as CE.
        unfold gz_cells.
        replace (gz_rd g2) with true by (symmetry; exact Erd).
        cbn [pick negb]. unfold GzReadBridgeP.zs_cur in CE. cbn [app] in CE. exact CE. }
    unfold GzReadLoopInvP.INVR. split; [| split; [| split; [| split]]].
    -  
      apply (H_STORE m m2 st d LBL fc g1 g2 HK HR WM2 MI2 ST2); [| reflexivity | reflexivity].
      intros x Hx. apply U2. clear - Hx. lia.
    -  
      unfold GzReadLoopInvP.RHND. split; [exact Hrep2|]. split; [exact Hheap|].
      split; [split; [exact (rpg_rhinv2 k g1 RH) | exact MO]|].
      split; [exact HrdW|]. split; [exact Hcp|]. split; [exact Hf2s | exact HEA].
    -  
      unfold GzReadLoopInvP.BUFR, GzReadP.buf_bytes. split; [| split].
      + apply (Keep2 b _ HBb). cbn [cells_size csize]. clear - Dp HBl. lia.
      + exists junk. apply (Keep2 _ _ HBj). cbn [cells_size csize]. clear - Dp HBl. lia.
      + exact HBl.
    -  
      unfold GzReadLoopInvP.POSR, GzBoundS.gz_lowU, g2.
      rewrite rpg_g2_have, rpg_g2_pos, rpg_g2_skip, length_app, Nat2Z.inj_add.
      unfold GzBoundS.GZ_BND. clear - LU1 LU2 HPB N1 Ek. lia.
    -  
      exact HA.
  Qed.

   
  Theorem gz_read_pgrpP :
    @GzReadLoopInvP.PGRP_stmt rc Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f.
  Proof using H_ENTRY H_STORE H_MEM H_FRAME.
    unfold GzReadLoopInvP.PGRP_stmt. intros fuel IH acc bytes rc1 g1 d st LBL fc m ms HI Hlen Hrc HMS HFU HT.
    unfold GzReadLoopInvP.LOOP_OK_stmt in IH.
    destruct (rpg_facts m st d LBL fc g1 acc bytes HI) as (N1 & _ & NR1 & _).
    pose proof (rpg_machine acc bytes rc1 g1 d st LBL fc m ms HI Hlen Hrc HMS) as HM.
    set (lenl := len - Z.of_nat (length acc)) in *.
    set (k := Z.of_nat (length bytes)) in *.
    assert (Elenl : lenl = len - Z.of_nat (length acc)) by reflexivity.
    assert (EG : Z.of_nat (length (acc ++ bytes)) = Z.of_nat (length acc) + k)
      by (rewrite length_app, Nat2Z.inj_add; reflexivity).
    assert (Epos : SysState.s64 (gz_pos g1 + k) = gz_pos g1 + k) by (apply GzSeekM.s64_id; exact NR1).
    unfold GzReadLoopInvP.PROG. cbv zeta. rewrite Epos.
    change (GzReadM.gz_set_xfer (gz_have g1) (gz_next g1) (gz_pos g1 + k) (gz_skip g1) g1) with (rpg_g2 k g1).
     
    unfold GzReadLoopInvP.TICKB, GzReadLoopInvP.PROG in HT. cbv beta zeta in HT. rewrite Epos in HT.
    change (GzReadM.gz_set_xfer (gz_have g1) (gz_next g1) (gz_pos g1 + k) (gz_skip g1) g1) with (rpg_g2 k g1) in HT.
    destruct HT as (rT & ghT & ET & TT).
    destruct ((lenl - k =? 0) || (rc1 =? -1)) eqn:Ec.
    -  
      apply GzReadLen0P.rl0_implM with (r := (acc ++ bytes, rpg_g2 k g1)); [reflexivity|].
      eapply evt_mono; [exact HM|]. intros ms' (m' & HI' & HX).
      unfold GzReadLoopInvP.QEXIT. exists m', LBL, fc. rewrite EG. split; [exact HI'|].
      replace (len - (Z.of_nat (length acc) + k)) with (lenl - k) by (clear - Elenl; lia).
      replace (b + (Z.of_nat (length acc) + k)) with (b + Z.of_nat (length acc) + k) by (clear; lia).
      exact HX.
    -  
      eapply implM_evt; [exact HM|]. intros ms' (m' & HI' & HX).
      apply orb_false_iff in Ec. destruct Ec as (Ec1 & Ec2). apply Z.eqb_neq in Ec1. apply Z.eqb_neq in Ec2.
      assert (E0 : rc1 = 0) by (clear - Hrc Ec2; lia).
      assert (N1m : k < lenl) by (clear - N1 Ec1; lia).
      pose proof (HFU N1m E0) as HF'.
      pose proof (IH (acc ++ bytes) (rpg_g2 k g1) d st LBL fc m' ms' HI') as IH'.
      rewrite EG in IH'.
      replace (len - (Z.of_nat (length acc) + k)) with (lenl - k) in IH' by (clear - Elenl; lia).
      replace (b + (Z.of_nat (length acc) + k)) with (b + Z.of_nat (length acc) + k) in IH' by (clear; lia).
      assert (Hl' : 0 < lenl - k) by (clear - N1m; lia).
      refine (IH' Hl' HF' _ HX).
      unfold GzReadLoopInvP.TICKB. exists rT, ghT. split; [exact ET | exact TT].
  Qed.
End ReadPgrp.
