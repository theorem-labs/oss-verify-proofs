(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzDpostSeqAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzRdOpsNrLeafPfAU GzDecompWalkPfAU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation evtF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).

Lemma wa_uXA : forall a, 0 <= a < 2^64 -> bv_unsigned (Mem.wa a) = a.
Proof. intros a Ha. unfold Mem.wa. apply unsigned_lit. lia. Qed.

 
Lemma rw_cells_sliceXA : forall (m : mem) A cs i j,
  rw_cells psegsAUS m A cs -> rw_cells psegsAUS m (A + Z.of_nat (cells_size (firstn i cs))) (firstn j (skipn i cs)).
Proof.
  intros m A cs i j [[Hwf Hb] Hw].
  pose proof (firstn_skipn i cs) as E1. pose proof (firstn_skipn j (skipn i cs)) as E2.
  set (pre := firstn i cs) in *. set (mid := firstn j (skipn i cs)) in *. set (post := skipn j (skipn i cs)) in *.
  assert (EC : cs = pre ++ mid ++ post) by (rewrite E2; exact (eq_sym E1)).
  rewrite EC in Hwf, Hb, Hw.
  apply cells_wf_app in Hwf as [Wpre Hwf2]. apply cells_wf_app in Hwf2 as [Wmid Wpost].
  rewrite !cells_bytes_app in Hb. apply bytes_at_app in Hb as [_ Hb]. apply bytes_at_app in Hb as [Hb _].
  rewrite cells_bytes_length in Hb by exact Wpre.
  split; [split; [exact Wmid| exact Hb]|].
  rewrite !cells_size_app in Hw.
  eapply (GzDpostSeqAU.wr_at_subA psegsAUS m A); [exact Hw| lia| lia].
Qed.

 
Lemma rw_cells_app2XA : forall (m : mem) A cs1 cs2, rw_cells psegsAUS m A cs1 ->
  rw_cells psegsAUS m (A + Z.of_nat (cells_size cs1)) cs2 -> rw_cells psegsAUS m A (cs1 ++ cs2).
Proof.
  intros m A cs1 cs2 [[W1 B1] R1] [[W2 B2] R2]. split; [split|].
  - apply cells_wf_app. split; assumption.
  - rewrite cells_bytes_app. apply bytes_at_app. split; [exact B1|]. rewrite cells_bytes_length by exact W1. exact B2.
  - rewrite cells_size_app. destruct R1 as (A0 & A1 & H1). destruct R2 as (C0 & C1 & H2).
    split; [lia|]. split; [lia|]. intros i Hi.
    destruct (Z_lt_ge_dec i (Z.of_nat (cells_size cs1))) as [L|L]; [apply H1; lia|].
    replace (A + i) with (A + Z.of_nat (cells_size cs1) + (i - Z.of_nat (cells_size cs1))) by lia. apply H2. lia.
Qed.

 
Lemma cells_keepXA : forall (W : list (Z * Z)) (m m' : mem) (A : Z) (cs : list cell),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m' -> rw_cells psegsAUS m A cs ->
  (forall a, A <= a < A + Z.of_nat (cells_size cs) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside W a) -> rw_cells psegsAUS m' A cs.
Proof.
  intros W m m' A cs MU WM RW HR.
  apply (DrvAgree.rw_cells_magree psegsAUS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside W) m m' A cs); [| exact RW | exact HR].
  intros a Ha Hp. split; [| apply WM].
  apply MU. rewrite wa_uXA by exact Ha. exact Hp.
Qed.

 
Lemma join_hd3XA : forall (m : mem) p n pad1 b0 rest,
  rw_cells psegsAUS m p [C4 (Z_to_bv 64 n)] -> rw_cells psegsAUS m (p + 4) [CB 4 pad1] ->
  rw_cells psegsAUS m (p + 8) [C8 (Z_to_bv 64 b0)] -> rw_cells psegsAUS m (p + 16) rest ->
  rw_cells psegsAUS m p (C4 (Z_to_bv 64 n) :: CB 4 pad1 :: C8 (Z_to_bv 64 b0) :: rest).
Proof.
  intros m p n pad1 b0 rest H0 H1 H2 H3.
  apply (rw_cells_app2XA m p [C4 (Z_to_bv 64 n)] (CB 4 pad1 :: C8 (Z_to_bv 64 b0) :: rest)); [exact H0 |].
  replace (p + Z.of_nat (cells_size [C4 (Z_to_bv 64 n)])) with (p + 4) by (cbn [cells_size csize Nat.add]; lia).
  apply (rw_cells_app2XA m (p + 4) [CB 4 pad1] (C8 (Z_to_bv 64 b0) :: rest)); [exact H1 |].
  replace (p + 4 + Z.of_nat (cells_size [CB 4 pad1])) with (p + 8) by (cbn [cells_size csize Nat.add]; lia).
  apply (rw_cells_app2XA m (p + 8) [C8 (Z_to_bv 64 b0)] rest); [exact H2 |].
  replace (p + 8 + Z.of_nat (cells_size [C8 (Z_to_bv 64 b0)])) with (p + 16) by (cbn [cells_size csize Nat.add]; lia).
  exact H3.
Qed.

 
Lemma join_mid2XA : forall (m : mem) A r1 w1 w2 r2,
  rw_cells psegsAUS m A r1 -> rw_cells psegsAUS m (A + Z.of_nat (cells_size r1)) [C4 w1] ->
  rw_cells psegsAUS m (A + Z.of_nat (cells_size r1) + 4) [C4 w2] ->
  rw_cells psegsAUS m (A + Z.of_nat (cells_size r1) + 8) r2 ->
  rw_cells psegsAUS m A (r1 ++ [C4 w1; C4 w2] ++ r2).
Proof.
  intros m A r1 w1 w2 r2 H0 H1 H2 H3.
  apply (rw_cells_app2XA m A r1 ([C4 w1; C4 w2] ++ r2)); [exact H0 |].
  apply (rw_cells_app2XA m _ [C4 w1] (C4 w2 :: r2)); [exact H1 |].
  replace (A + Z.of_nat (cells_size r1) + Z.of_nat (cells_size [C4 w1])) with (A + Z.of_nat (cells_size r1) + 4)
    by (cbn [cells_size csize Nat.add]; lia).
  apply (rw_cells_app2XA m _ [C4 w2] r2); [exact H2 |].
  replace (A + Z.of_nat (cells_size r1) + 4 + Z.of_nat (cells_size [C4 w2])) with (A + Z.of_nat (cells_size r1) + 8)
    by (cbn [cells_size csize Nat.add]; lia).
  exact H3.
Qed.

Section DcExitAU.
  Context {rc : runConstT}.
   
  Variable AHEAPS : alayout -> footprint -> astateA -> list ablock -> mem -> Prop.
  Variable apresS : list ablock -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable sched_rep : mem -> DSA -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okA : mem -> Z -> Prop.
  Variable sys_preA : Z -> mem -> SysState.sysS -> word -> word -> Z -> Prop.
  Variable errno_preA : Z -> mem -> word -> word -> word -> Prop.
  Variable sys_cellsA : mem -> SysState.sysS -> Prop.
  Variable errno_addrA : word -> Z.
  Variable sys_fpA : Z -> Prop.
  Variable RATPA : Z.
  Variable rt_cellsS : mem -> Prop.
  Variable glob_shzS : mem -> Prop.
  Variable atraces_okS : alayout -> Prop.
  Variable aresv_okS : alayout -> Prop.
  Variable aclientS : list ablock -> Z -> Z -> Prop.

  #[local] Abbreviation call_preA :=
    (@GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA
       sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Abbreviation call_postA :=
    (@GzCallAU.gz_call_postA rc psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
       errno_addrA sys_fpA rt_cellsS glob_shzS).
  #[local] Abbreviation Lof d LBL := (LibBlkMapA.bmapA (DState.d_blocks d) LBL).

   
  Hypothesis L1 : GzCallAU.GZA_SYS_PRE psegsAUS sys_preA sys_cellsA.
  Hypothesis L3 : @GzCallAU.GZA_AHEAP_BELOW rc AHEAPS.
  Hypothesis C_APRES : GzCallAU.GZA_APRES_CLIENT psegsAUS apresS aclientS.
  Hypothesis W_AHEAP : GzCallAU.GZA_AHEAP_WR psegsAUS AHEAPS.
  Hypothesis W_APRES : GzCallAU.GZA_APRES_WR psegsAUS apresS.
  Hypothesis W_RAUXV : GzCallAU.GZA_RAUXV_WR psegsAUS AHEAPS rauxv_okA.
  Hypothesis W_SCHED : GzCallAU.GZA_SCHED_WR psegsAUS AHEAPS sched_rep.
  Hypothesis W_RT : GzCallAU.GZA_RT_WR psegsAUS AHEAPS rt_cellsS.
  Hypothesis W_GLOB : GzCallAU.GZA_GLOB_WR psegsAUS AHEAPS glob_shzS.
  Hypothesis W_STKSH : GzCallAU.GZA_STKSH_WR psegsAUS AHEAPS.
  Hypothesis W_SYS : GzCallAU.GZA_SYS_WR psegsAUS AHEAPS sys_cellsA.
  Hypothesis W_ERRNO : GzCallAU.GZA_ERRNO_WR psegsAUS AHEAPS errno_addrA RATPA.
  Hypothesis A_TRANS : GzCallAU.GZA_APRES_TRANS apresS.
  Hypothesis A_SHIFT : GzCallAU.GZA_APRES_SHIFT apresS.
  Hypothesis C_STKSH : GzCallAU.GZA_ACLIENT_STKSH aclientS.
  Hypothesis X_STKSH : GzCallAU.GZA_XSYS_OFF_STKSH sched_fp errno_addrA sys_fpA RATPA.

   
  Variables (D T : Z) (L : alayout) (RNG : footprint) (m0 : mem) (st0 : PStateA) (d0 : DSA) (LB LBL0 : list ablk3)
            (FK : list ablock) (ra sp gp tp : word) (fc0 : bv 32) (lo B p : Z) (g0 : gzst)
            (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (j0 : list byte) (m1 : mem) (W : Z -> Prop).
  Hypothesis PRE0 : call_preA D T L RNG m0 st0 d0 LB LBL0 FK ra sp tp fc0 lo B.
  Hypothesis HD : 160 < D.
  Hypothesis MU1 : munch [(bv_unsigned sp - 160, bv_unsigned sp)] m0 m1.
  Hypothesis WM1 : wmono psegsAUS m0 m1.
  Hypothesis HGEO : GzRdOpsNrLeafPfAU.nrl_geoA 160 (bv_unsigned sp) lo.

  #[local] Abbreviation spk := (Z_to_bv 64 (bv_unsigned sp + -160)).
   
  Definition frxA : list cell :=
    GzDecompWalkPfAU.gdc_spillAU j0 p ++ GzDecompWalkPfAU.gdc_savedAU s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra.
   
  Definition XWA (a : Z) : Prop := GzStateBlkA.gzfpA (Lof d0 LBL0) p g0 a \/ W a.
   
  Definition xresA (v : Z) : Z := if v =? 1 then 0 else if v =? 0 then 0 else -1.
   
  Definition xgA (v : Z) (g : gzst) : gzst := if v =? 1 then gz_set_how LOOK (gz_set_junk 0 g) else g.

   
  Lemma spk_vA : bv_unsigned spk = bv_unsigned sp + -160 /\ ATOP <= lo /\ lo + 160 <= bv_unsigned sp
                 /\ HIGHMEM_LO <= bv_unsigned sp - 160 /\ bv_unsigned sp <= 2 ^ 47 /\ bv_unsigned sp mod 16 = 0.
  Proof using PRE0 HGEO.
    pose proof PRE0 as ((_ & _ & _ & _ & _ & _ & _ & _ & HAT & _) & _).
    unfold GzCallAU.GZA_PAGE in HAT.
    pose proof HGEO as G. unfold GzRdOpsNrLeafPfAU.nrl_geoA in G. destruct G as (G1 & G2 & G3 & G4 & G5).
    unfold HIGHMEM_LO in G4.
    split; [apply unsigned_lit; lia|].
    split; [lia|]. split; [lia|]. split; [unfold HIGHMEM_LO; lia|]. split; [lia | exact G2].
  Qed.

  

  Lemma dexitA : forall (v had b0 : Z) (acc : list Z) (g : gzst) (m : mem) (st : PStateA) (d : DSA) (LBL : list ablk3)
      (fc : bv 32) (Xk : Z -> Prop) (RNG' : footprint) (pa ma ia oa nx st' jk hw ef rs fn ni : Z)
      (pad1 pad2 zr1 zr2 : list byte)
      (w7 ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (Q : machine_state -> Prop),
    call_postA (D - 160) spk tp L RNG LB LBL0 FK Xk lo m1 st d m LBL fc B RNG' ->
    (forall a, Xk a -> XWA a \/ (bv_unsigned sp - 160 <= a < bv_unsigned sp)) ->
    (forall a, bv_unsigned sp - 160 <= a < bv_unsigned sp -> ~ Xk (shadow_of a)) ->
    rw_cells psegsAUS m (bv_unsigned sp + -160) frxA ->
    rw_cells psegsAUS m p (GzStateP.gz_cells g pa ma ia oa nx st' jk hw ef rs fn ni (b0 + Z.of_nat (length acc))
                             (had - Z.of_nat (length acc)) pad1 pad2 zr1 zr2) ->
    GzStateP.gz_has_def g = false -> GzStateP.gz_rd g = true ->
    0 <= Z.of_nat (length acc) <= had -> had < 2 ^ 31 -> - 2 ^ 31 <= v < 2 ^ 31 ->
    0 < b0 -> b0 + Z.of_nat (length acc) < 2 ^ 64 ->
    (exists k : ablk3, In k (LB ++ LBL)
       /\ LibBlkMapA.ab3_addr k <= p /\ p + 248 <= LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k) ->
    gz_blkA m p -> GzRdOpsNrLeafPfAU.nrl_fpA RNG' 160 (bv_unsigned sp) -> gz_fpA RNG' p ->
    (forall (m' : mem) (a1' a2' a3' : word),
       call_postA D sp tp L RNG LB LBL0 FK XWA lo m0 st d m' LBL fc B RNG' ->
       (forall x : word, ~ (p <= bv_unsigned x < p + 76) -> m' x = m x) -> wmono psegsAUS m m' ->
       rw_cells psegsAUS m' p (C4 (Z_to_bv 64 (Z.of_nat (length acc))) :: CB 4 pad1 :: C8 (Z_to_bv 64 b0)
                               :: skipn 3 (GzStateP.gz_cells (xgA v g) pa ma ia oa nx st' jk hw ef rs fn ni
                                             (b0 + Z.of_nat (length acc)) (had - Z.of_nat (length acc)) pad1 pad2 zr1 zr2)) ->
       Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (xresA v)) a1' a2' a3' a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                  s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG' Q
      (GzDecompWalkPfAU.gdc_at_msAU (AddrAUS.f_gz_decomp + 668) p had (Z_to_bv 64 v) w7 ra' gp tp t0 t1 t2
         a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m (bv_unsigned sp)).
  Proof using PRE0 HD MU1 WM1 HGEO L1 L3 C_APRES W_AHEAP W_APRES W_RAUXV W_SCHED W_RT W_GLOB W_STKSH W_SYS W_ERRNO
    A_TRANS A_SHIFT C_STKSH X_STKSH.
    intros v had b0 acc g m st d LBL fc Xk RNG' pa ma ia oa nx st' jk hw ef rs fn ni pad1 pad2 zr1 zr2
      w7 ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F Q CP HXk HSH FR Hc HD0 HRD HA HH HR HB0 HO HBK BLK FPN FPA HP.
    destruct spk_vA as (USPK & HAT & HLO & HSPL & HSPH & HS16).
    pose proof CP as ((_ & MIF & STF & _ & Q5 & _) & _).
    rewrite USPK in STF.
    pose proof BLK as (AL & SZ & RV).
    assert (P0 : 0 <= p /\ p + 248 <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RV; lia).
     
    destruct HBK as (k & Hk & Hka & Hks).
    assert (INB : In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB LBL FK))
      by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; exact Hk).
    assert (HBk : 0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k
                  /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP) by exact (L3 _ _ _ _ _ _ Q5 INB).
    destruct HBk as (KB0 & KBS & KB1).
    assert (PAT : p + 248 <= ATOP) by lia.
    set (n := Z.of_nat (length acc)) in *.
    set (CS := GzStateP.gz_cells g pa ma ia oa nx st' jk hw ef rs fn ni (b0 + n) (had - n) pad1 pad2 zr1 zr2) in *.
     
    assert (CA : rw_cells psegsAUS m (p + 168) [C4 (Z_to_bv 64 (had - n))]).
    { pose proof (rw_cells_sliceXA m p CS 30 1 Hc) as C. unfold CS, GzStateP.gz_cells in C. cbn [firstn skipn] in C.
      rewrite HD0 in C. exact C. }
    assert (CO : rw_cells psegsAUS m (p + 160) [C8 (Z_to_bv 64 (b0 + n))]).
    { pose proof (rw_cells_sliceXA m p CS 29 1 Hc) as C. unfold CS, GzStateP.gz_cells in C. cbn [firstn skipn] in C.
      rewrite HD0 in C. exact C. }
    assert (C0 : rw_cells psegsAUS m p [C4 (Z_to_bv 64 (gz_have g))]).
    { pose proof (rw_cells_sliceXA m p CS 0 1 Hc) as C. cbn [firstn cells_size Z.of_nat] in C. rewrite Z.add_0_r in C.
      exact C. }
    pose proof (rw_cells_sliceXA m p CS 2 1 Hc) as HN8. unfold CS, GzStateP.gz_cells in HN8. cbn [firstn skipn] in HN8.
    pose proof (rw_cells_sliceXA m p CS 12 1 Hc) as HJ68. unfold CS, GzStateP.gz_cells in HJ68. cbn [firstn skipn] in HJ68.
    pose proof (rw_cells_sliceXA m p CS 13 1 Hc) as HH72. unfold CS, GzStateP.gz_cells in HH72. cbn [firstn skipn] in HH72.
    assert (PAD : rw_cells psegsAUS m (p + 4) [CB 4 pad1]) by exact (rw_cells_sliceXA m p CS 1 1 Hc).
    assert (C8' : rw_cells psegsAUS m (p + 8)
                    [C8 (Z_to_bv 64 (if GzStateP.gz_next_live g then oa + gz_next g else nx))]) by exact HN8.
    assert (C68' : rw_cells psegsAUS m (p + 68)
                     [C4 (Z_to_bv 64 (GzStateP.pick (GzStateP.gz_rd g) (gz_junk g) jk))]) by exact HJ68.
    assert (C72' : rw_cells psegsAUS m (p + 72)
                     [C4 (Z_to_bv 64 (GzStateP.pick (GzStateP.gz_rd g) (gz_how g) hw))]) by exact HH72.
    clear HN8 HJ68 HH72.
     
    assert (R1 : rw_cells psegsAUS m (p + 16) (firstn 9 (skipn 3 CS))) by exact (rw_cells_sliceXA m p CS 3 9 Hc).
    assert (R2 : rw_cells psegsAUS m (p + 76) (skipn 2 (skipn 9 (skipn 3 CS)))) by exact (rw_cells_sliceXA m p CS 14 18 Hc).
    assert (REST : rw_cells psegsAUS m (p + 16) (skipn 3 CS)) by exact (rw_cells_sliceXA m p CS 3 29 Hc).
    assert (SZR1 : Z.of_nat (cells_size (firstn 9 (skipn 3 CS))) = 52)
      by (unfold CS, GzStateP.gz_cells; cbn [firstn skipn cells_size csize GzStateP.c4 GzStateP.c8 Nat.add]; lia).
    assert (SZR2 : Z.of_nat (cells_size (skipn 2 (skipn 9 (skipn 3 CS)))) = 172)
      by (unfold CS, GzStateP.gz_cells; cbn [firstn skipn cells_size csize GzStateP.c4 GzStateP.c8 Nat.add]; lia).
    assert (SZREST : Z.of_nat (cells_size (skipn 3 CS)) = 232)
      by (unfold CS, GzStateP.gz_cells; cbn [firstn skipn cells_size csize GzStateP.c4 GzStateP.c8 Nat.add]; lia).
     
    assert (POST : forall m' : mem, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(p, p + 76)] m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
                   stk psegsAUS m' lo (bv_unsigned sp) ->
                   call_postA D sp tp L RNG LB LBL0 FK XWA lo m0 st d m' LBL fc B RNG').
    { intros m' MU' WM' MI' ST'.
      apply (GzDpostSeqAU.gz_call_post_seq_wfA psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS apresS sched_rep sched_fp
               rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS
               aresv_okS aclientS W_AHEAP L3 W_APRES W_RAUXV W_SCHED W_RT W_GLOB W_STKSH L1 W_SYS W_ERRNO A_TRANS
               A_SHIFT C_APRES C_STKSH X_STKSH D (D - 160) T L RNG m0 st0 d0 LB LBL0 FK ra sp spk tp fc0 fc lo B m1 m m'
               Xk XWA st d LBL RNG' [(bv_unsigned sp - 160, bv_unsigned sp)] [(p, p + 76)] PRE0).
      - rewrite USPK. lia.
      - rewrite USPK. lia.
      - lia.
      - rewrite USPK. Z.div_mod_to_equations. lia.
      - exact MU1.
      - exact WM1.
      - unfold GzDpostSeqAU.gz_wfx_okA. constructor; [cbn [fst snd]; left; rewrite USPK; lia | constructor].
      - exact CP.
      - exact MU'.
      - exact WM'.
      - unfold GzDpostSeqAU.gz_wfx_okA. constructor; [| constructor].
        cbn [fst snd]. right. split.
        + exists k. split; [exact INB | lia].
        + intros a Ha. unfold XWA, GzStateBlkA.gzfpA. left. left. lia.
      - exact MI'.
      - destruct (stk_split psegsAUS m' lo (bv_unsigned sp + -160) (bv_unsigned sp) ST' ltac:(lia)) as [_ S2].
        rewrite USPK. exact S2.
      - intros a Xa. destruct (HXk a Xa) as [Wa | Fa]; [left; exact Wa | right; rewrite USPK; lia].
      - intros a Ha. rewrite USPK in Ha. apply HSH. lia. }
     
    assert (PREH : GzDecompWalkPfAU.gdc_fin_preAU p had (had - n) (gz_have g) (b0 + n)
                     (if GzStateP.gz_next_live g then oa + gz_next g else nx) m RNG' (bv_unsigned sp)).
    { unfold GzDecompWalkPfAU.gdc_fin_preAU.
      split; [lia|]. split; [lia|]. split; [lia|].
      split; [exact CA|]. split; [exact C0|]. split; [exact CO|]. split; [exact C8'|].
      split; [lia|]. split; [lia|]. split; [exact BLK|]. split; [exact MIF|]. split; [exact FPN | exact FPA]. }
    apply (ExecF.evtF_cut psegsAUS RNG' _ Q _
             (GzDecompWalkPfAU.gz_decomp_fin_have_walkAU (Z_to_bv 64 v) w7 ra' gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
                t3 t4 t5 t6 F fc m p had (had - n) (gz_have g) (b0 + n) _ RNG' (bv_unsigned sp) PREH)).
    intros ms' (a0' & a1' & a3' & m2 & -> & Chv & Cnx & MU2 & MI2 & WM2).
    replace (had - (had - n)) with n in Chv, Cnx by lia.
    replace (b0 + n - n) with b0 in Cnx by lia.
     
    assert (OW2 : forall a, ~ (p <= a < p + 16) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside [(p, p + 4); (p + 8, p + 16)] a)
      by (intros a Ha; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]; repeat split; lia).
    assert (FR2 : rw_cells psegsAUS m2 (bv_unsigned sp + -160) frxA).
    { apply (cells_keepXA _ m m2 _ _ MU2 WM2 FR). intros a Ha. apply OW2.
      unfold frxA, GzDecompWalkPfAU.gdc_spillAU, GzDecompWalkPfAU.gdc_savedAU in Ha.
      cbn [cells_size csize app Nat.add] in Ha. lia. }
    assert (ST2 : stk psegsAUS m2 lo (bv_unsigned sp + -160)).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk_transport_disjoint psegsAUS _ m m2 lo _ STF MU2 WM2).
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. repeat split; lia. }
    assert (BLK2 : gz_blkA m2 p).
    { apply (gz_blkA_munch [(p, p + 4); (p + 8, p + 16)] m m2 p (proj1 P0)); [| exact BLK | exact MU2].
      intros x Hx. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. clear - RV Hx. unfold amem_rng, HIGHMEM_LO, SHB in *. repeat split; lia. }
    assert (KEEP2 : forall A cs, rw_cells psegsAUS m A cs -> (forall a, A <= a < A + Z.of_nat (cells_size cs) ->
                      ~ (p <= a < p + 16)) -> rw_cells psegsAUS m2 A cs).
    { intros A cs RW HRg. apply (cells_keepXA _ m m2 _ _ MU2 WM2 RW). intros a Ha. apply OW2. exact (HRg a Ha). }
    assert (PAD2 : rw_cells psegsAUS m2 (p + 4) [CB 4 pad1]).
    { apply (cells_keepXA _ m m2 _ _ MU2 WM2 PAD). intros a Ha. cbn [cells_size csize Nat.add] in Ha.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. repeat split; lia. }
    assert (MUW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(p, p + 76)] m m2).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch_weaken [(p, p + 4); (p + 8, p + 16)]); [| exact MU2].
      intros x Hx. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside] in *. repeat split; lia. }
    destruct (Z.eq_dec v 1) as [E1 | N1]; [| destruct (Z.eq_dec v 0) as [E0 | N0]].
    -  
      subst v.
      assert (C682 : rw_cells psegsAUS m2 (p + 68) [C4 (Z_to_bv 64 (GzStateP.pick (GzStateP.gz_rd g) (gz_junk g) jk))])
        by (apply KEEP2; [exact C68' | intros a Ha; cbn [cells_size csize Nat.add] in Ha; lia]).
      assert (C722 : rw_cells psegsAUS m2 (p + 72) [C4 (Z_to_bv 64 (GzStateP.pick (GzStateP.gz_rd g) (gz_how g) hw))])
        by (apply KEEP2; [exact C72' | intros a Ha; cbn [cells_size csize Nat.add] in Ha; lia]).
      assert (PRE1 : GzDecompWalkPfAU.gdc_fin1_preAU p (GzStateP.pick (GzStateP.gz_rd g) (gz_junk g) jk)
                       (GzStateP.pick (GzStateP.gz_rd g) (gz_how g) hw) m2 RNG' (bv_unsigned sp) lo
                       (GzDecompWalkPfAU.gdc_spillAU j0 p
                        ++ GzDecompWalkPfAU.gdc_savedAU s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
      { unfold GzDecompWalkPfAU.gdc_fin1_preAU.
        split; [exact C682|]. split; [exact C722|]. split; [exact BLK2|].
        split; [unfold GzDecompWalkPfAU.gdc_midAU; split; [exact FR2|]; split; [exact ST2|]; split; [exact MI2|];
                split; [exact HGEO | exact FPN] |].
        split; [left; lia | exact FPA]. }
      eapply ExecF.evtF_mono.
      + exact (GzDecompWalkPfAU.gz_decomp_fin_end_walkAU w7 ra' gp tp t0 t1 t2 a0' a1' a3' a4 a5 a6 a7 t3 t4 t5 t6 F fc m2 p
                 had _ _ RNG' (bv_unsigned sp) lo j0 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 PRE1).
      + intros ms' (m3 & -> & C68n & C72n & MU3 & MI3 & ST3 & WM3).
        rewrite Z_to_bv_bv_unsigned.
        assert (WM23 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m3) by (intros x Hx; apply WM3; apply WM2; exact Hx).
        assert (MU23 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(p, p + 76)] m m3).
        { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch_trans _ m m2 m3 MUW).
          apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch_weaken [(p + 68, p + 72); (p + 72, p + 76)]); [| exact MU3].
          intros x Hx. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside] in *. repeat split; lia. }
        assert (OW3 : forall a, ~ (p + 68 <= a < p + 76) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside [(p + 68, p + 72); (p + 72, p + 76)] a)
          by (intros a Ha; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]; repeat split; lia).
        assert (KEEP3 : forall A cs, rw_cells psegsAUS m2 A cs -> (forall a, A <= a < A + Z.of_nat (cells_size cs) ->
                          ~ (p + 68 <= a < p + 76)) -> rw_cells psegsAUS m3 A cs).
        { intros A cs RW HRg. apply (cells_keepXA _ m2 m3 _ _ MU3 WM3 RW). intros a Ha. apply OW3. exact (HRg a Ha). }
        assert (HM : forall x : word, ~ (p <= bv_unsigned x < p + 76) -> m3 x = m x).
        { intros x Hx. apply MU23. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. split; [lia | exact I]. }
        apply (HP m3 (Z_to_bv 64 0) (Z_to_bv 64 1) a3' (POST m3 MU23 WM23 MI3 ST3) HM WM23).
        assert (EQR : skipn 3 (GzStateP.gz_cells (xgA 1 g) pa ma ia oa nx st' jk hw ef rs fn ni (b0 + n) (had - n)
                                 pad1 pad2 zr1 zr2)
                      = firstn 9 (skipn 3 CS) ++ [C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0)] ++ skipn 2 (skipn 9 (skipn 3 CS))).
        { unfold xgA. rewrite Z.eqb_refl. unfold CS, GzStateP.gz_cells. cbn [skipn firstn app].
          change (GzStateP.gz_rd (gz_set_how LOOK (gz_set_junk 0 g))) with (GzStateP.gz_rd g). rewrite HRD. reflexivity. }
        rewrite EQR.
        apply join_hd3XA.
        * apply KEEP3; [exact Chv | intros a Ha; cbn [cells_size csize Nat.add] in Ha; lia].
        * apply KEEP3; [exact PAD2 | intros a Ha; cbn [cells_size csize Nat.add] in Ha; lia].
        * apply KEEP3; [exact Cnx | intros a Ha; cbn [cells_size csize Nat.add] in Ha; lia].
        * apply join_mid2XA.
          -- apply KEEP3; [apply KEEP2; [exact R1 | intros a Ha; rewrite SZR1 in Ha; lia] |
                           intros a Ha; rewrite SZR1 in Ha; lia].
          -- rewrite SZR1. replace (p + 16 + 52) with (p + 68) by lia. exact C68n.
          -- rewrite SZR1. replace (p + 16 + 52 + 4) with (p + 72) by lia. exact C72n.
          -- rewrite SZR1. replace (p + 16 + 52 + 8) with (p + 76) by lia.
             apply KEEP3; [apply KEEP2; [exact R2 | intros a Ha; rewrite SZR2 in Ha; lia] |
                           intros a Ha; rewrite SZR2 in Ha; lia].
    -  
      subst v.
      assert (MID : GzDecompWalkPfAU.gdc_midAU m2 RNG' (bv_unsigned sp) lo
                      (CB (cells_size (GzDecompWalkPfAU.gdc_spillAU j0 p)) (cells_bytes (GzDecompWalkPfAU.gdc_spillAU j0 p))
                       :: GzDecompWalkPfAU.gdc_savedAU s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
      { unfold GzDecompWalkPfAU.gdc_midAU.
        split; [exact (rw_cells_merge psegsAUS m2 (bv_unsigned sp + -160) [] (GzDecompWalkPfAU.gdc_spillAU j0 p)
                         (GzDecompWalkPfAU.gdc_savedAU s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) FR2)|].
        split; [exact ST2|]. split; [exact MI2|]. split; [exact HGEO | exact FPN]. }
      eapply ExecF.evtF_mono.
      + exact (GzDecompWalkPfAU.gz_decomp_fin_zero_walkAU w7 ra' gp tp t0 t1 t2 a0' a1' a3' a4 a5 a6 a7 t3 t4 t5 t6 F fc m2
                 p had RNG' (bv_unsigned sp) lo _ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 MID).
      + intros ms' (-> & ST3).
        rewrite Z_to_bv_bv_unsigned.
        assert (HM : forall x : word, ~ (p <= bv_unsigned x < p + 76) -> m2 x = m x).
        { intros x Hx. apply MUW. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. split; [lia | exact I]. }
        apply (HP m2 (Z_to_bv 64 0) (Z_to_bv 64 1) a3' (POST m2 MUW WM2 MI2 ST3) HM WM2).
        unfold xgA. cbn [Z.eqb Pos.eqb]. fold CS.
        apply join_hd3XA; [exact Chv | exact PAD2 | exact Cnx |].
        apply KEEP2; [exact REST | intros a Ha; rewrite SZREST in Ha; lia].
    -  
      assert (MID : GzDecompWalkPfAU.gdc_midAU m2 RNG' (bv_unsigned sp) lo
                      (CB (cells_size (GzDecompWalkPfAU.gdc_spillAU j0 p)) (cells_bytes (GzDecompWalkPfAU.gdc_spillAU j0 p))
                       :: GzDecompWalkPfAU.gdc_savedAU s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
      { unfold GzDecompWalkPfAU.gdc_midAU.
        split; [exact (rw_cells_merge psegsAUS m2 (bv_unsigned sp + -160) [] (GzDecompWalkPfAU.gdc_spillAU j0 p)
                         (GzDecompWalkPfAU.gdc_savedAU s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) FR2)|].
        split; [exact ST2|]. split; [exact MI2|]. split; [exact HGEO | exact FPN]. }
      eapply ExecF.evtF_mono.
      + exact (GzDecompWalkPfAU.gz_decomp_fin_err_walkAU w7 ra' gp tp t0 t1 t2 a0' a1' a3' a4 a5 a6 a7 t3 t4 t5 t6 F fc m2
                 p had v RNG' (bv_unsigned sp) lo _ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 MID N0 N1 HR).
      + intros ms' (-> & ST3).
        rewrite Z_to_bv_bv_unsigned.
        assert (HM : forall x : word, ~ (p <= bv_unsigned x < p + 76) -> m2 x = m x).
        { intros x Hx. apply MUW. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. split; [lia | exact I]. }
        assert (XR : xresA v = -1)
          by (unfold xresA; rewrite (proj2 (Z.eqb_neq v 1) N1), (proj2 (Z.eqb_neq v 0) N0); reflexivity).
        assert (XG : xgA v g = g) by (unfold xgA; rewrite (proj2 (Z.eqb_neq v 1) N1); reflexivity).
        pose proof (HP m2 (Z_to_bv 64 (-1)) (Z_to_bv 64 1) a3' (POST m2 MUW WM2 MI2 ST3) HM WM2) as HP'.
        rewrite XR, XG in HP'. fold CS in HP'.
        apply HP'.
        apply join_hd3XA; [exact Chv | exact PAD2 | exact Cnx |].
        apply KEEP2; [exact REST | intros a Ha; rewrite SZREST in Ha; lia].
  Qed.
End DcExitAU.
