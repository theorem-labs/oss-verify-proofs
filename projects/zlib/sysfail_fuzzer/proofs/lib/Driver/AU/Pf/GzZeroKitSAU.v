(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzLeafStateAU GzWriteDSAU GzWriteSAU GzDpostSeqAU GzEntryKitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzLeafKeepAU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsAUS := DAUSImg.psegsAUS.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation rng := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation chg := (GzCallAU.gz_stk_chgA psegsAUS).

 
Lemma gzzA_frame : GzWriteDSAU.GZZERO_FRAME_AU = 144.
Proof. reflexivity. Qed.

 
Lemma gzzA_chg_frame : forall (m m' : mem) lo sp, lo <= sp - 144 ->
  Frame.munch [(sp - 144, sp)] m m' -> Frame.wmono psegsAUS m m' -> chg lo sp m m'.
Proof. intros m m' lo sp HL MU WM. exact (GzEntryKitAU.gz_chg_of_munchA m m' lo sp 144 HL ltac:(lia) MU WM). Qed.

 
Lemma gzzA_chg_refl : forall (m : mem) l h, chg l h m m.
Proof. intros m l h. split; [apply Frame.wmono_refl | intros x _; reflexivity]. Qed.

Section GzZeroKitSAU.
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
  Variable LOCPS : Z.
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variables (DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A : Z).
  Variables (MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A : Z).

  #[local] Abbreviation DEPTH :=
    (GzWriteSAU.GZZERO_DEPTH_AU DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A
       STRERR_DEPTH_A ERRNO_DEPTH_A).
  #[local] Abbreviation IDEPTH :=
    (GzWriteSAU.GZINIT_DEPTH_AU DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A).
  #[local] Abbreviation CDEPTH :=
    (GzWriteSAU.GZCOMP_DEPTH_AU DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A
       STRERR_DEPTH_A ERRNO_DEPTH_A).
  #[local] Abbreviation call_preA :=
    (@GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA sys_preA errno_preA
       errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Abbreviation call_postA :=
    (@GzCallAU.gz_call_postA rc psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
       rt_cellsS glob_shzS).
  #[local] Abbreviation repA := (GzLeafStateAU.gzrepA gz_defrep gz_infrep).
  #[local] Abbreviation bmapA := LibBlkMapA.bmapA.

  

  Hypothesis TPOS : 0 < TMALLOC_DEPTH_A.
  Hypothesis MPOS : 0 < MEMSET_DEPTH_A.

   
  Lemma gzzA_depths :
    144 + IDEPTH <= DEPTH /\ 144 + CDEPTH <= DEPTH /\ 144 + MEMSET_DEPTH_A <= DEPTH
    /\ 0 < IDEPTH /\ 0 < CDEPTH.
  Proof using TPOS MPOS.
     
    assert (I0 : 0 < IDEPTH) by (unfold GzWriteSAU.GZINIT_DEPTH_AU, GzWriteDSAU.GZINIT_FRAME_AU; lia).
    assert (C0 : 0 < CDEPTH).
    { unfold GzWriteSAU.GZCOMP_DEPTH_AU, GzWriteSAU.GZCOMP_NOREC_DEPTH_AU, GzWriteSAU.GZCOMP_CALLEES_AU,
        GzWriteDSAU.GZCOMP_FRAME_AU.
      lia. }
    unfold GzWriteSAU.GZZERO_DEPTH_AU, GzWriteDSAU.GZZERO_FRAME_AU.
    repeat split; lia.
  Qed.

   
  Hypothesis HPF : @GzCallAU.GZA_PRE_FRAME rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA
                     sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS.
  Hypothesis L1 : GzCallAU.GZA_SYS_PRE psegsAUS sys_preA sys_cellsA.
  Hypothesis L3 : @GzCallAU.GZA_AHEAP_BELOW rc AHEAPS.
  Hypothesis L4 : GzCallAU.GZA_AHEAP_FP AHEAPS.
  Hypothesis L5 : @GzCallAU.GZA_APRES_STK rc psegsAUS apresS.
  Hypothesis L6 : GzCallAU.GZA_RT_SHBASE psegsAUS rt_cellsS.
  Hypothesis P_SYS : GzCallAU.GZA_SYS_PUSH psegsAUS sys_preA.
  Hypothesis P_ERRNO : GzCallAU.GZA_ERRNO_PUSH errno_preA.
  Hypothesis C_APRES : GzCallAU.GZA_APRES_CLIENT psegsAUS apresS aclientS.
  Hypothesis C_ABOVE : GzCallAU.GZA_ACLIENT_ABOVE aclientS.
  Hypothesis C_STKSH : GzCallAU.GZA_ACLIENT_STKSH aclientS.
  Hypothesis X_STKSH : @GzCallAU.GZA_XSYS_OFF_STKSH rc sched_fp errno_addrA sys_fpA RATPA.

   
  Lemma gzzA_entry : forall T L RNG m st d LB LBL FK ra sp tp fc lo B p g,
    call_preA DEPTH T L RNG m st d LB LBL FK ra sp tp fc lo B ->
    repA m (bmapA (DState.d_blocks d) LBL) p g ->
    GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d) LBL) g LBL ->
    mem_inv psegsAUS m /\ stk psegsAUS m lo (bv_unsigned sp)
    /\ lo + 144 <= bv_unsigned sp /\ ATOP + 4096 <= lo /\ lo <= bv_unsigned sp - DEPTH
    /\ bv_unsigned sp mod 16 = 0 /\ bv_unsigned sp <= 2 ^ 47 /\ HIGHMEM_LO <= bv_unsigned sp - 144
    /\ rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) /\ rng RNG (bv_unsigned sp - 144) 144
    /\ shbase_ok psegsAUS m /\ gz_fpA RNG p /\ gz_blkA m p
    /\ (p + 248 <= bv_unsigned sp - 144 \/ bv_unsigned sp <= p)
    /\ (0 <= p /\ p + 248 <= ATOP)
    /\ (forall k, In k (LB ++ LBL) ->
          0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k
          /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP).
  Proof using rc L1 L3 L4 L6 TPOS MPOS.
    intros T L RNG m st d LB LBL FK ra sp tp fc lo B p g Hpre Hrep HIH.
    pose proof gzzA_depths as (DT & DC & DM & _).
    assert (KD : 0 <= 144 <= DEPTH) by lia.
    destruct (GzEntryKitAU.gz_entryA AHEAPS sched_rep rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA RATPA rt_cellsS
                glob_shzS atraces_okS aresv_okS gz_defrep gz_infrep L1 L3 L4 L6 DEPTH T 144 L RNG m st d LB LBL FK ra sp
                tp fc lo B p g KD Hpre Hrep HIH)
      as (MI & ST & LOK & LOA & LD & FSTK & FIMG & SB & FPA & SEP & PB & HB).
    pose proof Hpre as Hpre0.
    destruct Hpre0 as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                       (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)].
    unfold GzCallAU.GZA_PAGE in P9.
    pose proof (@GzDpostSeqAU.atop_hmA rc) as HM.
    destruct Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                      & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BLK).
    split; [exact MI|]. split; [exact ST|]. split; [exact LOK|]. split; [exact P9|]. split; [exact LD|].
    split; [exact X2|]. split; [lia|]. split; [lia|]. split; [exact FIMG|].
    split; [apply (ExecF.rng_sub RNG lo (bv_unsigned sp - lo)); [exact FSTK | lia | lia]|].
    split; [exact SB|]. split; [exact FPA|]. split; [exact BLK|].
    split; [destruct SEP as [S1 | S1]; [left; lia | right; exact S1]|].
    split; [exact PB | exact HB].
  Qed.

   
  Lemma gzzA_cpre : forall D T D' T' L RNG (m m1 : mem) st d LB LBL FK ra ra' sp tp fc lo B,
    call_preA D T L RNG m st d LB LBL FK ra sp tp fc lo B ->
    0 < D' -> 144 + D' <= D -> lo + 144 <= bv_unsigned sp -> T' <= T -> bv_unsigned ra' mod 2 = 0 ->
    chg (bv_unsigned sp - 144) (bv_unsigned sp) m m1 -> mem_inv psegsAUS m1 -> stk psegsAUS m1 lo (bv_unsigned sp - 144) ->
    call_preA D' T' L RNG m1 st d LB LBL FK ra' (Z_to_bv 64 (bv_unsigned sp - 144)) tp fc lo B.
  Proof using rc HPF L1 P_SYS P_ERRNO.
    intros D T D' T' L RNG m m1 st d LB LBL FK ra ra' sp tp fc lo B Hpre HD0 HD HLO HT HRA CHG MI1 ST1.
    exact (GzDpostSeqAU.gz_call_pre_pushA psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA sys_preA
             errno_preA sys_cellsA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS HPF L1 P_SYS P_ERRNO
             D T D' T' L RNG m m1 st d LB LBL FK ra ra' sp tp fc (bv_unsigned sp - 144) lo B Hpre HD0 ltac:(lia)
             ltac:(lia) ltac:(lia)
             ltac:(replace (bv_unsigned sp - (bv_unsigned sp - 144)) with 144 by lia; reflexivity)
             HT HRA CHG MI1 ST1).
  Qed.

  

  Hypothesis X_BELOW : forall x, GzCallAU.gz_xsysA sched_fp errno_addrA sys_fpA (Z_to_bv 64 RATPA) x -> x < ATOP.

  Lemma gzzA_frame_keep : forall Dk (sp tp : word) L RNG RNG' LB LBL LBL' FK (Xk : Z -> Prop) lo B (m1 m' : mem)
      st' d' fc' (cs : list cell),
    call_postA Dk (Z_to_bv 64 (bv_unsigned sp - 144)) tp L RNG LB LBL FK Xk lo m1 st' d' m' LBL' fc' B RNG' ->
    tp = Z_to_bv 64 RATPA -> ATOP + 144 <= bv_unsigned sp -> bv_unsigned sp <= 2 ^ 47 ->
    Z.of_nat (cells_size cs) <= 144 ->
    (forall a, bv_unsigned sp - 144 <= a < bv_unsigned sp -> ~ Xk a) ->
    rw_cells psegsAUS m1 (bv_unsigned sp - 144) cs -> rw_cells psegsAUS m' (bv_unsigned sp - 144) cs.
  Proof using rc C_APRES C_ABOVE X_BELOW.
    intros Dk sp tp L RNG RNG' LB LBL LBL' FK Xk lo B m1 m' st' d' fc' cs CP Etp HA H47 HS HX HC.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 144)) = bv_unsigned sp - 144) by (apply unsigned_lit; lia).
    assert (SAME : forall a, bv_unsigned sp - 144 <= a < bv_unsigned sp - 144 + Z.of_nat (cells_size cs) ->
              m' (wa a) = m1 (wa a) /\ (wview psegsAUS m1 (wa a) <> None -> wview psegsAUS m' (wa a) <> None)).
    { intros a Ha.
      apply (GzDpostSeqAU.gz_call_post_stk_sameA psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
               errno_addrA sys_fpA rt_cellsS glob_shzS aclientS C_APRES C_ABOVE Dk _ tp L RNG RNG' LB LBL LBL' FK
               Xk lo B m1 m' st' d' fc' a CP); [rewrite USP; lia | lia | apply HX; lia |].
      intros XS. rewrite Etp in XS. pose proof (X_BELOW a XS). lia. }
    apply (GzLeafKeepAU.rw_cells_agree_wkA m1 m' (bv_unsigned sp - 144) cs HC).
    - intros a Ha. exact (proj2 (SAME a Ha)).
    - intros a Ha. exact (proj1 (SAME a Ha)).
  Qed.

  

  Hypothesis F_AHEAP : @GzCallAU.GZA_AHEAP_FRAME rc psegsAUS AHEAPS.
  Hypothesis F_RAUXV : @GzCallAU.GZA_RAUXV_FRAME rc psegsAUS rauxv_okA.
  Hypothesis F_SCHED : @GzCallAU.GZA_SCHED_FRAME rc psegsAUS sched_rep.
  Hypothesis F_RT : @GzCallAU.GZA_RT_FRAME rc psegsAUS rt_cellsS.
  Hypothesis F_GLOB : @GzCallAU.GZA_GLOB_FRAME rc psegsAUS glob_shzS.
  Hypothesis W_SYS : @GzCallAU.GZA_SYS_WR rc psegsAUS AHEAPS sys_cellsA.
  Hypothesis W_ERRNO : @GzCallAU.GZA_ERRNO_WR rc psegsAUS AHEAPS errno_addrA RATPA.
  Hypothesis A_TRANS : GzCallAU.GZA_APRES_TRANS apresS.
  Hypothesis A_MONO : GzCallAU.GZA_APRES_MONO apresS.

  Lemma gzzA_post_back : forall D T Dk' L RNG (m m1 m2 : mem) st d LB LBL FK ra sp tp fc fc' lo B
      (Xk X : Z -> Prop) st' d' LBL' RNG',
    call_preA D T L RNG m st d LB LBL FK ra sp tp fc lo B ->
    0 < Dk' -> 144 + Dk' <= D -> Dk' mod 8 = 0 -> lo + 144 <= bv_unsigned sp ->
    chg (bv_unsigned sp - 144) (bv_unsigned sp) m m1 ->
    call_postA Dk' (Z_to_bv 64 (bv_unsigned sp - 144)) tp L RNG LB LBL FK Xk lo m1 st' d' m2 LBL' fc' B RNG' ->
    stk psegsAUS m2 (bv_unsigned sp - 144) (bv_unsigned sp) ->
    (forall a, Xk a -> X a) ->
    (forall a, bv_unsigned sp - D <= a < bv_unsigned sp -> ~ Xk (shadow_of a)) ->
    call_postA D sp tp L RNG LB LBL FK X lo m st' d' m2 LBL' fc' B RNG'.
  Proof using rc L1 L3 L5 C_APRES C_STKSH X_STKSH F_AHEAP F_RAUXV F_SCHED F_RT F_GLOB W_SYS W_ERRNO A_TRANS A_MONO.
    intros D T Dk' L RNG m m1 m2 st d LB LBL FK ra sp tp fc fc' lo B Xk X st' d' LBL' RNG'
      Hpre HD0 HD H8 HLO CHG CP STK2 XX XSH.
    pose proof Hpre as Hpre0.
    destruct Hpre0 as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                       (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)].
    destruct (L1 _ _ _ _ _ _ P6) as (_ & _ & LD).
    unfold GzCallAU.GZA_PAGE in P9.
    pose proof (@GzDpostSeqAU.atop_hmA rc) as HM.
    pose proof CP as ((_ & MI2 & _) & _).
    assert (S47 : bv_unsigned sp <= 2 ^ 47) by lia.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 144)) = bv_unsigned sp - 144) by (apply unsigned_lit; lia).
    assert (M8 : (bv_unsigned sp - 144) mod 8 = 0) by (Z.div_mod_to_equations; lia).
     
    assert (CPk : call_postA (D - 144) (Z_to_bv 64 (bv_unsigned sp - 144)) tp L RNG LB LBL FK Xk lo m1 st' d' m2 LBL'
                    fc' B RNG').
    { apply (GzDpostSeqAU.gz_call_post_depthA psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA
               sys_fpA RATPA rt_cellsS glob_shzS aclientS C_APRES C_STKSH X_STKSH (D - 144) Dk' _ tp L RNG RNG' LB LBL
               LBL' FK Xk lo B m1 m2 st' d' fc'); rewrite ?USP.
      - exact HD0.
      - lia.
      - Z.div_mod_to_equations. lia.
      - lia.
      - lia.
      - exact X1.
      - intros HLT.
        assert (SK0 : GzDpostSeqAU.shok psegsAUS m (bv_unsigned sp - D) D) by exact (conj P13 P14).
        pose proof (GzDpostSeqAU.shok_chgA psegsAUS (bv_unsigned sp - 144) (bv_unsigned sp) m m1 (bv_unsigned sp - D) D
                      CHG ltac:(unfold HIGHMEM_LO in *; lia) S47 ltac:(unfold HIGHMEM_LO in *; lia) ltac:(lia) ltac:(lia)
                      SK0) as SK1.
        replace (bv_unsigned sp - 144 - (D - 144)) with (bv_unsigned sp - D) by lia.
        exact (GzDpostSeqAU.shok_sub psegsAUS m1 (bv_unsigned sp - D) D (bv_unsigned sp - D) (D - 144 - Dk') SK1
                 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
      - exact CP.
      - intros a Ha. apply XSH. lia. }
    apply (GzDpostSeqAU.gz_call_post_seqA psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS apresS sched_rep sched_fp rauxv_okA
             sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS aclientS
             F_AHEAP L3 L5 F_RAUXV F_SCHED F_RT F_GLOB L1 W_SYS W_ERRNO A_TRANS A_MONO C_APRES C_STKSH X_STKSH
             D (D - 144) T L RNG m st d LB LBL FK ra sp (Z_to_bv 64 (bv_unsigned sp - 144)) tp fc fc' lo B m1 m2 m2
             Xk X st' d' LBL' RNG' Hpre); rewrite ?USP.
    - lia.
    - lia.
    - lia.
    - exact M8.
    - exact CHG.
    - exact CPk.
    - apply gzzA_chg_refl.
    - exact MI2.
    - exact STK2.
    - exact XX.
    - intros a Ha. apply XSH. lia.
  Qed.

   
  Hypothesis H_SYSWF : forall (m : mem) (s : SysState.sysS), sys_cellsA m s -> SysState.sys_wf s.

  Lemma gzzA_syswf : forall D T L RNG (m : mem) st d LB LBL FK ra sp tp fc lo B,
    call_preA D T L RNG m st d LB LBL FK ra sp tp fc lo B -> SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)).
  Proof using L1 H_SYSWF.
    intros D T L RNG m st d LB LBL FK ra sp tp fc lo B Hpre.
    destruct Hpre as [(P1 & P2 & P3 & P4 & P5 & P6 & _) _].
    destruct (L1 _ _ _ _ _ _ P6) as (SC & _ & _).
    exact (H_SYSWF _ _ SC).
  Qed.
End GzZeroKitSAU.
