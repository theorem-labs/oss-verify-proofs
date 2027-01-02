(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LocPin0SAU LocPin0InstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipRuntimePinAU GzipPrintShadowAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require PinnedWriteAtAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require PinnedSequenceAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require PinnedWriteAtAU.


From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From stdpp Require base.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame MState InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS LibBlkMapA GzStateBlkA ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzZeroModelL GzZeroLiftF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzErrorS StrError GzWrite_m GzWriteRun GzRunS GzRunFacts GzCompRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSKitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzLeafStateAU GzWriteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftTblF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapKeepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzWKitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzZeroPfAU GzZeroPf2AU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzZeroKitSAU PinnedZeroLoopAU PinnedZeroFirstAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzMemsetLawAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzDpostSeqAU GzFpKeepSAU GzRclientLawsAU GzPostFoldAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzWriteDSAU GzKeepTransAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation psegsAUS := DAUSImg.psegsAUS.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Notation Lof d LBL := (LibBlkMapA.bmapA (DState.d_blocks d) LBL).

 
Lemma gzpA_ra112 : 0 <= GZZ_120 < 2 ^ 64 /\ GZZ_120 mod 2 = 0.
Proof. unfold GZZ_120. vm_compute. repeat split; congruence. Qed.
Lemma gzpA_ra160 : 0 <= GZZ_168 < 2 ^ 64 /\ GZZ_168 mod 2 = 0.
Proof. unfold GZZ_168. vm_compute. repeat split; congruence. Qed.

Section PinnedZeroAU.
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
  Variable RESV : list (Z * Z).
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variables (DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A : Z).
  Variables (MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A : Z).

  #[local] Abbreviation ZDEPTH :=
    (GzWriteSAU.GZZERO_DEPTH_AU DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A
       STRERR_DEPTH_A ERRNO_DEPTH_A).
  #[local] Abbreviation call_preA :=
    (@GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA sys_preA errno_preA
       errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Abbreviation call_postA :=
    (@GzCallAU.gz_call_postA rc psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
       rt_cellsS glob_shzS).
  #[local] Abbreviation lpinA := (GzipRuntimePinAU.pin psegsAUS LOCPS).
  #[local] Abbreviation whA := (GzWriteSAU.gz_whandleAU gz_defrep gz_infrep).
  #[local] Notation liftA := (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0).

   
  Variable Tc : Z.
  Hypothesis HTc1 : 1 <= Tc.

   
  Hypothesis HPF : @GzCallAU.GZA_PRE_FRAME rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA
                     sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS.
  Hypothesis L1 : GzCallAU.GZA_SYS_PRE psegsAUS sys_preA sys_cellsA.
  Hypothesis P_SYS : GzCallAU.GZA_SYS_PUSH psegsAUS sys_preA.
  Hypothesis P_ERRNO : GzCallAU.GZA_ERRNO_PUSH errno_preA.
  Hypothesis TPOS : 0 < TMALLOC_DEPTH_A.
  Hypothesis MPOS : 0 < MEMSET_DEPTH_A.
  Hypothesis L4 : GzCallAU.GZA_AHEAP_FP AHEAPS.
  Hypothesis L_WIN : GzCallAU.GZA_AHEAP_WIN AHEAPS.
  Hypothesis L_BSH : GzCallAU.GZA_AHEAP_BLK_SH psegsAUS AHEAPS.
  Hypothesis L_BEQ : GzCallAU.GZA_AHEAP_BLK_EQ AHEAPS.
  

  Hypothesis L2 : GzCallAU.GZA_ERRNO_CELL psegsAUS errno_preA errno_addrA.
  Hypothesis L3 : @GzCallAU.GZA_AHEAP_BELOW rc AHEAPS.
  Hypothesis W_AHEAP : @GzCallAU.GZA_AHEAP_WR rc psegsAUS AHEAPS.
  Hypothesis W_RAUXV : @GzCallAU.GZA_RAUXV_WR rc psegsAUS AHEAPS rauxv_okA.
  Hypothesis W_SCHED : @GzCallAU.GZA_SCHED_WR rc psegsAUS AHEAPS sched_rep.
  Hypothesis W_SYS : @GzCallAU.GZA_SYS_WR rc psegsAUS AHEAPS sys_cellsA.
  Hypothesis W_ERRNO : @GzCallAU.GZA_ERRNO_WR rc psegsAUS AHEAPS errno_addrA RATPA.
  Hypothesis W_RT : @GzCallAU.GZA_RT_WR rc psegsAUS AHEAPS rt_cellsS.
  Hypothesis W_GLOB : @GzCallAU.GZA_GLOB_WR rc psegsAUS AHEAPS glob_shzS.
  Hypothesis W_STKSH : @GzCallAU.GZA_STKSH_WR rc psegsAUS AHEAPS.
  Hypothesis W_APRES : @GzCallAU.GZA_APRES_WR rc psegsAUS apresS.
  Hypothesis A_TRANS : GzCallAU.GZA_APRES_TRANS apresS.
  Hypothesis A_MONO : GzCallAU.GZA_APRES_MONO apresS.
  Hypothesis A_LIST : GzCallAU.GZA_APRES_LIST apresS.
  Hypothesis N_SYS : GzCallAU.GZA_SYS_NEXT psegsAUS sys_preA sys_cellsA.
  Hypothesis N_ERRNO : GzCallAU.GZA_ERRNO_NEXT psegsAUS errno_preA errno_addrA.
  Hypothesis LP_APRES : GzipRuntimePinAU.call_law psegsAUS apresS RATPA LOCPS.
  Hypothesis LP_XSYS : GzipRuntimePinAU.controls_law sched_fp errno_addrA sys_fpA RATPA LOCPS.
  Hypothesis E_ZAPART : @GzCallAU.GZA_ERRNO_ZAPART rc errno_addrA RATPA.
  Hypothesis X_OFFL : GzipRuntimePinAU.heap_law AHEAPS RATPA LOCPS.
   
  Hypothesis FPK : GzFpKeepSAU.FPK_A AHEAPS.
  Hypothesis A_FRESH : GzRclientLawsAU.GZA_ACLIENT_FRESH AHEAPS aclientS.
  Hypothesis A_FK : GzPostFoldAU.GZA_AHEAP_FK_APART AHEAPS.
  Hypothesis A_NONCL : GzRclientLawsAU.GZA_APRES_NONCLIENT apresS aclientS.
  Hypothesis C_HEAP : GzCallAU.GZA_ACLIENT_HEAP aclientS.
   
  Hypothesis C_APRES : GzCallAU.GZA_APRES_CLIENT psegsAUS apresS aclientS.
  Hypothesis C_ABOVE : GzCallAU.GZA_ACLIENT_ABOVE aclientS.
  Hypothesis C_STKSH : GzCallAU.GZA_ACLIENT_STKSH aclientS.
  Hypothesis X_STKSH : @GzCallAU.GZA_XSYS_OFF_STKSH rc sched_fp errno_addrA sys_fpA RATPA.
  Hypothesis X_BELOW : forall x, GzCallAU.gz_xsysA sched_fp errno_addrA sys_fpA (Z_to_bv 64 RATPA) x -> x < ATOP.
  Hypothesis L5 : @GzCallAU.GZA_APRES_STK rc psegsAUS apresS.
  Hypothesis L6 : GzCallAU.GZA_RT_SHBASE psegsAUS rt_cellsS.
  Hypothesis F_AHEAP : @GzCallAU.GZA_AHEAP_FRAME rc psegsAUS AHEAPS.
  Hypothesis F_RAUXV : @GzCallAU.GZA_RAUXV_FRAME rc psegsAUS rauxv_okA.
  Hypothesis F_SCHED : @GzCallAU.GZA_SCHED_FRAME rc psegsAUS sched_rep.
  Hypothesis F_RT : @GzCallAU.GZA_RT_FRAME rc psegsAUS rt_cellsS.
  Hypothesis F_GLOB : @GzCallAU.GZA_GLOB_FRAME rc psegsAUS glob_shzS.
  Hypothesis ID_EQ : GzCallAU.GZA_AHEAP_ID_EQ AHEAPS.
  Hypothesis L_OFFSH : GzCallAU.GZA_AHEAP_OFF_SHADOW AHEAPS.
   
  Hypotheses (D8_DEFL : DEFL_DEPTH_A mod 8 = 0) (D8_TMALLOC : TMALLOC_DEPTH_A mod 8 = 0) (D8_FREE : FREE_DEPTH_A mod 8 = 0)
             (D8_TSWRITE : TSWRITE_DEPTH_A mod 8 = 0) (D8_GZERROR : GZERROR_DEPTH_A mod 8 = 0)
             (D8_MEMSET : MEMSET_DEPTH_A mod 8 = 0) (D8_STRERR : STRERR_DEPTH_A mod 8 = 0)
             (D8_ERRNO : ERRNO_DEPTH_A mod 8 = 0).
  

  Hypothesis HMS2224 : 2224 <= MEMSET_DEPTH_A.
   
  Hypothesis HCOMP : PinnedWriteAtAU.zcomp_atAU AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
                       errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS LOCPS RESV gz_defrep gz_infrep
                       aclientS (GzWriteSAU.GZCOMP_DEPTH_AU DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A
                       STRERR_DEPTH_A ERRNO_DEPTH_A) Tc.
  Hypothesis HINIT : GzWriteSAU.gz_init_stmtAU AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
                       errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS LOCPS RESV gz_defrep gz_infrep
                       DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A.
  

  Hypothesis FDH : GzLeafStateAU.GZA_DEFREP_HEAP_FRAME gz_defrep.
  Hypothesis FIH : GzLeafStateAU.GZA_INFREP_HEAP_FRAME gz_infrep.
  Hypothesis HRTMS : GzMemsetLawAU.GZA_RT_MEMSET rt_cellsS.
  

  Hypothesis A_POS : GzCallAU.GZA_AHEAP_POS AHEAPS.
  Hypothesis W_SYSWF : forall (m : mem) (s : SysState.sysS), sys_cellsA m s -> SysState.sys_wf s.
  Local Lemma gzpA_m8_add : forall a b, a mod 8 = 0 -> b mod 8 = 0 -> (a + b) mod 8 = 0.
  Proof. intros a b Ha Hb. rewrite Z.add_mod by lia. rewrite Ha, Hb. reflexivity. Qed.
  Local Lemma gzpA_m8_max : forall a b, a mod 8 = 0 -> b mod 8 = 0 -> Z.max a b mod 8 = 0.
  Proof. intros a b Ha Hb. destruct (Z.max_spec a b) as [[_ ->] | [_ ->]]; assumption. Qed.
  Lemma gzpA_cdepth8 :
    GzWriteSAU.GZCOMP_DEPTH_AU DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A
      STRERR_DEPTH_A ERRNO_DEPTH_A mod 8 = 0.
  Proof.
    unfold GzWriteSAU.GZCOMP_DEPTH_AU, GzWriteSAU.GZCOMP_NOREC_DEPTH_AU, GzWriteSAU.GZCOMP_CALLEES_AU,
      GzWriteSAU.GZINIT_DEPTH_AU, GzWriteDSAU.GZCOMP_FRAME_AU, GzWriteDSAU.GZINIT_FRAME_AU.
    repeat first [ apply gzpA_m8_add | apply gzpA_m8_max | assumption | reflexivity ].
  Qed.
  Lemma gzpA_idepth8 :
    GzWriteSAU.GZINIT_DEPTH_AU DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A mod 8 = 0.
  Proof.
    unfold GzWriteSAU.GZINIT_DEPTH_AU, GzWriteDSAU.GZINIT_FRAME_AU.
    repeat first [ apply gzpA_m8_add | apply gzpA_m8_max | assumption | reflexivity ].
  Qed.

   
  Lemma gzpA_post_mono : forall D sp tp L RNG LB LBL FK (X X' : Z -> Prop) lo m st' d' m' LBL' fc' B RNG',
    call_postA D sp tp L RNG LB LBL FK X lo m st' d' m' LBL' fc' B RNG' -> (forall a, X a -> X' a) ->
    call_postA D sp tp L RNG LB LBL FK X' lo m st' d' m' LBL' fc' B RNG'.
  Proof.
    intros D sp tp L RNG LB LBL FK X X' lo m st' d' m' LBL' fc' B RNG' Hp HX.
    destruct Hp as ((FPq & MI & STK & RX & AH & LR & AP & SC & EC & SR & KP & RT & GL & SZ & SW) & XP & ND & IDS).
    split; [| exact (conj XP (conj ND IDS))].
    refine (conj FPq (conj MI (conj STK (conj RX (conj AH (conj LR (conj _ (conj SC (conj EC (conj SR
             (conj _ (conj RT (conj GL (conj SZ SW)))))))))))))).
    - eapply A_MONO; [exact AP | lia |]. intros a [Ha | Ha]; [left; exact (HX a Ha) | right; exact Ha].
    - intros k Hk. destruct (KP k Hk) as [I | W]; [left; exact I | right]. intros a Ha. exact (HX a (W a Ha)).
  Qed.

   
  Local Lemma gzpA_pre_ticks : forall D T T' L RNG m st d LB LBL FK ra sp tp fc lo B,
    call_preA D T L RNG m st d LB LBL FK ra sp tp fc lo B -> DState.d_alloc_n d + T' < 2 ^ 31 ->
    call_preA D T' L RNG m st d LB LBL FK ra sp tp fc lo B.
  Proof.
    intros D T T' L RNG m st d LB LBL FK ra sp tp fc lo B
      (DP & X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14) HT.
    split; [exact DP|].
    exact (conj X1 (conj X2 (conj X3 (conj X4 (conj X5 (conj X6 (conj X7 (conj X8 (conj HT (conj X10 (conj X11
             (conj X12 (conj X13 X14))))))))))))).
  Qed.

  

  Definition gzpA_inv (ra0 tp : word) (spe p : Z) (L : alayout) (LB : list ablk3) (FK : list ablock) (lo B : Z)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      (m0 : mem) (d0 : DSA) (LBL0 : list ablk3) (RNG0 : footprint) (g0 : gzst)
      : list cell -> mem -> PStateA -> DSA -> list ablk3 -> bv 32 -> footprint -> gzst -> Prop :=
    fun hd m st d LBL fc RNG g =>
       
      (forall T, 0 <= T -> DState.d_alloc_n d + T < 2 ^ 31 ->
         call_preA ZDEPTH T L RNG m st d LB LBL FK ra0 (wz spe) tp fc lo B)
      /\ lpinA m tp /\ tp = wz RATPA
       
      /\ rw_cells psegsAUS m (spe - 144)
           (hd ++ [C8 (wz (shadow_of (p + 40))); C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20;
                   C8 x19; C8 x18; C8 x9; C8 x8; C8 x1])
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk psegsAUS m lo (spe - 144)
       
      /\ call_postA ZDEPTH (wz spe) tp L RNG0 LB LBL0 FK (GzStateBlkA.gzfpA (Lof d0 LBL0) p g0) lo m0 st d m LBL fc
           B RNG
      /\ GzCallAU.gz_bkeepA d0 d LBL0 (GzStateBlkA.gzfpA (Lof d0 LBL0) p g0) /\ GzCallAU.gz_lkeepA d0 d LBL0 LBL
       
      /\ gz_self g = gz_self g0
      /\ (forall b, In b (gz_blks g) -> In b (gz_blks g0) \/ DState.d_alloc_n d0 <= Z.of_N b)
      /\ DState.d_sched32 d = DState.d_sched32 d0 /\ DState.d_cfg d = DState.d_cfg d0
      /\ DState.d_alloc_n d0 <= DState.d_alloc_n d
       
      /\ rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) /\ rng RNG (spe - 144) 144 /\ gz_fpA RNG p /\ gz_blkA m p
      /\ ((0 <= p /\ p + 248 <= ATOP)
          /\ (forall k, In k LBL ->
                0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k
                /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP))
       
      /\ lo <= spe - 144 - 2224 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.KHIGH <= lo /\ ATOP <= lo
      /\ rng RNG lo (spe - 144 - lo)
       
      /\ DState.d_alloc_n d < 2 ^ 31
       
      /\ cells_size hd = 32%nat
      /\ GzStateBlkA.blk_isA (Lof d LBL) (gz_self g) p 248
      /\ GzStateBlkA.gz_in_heapA (Lof d LBL) g LBL.

   
  Section Proj.
    Variables (ra0 tp : word) (spe p : Z) (L : alayout) (LB : list ablk3) (FK : list ablock) (lo B : Z).
    Variables (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word).
    Variables (m0 : mem) (d0 : DSA) (LBL0 : list ablk3) (RNG0 : footprint) (g0 : gzst).
    #[local] Abbreviation INV :=
      (gzpA_inv ra0 tp spe p L LB FK lo B x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 m0 d0 LBL0 RNG0 g0).

    Lemma gzpA_mi : forall hd m st d LBL fc RNG g, INV hd m st d LBL fc RNG g -> mem_inv psegsAUS m.
    Proof.
      intros hd m st d LBL fc RNG g I.
      destruct I as (_ & _ & _ & _ & _ & ((_ & MI & _) & _) & _). exact MI.
    Qed.

    Lemma gzpA_walk : forall hd m st d LBL fc RNG g, INV hd m st d LBL fc RNG g ->
      rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) /\ rng RNG (spe - 144) 144 /\ gz_fpA RNG p /\ gz_blkA m p.
    Proof.
      intros hd m st d LBL fc RNG g I.
      destruct I as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & R1 & R2 & R3 & R4 & _).
      exact (conj R1 (conj R2 (conj R3 R4))).
    Qed.

    Lemma gzpA_fr : forall hd m st d LBL fc RNG g, INV hd m st d LBL fc RNG g ->
      rw_cells psegsAUS m (spe - 144)
        (hd ++ [C8 (wz (shadow_of (p + 40))); C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20;
                C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]).
    Proof.
      intros hd m st d LBL fc RNG g I. destruct I as (_ & _ & _ & FR & _). exact FR.
    Qed.

    Lemma gzpA_ids : forall hd m st d LBL fc RNG g, INV hd m st d LBL fc RNG g ->
      List.NoDup (map fst (DState.d_blocks d)) /\ Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d) (DState.d_blocks d).
    Proof.
      intros hd m st d LBL fc RNG g I.
      destruct I as (_ & _ & _ & _ & _ & (_ & _ & ND & (IDS & _)) & _). exact (conj ND IDS).
    Qed.

    Lemma gzpA_bnd : forall hd m st d LBL fc RNG g, INV hd m st d LBL fc RNG g ->
      (0 <= p /\ p + 248 <= ATOP)
      /\ (forall k, In k LBL ->
            0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP).
    Proof.
      intros hd m st d LBL fc RNG g I.
      destruct I as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BND & _). exact BND.
    Qed.

     
    Lemma gzpA_ms : forall hd m st d LBL fc RNG g, INV hd m st d LBL fc RNG g ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk psegsAUS m lo (spe - 144)
      /\ lo <= spe - 144 - 2224 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.KHIGH <= lo /\ ATOP <= lo
      /\ rt_cellsS m /\ rng RNG lo (spe - 144 - lo).
    Proof.
      intros hd m st d LBL fc RNG g I.
      destruct I as (_ & _ & _ & _ & STK & ((_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RT & _) & _)
                     & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & M1 & M2 & M3 & M4 & _).
      exact (conj STK (conj M1 (conj M2 (conj M3 (conj RT M4))))).
    Qed.

     
    Lemma gzpA_blks : forall hd m st d LBL fc RNG g, INV hd m st d LBL fc RNG g -> whA m d LBL p g ->
      List.NoDup (gz_blks g) /\ incl (gz_blks g) (map fst (DState.d_blocks d)).
    Proof.
      intros hd m st d LBL fc RNG g I (_ & _ & _ & _ & (ND & HIN & _)).
      destruct I as (_ & _ & _ & _ & _ & ((_ & _ & _ & _ & _ & LR & _) & _) & _).
      split; [exact (proj1 (stdpp.base.NoDup_ListNoDup _) ND)|].
      intros b Hb. destruct (HIN b Hb) as (k & Hk & _).
      pose proof (LibBlkMapKeepA.bmapA_lookup (DState.d_blocks d) LBL b k LR Hk) as Hl.
      destruct (ZHooksD.blk_lookup b (DState.d_blocks d)) as [e|] eqn:Ee; [| discriminate Hl].
      apply (in_map fst (DState.d_blocks d) (b, e)).
      exact (ZliftTblF.blk_lookup_In b (DState.d_blocks d) e Ee).
    Qed.

     
    Lemma gzpA_listed : forall hd m st d LBL fc RNG g b k, INV hd m st d LBL fc RNG g -> whA m d LBL p g ->
      In b (gz_blks g) -> Lof d LBL b = Some k ->
      (exists s, AHEAPS L RNG s (GzCallAU.gz_blocksA LB LBL FK) m)
      /\ In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB LBL FK).
    Proof.
      intros hd m st d LBL fc RNG g b k I (_ & _ & _ & _ & (_ & HIN & _)) Hb Hk.
      destruct I as (_ & _ & _ & _ & _ & ((_ & _ & _ & _ & AH & _) & _) & _).
      split; [eexists; exact AH|].
      destruct (HIN b Hb) as (k' & Hk' & Ik'). rewrite Hk in Hk'. injection Hk' as <-.
      unfold GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map. apply in_or_app. right. exact Ik'.
    Qed.

     
    Lemma gzpA_win : forall hd m st d LBL fc RNG g b s k n, INV hd m st d LBL fc RNG g -> whA m d LBL p g ->
      gz_in g = Some (b, s) -> Lof d LBL b = Some k -> 0 < n <= LibBlkMapA.ab3_size k ->
      shz psegsAUS m (LibBlkMapA.ab3_addr k) n
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m (LibBlkMapA.ab3_addr k) n
      /\ rng RNG (LibBlkMapA.ab3_addr k) n
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG (LibBlkMapA.ab3_addr k) n.
    Proof.
      intros hd m st d LBL fc RNG g b s k n I HW Ein Ek Hn.
      assert (Hb : In b (gz_blks g))
        by (change (gz_blks g) with (gz_self g :: GzStateBlkA.gz_ownedA g); right; exact (GzStateP.in_owned_in g b s Ein)).
      destruct (gzpA_listed hd m st d LBL fc RNG g b k I HW Hb Ek) as ((s0 & AH) & IN).
      destruct (L_WIN L RNG s0 _ m k (LibBlkMapA.ab3_addr k) n AH IN ltac:(lia) ltac:(lia) ltac:(lia)) as (AW & WS).
      destruct (L4 L RNG s0 _ m k AH IN) as (FP & _).
      split; [exact (L_BSH L RNG s0 _ m k (LibBlkMapA.ab3_addr k) n AH IN ltac:(lia) ltac:(lia) ltac:(lia))|].
      split; [exact AW|]. split; [| exact WS].
      apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub RNG (LibBlkMapA.ab3_addr k) (LibBlkMapA.ab3_size k));
        [exact FP | lia | lia].
    Qed.

     
    Lemma gzpA_disj : forall hd m st d LBL fc RNG g b1 b2 k1 k2, INV hd m st d LBL fc RNG g -> whA m d LBL p g ->
      In b1 (gz_blks g) -> In b2 (gz_blks g) -> Lof d LBL b1 = Some k1 -> Lof d LBL b2 = Some k2 -> b1 <> b2 ->
      forall a, LibBlkMapA.ab3_addr k1 <= a < LibBlkMapA.ab3_addr k1 + LibBlkMapA.ab3_size k1 ->
        ~ (LibBlkMapA.ab3_addr k2 <= a < LibBlkMapA.ab3_addr k2 + LibBlkMapA.ab3_size k2).
    Proof.
      intros hd m st d LBL fc RNG g b1 b2 k1 k2 I HW Hb1 Hb2 Hk1 Hk2 Hne a Ha1 Ha2.
      destruct (gzpA_listed hd m st d LBL fc RNG g b1 k1 I HW Hb1 Hk1) as ((s0 & AH) & IN1).
      destruct (gzpA_listed hd m st d LBL fc RNG g b2 k2 I HW Hb2 Hk2) as (_ & IN2).
      pose proof (L_BEQ L RNG s0 _ m k1 k2 a AH IN1 IN2 Ha1 Ha2) as E. subst k2.
      destruct HW as (_ & _ & _ & _ & (_ & _ & HPT)).
      exact (Hne (HPT b1 b2 k1 k1 Hb1 Hb2 Hk1 Hk2 eq_refl)).
    Qed.

     
    Hypothesis HSPH : spe <= 2 ^ 47.
    Hypothesis HSPL : HIGHMEM_LO <= spe - 144.

     
    Local Lemma gzpA_shadow_off : forall a n x, amem_rng a n -> 0 <= x < 2 ^ 47 -> ~ (a <= shadow_of x < a + n).
    Proof.
      intros a n x Ha Hx Hs. unfold amem_rng, shadow_of, SHB, HIGHMEM_LO in *.
      rewrite Z.shiftr_div_pow2 in Hs by lia. change (2 ^ 3) with 8 in Hs. change (2 ^ 47) with 140737488355328 in *.
      destruct Ha as [Ha|Ha]; Z.div_mod_to_equations; lia.
    Qed.
    Local Lemma gzpA_shadow_word : forall x, 0 <= x < 2 ^ 47 -> 0 <= shadow_of x < 2 ^ 64.
    Proof.
      intros x Hx. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      change (2 ^ 47) with 140737488355328 in *. change (2 ^ 64) with 18446744073709551616. Z.div_mod_to_equations. lia.
    Qed.

     
    Lemma gzpA_store : forall hd hd' m m' st d LBL fc RNG g g', INV hd m st d LBL fc RNG g ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
      (forall x : word, ~ (p <= bv_unsigned x < p + 248) -> ~ (spe - 144 <= bv_unsigned x < spe) -> m' x = m x) ->
      rw_cells psegsAUS m' (spe - 144)
        (hd' ++ [C8 (wz (shadow_of (p + 40))); C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20;
                 C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]) ->
      gz_self g' = gz_self g -> gz_blks g' = gz_blks g -> cells_size hd' = 32%nat -> INV hd' m' st d LBL fc RNG g'.
    Proof.
      intros hd hd' m m' st d LBL fc RNG g g' I WM MI' AG FR' ES EB SZ'.
      destruct I as (PRE & PIN & TP & FR & STK & POST & BK & LK & SELF & NEW & S32 & CFG & AN & R1 & R2 & R3 & BLK & BND
                     & M1 & M2 & M3 & M4 & TB1 & SZ & SB & HIH).
      pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
      destruct BND as ((P0 & PB) & BL).
      assert (USP : bv_unsigned (wz spe) = spe) by (apply unsigned_lit; unfold HIGHMEM_LO in *; lia).
       
      assert (MU : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(p, p + 248); (spe - 144, spe)] m m').
      { intros x Hx. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside] in Hx. apply AG; lia. }
       
      assert (STK' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk psegsAUS m' lo (spe - 144)).
      { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk_transport_disjoint psegsAUS
                 [(p, p + 248); (spe - 144, spe)] m m' lo (spe - 144) STK MU WM).
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. repeat split; lia. }
      assert (STKF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk psegsAUS m' lo (bv_unsigned (wz spe))).
      { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk_release psegsAUS m' lo (spe - 144) _ STK' FR' ltac:(lia))
          as K.
        rewrite cells_size_app, SZ' in K. cbn [cells_size csize] in K. rewrite USP.
        replace spe with (spe - 144 + Z.of_nat (32 + 112)) at 1 by lia. exact K. }
       
      destruct SB as (k & Hk & Ek & Sk).
      assert (Hself : In (gz_self g) (gz_blks g)) by (change (gz_blks g) with (gz_self g :: GzStateBlkA.gz_ownedA g); left; reflexivity).
      destruct HIH as (HND & HIN & HPT).
      destruct (HIN (gz_self g) Hself) as (k' & Hk' & Ik). rewrite Hk in Hk'. injection Hk' as <-.
      assert (INk : In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB LBL FK)).
      { unfold GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map. apply in_or_app. right. exact Ik. }
      pose proof POST as ((_ & _ & _ & _ & AH & _) & _).
       
      pose proof (PRE 0 ltac:(lia) ltac:(lia)) as PRE0.
      pose proof (GzZeroKitSAU.gzzA_depths DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A
                    MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A TPOS MPOS) as (_ & DC & _ & _ & C0).
      pose proof PRE0 as (_ & (_ & _ & RA & _)).
       
      assert (WFX : GzDpostSeqAU.gz_wfx_okA (GzCallAU.gz_blocksA LB LBL FK) lo (bv_unsigned (wz spe))
                      (fun a => p <= a < p + 248) [(p, p + 248); (spe - 144, spe)]).
      { constructor.
        - right. split; [| intros a Ha; exact Ha]. exists k. split; [exact INk|]. cbn [fst snd]. lia.
        - constructor; [left; cbn [fst snd]; lia | constructor]. }
      assert (WP : call_postA ZDEPTH (wz spe) tp L RNG LB LBL FK (fun a => p <= a < p + 248) lo m st d m' LBL fc B RNG).
      { eapply GzDpostSeqAU.gz_call_post_wrA with (spk := lo) (W := [(p, p + 248); (spe - 144, spe)]) (TICKS := 0)
          (ra := ra0).
        all: first [ exact PRE0 | exact MU | exact WM | exact WFX | exact MI' | exact STKF | eassumption | lia ]. }
       
      assert (NX : forall T, 0 <= T -> DState.d_alloc_n d + T < 2 ^ 31 ->
                 call_preA ZDEPTH T L RNG m' st d LB LBL FK ra0 (wz spe) tp fc lo B /\ lpinA m' tp).
      { intros T HT0 HTB.
        eapply PinnedSequenceAU.gz_call_pre_nextA with (TICKS := T) (m := m) (X := fun a => p <= a < p + 248).
        all: first [ exact (PRE T HT0 HTB) | exact WP | exact PIN | exact RA | reflexivity | exact HTB
                   | (intros a HL Ha; rewrite TP in HL;
                      eapply X_OFFL; [exact AH | exact INk | | exact HL];
                      unfold GzCallAU.to_ablockS; cbn; unfold LibBlkMapA.ab3_addr, LibBlkMapA.ab3_size in *; lia)
                   | eassumption | lia | (apply Z.leb_le; vm_compute; reflexivity) ]. }
       
      assert (PT : call_postA ZDEPTH (wz spe) tp L RNG0 LB LBL0 FK
                     (fun a => GzStateBlkA.gzfpA (Lof d0 LBL0) p g0 a \/ (p <= a < p + 248)) lo m0 st d m' LBL fc B RNG).
      { eapply GzDpostSeqAU.gz_call_post_transA; [eassumption | eassumption | eassumption | exact POST | exact WP]. }
      pose proof (gzpA_post_mono _ _ _ _ _ _ _ _ _ (GzStateBlkA.gzfpA (Lof d0 LBL0) p g0) _ _ _ _ _ _ _ _ _ PT
                    ltac:(intros a [Ha | Ha]; [exact Ha | left; exact Ha])) as POST'.
       
      assert (BLK' : gz_blkA m' p).
      { destruct BLK as (P8 & SZ0 & AM). split; [exact P8|]. split; [| exact AM].
        apply (GzLeafStateAU.shz0_agreeA psegsAUS m m' p 248 P0 ltac:(lia) SZ0). intros x Hx.
        assert (X47 : 0 <= x < 2 ^ 47) by (change (2 ^ 47) with 140737488355328; lia).
        pose proof (gzpA_shadow_word x X47) as SW.
        assert (AMS : amem_rng (spe - 144) 144) by (unfold amem_rng, HIGHMEM_LO in *; first [right; lia | left; lia]).
        apply AG; rewrite wa_unsigned by lia.
        - exact (gzpA_shadow_off p 248 x AM X47).
        - intros Hs. exact (gzpA_shadow_off (spe - 144) 144 x AMS X47 ltac:(lia)). }
      unfold gzpA_inv.
      split; [intros T HT0 HTB; exact (proj1 (NX T HT0 HTB))|].
      split; [exact (proj2 (NX 0 ltac:(lia) ltac:(lia)))|].
      split; [exact TP|]. split; [exact FR'|]. split; [exact STK'|]. split; [exact POST'|].
      split; [exact BK|]. split; [exact LK|].
      split; [rewrite ES; exact SELF|].
      split; [intros b Hb; rewrite EB in Hb; exact (NEW b Hb)|].
      split; [exact S32|]. split; [exact CFG|]. split; [exact AN|].
      split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact BLK'|].
      split; [exact (conj (conj P0 PB) BL)|].
      split; [exact M1|]. split; [exact M2|]. split; [exact M3|]. split; [exact M4|]. split; [exact TB1|].
      split; [exact SZ'|].
      split; [rewrite ES; unfold GzStateBlkA.blk_isA; exists k; exact (conj Hk (conj Ek Sk))|].
      unfold GzStateBlkA.gz_in_heapA. rewrite EB. exact (conj HND (conj HIN HPT)).
    Qed.

     
    Variables (T0 : Z) (st0 : PStateA) (fc0 : bv 32).
    Hypothesis HPRE0 : call_preA ZDEPTH T0 L RNG0 m0 st0 d0 LB LBL0 FK ra0 (wz spe) tp fc0 lo B.

     
    Lemma gzpA_winfold : forall hd m st d LBL fc RNG g, INV hd m st d LBL fc RNG g ->
      forall a, GzStateBlkA.gzfpA (Lof d LBL) p g a ->
        GzStateBlkA.gzfpA (Lof d0 LBL0) p g0 a \/ ~ aclientS (GzCallAU.gz_blocksA LB LBL0 FK) spe a.
    Proof.
      intros hd m st d LBL fc RNG g I a Ha.
      destruct I as (_ & _ & _ & _ & _ & POST & BK & _ & SELF & NEW & _ & _ & _ & _ & _ & _ & _ & _ & M1 & M2 & M3 & _).
      destruct POST as ((_ & _ & _ & _ & AH & LR & _ & _ & _ & _ & KP & _) & _ & ND & _).
      pose proof HPRE0 as [(P1 & P2 & P3 & _) (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & X11 & _)].
      exact (GzPostFoldAU.gz_win_premiseA AHEAPS aclientS FPK A_FRESH A_FK L3 L L RNG0 RNG _ _ d0 d LB LBL0 LBL FK m0 m p g0 g
               (GzStateBlkA.gzfpA (Lof d0 LBL0) p g0) (GzStateBlkA.gzfpA (Lof d0 LBL0) p g0) spe P1 AH P2 P3 LR ND KP BK X11
               SELF NEW (fun a H => H) (fun a H => H) ltac:(lia) a Ha).
    Qed.

     
    Lemma gzpA_fill : forall hd m m' st d LBL fc RNG g b s s' k n, INV hd m st d LBL fc RNG g -> whA m d LBL p g ->
      gz_in g = Some (b, s) -> Lof d LBL b = Some k -> length s' = length s ->
      0 < n <= LibBlkMapA.ab3_size k ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch
        [(spe - 144 - 2224, spe - 144); (LibBlkMapA.ab3_addr k, LibBlkMapA.ab3_addr k + n)] m m' ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk psegsAUS m' lo (spe - 144) ->
      INV hd m' st d LBL fc RNG (gz_set_in (Some (b, s')) g).
    Proof.
      intros hd m m' st d LBL fc RNG g b s s' k n I HW Ein Ek Hl Hn MU WM MI' STK'.
      pose proof I as I0.
      destruct I as (PRE & PIN & TP & FR & STK & POST & BK & LK & SELF & NEW & S32 & CFG & AN & R1 & R2 & R3 & BLK & BND
                     & M1 & M2 & M3 & M4 & TB1 & SZ & SB & HIH).
      pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
      destruct BND as ((P0 & PB) & BL).
      assert (USP : bv_unsigned (wz spe) = spe) by (apply unsigned_lit; unfold HIGHMEM_LO in *; lia).
      pose proof (GzZeroKitSAU.gzzA_depths DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A
                    MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A TPOS MPOS) as (_ & DC & _ & _ & C0).
       
      assert (Hbo : In b (GzStateBlkA.gz_ownedA g)) by exact (GzStateP.in_owned_in g b s Ein).
      assert (Hb : In b (gz_blks g)) by (change (gz_blks g) with (gz_self g :: GzStateBlkA.gz_ownedA g); right; exact Hbo).
      destruct (gzpA_listed hd m st d LBL fc RNG g b k I0 HW Hb Ek) as ((s0 & AH) & INk).
      pose proof HW as (_ & _ & _ & _ & (HND & HIN & _)).
      destruct (HIN b Hb) as (k' & Hk' & Ik). rewrite Ek in Hk'. injection Hk' as <-.
      destruct (BL k Ik) as (K0 & K1 & K2).
      assert (Hns : b <> gz_self g).
      { intros E. pose proof (proj1 (stdpp.base.NoDup_ListNoDup _) HND) as HND'.
        change (gz_blks g) with (gz_self g :: GzStateBlkA.gz_ownedA g) in HND'.
        apply NoDup_cons_iff in HND'. destruct HND' as [Hn0 _]. apply Hn0. rewrite <- E. exact Hbo. }
       
      destruct (L_WIN L RNG s0 _ m k (LibBlkMapA.ab3_addr k) n AH INk ltac:(lia) ltac:(lia) ltac:(lia)) as ((AMk & _) & _).
      assert (AMn : amem_rng (LibBlkMapA.ab3_addr k) n) by (unfold amem_rng in *; destruct AMk as [?|?]; [left | right]; lia).
       
      assert (FR' : rw_cells psegsAUS m' (spe - 144)
                      (hd ++ [C8 (wz (shadow_of (p + 40))); C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20;
                              C8 x19; C8 x18; C8 x9; C8 x8; C8 x1])).
      { apply (GzStateP.rw_cells_agree psegsAUS m m' (spe - 144) _ FR WM). intros a Ha.
        rewrite cells_size_app, SZ in Ha. cbn [cells_size csize] in Ha.
        apply MU. rewrite wa_unsigned by (unfold HIGHMEM_LO in *; lia).
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. repeat split; first [exact I | lia]. }
      assert (STKF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk psegsAUS m' lo (bv_unsigned (wz spe))).
      { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk_release psegsAUS m' lo (spe - 144) _ STK' FR' ltac:(lia))
          as K.
        rewrite cells_size_app, SZ in K. cbn [cells_size csize] in K. rewrite USP.
        replace spe with (spe - 144 + Z.of_nat (32 + 112)) at 1 by lia. exact K. }
      pose proof POST as ((_ & _ & _ & _ & AH0 & _) & _).
      pose proof (PRE 0 ltac:(lia) ltac:(lia)) as PRE0.
      pose proof PRE0 as (_ & (_ & _ & RA & _)).
       
      assert (WFX : GzDpostSeqAU.gz_wfx_okA (GzCallAU.gz_blocksA LB LBL FK) lo (bv_unsigned (wz spe))
                      (fun a => LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + n)
                      [(spe - 144 - 2224, spe - 144); (LibBlkMapA.ab3_addr k, LibBlkMapA.ab3_addr k + n)]).
      { constructor; [left; cbn [fst snd]; lia|].
        constructor; [| constructor].
        right. split; [| intros a Ha; exact Ha]. exists k. split; [exact INk|]. cbn [fst snd]. lia. }
      assert (WP : call_postA ZDEPTH (wz spe) tp L RNG LB LBL FK
                     (fun a => LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + n) lo m st d m' LBL fc B RNG).
      { eapply GzDpostSeqAU.gz_call_post_wrA with (spk := lo)
          (W := [(spe - 144 - 2224, spe - 144); (LibBlkMapA.ab3_addr k, LibBlkMapA.ab3_addr k + n)]) (TICKS := 0) (ra := ra0).
        all: first [ exact PRE0 | exact MU | exact WM | exact WFX | exact MI' | exact STKF | eassumption | lia ]. }
      assert (NX : forall T, 0 <= T -> DState.d_alloc_n d + T < 2 ^ 31 ->
                 call_preA ZDEPTH T L RNG m' st d LB LBL FK ra0 (wz spe) tp fc lo B /\ lpinA m' tp).
      { intros T HT0 HTB.
        eapply PinnedSequenceAU.gz_call_pre_nextA with (TICKS := T) (m := m)
          (X := fun a => LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + n).
        all: first [ exact (PRE T HT0 HTB) | exact WP | exact PIN | exact RA | reflexivity | exact HTB
                   | (intros a HL Ha; rewrite TP in HL;
                      eapply X_OFFL; [exact AH | exact INk | | exact HL];
                      unfold GzCallAU.to_ablockS; cbn; unfold LibBlkMapA.ab3_addr, LibBlkMapA.ab3_size in *; lia)
                   | eassumption | lia | (apply Z.leb_le; vm_compute; reflexivity) ]. }
       
      assert (PT : call_postA ZDEPTH (wz spe) tp L RNG0 LB LBL0 FK
                     (fun a => GzStateBlkA.gzfpA (Lof d0 LBL0) p g0 a
                               \/ (LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + n)) lo m0 st d m' LBL fc B RNG).
      { eapply GzDpostSeqAU.gz_call_post_transA; [eassumption | eassumption | eassumption | exact POST | exact WP]. }
      assert (POST' : call_postA ZDEPTH (wz spe) tp L RNG0 LB LBL0 FK (GzStateBlkA.gzfpA (Lof d0 LBL0) p g0) lo m0 st d m'
                        LBL fc B RNG).
      { eapply GzPostFoldAU.gz_call_post_foldA; [exact A_NONCL | exact C_HEAP | exact PT |].
        intros a Ha. cbv beta in Ha. rewrite USP.
        apply (gzpA_winfold hd m st d LBL fc RNG g I0 a). right. exists b, k.
        split; [exact Hb|]. split; [exact Hns|]. split; [exact Ek | lia]. }
       
      assert (BLK' : gz_blkA m' p).
      { destruct BLK as (P8 & SZ0 & AM). split; [exact P8|]. split; [| exact AM].
        apply (GzLeafStateAU.shz0_agreeA psegsAUS m m' p 248 P0 ltac:(lia) SZ0). intros x Hx.
        assert (X47 : 0 <= x < 2 ^ 47) by (change (2 ^ 47) with 140737488355328; lia).
        pose proof (gzpA_shadow_word x X47) as SW.
        assert (AMS : amem_rng (spe - 144 - 2224) 2224)
          by (unfold amem_rng, HIGHMEM_LO, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.KHIGH in *;
              first [right; lia | left; lia]).
        pose proof (gzpA_shadow_off (spe - 144 - 2224) 2224 x AMS X47) as N1.
        pose proof (gzpA_shadow_off (LibBlkMapA.ab3_addr k) n x AMn X47) as N2.
        apply MU. rewrite wa_unsigned by lia.
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. repeat split; first [exact I | lia]. }
      assert (Eblk : gz_blks (gz_set_in (Some (b, s')) g) = gz_blks g).
      { unfold gz_blks. cbn [gz_set_in gz_self gz_path_blk gz_in gz_out gz_msg gz_strm]. rewrite Ein. reflexivity. }
      assert (Eself : gz_self (gz_set_in (Some (b, s')) g) = gz_self g) by reflexivity.
      unfold gzpA_inv.
      split; [intros T HT0 HTB; exact (proj1 (NX T HT0 HTB))|].
      split; [exact (proj2 (NX 0 ltac:(lia) ltac:(lia)))|].
      split; [exact TP|]. split; [exact FR'|]. split; [exact STK'|]. split; [exact POST'|].
      split; [exact BK|]. split; [exact LK|].
      split; [rewrite Eself; exact SELF|].
      split; [intros b0 Hb0; rewrite Eblk in Hb0; exact (NEW b0 Hb0)|].
      split; [exact S32|]. split; [exact CFG|]. split; [exact AN|].
      split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact BLK'|].
      split; [exact (conj (conj P0 PB) BL)|].
      split; [exact M1|]. split; [exact M2|]. split; [exact M3|]. split; [exact M4|]. split; [exact TB1|].
      split; [exact SZ|].
      split; [rewrite Eself; exact SB|].
      unfold GzStateBlkA.gz_in_heapA in *. rewrite Eblk. exact HIH.
    Qed.

     
    Lemma gzpA_fp_blocks : forall hd m st d LBL fc RNG g, INV hd m st d LBL fc RNG g ->
      forall a, GzStateBlkA.gzfpA (Lof d LBL) p g a ->
        exists k, In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB LBL FK)
                  /\ LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k
                  /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP.
    Proof.
      intros hd m st d LBL fc RNG g I a Ha.
      destruct I as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & BL) & _ & _ & _ & _ & _ & _
                     & SB & (_ & HIN & _)).
      assert (LB_in : forall b k, In b (gz_blks g) -> Lof d LBL b = Some k ->
                        In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB LBL FK) /\ In k LBL).
      { intros b k Hb Hk. destruct (HIN b Hb) as (k' & Hk' & Ik). rewrite Hk in Hk'. injection Hk' as <-.
        split; [| exact Ik].
        unfold GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map. apply in_or_app. right. exact Ik. }
      destruct Ha as [Ha | (b & k & Hb & _ & Hk & Hr)].
      - destruct SB as (k & Hk & Ek & Sk).
        assert (Hself : In (gz_self g) (gz_blks g))
          by (change (gz_blks g) with (gz_self g :: GzStateBlkA.gz_ownedA g); left; reflexivity).
        destruct (LB_in _ _ Hself Hk) as (INk & Ik). destruct (BL k Ik) as (_ & _ & K2).
        exists k. split; [exact INk|]. split; [lia | exact K2].
      - destruct (LB_in _ _ Hb Hk) as (INk & Ik). destruct (BL k Ik) as (_ & _ & K2).
        exists k. split; [exact INk|]. split; [exact Hr | exact K2].
    Qed.

    

    Lemma gzpA_post_gen : forall Dk, 0 < Dk -> 144 + Dk <= ZDEPTH -> Dk mod 8 = 0 ->
      forall hd m st d LBL fc RNG m' st' d' LBL' fc' RNG' gc g2,
      INV hd m st d LBL fc RNG gc -> whA m d LBL p gc ->
      call_postA Dk (wz (spe - 144)) tp L RNG LB LBL FK (GzStateBlkA.gzfpA (Lof d LBL) p gc) lo m st' d' m' LBL' fc' B RNG' ->
      GzCallAU.gz_bkeepA d d' LBL (GzStateBlkA.gzfpA (Lof d LBL) p gc) -> GzCallAU.gz_lkeepA d d' LBL LBL' ->
      GzZeroLiftF.gz_oldkeepF d d' ->
      whA m' d' LBL' p g2 -> gz_self g2 = gz_self gc ->
      (forall b, In b (gz_blks g2) -> In b (gz_blks gc) \/ DState.d_alloc_n d <= Z.of_N b) ->
      DState.d_sched32 d' = DState.d_sched32 d -> DState.d_cfg d' = DState.d_cfg d ->
      DState.d_alloc_n d <= DState.d_alloc_n d' -> DState.d_alloc_n d' < 2 ^ 31 ->
      INV hd m' st' d' LBL' fc' RNG' g2.
    Proof.
      intros Dk HD0 HD HD8 hd m st d LBL fc RNG m' st' d' LBL' fc' RNG' gc g2 I HW CP BKc LKc OK HW2 ES NB S32' CFG' AN' TB'.
      pose proof I as I0.
      pose proof (gzpA_fp_blocks hd m st d LBL fc RNG gc I0) as XcB.
      destruct I as (PRE & PIN & TP & FR & STK & POST & BK & LK & SELF & NEW & S32 & CFG & AN & R1 & R2 & R3 & BLK & BND
                     & M1 & M2 & M3 & M4 & TB1 & SZ & SB & HIH).
      pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
      destruct BND as ((P0 & PB) & BL).
      assert (USP : bv_unsigned (wz spe) = spe) by (apply unsigned_lit; unfold HIGHMEM_LO in *; lia).
      pose proof (GzZeroKitSAU.gzzA_depths DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A
                    MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A TPOS MPOS) as (_ & DC & _ & _ & C0).
      pose proof POST as ((_ & _ & _ & _ & AH & LR & _ & _ & _ & _ & KP & _) & _).
      pose proof (PRE 0 ltac:(lia) ltac:(lia)) as PRE0.
      pose proof PRE0 as ((_ & _ & _ & _ & _ & P6 & _) & (_ & _ & RA & _)).
      destruct (L1 _ _ _ _ _ _ P6) as (_ & _ & LD).
      assert (CP' : call_postA Dk (Z_to_bv 64 (bv_unsigned (wz spe) - 144)) tp L RNG LB LBL FK
                      (GzStateBlkA.gzfpA (Lof d LBL) p gc) lo m st' d' m' LBL' fc' B RNG') by (rewrite USP; exact CP).
       
      assert (FR' : rw_cells psegsAUS m' (bv_unsigned (wz spe) - 144)
                      (hd ++ [C8 (wz (shadow_of (p + 40))); C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20;
                              C8 x19; C8 x18; C8 x9; C8 x8; C8 x1])).
      { eapply GzZeroKitSAU.gzzA_frame_keep.
        all: first [ exact CP' | exact TP | (rewrite USP; exact FR)
                   | (rewrite cells_size_app, SZ; cbn [cells_size csize]; lia)
                   | (intros a Ha HX; destruct (XcB a HX) as (k & _ & Hr & K2); rewrite USP in Ha; lia)
                   | eassumption | lia ]. }
      rewrite USP in FR'.
      assert (STKFR : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk psegsAUS m' (bv_unsigned (wz spe) - 144)
                        (bv_unsigned (wz spe))).
      { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk_of_rw_cells psegsAUS m' (spe - 144) _ FR') as K.
        rewrite cells_size_app, SZ in K. cbn [cells_size csize] in K. rewrite USP.
        replace spe with (spe - 144 + Z.of_nat (32 + 112)) at 2 by lia. exact K. }
       
      assert (PBK : call_postA ZDEPTH (wz spe) tp L RNG LB LBL FK (GzStateBlkA.gzfpA (Lof d LBL) p gc) lo m st' d' m'
                      LBL' fc' B RNG').
      { eapply GzZeroKitSAU.gzzA_post_back with (m1 := m) (T := 0) (ra := ra0) (fc := fc) (Dk' := Dk).
        all: first [ exact PRE0 | exact CP' | exact HD0 | exact HD | exact HD8 | exact STKFR
                   | (rewrite USP; apply GzZeroKitSAU.gzzA_chg_refl)
                   | (intros a Ha; exact Ha)
                   | (intros a Ha HX; destruct (XcB _ HX) as (k & INk & Hr & _);
                      exact (L_OFFSH L RNG _ _ m k a AH INk ltac:(rewrite USP in Ha; change (2 ^ 47) with 140737488355328 in *;
                                                                  lia) Hr))
                   | eassumption | lia ]. }
       
      assert (NX : forall T, 0 <= T -> DState.d_alloc_n d' + T < 2 ^ 31 ->
                 call_preA ZDEPTH T L RNG' m' st' d' LB LBL' FK ra0 (wz spe) tp fc' lo B /\ lpinA m' tp).
      { intros T HT0 HTB.
        eapply PinnedSequenceAU.gz_call_pre_nextA with (TICKS := T) (m := m) (st := st) (d := d) (LBL := LBL) (RNG := RNG)
          (fc := fc) (X := GzStateBlkA.gzfpA (Lof d LBL) p gc).
        all: first [ (lazymatch goal with |- context [GzCallAU.gz_call_preA] => exact (PRE T HT0 ltac:(lia)) end) | exact PBK | exact PIN | exact RA | exact S32' | exact CFG' | exact AN'
                   | exact HTB
                   | (intros a HL HX; rewrite TP in HL; destruct (XcB a HX) as (k & INk & Hr & _);
                      eapply X_OFFL; [exact AH | exact INk | | exact HL];
                      unfold GzCallAU.to_ablockS; cbn; unfold LibBlkMapA.ab3_addr, LibBlkMapA.ab3_size in *; lia)
                   | eassumption | (apply Z.leb_le; vm_compute; reflexivity) | lia ]. }
      pose proof (NX 0 ltac:(lia) ltac:(lia)) as (PRE2 & PIN2).
       
      assert (HY : forall a, GzStateBlkA.gzfpA (Lof d LBL) p gc a ->
                     GzStateBlkA.gzfpA (Lof d0 LBL0) p g0 a \/ ~ aclientS (GzCallAU.gz_blocksA LB LBL0 FK) spe a)
        by exact (gzpA_winfold hd m st d LBL fc RNG gc I0).
      assert (PT : call_postA ZDEPTH (wz spe) tp L RNG0 LB LBL0 FK
                     (fun a => GzStateBlkA.gzfpA (Lof d0 LBL0) p g0 a \/ GzStateBlkA.gzfpA (Lof d LBL) p gc a) lo m0 st' d'
                     m' LBL' fc' B RNG').
      { eapply GzDpostSeqAU.gz_call_post_transA; [eassumption | eassumption | eassumption | exact POST | exact PBK]. }
      assert (POST' : call_postA ZDEPTH (wz spe) tp L RNG0 LB LBL0 FK (GzStateBlkA.gzfpA (Lof d0 LBL0) p g0) lo m0 st' d'
                        m' LBL' fc' B RNG').
      { eapply GzPostFoldAU.gz_call_post_foldA; [exact A_NONCL | exact C_HEAP | exact PT |].
        intros a Ha. rewrite USP. exact (HY a Ha). }
       
      assert (BK' : GzCallAU.gz_bkeepA d0 d' LBL0 (GzStateBlkA.gzfpA (Lof d0 LBL0) p g0)).
      { assert (BK2 : GzCallAU.gz_bkeepA d0 d' LBL0
                        (fun a => GzStateBlkA.gzfpA (Lof d0 LBL0) p g0 a \/ GzStateBlkA.gzfpA (Lof d LBL) p gc a)).
        { apply (GzKeepTransAU.gz_bkeep_transA d0 d d' LBL0 LBL _ _ _ BK BKc KP).
          - intros a Ha. left. exact Ha.
          - intros a Ha. right. exact Ha. }
        eapply GzPostFoldAU.gz_bkeep_foldA; [exact C_HEAP | exact BK2 |]. exact HY. }
       
      assert (LK' : GzCallAU.gz_lkeepA d0 d' LBL0 LBL').
      { pose proof HPRE0 as ((_ & R0 & _) & (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (IDS0 & _) & _)).
        apply (GzKeepTransAU.gz_lkeep_transA AHEAPS ID_EQ d0 d d' LBL0 LBL LBL' LB FK L RNG _ m LK LKc R0 LR AH).
        intros x e Hd0 Hd'. apply (OK x e); [| exact Hd'].
        pose proof (ZliftTblF.blk_lookup_In x (DState.d_blocks d0) e Hd0) as Hin.
        rewrite Forall_forall in IDS0. pose proof (IDS0 (x, e) Hin) as LT. cbn [fst] in LT. lia. }
       
      pose proof HW2 as (_ & REP2 & _ & _ & HIH2).
      pose proof (GzZeroKitSAU.gzzA_entry AHEAPS sched_rep rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA RATPA rt_cellsS
                    glob_shzS atraces_okS aresv_okS gz_defrep gz_infrep DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A
                    TSWRITE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A TPOS MPOS L1 L3 L4 L6
                    0 L RNG' m' st' d' LB LBL' FK ra0 (wz spe) tp fc' lo B p g2 PRE2 REP2 HIH2)
        as (_ & _ & _ & _ & _ & _ & _ & _ & FIMG & FSTK & _ & FPA & BLK2 & _ & PB2 & HB2).
      pose proof PRE2 as ((_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (FP0 & _) & _) & (_ & _ & _ & _ & _ & _ & _
                          & _ & _ & _ & _ & X12 & _)).
      pose proof CP as ((_ & _ & STKc & _) & _).
      assert (USP1 : bv_unsigned (wz (spe - 144)) = spe - 144) by (apply unsigned_lit; unfold HIGHMEM_LO in *; lia).
      rewrite USP1 in STKc. rewrite USP in FSTK, X12.
      pose proof REP2 as (pa2 & ma2 & ia2 & oa2 & nx2 & st2 & jk2 & hw2 & ef2 & rs2 & fn2 & ni2 & no2 & ao2 & q1 & q2 & q3 & q4
                          & SB2 & _).
      unfold gzpA_inv.
      split; [intros T HT0 HTB; exact (proj1 (NX T HT0 HTB))|].
      split; [exact PIN2|]. split; [exact TP|]. split; [exact FR'|]. split; [exact STKc|]. split; [exact POST'|].
      split; [exact BK'|]. split; [exact LK'|].
      split; [rewrite ES; exact SELF|].
      split; [intros b Hb; destruct (NB b Hb) as [H | H]; [exact (NEW b H) | right; lia]|].
      split; [rewrite S32'; exact S32|]. split; [rewrite CFG'; exact CFG|]. split; [lia|].
      split; [exact FIMG|]. split; [exact FSTK|]. split; [exact FPA|]. split; [exact BLK2|].
      split; [split; [exact PB2 | intros k Hk; exact (HB2 k (in_or_app _ _ _ (or_intror Hk)))]|].
      split; [exact M1|]. split; [exact M2|]. split; [exact M3|].
      split; [apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub RNG' lo (ABase.al_top L - lo)); [exact FP0 | lia | lia]|].
      split; [exact TB'|]. split; [exact SZ|]. split; [exact SB2 | exact HIH2].
    Qed.

     
    Lemma gzpA_post : forall hd m st d LBL fc RNG m' st' d' LBL' fc' RNG' gc g2,
      INV hd m st d LBL fc RNG gc -> whA m d LBL p gc ->
      call_postA
        (GzWriteSAU.GZCOMP_DEPTH_AU DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A
           STRERR_DEPTH_A ERRNO_DEPTH_A)
        (wz (spe - 144)) tp L RNG LB LBL FK (GzStateBlkA.gzfpA (Lof d LBL) p gc) lo m st' d' m' LBL' fc' B RNG' ->
      GzCallAU.gz_bkeepA d d' LBL (GzStateBlkA.gzfpA (Lof d LBL) p gc) -> GzCallAU.gz_lkeepA d d' LBL LBL' ->
      GzZeroLiftF.gz_oldkeepF d d' ->
      whA m' d' LBL' p g2 -> gz_self g2 = gz_self gc ->
      (forall b, In b (gz_blks g2) -> In b (gz_blks gc) \/ DState.d_alloc_n d <= Z.of_N b) ->
      DState.d_sched32 d' = DState.d_sched32 d -> DState.d_cfg d' = DState.d_cfg d ->
      DState.d_alloc_n d <= DState.d_alloc_n d' -> DState.d_alloc_n d' < 2 ^ 31 ->
      INV hd m' st' d' LBL' fc' RNG' g2.
    Proof.
      pose proof (GzZeroKitSAU.gzzA_depths DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A
                    MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A TPOS MPOS) as (_ & DC & _ & _ & C0).
      exact (gzpA_post_gen _ C0 DC gzpA_cdepth8).
    Qed.

    

    Variable gp : word.
    Lemma gzpA_kexit : forall (hd : list cell) (r : Z) (gF : gzst) (mF : mem) (stF : PStateA) (dF : DSA)
        (LBLF : list ablk3) (fcF : bv 32) (RNGF : footprint)
        (ra' t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F' : bvmap 5 word),
      INV hd mF stF dF LBLF fcF RNGF gF -> whA mF dF LBLF p gF -> (r = 0 \/ r = -1) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAUS RNGF
        (fun ms' => exists (u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 : word) (F'' : bvmap 5 word) (fc' : bv 32) (m' : mem)
                      (LBL' : list ablk3),
           ms' = MS (mkR x1 (wz spe) gp tp u0 u1 u2 x8 x9 (Z_to_bv 64 r) b1 b2 b3 b4 b5 b6 b7 x18 x19 x20 x21 x22 x23 x24
                         x25 x26 x27 u3 u4 u5 u6)
                    F'' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc x1) fc' None m' (seg_rom psegsAUS)
           /\ call_postA ZDEPTH (wz spe) tp L RNG0 LB LBL0 FK (GzStateBlkA.gzfpA (Lof d0 LBL0) p g0) lo m0 stF dF m' LBL'
                fc' B RNGF
           /\ GzCallAU.gz_bkeepA d0 dF LBL0 (GzStateBlkA.gzfpA (Lof d0 LBL0) p g0)
           /\ GzCallAU.gz_lkeepA d0 dF LBL0 LBL'
           /\ whA m' dF LBL' p gF)
        (gzz_ms ra' spe gp tp t0 t1 t2 p a0 (wz r) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F' GZZ_764 fcF mF).
    Proof.
      intros hd r gF mF stF dF LBLF fcF RNGF ra' t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F'
        I HW Hr.
      destruct I as (_ & _ & _ & FR & STK & POST & BK & LK & _ & _ & _ & _ & _ & R1 & R2 & _ & _ & _ & M1 & M2 & M3 & _ & _
                     & SZ & _).
      pose proof POST as ((_ & MI & _) & _).
      pose proof (@ATOP_lo rc) as ALO.
       
      assert (FR40 : rw_cells psegsAUS mF (spe - 144)
                       [CB 40 (cells_bytes (hd ++ [C8 (wz (shadow_of (p + 40)))])); C8 x27; C8 x26; C8 x25; C8 x24; C8 x23;
                        C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]).
      { pose proof (rw_cells_merge psegsAUS mF (spe - 144) [] (hd ++ [C8 (wz (shadow_of (p + 40)))])
                      [C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1])
          as K.
        rewrite cells_size_app, SZ in K. cbn [cells_size csize app] in K.
        apply K. rewrite <- app_assoc. exact FR. }
      apply (gzz_epiAU RNGF _ p r spe lo mF F' fcF (cells_bytes (hd ++ [C8 (wz (shadow_of (p + 40)))]))
               x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
               ra' gp tp t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               R1 R2 MI STK ltac:(lia) HSPH FR40).
      intros _. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      exists t0, t1, t2, (wz r), a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F', fcF, mF, LBLF.
      split; [reflexivity|]. split; [exact POST|]. split; [exact BK|]. split; [exact LK | exact HW].
    Qed.
    Lemma gzpA_pre : forall hd m st d LBL fc RNG g ra', INV hd m st d LBL fc RNG g ->
      DState.d_alloc_n d + Tc < 2 ^ 31 -> bv_unsigned ra' mod 2 = 0 ->
      call_preA
        (GzWriteSAU.GZCOMP_DEPTH_AU DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A
           STRERR_DEPTH_A ERRNO_DEPTH_A)
        Tc L RNG m st d LB LBL FK ra' (wz (spe - 144)) tp fc lo B /\ lpinA m tp.
    Proof.
      intros hd m st d LBL fc RNG g ra' I HT HRA.
      destruct I as (PRE & PIN & _ & _ & STK & ((_ & MI & _) & _)
                     & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & M1 & M2 & M3 & M4 & _).
      pose proof (@ATOP_lo rc) as ALO.
      assert (USP : bv_unsigned (wz spe) = spe) by (apply unsigned_lit; lia).
      pose proof (GzZeroKitSAU.gzzA_depths DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A
                    MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A TPOS MPOS) as (_ & DC & _ & _ & C0).
      pose proof (GzZeroKitSAU.gzzA_cpre AHEAPS sched_rep rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA RATPA
                    rt_cellsS glob_shzS atraces_okS aresv_okS HPF L1 P_SYS P_ERRNO ZDEPTH Tc
                    (GzWriteSAU.GZCOMP_DEPTH_AU DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A
                       MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A)
                    Tc L RNG m m st d LB LBL FK ra0 ra' (wz spe) tp fc lo B (PRE Tc ltac:(lia) HT) C0 DC
                    ltac:(rewrite USP; lia) ltac:(lia) HRA
                    ltac:(rewrite USP; apply GzZeroKitSAU.gzzA_chg_refl) MI ltac:(rewrite USP; exact STK)) as K.
      rewrite USP in K. exact (conj K PIN).
    Qed.

    

    Lemma gzpA_pre_gen : forall Dk Tk, 0 < Dk -> 144 + Dk <= ZDEPTH -> 0 <= Tk ->
      forall hd m st d LBL fc RNG g ra', INV hd m st d LBL fc RNG g ->
      DState.d_alloc_n d + Tk < 2 ^ 31 -> bv_unsigned ra' mod 2 = 0 ->
      call_preA Dk Tk L RNG m st d LB LBL FK ra' (wz (spe - 144)) tp fc lo B /\ lpinA m tp.
    Proof.
      intros Dk Tk HD0 HD HTk hd m st d LBL fc RNG g ra' I HT HRA.
      destruct I as (PRE & PIN & _ & _ & STK & ((_ & MI & _) & _)
                     & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & M1 & M2 & M3 & M4 & _).
      pose proof (@ATOP_lo rc) as ALO.
      assert (USP : bv_unsigned (wz spe) = spe) by (apply unsigned_lit; unfold HIGHMEM_LO in *; lia).
      pose proof (GzZeroKitSAU.gzzA_cpre AHEAPS sched_rep rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA RATPA
                    rt_cellsS glob_shzS atraces_okS aresv_okS HPF L1 P_SYS P_ERRNO ZDEPTH Tk Dk Tk
                    L RNG m m st d LB LBL FK ra0 ra' (wz spe) tp fc lo B (PRE Tk HTk HT) HD0 HD
                    ltac:(rewrite USP; lia) ltac:(lia) HRA
                    ltac:(rewrite USP; apply GzZeroKitSAU.gzzA_chg_refl) MI ltac:(rewrite USP; exact STK)) as K.
      rewrite USP in K. exact (conj K PIN).
    Qed.

    

    Lemma gzpA_inv0 : forall (m' : mem) (j : list byte),
      0 <= T0 -> whA m0 d0 LBL0 p g0 -> lpinA m0 tp ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(spe - 144, spe)] m0 m' ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m0 m' -> mem_inv psegsAUS m' ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk psegsAUS m' lo (spe - 144) ->
      rw_cells psegsAUS m' (spe - 144)
        (gzz_frame j (shadow_of (p + 40)) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
      INV [CB 32 j] m' st0 d0 LBL0 fc0 RNG0 g0.
    Proof.
      intros m' j HT0 HW PIN MU WM MI' STK' FR'.
      unfold gzz_frame in FR'.
      pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
      assert (USP : bv_unsigned (wz spe) = spe) by (apply unsigned_lit; unfold HIGHMEM_LO in *; lia).
      pose proof HPRE0 as ((_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (FP0 & _) & _)
                           & (TP & _ & RA & _ & _ & _ & _ & AN0 & TB & _ & _ & X12 & _)).
      pose proof HW as (_ & REP & _ & _ & HIH).
      pose proof (GzZeroKitSAU.gzzA_entry AHEAPS sched_rep rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA RATPA
                    rt_cellsS glob_shzS atraces_okS aresv_okS gz_defrep gz_infrep DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A
                    TSWRITE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A TPOS MPOS L1 L3 L4 L6
                    T0 L RNG0 m0 st0 d0 LB LBL0 FK ra0 (wz spe) tp fc0 lo B p g0 HPRE0 REP HIH)
        as (MI0 & STK0 & LOK & LOA & LD & _ & _ & _ & FIMG & FSTK & _ & FPA & BLK & _ & PB & HB).
      rewrite USP in STK0, LOK, LD, FSTK.
      pose proof (GzZeroKitSAU.gzzA_depths DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A
                    MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A TPOS MPOS) as (_ & _ & DM & _ & _).
       
      assert (STKF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk psegsAUS m' lo (bv_unsigned (wz spe))).
      { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk_release psegsAUS m' lo (spe - 144) _ STK' FR' ltac:(lia))
          as K.
        cbn [cells_size csize] in K. rewrite USP.
        replace spe with (spe - 144 + Z.of_nat (32 + 112)) at 1 by lia. exact K. }
       
      assert (WFX : GzDpostSeqAU.gz_wfx_okA (GzCallAU.gz_blocksA LB LBL0 FK) lo (bv_unsigned (wz spe)) (fun _ => False)
                      [(spe - 144, spe)]).
      { constructor; [left; cbn [fst snd]; lia | constructor]. }
      pose proof (gzpA_pre_ticks _ T0 0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ HPRE0 ltac:(lia)) as PRE0.
      assert (WP : call_postA ZDEPTH (wz spe) tp L RNG0 LB LBL0 FK (fun _ => False) lo m0 st0 d0 m' LBL0 fc0 B RNG0).
      { eapply GzDpostSeqAU.gz_call_post_wrA with (spk := lo) (W := [(spe - 144, spe)]) (TICKS := 0) (ra := ra0).
        all: first [ exact PRE0 | exact MU | exact WM | exact WFX | exact MI' | exact STKF | eassumption | lia ]. }
       
      assert (NX : forall T, 0 <= T -> DState.d_alloc_n d0 + T < 2 ^ 31 ->
                 call_preA ZDEPTH T L RNG0 m' st0 d0 LB LBL0 FK ra0 (wz spe) tp fc0 lo B /\ lpinA m' tp).
      { intros T HTa HTB.
        eapply PinnedSequenceAU.gz_call_pre_nextA with (TICKS := T) (m := m0) (X := fun _ => False).
        all: first [ exact (gzpA_pre_ticks _ T0 T _ _ _ _ _ _ _ _ _ _ _ _ _ _ HPRE0 HTB) | exact WP | exact PIN | exact RA
                   | reflexivity | exact HTB | (intros a _ Ha; exact (False_ind _ Ha))
                   | eassumption | lia | (apply Z.leb_le; vm_compute; reflexivity) ]. }
       
      assert (BLK' : gz_blkA m' p).
      { destruct BLK as (P8 & SZ0 & AM). split; [exact P8|]. split; [| exact AM].
        apply (GzLeafStateAU.shz0_agreeA psegsAUS m0 m' p 248 ltac:(lia) ltac:(lia) SZ0). intros x Hx.
        assert (X47 : 0 <= x < 2 ^ 47) by (change (2 ^ 47) with 140737488355328; lia).
        pose proof (gzpA_shadow_word x X47) as SW.
        assert (AMS : amem_rng (spe - 144) 144) by (unfold amem_rng, HIGHMEM_LO in *; first [right; lia | left; lia]).
        apply MU. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. rewrite wa_unsigned by lia.
        split; [| exact I]. intros Hs. exact (gzpA_shadow_off (spe - 144) 144 x AMS X47 ltac:(lia)). }
      destruct REP as (pa & ma & ia & oa & nx & stz & jk & hw & ef & rs & fn & ni & no & ao & q1 & q2 & q3 & q4 & SB & _).
      unfold gzpA_inv.
      split; [intros T HTa HTB; exact (proj1 (NX T HTa HTB))|].
      split; [exact (proj2 (NX 0 ltac:(lia) ltac:(lia)))|].
      split; [exact TP|]. split; [exact FR'|]. split; [exact STK'|].
      split; [exact (gzpA_post_mono _ _ _ _ _ _ _ _ _ (GzStateBlkA.gzfpA (Lof d0 LBL0) p g0) _ _ _ _ _ _ _ _ _ WP
                       (fun a Ha => False_ind _ Ha))|].
      split; [intros x e H; left; exact H|].
      split; [intros x e k H _ Hk; exact (LibBlkMapA.bmapA_In _ _ _ _ Hk)|].
      split; [reflexivity|]. split; [intros b Hb; left; exact Hb|].
      split; [reflexivity|]. split; [reflexivity|]. split; [lia|].
      split; [exact FIMG|]. split; [exact FSTK|].
      split; [exact FPA|]. split; [exact BLK'|].
      split; [split; [exact PB | intros k Hk; exact (HB k (in_or_app _ _ _ (or_intror Hk)))]|].
      split; [lia|].
      split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.KHIGH; lia|]. split; [lia|].
      split; [apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub RNG0 lo (ABase.al_top L - lo)); [exact FP0 | lia | lia]|].
      split; [lia|]. split; [reflexivity|]. split; [exact SB | exact HIH].
    Qed.

    

    Lemma gzpA_z168 : forall (Q : (Z * gzst) * DSA -> PStateA -> footprint -> machine_state -> Prop),
      (forall (hd : list cell) (r : Z) (gF : gzst) (mF : mem) (stF : PStateA) (dF : DSA) (LBLF : list ablk3)
         (fcF : bv 32) (RNGF : footprint) (ra' t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F' : bvmap 5 word),
       INV hd mF stF dF LBLF fcF RNGF gF -> whA mF dF LBLF p gF -> (r = 0 \/ r = -1) ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAUS RNGF (Q ((r, gF), dF) stF RNGF)
         (gzz_ms ra' spe gp tp t0 t1 t2 p a0 (wz r) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
            F' GZZ_764 fcF mF)) ->
      forall (g : gzst) (m : mem) (st : PStateA) (d : DSA) (LBL : list ablk3) (fc : bv 32) (RNG : footprint)
        (j0 : list byte) (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s9 s10 s11 t3 t4 t5 t6 : word)
        (F : bvmap 5 word),
      0 < p -> INV [CB 32 j0] m st d LBL fc RNG g -> whA m d LBL p g ->
      8 <= gz_size g < 2 ^ 31 -> 0 < gz_skip g < 2 ^ 63 -> gz_avail_in g = 0 ->
      0 <= DState.d_alloc_n d -> DState.d_alloc_n d + Tc < 2 ^ 31 -> SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
      ImplA.implMDA RNG
        (liftA (fun hk => GzWrite_m.zero_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m (S (Z.to_nat (gz_skip g)))
                            true g) d)
        st Q
        (gzz_ms ra' spe gp tp t0 t1 t2 p a0 a1 a2 a3 a4 a5 a6 a7 (wz (p + 144)) s3 s4 (wz SHB) s6 s5
           (wz (shadow_of p + 18)) s9 s10 s11 t3 t4 t5 t6 F GZZ_176 fc m).
    Proof.
      intros Q KQ g m st d LBL fc RNG j0 ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s9 s10 s11 t3 t4 t5 t6 F
        HP0 I0 HW Hsz Hsk Hav HA0p HTB SW.
      pose proof I0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ((P0 & PB) & _) & M1 & _ & M3 & _).
      pose proof (@ATOP_lo rc) as ALO.
      eapply PinnedZeroFirstAU.gzfA_zfirst with (INVF := INV) (Q := Q) (Tc := Tc) (A0 := DState.d_alloc_n d)
        (HCOMP := HCOMP) (FDH := FDH) (FIH := FIH) (HRTMS := HRTMS)
        (HF_mi := gzpA_mi) (HF_walk := gzpA_walk) (HF_fr := gzpA_fr) (HF_ids := gzpA_ids) (HF_blks := gzpA_blks)
        (HF_bnd := gzpA_bnd) (HF_store := gzpA_store) (HF_pre := gzpA_pre) (HF_post := gzpA_post) (KEXITF := KQ)
        (HF_ms := gzpA_ms) (HF_win := gzpA_win) (HF_disj := gzpA_disj) (HF_fill := gzpA_fill).
      all: first [ exact I0 | exact HW | exact Hsz | exact Hsk | exact Hav | exact SW | exact HP0 | exact HSPH
                 | exact HSPL | exact HTc1 | reflexivity | (left; lia) | lia | eassumption ].
    Qed.

    

    Lemma gzpA_z120 : forall (Q : (Z * gzst) * DSA -> PStateA -> footprint -> machine_state -> Prop),
      (forall (hd : list cell) (r : Z) (gF : gzst) (mF : mem) (stF : PStateA) (dF : DSA) (LBLF : list ablk3)
         (fcF : bv 32) (RNGF : footprint) (ra' t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F' : bvmap 5 word),
       INV hd mF stF dF LBLF fcF RNGF gF -> whA mF dF LBLF p gF -> (r = 0 \/ r = -1) ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAUS RNGF (Q ((r, gF), dF) stF RNGF)
         (gzz_ms ra' spe gp tp t0 t1 t2 p a0 (wz r) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
            F' GZZ_764 fcF mF)) ->
      forall (g : gzst) (m : mem) (st : PStateA) (d : DSA) (LBL : list ablk3) (fc : bv 32) (RNG : footprint)
        (j : list byte) (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s8 s9 s10 s11 t3 t4 t5 t6 : word)
        (F : bvmap 5 word),
      0 < p -> INV [CB 32 j] m st d LBL fc RNG g -> whA m d LBL p g ->
      8 <= gz_size g < 2 ^ 31 -> 0 < gz_skip g < 2 ^ 63 ->
      0 <= DState.d_alloc_n d -> DState.d_alloc_n d + Tc < 2 ^ 31 -> SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
      ImplA.implMDA RNG (liftA (fun hk => GzZeroModelL.zk2 g hk) d) st Q
        (gzz_ms ra' spe gp tp t0 t1 t2 p a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz SHB) s6 s5 s8 s9 s10 s11 t3 t4 t5 t6
           F GZZ_128 fc m).
    Proof.
      intros Q KQ g m st d LBL fc RNG j ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s8 s9 s10 s11 t3 t4 t5 t6 F
        HP0 I0 HW Hsz Hsk HA0p HTB SW.
      pose proof HW as (Hmd & Hrep & Hhv & Hwh & HIH).
      pose proof Hrep as (pa & ma & ia & oa & nx & stz & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                          HS & Hc & HL1 & HL2 & HL3 & HL4 & Hr & Hrest & Hb & Hm & Hap & Hblk).
      destruct (gzpA_walk _ _ _ _ _ _ _ _ I0) as (RIMG & RSTK & FPA & BLK).
      destruct (gzpA_bnd _ _ _ _ _ _ _ _ I0) as ((P0 & PB) & HB).
      pose proof (@ATOP_hi rc) as AHI.
      pose proof (proj1 Hwh) as WW. pose proof WW as (WK & _).
      pose proof WK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & WZN).
      destruct (WZN ltac:(lia)) as (_ & _ & AVL & _).
      assert (AVR : 0 <= gz_avail_in g < 2 ^ 31)
        by (destruct AVL as [(A0 & _) | (q & _ & Q0 & AP & QA)]; lia).
      assert (CAV : rw_cells psegsAUS m (p + 144) [C4 (wz (gz_avail_in g))])
        by exact (GzqRepCellsP.rw_cells_slice psegsAUS m p _ 27 1 Hc).
      apply PinnedZeroLoopAU.gzlA_prefix.
      eapply (gzz_p128AU RNG _ p (gz_avail_in g) spe m F fc ra' gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s5 s8 s9
                s10 s11 t3 t4 t5 t6 RIMG HP0 CAV AVR BLK FPA).
      -  
        intros Hav0. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
        assert (NB : forall a, gz_next_in g <> GpAt a).
        { intros a E. destruct AVL as [(A0 & _) | (q & Eq & _)]; [lia | rewrite Eq in E; discriminate E]. }
        destruct gzpA_ra160 as (R160 & E160).
        assert (RA160 : bv_unsigned (wz GZZ_168) mod 2 = 0) by (rewrite unsigned_lit by exact R160; exact E160).
        destruct (gzpA_pre _ m st d LBL fc RNG g (wz GZZ_168) I0 HTB RA160) as (PRE1 & PIN1).

        rewrite ZliftSKitA.implMDA_is_implMF.
        eapply (GzZeroLiftF.zero_comp0_seq4F _ _ _ (ModelA.amallocD RESV) ModelA.afreeD RNG g d st Q _ _ WW ltac:(lia) Hav0 SW).
        + exact (proj1 (gzpA_blks _ _ _ _ _ _ _ _ I0 HW)).
        + exact (proj2 (gzpA_blks _ _ _ _ _ _ _ _ I0 HW)).
        + exact (proj1 (gzpA_ids _ _ _ _ _ _ _ _ I0)).
        + exact (proj2 (gzpA_ids _ _ _ _ _ _ _ _ I0)).
        + lia.
        + lia.
        + rewrite <- ZliftSKitA.implMDA_is_implMF.
          exact (HCOMP (wz GZZ_168) (wz (spe - 144)) gp tp t0 t1 t2 (wz p) (wz (p + 40)) (wz p) (wz 0) a2 a3 a4 a5 a6 a7
                   (wz (p + 144)) s3 s4 (wz SHB) s6 s5 (wz (shadow_of p + 18)) s9 s10 s11 t3 t4 t5 t6 F fc m L RNG st d
                   LB LBL FK p g GzWrite_m.ZW_NO_FLUSH [] lo B
                   ltac:(apply unsigned_lit; lia) eq_refl ltac:(cbv; split; discriminate) HW
                   ltac:(intros a' E0; exfalso; exact (NB a' E0)) (fun _ => eq_refl) ltac:(intros E0; lia)
                   ltac:(intros a ptr; exfalso; exact (NB a ptr)) PIN1 PRE1).
        +  
          intros r g2 ext' es d1 st1 RNG1 ms1 Hcm EVO OKP Ent DRN Ean1 Esc1 Ecf1 SW1 HQ1.
          unfold GzWriteSAU.gz_c_post_cAU, GzWriteSAU.gz_w_postAU in HQ1. cbv beta iota in HQ1.
          destruct HQ1 as (v0 & v1 & v2 & va1 & va2 & va3 & va4 & va5 & va6 & va7 & v3 & v4 & v5 & v6 & F' & fc' & m2 & LBL2
                           & Ems & CP & BK2 & LK & HWc2 & BUFK & STR & AVL2 & NIN & IBK).
          subst ms1.
          pose proof (STR HW) as HW2.
          destruct Hcm as (WW2 & PERM & (Eself & Es2 & Ew2 & Ein2 & Ekk2 & Ed2 & Ea2 & Eni2 & Eerr2 & Epos2 & Ehv2) & RES).
          cbn [snd fst] in WW2, PERM, Eself, Es2, Ew2, Ein2, Ekk2, Ed2, Ea2, Eni2, Eerr2, Epos2, Ehv2, RES.
          assert (Hnt : Z.of_nat (GzRunS.gz_ntick es) <= 1)
            by (pose proof Ent as E'; unfold GzCompRunPf.ntz in E'; cbn [fst] in E'; destruct (r =? -1); lia).
          assert (BREL : forall b0, In b0 (gz_blks g2) -> In b0 (gz_blks g) \/ DState.d_alloc_n d <= Z.of_N b0).
          { intros b0 Hb0. apply (Permutation_in _ PERM) in Hb0.
            exact (GzZeroModelL.kept_fresh es (DState.d_alloc_n d) (gz_blks g) b0 ltac:(lia) ltac:(lia) EVO Hb0). }
          assert (ANE : DState.d_alloc_n d1 = DState.d_alloc_n d + Z.of_nat (GzRunS.gz_ntick es)).
          { rewrite Ean1. unfold GzRunFacts.gz_tick_end.
            rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq (GzRunS.gz_ntick es) (DState.d_alloc_n d)
                       ltac:(lia) ltac:(lia)). lia. }
          assert (AM : DState.d_alloc_n d <= DState.d_alloc_n d1) by lia.
          assert (AB : DState.d_alloc_n d1 < 2 ^ 31) by lia.
          pose proof (gzpA_post _ m st d LBL fc RNG m2 st1 d1 LBL2 fc' RNG1 g g2 I0 HW CP BK2 LK OKP HW2 Eself BREL Esc1 Ecf1
                        AM AB) as INV2.
          destruct (gzpA_walk _ _ _ _ _ _ _ _ INV2) as (RIMG2 & _ & _ & _).
          assert (Hrr : r = 0 \/ r = -1) by (destruct RES as [[E _]|[E _]]; [left|right]; exact E).
          rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc_even GZZ_168 R160 E160).
          rewrite <- ZliftSKitA.implMDA_is_implMF.
          apply PinnedZeroLoopAU.gzlA_prefix.
          eapply (gzz_ret_comp1AU RNG1 _ p r spe m2 F' fc' (wz GZZ_168) gp tp v0 v1 v2 va1 va2 va3 va4 va5 va6 va7
                    (wz (p + 144)) s3 s4 (wz SHB) s6 s5 (wz (shadow_of p + 18)) s9 s10 s11 v3 v4 v5 v6 RIMG2 Hrr).
          *  
            intros Hrm. subst r.
            apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta.
            lazymatch goal with |- ImplA.implMDA _ _ _ _ ?ms =>
              change (ImplA.implMDA RNG1
                        (liftA (fun _ : ZHooksS.gzhooks ZHooksS.zgS => ZIface.sret (-1, g2)) d1) st1 Q ms) end.
            apply (proj2 (ZliftSKitA.zliftS_retA (ModelA.amallocD RESV) ModelA.afreeD RNG1 _ ZHooksD.G0 _ d1 st1 Q _)).
            rewrite ZliftSKitA.implMDA_is_implMF. apply ZliftSKitF.implMF_retD.
            exact (KQ [CB 32 j] (-1) g2 m2 st1 d1 LBL2 fc' RNG1 (wz GZZ_168) v0 v1 v2 (wz (-1)) va2 va3 va4 va5 va6 va7
                     (wz (p + 144)) s3 s4 (wz SHB) s6 s5 (wz (shadow_of p + 18)) s9 s10 s11 v3 v4 v5 v6 F' INV2 HW2
                     (or_intror eq_refl)).
          *  
            intros Hr0. subst r.
            apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta.
            assert (Nt0 : Z.of_nat (GzRunS.gz_ntick es) <= 0)
              by (pose proof Ent as E'; unfold GzCompRunPf.ntz in E'; cbn in E'; lia).
            rewrite ZliftSKitA.implMDA_is_implMF.
            apply (GzZeroLiftF.zk3_okF _ _ _ (ModelA.amallocD RESV) ModelA.afreeD RNG1 0 g2 d1 st1 Q _ ltac:(lia)).
            rewrite <- ZliftSKitA.implMDA_is_implMF.
            exact (gzpA_z168 Q KQ g2 m2 st1 d1 LBL2 fc' RNG1 j (wz GZZ_168) v0 v1 v2 (wz 0) (wz (-1)) va2 va3 va4 va5 va6 va7
                     s3 s4 s5 s6 s9 s10 s11 v3 v4 v5 v6 F' HP0 INV2 HW2 ltac:(rewrite Es2; lia) ltac:(rewrite Ekk2; lia)
                     (DRN eq_refl) ltac:(lia) ltac:(lia) SW1).
      -  
        intros Hav0 y10. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
        rewrite ZliftSKitA.implMDA_is_implMF.
        apply (GzZeroLiftF.zk2_avail0F _ _ _ (ModelA.amallocD RESV) ModelA.afreeD RNG g d st Q _ Hav0).
        rewrite <- ZliftSKitA.implMDA_is_implMF.
        exact (gzpA_z168 Q KQ g m st d LBL fc RNG j ra' t0 t1 t2 y10 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s9 s10 s11 t3 t4 t5 t6
                 F HP0 I0 HW Hsz Hsk Hav0 HA0p HTB SW).
    Qed.

     
    Local Lemma gzpA_wh_frame : forall (m m' : mem) (d : DSA) (LBL : list ablk3) (g : gzst),
      whA m d LBL p g ->
      (forall k, In k LBL ->
         0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP) ->
      0 <= p -> p + 248 <= ATOP -> ATOP <= spe - 144 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m' ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(spe - 144, spe)] m m' ->
      whA m' d LBL p g.
    Proof.
      intros m m' d LBL g (Hmd & Hrep & Hhv & Hwh & HIH) HB P0 PB LO WM MU.
      assert (HX : forall x : word, ~ (spe - 144 <= bv_unsigned x < spe) -> m' x = m x).
      { intros x Hx. apply MU. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. split; [exact Hx| exact I]. }
      split; [exact Hmd|]. split.
      { exact (GzLeafStateAU.gzrepA_stk_chg gz_defrep gz_infrep m m' (Lof d LBL) p g LBL (spe - 144) spe FDH FIH Hrep HIH HB LO
                 WM HX). }
      split; [exact Hhv|]. split; [| exact HIH].
      destruct Hwh as [W C]. split; [exact W|].
      intros Hs. destruct (C Hs) as (b & s & k & Ein & Ek & Hc). exists b, s, k. split; [exact Ein|]. split; [exact Ek|].
      apply (GzStateP.rw_cells_agree psegsAUS m m' (p + 136) _ Hc WM).
      intros a Ha. cbn [cells_size csize GzStateP.c8] in Ha. apply HX. rewrite wa_unsigned by lia. lia.
    Qed.

    

    Definition gzpA_Q : (Z * gzst) * DSA -> PStateA -> footprint -> machine_state -> Prop :=
      fun res st' RNG' ms' => let '((r, g'), d') := res in
        exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32) (m' : mem)
               (LBL' : list ablk3),
        ms' = MS (mkR x1 (wz spe) gp tp t0 t1 t2 x8 x9 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25
                      x26 x27 t3 t4 t5 t6)
                 F' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc x1) fc' None m' (seg_rom psegsAUS)
        /\ call_postA ZDEPTH (wz spe) tp L RNG0 LB LBL0 FK (GzStateBlkA.gzfpA (Lof d0 LBL0) p g0) lo m0 st' d' m' LBL' fc'
             B RNG'
        /\ GzCallAU.gz_bkeepA d0 d' LBL0 (GzStateBlkA.gzfpA (Lof d0 LBL0) p g0)
        /\ GzCallAU.gz_lkeepA d0 d' LBL0 LBL'
        /\ whA m' d' LBL' p g'.

     
    Lemma gzpA_kq : forall (hd : list cell) (r : Z) (gF : gzst) (mF : mem) (stF : PStateA) (dF : DSA) (LBLF : list ablk3)
        (fcF : bv 32) (RNGF : footprint) (ra' t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
        (F' : bvmap 5 word),
      INV hd mF stF dF LBLF fcF RNGF gF -> whA mF dF LBLF p gF -> (r = 0 \/ r = -1) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAUS RNGF (gzpA_Q ((r, gF), dF) stF RNGF)
        (gzz_ms ra' spe gp tp t0 t1 t2 p a0 (wz r) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F' GZZ_764 fcF mF).
    Proof.
      intros hd r gF mF stF dF LBLF fcF RNGF ra' t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
        F' I0 HW Hr.
      exact (gzpA_kexit hd r gF mF stF dF LBLF fcF RNGF ra' t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6 F' I0 HW Hr).
    Qed.

    

    Lemma gzpA_head : forall (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word),
      GzWriteSAU.GZINIT_TICKS_AU <= T0 -> Tc + 7 <= T0 ->
      whA m0 d0 LBL0 p g0 -> 0 < gz_skip g0 -> (gz_size g0 = 0 -> 2 * gz_want g0 <= ABase.AREQMAX) -> lpinA m0 tp ->
      ImplA.implMDA RNG0
        (liftA (fun hk => GzWrite_m.gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g0) d0) st0 gzpA_Q
        (MS (mkR x1 (wz spe) gp tp t0 t1 t2 x8 x9 (wz p) a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                 t3 t4 t5 t6) F (wz AddrAUS.f_gz_zero) fc0 None m0 (seg_rom psegsAUS)).
    Proof.
      intros t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F HTi HTz HW0 HSK0 HAREQ PIN0.
      pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
      assert (USP : bv_unsigned (wz spe) = spe) by (apply unsigned_lit; clear - HSPH HSPL; unfold HIGHMEM_LO in *; lia).
      pose proof HPRE0 as Hpre0.
      destruct Hpre0 as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                         (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)].
      assert (SW0 : SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d0))).
      { destruct (L1 _ _ _ _ _ _ P6) as (SC & _). exact (W_SYSWF m0 _ SC). }
      pose proof HW0 as (Hmd & Hrep & Hhv & Hwh & HIH).
      pose proof (proj1 Hwh) as WW. pose proof WW as (WK & _).
      pose proof WK as (_ & W8 & W2 & _ & _ & _ & _ & _ & WZ0 & WZN).
      pose proof Hrep as (pa & ma & ia & oa & nx & stz & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                          HS & Hc & HL1 & HL2 & HL3 & HL4 & Hr & Hrest & Hb & Hm & Hap & Hblk).
      pose proof Hr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Rsk & _).
      assert (SK63 : - 2 ^ 63 <= gz_skip g0 < 2 ^ 63) by exact Rsk.
      pose proof (GzZeroKitSAU.gzzA_entry AHEAPS sched_rep rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA RATPA
                    rt_cellsS glob_shzS atraces_okS aresv_okS gz_defrep gz_infrep DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A
                    TSWRITE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A TPOS MPOS L1 L3 L4 L6
                    T0 L RNG0 m0 st0 d0 LB LBL0 FK ra0 (wz spe) tp fc0 lo B p g0 HPRE0 Hrep HIH)
        as (MI0 & STK0 & LOK & LOA & LD & SP16 & SPH & SPL & FIMG & FSTK & SB0 & FPA & BLK & SEP & PB & HB).
      rewrite USP in STK0, LOK, LD, SP16, SPH, SPL, FSTK, SEP.
      pose proof (GzZeroKitSAU.gzzA_depths DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A
                    MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A TPOS MPOS) as (DI & DC & DM & I0 & C0).
       
      assert (HP0 : 0 < p).
      { pose proof HS as (ks & Hks & Aks & Sks).
        pose proof HIH as (HND & HIN & HID).
        assert (Hself : In (gz_self g0) (gz_blks g0))
          by (change (gz_blks g0) with (gz_self g0 :: GzStateBlkA.gz_ownedA g0); left; reflexivity).
        destruct (HIN _ Hself) as (ks' & Hks' & INs). rewrite Hks in Hks'. injection Hks' as <-.
        assert (INk : In (GzCallAU.to_ablockS ks) (GzCallAU.gz_blocksA LB LBL0 FK))
          by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right; exact INs).
        pose proof (A_POS _ _ _ _ _ _ P1 INk) as K.
        destruct ks as [[pk Ak] nk].
        cbn [GzCallAU.to_ablockS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr LibBlkMapA.ab3_addr fst snd]
          in K, Aks.
        clear - K Aks; lia. }
      assert (SZR : 0 <= gz_size g0 < 2 ^ 31).
      { destruct (Z.eq_dec (gz_size g0) 0) as [E | E]; [rewrite E; clear; lia|]. destruct (WZN E) as (Esw & _). clear - Esw W8 W2; lia. }
      assert (CSZ : rw_cells psegsAUS m0 (p + 40) [C4 (wz (gz_size g0))])
        by exact (GzqRepCellsP.rw_cells_slice psegsAUS m0 p _ 7 1 Hc).
      assert (HBL : forall k, In k LBL0 ->
                 0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k
                 /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP)
        by (intros k Hk; exact (HB k (in_or_app _ _ _ (or_intror Hk)))).
      apply PinnedZeroLoopAU.gzlA_prefix.
      apply (gzz_headAU RNG0 _ p (gz_size g0) spe lo m0 F fc0 x1 gp tp t0 t1 t2 x8 x9 a1 a2 a3 a4 a5 a6 a7
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6 MI0 STK0 LOK SP16 SPH SPL FIMG FSTK HP0 CSZ SZR SB0
               BLK FPA SEP).
      -  
        intros S0 m' j MU WM MI' STK' FR'.
        pose proof (gzpA_inv0 m' j ltac:(clear - HTz HTc1; lia) HW0 PIN0 MU WM MI' STK' FR') as INV0.
        pose proof (gzpA_wh_frame m0 m' d0 LBL0 g0 HW0 HBL ltac:(clear - HP0; lia) ltac:(clear - PB; lia) ltac:(clear - LOA LOK; lia) WM MU) as HW'.
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
        destruct gzpA_ra112 as (R112 & E112).
        assert (RA112 : bv_unsigned (wz GZZ_120) mod 2 = 0) by (rewrite unsigned_lit by exact R112; exact E112).
        assert (TI0 : 0 <= GzWriteSAU.GZINIT_TICKS_AU) by (unfold GzWriteSAU.GZINIT_TICKS_AU; lia).
        destruct (gzpA_pre_gen _ GzWriteSAU.GZINIT_TICKS_AU I0 DI TI0 _ m' st0 d0 LBL0 fc0 RNG0 g0 (wz GZZ_120) INV0
                    ltac:(clear - X9 HTi; lia) RA112) as (PREi & PINi).
        rewrite ZliftSKitA.implMDA_is_implMF.
        eapply (GzZeroLiftF.zero_init_seq4F _ _ _ (ModelA.amallocD RESV) ModelA.afreeD RNG0 g0 d0 st0 gzpA_Q _ _ WW S0 SW0).
        + exact (proj1 (gzpA_blks _ _ _ _ _ _ _ _ INV0 HW')).
        + exact (proj2 (gzpA_blks _ _ _ _ _ _ _ _ INV0 HW')).
        + exact (proj1 (gzpA_ids _ _ _ _ _ _ _ _ INV0)).
        + exact (proj2 (gzpA_ids _ _ _ _ _ _ _ _ INV0)).
        + clear - X8; lia.
        + unfold GzWriteSAU.GZINIT_TICKS_AU in HTi. clear - HTi X9; lia.
        + rewrite <- ZliftSKitA.implMDA_is_implMF.
          exact (HINIT (wz GZZ_120) (wz (spe - 144)) gp tp t0 t1 t2 (wz p) (wz (p + 40)) (wz p) a1 a2 a3 a4 a5 a6 a7
                   x18 x19 x20 (wz SHB) x22 x23 x24 x25 x26 x27 t3 t4 t5 t6 F fc0 m' L RNG0 st0 d0 LB LBL0 FK p g0 lo B
                   ltac:(apply unsigned_lit; clear - HP0 PB AHI; lia) HW' S0 (HAREQ S0) (proj1 PINi) PREi).
        +  
          intros r g1 es d1 st1 RNG1 ms1 Hw1 EV1 OK1 R01 R0 Ent1 Ean1 Esc1 Ecf1 SW1 HQ1.
          unfold GzWriteSAU.gz_w_postAU in HQ1. cbv beta iota in HQ1.
          destruct HQ1 as (v0 & v1 & v2 & va1 & va2 & va3 & va4 & va5 & va6 & va7 & v3 & v4 & v5 & v6 & F' & fc' & m1 & LBL1
                           & Ems & CP & BK1 & LK1 & HW1).
          subst ms1.
          destruct Hw1 as (WW1 & PERM1 & ESELF1 & _). cbn [snd] in WW1, PERM1, ESELF1.
          assert (BREL1 : forall b0, In b0 (gz_blks g1) -> In b0 (gz_blks g0) \/ DState.d_alloc_n d0 <= Z.of_N b0).
          { intros b0 Hb0. apply (Permutation_in _ PERM1) in Hb0.
            exact (GzZeroModelL.kept_fresh es (DState.d_alloc_n d0) (gz_blks g0) b0 ltac:(clear - X8; lia) ltac:(clear - X8 X9 Ent1 HTz HTc1; lia) EV1 Hb0). }
          assert (ANE1 : DState.d_alloc_n d1 = DState.d_alloc_n d0 + Z.of_nat (GzRunS.gz_ntick es)).
          { rewrite Ean1. unfold GzRunFacts.gz_tick_end.
            rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq (GzRunS.gz_ntick es) (DState.d_alloc_n d0)
                       ltac:(clear - X8; lia) ltac:(clear - X8 X9 Ent1 HTz HTc1; lia)). lia. }
          assert (AM1 : DState.d_alloc_n d0 <= DState.d_alloc_n d1) by (clear - ANE1; lia).
          assert (AB1 : DState.d_alloc_n d1 < 2 ^ 31) by (clear - ANE1 Ent1 X9 HTz HTc1; lia).
          pose proof (gzpA_post_gen _ I0 DI gzpA_idepth8 _ m' st0 d0 LBL0 fc0 RNG0 m1 st1 d1 LBL1 fc' RNG1 g0 g1 INV0 HW' CP BK1
                        LK1 OK1 HW1 ESELF1 BREL1 Esc1 Ecf1 AM1 AB1) as INV1.
          destruct (gzpA_walk _ _ _ _ _ _ _ _ INV1) as (RIMG1 & _ & _ & _).
          rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc_even GZZ_120 R112 E112).
          rewrite <- ZliftSKitA.implMDA_is_implMF.
          apply PinnedZeroLoopAU.gzlA_prefix.
          eapply (gzz_ret_initAU RNG1 _ p r spe m1 F' fc' (wz GZZ_120) gp tp v0 v1 v2 va1 va2 va3 va4 va5 va6 va7
                    x18 x19 x20 (wz SHB) x22 x23 x24 x25 x26 x27 v3 v4 v5 v6 RIMG1 R01).
          *  
            intros Hrm. subst r.
            apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta.
            lazymatch goal with |- ImplA.implMDA _ _ _ _ ?ms =>
              change (ImplA.implMDA RNG1
                        (liftA (fun _ : ZHooksS.gzhooks ZHooksS.zgS => ZIface.sret (-1, g1)) d1) st1 gzpA_Q ms) end.
            apply (proj2 (ZliftSKitA.zliftS_retA (ModelA.amallocD RESV) ModelA.afreeD RNG1 _ ZHooksD.G0 _ d1 st1 gzpA_Q _)).
            rewrite ZliftSKitA.implMDA_is_implMF. apply ZliftSKitF.implMF_retD.
            exact (gzpA_kq _ (-1) g1 m1 st1 d1 LBL1 fc' RNG1 (wz GZZ_120) v0 v1 v2 (wz (-1)) va2 va3 va4 va5 va6 va7
                     x18 x19 x20 (wz SHB) x22 x23 x24 x25 x26 x27 v3 v4 v5 v6 F' INV1 HW1 (or_intror eq_refl)).
          *  
            intros Hr0. subst r.
            destruct (R0 eq_refl) as (Es1 & Ek1).
            apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta.
            lazymatch goal with |- ImplA.implMDA _ _ _ _ ?ms =>
              change (ImplA.implMDA RNG1 (liftA (fun hk => GzZeroModelL.zk2 g1 hk) d1) st1 gzpA_Q ms) end.
            exact (gzpA_z120 gzpA_Q gzpA_kq g1 m1 st1 d1 LBL1 fc' RNG1 j (wz GZZ_120) v0 v1 v2 (wz 0) (wz (-1))
                     va2 va3 va4 va5 va6 va7 x18 x19 x20 x23 x22 x24 x25 x26 x27 v3 v4 v5 v6 F' HP0 INV1 HW1
                     ltac:(rewrite Es1; clear - W8 W2; lia) ltac:(rewrite Ek1; clear - HSK0 SK63; lia) ltac:(clear - AM1 X8; lia)
                     ltac:(clear - ANE1 Ent1 X9 HTz; lia) SW1).
      -  
        intros S1 m' j y10 MU WM MI' STK' FR'.
        pose proof (gzpA_inv0 m' j ltac:(clear - HTz HTc1; lia) HW0 PIN0 MU WM MI' STK' FR') as INV0.
        pose proof (gzpA_wh_frame m0 m' d0 LBL0 g0 HW0 HBL ltac:(clear - HP0; lia) ltac:(clear - PB; lia) ltac:(clear - LOA LOK; lia) WM MU) as HW'.
        destruct (WZN S1) as (Esw & _).
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
        rewrite ZliftSKitA.implMDA_is_implMF.
        apply (GzZeroLiftF.zero_noinitF _ _ _ (ModelA.amallocD RESV) ModelA.afreeD RNG0 g0 d0 st0 gzpA_Q _ S1).
        rewrite <- ZliftSKitA.implMDA_is_implMF.
        exact (gzpA_z120 gzpA_Q gzpA_kq g0 m' st0 d0 LBL0 fc0 RNG0 j x1 t0 t1 t2 y10 a1 a2 a3 a4 a5 a6 a7
                 x18 x19 x20 x23 x22 x24 x25 x26 x27 t3 t4 t5 t6 F HP0 INV0 HW' ltac:(clear - Esw W8 W2; lia) ltac:(clear - HSK0 SK63; lia)
                 ltac:(clear - X8; lia) ltac:(clear - X9 HTz HTc1; lia)
                 SW0).
    Qed.
  End Proj.

  

  Theorem gz_zero_okA : forall Tz, GzWriteSAU.GZINIT_TICKS_AU <= Tz -> Tc + 7 <= Tz ->
    PinnedWriteAtAU.zzero_atAU AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA sys_fpA
      RATPA rt_cellsS glob_shzS atraces_okS aresv_okS LOCPS RESV gz_defrep gz_infrep (GzWriteSAU.GZZERO_DEPTH_AU DEFL_DEPTH_A TMALLOC_DEPTH_A
      FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A) Tz.
  Proof.
    intros Tz HTi HTz. unfold PinnedWriteAtAU.zzero_atAU.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m L RNG st d
      LB LBL FK p g lo B Ha0 HW HSK Hpos HAREQ PIN PRE.
    assert (Ea0 : a0 = wz p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned).
    subst a0.
    set (spe := bv_unsigned sp).
    assert (Esp : sp = wz spe) by (unfold spe; symmetry; apply Z_to_bv_bv_unsigned).
    assert (USP : bv_unsigned (wz spe) = spe) by (rewrite <- Esp; reflexivity).
    rewrite Esp in PRE |- *.
    pose proof (@ATOP_lo rc) as ALO.
    pose proof HW as (_ & Hrep & _ & _ & HIH).
    pose proof (GzZeroKitSAU.gzzA_entry AHEAPS sched_rep rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA RATPA
                  rt_cellsS glob_shzS atraces_okS aresv_okS gz_defrep gz_infrep DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A
                  TSWRITE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A TPOS MPOS L1 L3 L4 L6
                  Tz L RNG m st d LB LBL FK ra (wz spe) tp fc lo B p g PRE Hrep HIH)
      as (_ & _ & _ & _ & _ & _ & SPH & SPL & _).
    rewrite USP in SPH, SPL.
    unfold GzWriteSAU.gz_zero_zAU.
    exact (gzpA_head ra tp spe p L LB FK lo B ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d LBL RNG g SPH SPL Tz st fc PRE gp
             t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F HTi HTz HW HSK HAREQ PIN).
  Qed.
End PinnedZeroAU.
