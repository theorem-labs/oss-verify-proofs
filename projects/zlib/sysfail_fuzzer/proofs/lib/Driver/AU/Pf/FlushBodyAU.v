(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipRuntimePinAU GzErrorCaseStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require PinnedWriteAU PinnedSequenceAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require FlushErrorHeadAU.
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From stdpp Require base.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec Mem Cells MState Step Frame Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzReadM GzWriteRun GzWrite_m GzErrorRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzFlushPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzLeafStateAU GzLeafKeepAU GzEntryKitAU GzDpostSeqAU GzOpenSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzFlushSpecAU ZliftSKitA ZliftTblA ZliftDexitA GzKeepTransAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSKitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzWriteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzRclientLawsAU GzFpKeepSAU GzPostFoldAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require StrError GzErrorS GzCompRunPf GzRunFacts GzRunS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzFlushWalkSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require FwPf4 FwPf11M.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require FwPf6U FwPf8U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzFlushM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzSeekSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require FwPf1U FwPf5U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzFlushMFacts.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsAUS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation chg := (GzCallAU.gz_stk_chgA psegsAUS).
#[local] Abbreviation bmapA := LibBlkMapA.bmapA.

Lemma gzf10_uz64 : forall x, 0 <= x < 2 ^ 64 -> bv_unsigned (Z_to_bv 64 x) = x.
Proof.
  intros x Hx. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  rewrite Z.mod_small; [reflexivity | change (Z.of_N 64) with 64; lia].
Qed.

Lemma gzf10_word_of_signed : forall (a : word) x, bv_signed a = x -> a = Z_to_bv 64 x.
Proof.
  intros a x <-. rewrite zb_signed.
  assert (U : bv_unsigned a = bv_unsigned a mod 2^64).
  { rewrite <- unsigned_lit_wrap. f_equal. symmetry. apply Z_to_bv_bv_unsigned. }
  assert (R : 0 <= bv_unsigned a < 2^64) by (rewrite U; apply Z.mod_pos_bound; lia).
  apply bv_eq. rewrite unsigned_lit_wrap.
  destruct (bv_unsigned a <? 2^63).
  - rewrite Z.mod_small by lia. reflexivity.
  - replace (bv_unsigned a - 2^64) with (bv_unsigned a + (-1) * 2^64) by lia.
    rewrite Z.mod_add by lia. rewrite Z.mod_small by lia. reflexivity.
Qed.

Lemma gzf10_bkeep_wideA : forall (d d' : DSA) (LBL : list ablk3) (X Y : Z -> Prop),
  GzCallAU.gz_bkeepA d d' LBL X -> (forall a, X a -> Y a) -> GzCallAU.gz_bkeepA d d' LBL Y.
Proof.
  intros d d' LBL X Y H XY x e Hx. destruct (H x e Hx) as [K | K]; [left; exact K | right].
  intros k Hk Ek a Ha. exact (XY a (K k Hk Ek a Ha)).
Qed.

Lemma gzf12_prefixA : forall {A} RNG (c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.M PStateA A) s
    (Q : A -> PStateA -> footprint -> machine_state -> Prop) ms,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAUS RNG (fun ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG c s Q ms') ms ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG c s Q ms.
Proof.
  intros A RNG c s Q ms H. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftSKitA.implMDA_is_implMF.
  eapply ZliftSKitF.implMF_evt; [exact H|]. intros ms' H'. rewrite <- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftSKitA.implMDA_is_implMF. exact H'.
Qed.

Lemma gzf12_wok_gpat0 : forall g a, GzWrite_m.gz_wok g -> gz_next_in g = GpAt a -> 0 < gz_avail_in g -> False.
Proof.
  intros g a W E H.
  destruct (Z.eq_dec (gz_size g) 0) as [S0|S0].
  - unfold GzWrite_m.gz_wok in W. destruct W as (_ & _ & _ & _ & _ & _ & _ & _ & W9 & _).
    destruct (W9 S0) as (_ & _ & _ & A0). lia.
  - unfold GzWrite_m.gz_wok in W. destruct W as (_ & _ & _ & _ & _ & _ & _ & _ & _ & W10).
    specialize (W10 S0). decompose [and or ex] W10; try lia; congruence.
Qed.

Lemma gzf12_size0_areqA : forall g, GzWrite_m.gz_wok g -> gz_size g = 0 -> 2 * gz_want g <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AREQMAX.
Proof. intros g W _. destruct W as (_ & _ & W3 & _). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AREQMAX. lia. Qed.

Section FwPf10.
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
  Variable RESV : list (Z * Z).
  Variable aclientS : list ablock -> Z -> Z -> Prop.
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable GZFLUSH_STACK_SA : Z.
  Variable GZERROR_DEPTH_SA : Z.
  
  Variable LOCPS : Z.

  #[local] Abbreviation call_preA :=
    (@GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA
       sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Abbreviation call_postA :=
    (@GzCallAU.gz_call_postA rc psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
       errno_addrA sys_fpA rt_cellsS glob_shzS).
  #[local] Abbreviation repA := (GzLeafStateAU.gzrepA gz_defrep gz_infrep).
  #[local] Abbreviation whinvA := (GzCallAU.gz_whinvA psegsAUS).
  #[local] Abbreviation errpostA :=
    (@GzOpenSAU.gz_error_postDA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA rt_cellsS
       glob_shzS gz_defrep gz_infrep GZERROR_DEPTH_SA).
  #[local] Abbreviation postK := (@GzFlushSpecAU.gzflush_postSAK rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
                                    errno_addrA sys_fpA rt_cellsS glob_shzS gz_defrep gz_infrep).
  #[local] Abbreviation liftAU := (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0).

  Hypothesis DFIT0 : 48 <= GZFLUSH_STACK_SA.
  Hypothesis EDPOS : 0 < GZERROR_DEPTH_SA.
  Hypothesis EDFIT : GZERROR_DEPTH_SA + 48 <= GZFLUSH_STACK_SA.
  Hypothesis EDAL : GZERROR_DEPTH_SA mod 8 = 0.
  
  Hypothesis HPF : @GzCallAU.GZA_PRE_FRAME rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA
                     sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS.
  Hypothesis L1 : GzCallAU.GZA_SYS_PRE psegsAUS sys_preA sys_cellsA.
  Hypothesis L2 : GzCallAU.GZA_ERRNO_CELL psegsAUS errno_preA errno_addrA.
  Hypothesis L3 : @GzCallAU.GZA_AHEAP_BELOW rc AHEAPS.
  Hypothesis L4 : GzCallAU.GZA_AHEAP_FP AHEAPS.
  Hypothesis L5 : @GzCallAU.GZA_APRES_STK rc psegsAUS apresS.
  Hypothesis L6 : GzCallAU.GZA_RT_SHBASE psegsAUS rt_cellsS.
  Hypothesis AHF : @GzCallAU.GZA_AHEAP_FRAME rc psegsAUS AHEAPS.
  Hypothesis RXF : @GzCallAU.GZA_RAUXV_FRAME rc psegsAUS rauxv_okA.
  Hypothesis SCF : @GzCallAU.GZA_SCHED_FRAME rc psegsAUS sched_rep.
  Hypothesis RTF : @GzCallAU.GZA_RT_FRAME rc psegsAUS rt_cellsS.
  Hypothesis GLF : @GzCallAU.GZA_GLOB_FRAME rc psegsAUS glob_shzS.
  Hypothesis SYW : @GzCallAU.GZA_SYS_WR rc psegsAUS AHEAPS sys_cellsA.
  Hypothesis ERW : @GzCallAU.GZA_ERRNO_WR rc psegsAUS AHEAPS errno_addrA RATPA.
  Hypothesis TR : GzCallAU.GZA_APRES_TRANS apresS.
  Hypothesis MO : GzCallAU.GZA_APRES_MONO apresS.
  Hypothesis CL : GzCallAU.GZA_APRES_CLIENT psegsAUS apresS aclientS.
  Hypothesis CS : GzCallAU.GZA_ACLIENT_STKSH aclientS.
  Hypothesis XO : @GzCallAU.GZA_XSYS_OFF_STKSH rc sched_fp errno_addrA sys_fpA RATPA.
  Hypothesis O_SH : GzCallAU.GZA_AHEAP_OFF_SHADOW AHEAPS.
  Hypothesis C_HEAP : GzCallAU.GZA_ACLIENT_HEAP aclientS.
  Hypothesis C_ABOVE : GzCallAU.GZA_ACLIENT_ABOVE aclientS.
  Hypothesis A_OFFX : GzCallAU.GZA_AHEAP_OFF_XSYS AHEAPS sched_fp errno_addrA sys_fpA RATPA.
  Hypothesis A_IDEQ : GzCallAU.GZA_AHEAP_ID_EQ AHEAPS.
  Hypothesis XB : @GzCallAU.GZA_XSYS_BELOW rc sched_fp errno_addrA sys_fpA RATPA.
  
  Hypothesis FDH : GzLeafStateAU.GZA_DEFREP_HEAP_FRAME gz_defrep.
  Hypothesis FIH : GzLeafStateAU.GZA_INFREP_HEAP_FRAME gz_infrep.
  
  Hypothesis O_LOC : GzipRuntimePinAU.heap_law AHEAPS RATPA LOCPS.

  Variables (DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A : Z).
  #[local] Abbreviation TCOMP := GzWriteSAU.GZCOMP_TICKS_AU.
  #[local] Abbreviation CDEP := (GzWriteSAU.GZCOMP_DEPTH_AU DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A
                                   GZERROR_DEPTH_SA MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A).
  Hypothesis HCOMP : PinnedWriteAU.gz_comp_stmtAU AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
                       errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS LOCPS RESV gz_defrep gz_infrep
                       aclientS DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_SA MEMSET_DEPTH_A
                       STRERR_DEPTH_A ERRNO_DEPTH_A.
  Hypothesis CDFIT : 0 < CDEP /\ CDEP + 48 <= GZFLUSH_STACK_SA /\ CDEP mod 8 = 0.
  Hypothesis SYSWF : forall (m : mem) (s : SysState.sysS), sys_cellsA m s -> SysState.sys_wf s.
  Hypothesis N_SYS : GzCallAU.GZA_SYS_NEXT psegsAUS sys_preA sys_cellsA.
  Hypothesis N_ERRNO : GzCallAU.GZA_ERRNO_NEXT psegsAUS errno_preA errno_addrA.
  Hypothesis P_APRES : GzipRuntimePinAU.call_law psegsAUS apresS RATPA LOCPS.
  Hypothesis P_XSYS : GzipRuntimePinAU.controls_law sched_fp errno_addrA sys_fpA RATPA LOCPS.
  Hypothesis Z_ERRNO : @GzCallAU.GZA_ERRNO_ZAPART rc errno_addrA RATPA.
  Hypothesis A_LIST : GzCallAU.GZA_APRES_LIST apresS.
  Hypothesis P_SYS : GzCallAU.GZA_SYS_PUSH psegsAUS sys_preA.
  Hypothesis P_ERRNO : GzCallAU.GZA_ERRNO_PUSH errno_preA.

  #[local] Abbreviation TZERO := GzWriteSAU.GZZERO_TICKS_AU.
  #[local] Abbreviation ZDEP := (GzWriteSAU.GZZERO_DEPTH_AU DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A
                                   GZERROR_DEPTH_SA MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A).
  Hypothesis HZERO : PinnedWriteAU.gz_zero_stmtAU AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
                       errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS LOCPS RESV gz_defrep gz_infrep
                       DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_SA MEMSET_DEPTH_A
                       STRERR_DEPTH_A ERRNO_DEPTH_A.
  Hypothesis ZDFIT : 0 < ZDEP /\ ZDEP + 48 <= GZFLUSH_STACK_SA /\ ZDEP mod 8 = 0.
  Hypothesis A_NONCL : GzRclientLawsAU.GZA_APRES_NONCLIENT apresS aclientS.
  Hypothesis A_FRESH : GzRclientLawsAU.GZA_ACLIENT_FRESH AHEAPS aclientS.
  Hypothesis A_FKAP : GzPostFoldAU.GZA_AHEAP_FK_APART AHEAPS.
  Hypothesis A_FPK : GzFpKeepSAU.FPK_A AHEAPS.

  Variable str_out : Z -> Z -> Prop.
  Hypothesis ETFIT : GzOpenS.GZERROR_TICKS <= GzFlushPS.GZFLUSH_TICKS.
  Hypothesis LPF : GzipRuntimePinAU.stack_law psegsAUS RATPA LOCPS.
  Hypothesis HERR : @GzErrorCaseStmtSAU.gzerr_case_stmtA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
                      errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS aclientS RESV str_out gz_defrep
                      gz_infrep GZERROR_DEPTH_SA LOCPS (fun _ _ msg _ => msg=None).

  Lemma gzf10_entryA : forall L RNG m st d LB LBL FK ra sp tp fc lo B p g,
    call_preA GZFLUSH_STACK_SA GzFlushPS.GZFLUSH_TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
    repA m (bmapA (DState.d_blocks d) LBL) p g ->
    GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d) LBL) g LBL ->
    mem_inv psegsAUS m /\ stk psegsAUS m lo (bv_unsigned sp)
    /\ lo + 48 <= bv_unsigned sp /\ ATOP <= lo /\ lo <= bv_unsigned sp - GZFLUSH_STACK_SA
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG lo (bv_unsigned sp - lo)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo)
    /\ shbase_ok psegsAUS m /\ gz_fpA RNG p
    /\ (p + 248 <= bv_unsigned sp - 48 \/ bv_unsigned sp <= p)
    /\ (0 <= p /\ p + 248 <= ATOP)
    /\ (forall k, In k (LB ++ LBL) ->
          0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP).
  Proof.
    intros L RNG m st d LB LBL FK ra sp tp fc lo B p g Hpre Hrep HIH.
    eapply GzEntryKitAU.gz_entryA with (D := GZFLUSH_STACK_SA) (K := 48); try eassumption; lia.
  Qed.

  Lemma gzf10_in_blocksA : forall (d : DSA) (LB LBL : list ablk3) (FK : list ablock) (b : N) (k : ablk3),
    bmapA (DState.d_blocks d) LBL b = Some k ->
    In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB LBL FK).
  Proof.
    intros d LB LBL FK b k H. unfold GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map.
    apply in_or_app. right. exact (LibBlkMapA.bmapA_In _ _ _ _ H).
  Qed.

  Lemma gzf10_xwin_offshA : forall (L : alayout) (RNG : footprint) (s : astateA) (m : mem) (d : DSA)
      (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (a : Z),
    AHEAPS L RNG s (GzCallAU.gz_blocksA LB LBL FK) m ->
    GzStateBlkA.blk_isA (bmapA (DState.d_blocks d) LBL) (gz_self g) p 248 ->
    0 <= a < 2 ^ 47 ->
    ~ GzOpenSAU.gz_error_xA (bmapA (DState.d_blocks d) LBL) p g (shadow_of a).
  Proof.
    intros L RNG s m d LB LBL FK p g a AH (kS & HkS & HaS & HnS) Ha.
    intros [Hx | [Hx | (b & _ & (b0 & k & _ & Lk & Hka))]].
    - apply (O_SH L RNG s _ m kS a AH (gzf10_in_blocksA d LB LBL FK _ kS HkS) Ha). lia.
    - apply (O_SH L RNG s _ m kS a AH (gzf10_in_blocksA d LB LBL FK _ kS HkS) Ha). lia.
    - apply (O_SH L RNG s _ m k a AH (gzf10_in_blocksA d LB LBL FK _ k Lk) Ha). exact Hka.
  Qed.

  Lemma gzf10_fold_errA : forall (L : alayout) (RNG RNG' : footprint) (m m2 m3 m' : mem) (st st' : PStateA)
      (d d' : DSA) (LB LBL LBL' : list ablk3) (FK : list ablock) (ra sp tp : word) (fc fc' : bv 32) (lo B p : Z)
      (g : gzst),
    call_preA GZFLUSH_STACK_SA GzFlushPS.GZFLUSH_TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
    repA m (bmapA (DState.d_blocks d) LBL) p g ->
    GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d) LBL) g LBL ->
    chg (bv_unsigned sp - 48) (bv_unsigned sp) m m2 ->
    call_postA GZERROR_DEPTH_SA (Z_to_bv 64 (bv_unsigned sp + -48)) tp L RNG LB LBL FK
      (GzOpenSAU.gz_error_xA (bmapA (DState.d_blocks d) LBL) p g) lo m2 st' d' m3 LBL' fc' B RNG' ->
    chg (bv_unsigned sp - 48) (bv_unsigned sp) m3 m' -> mem_inv psegsAUS m' ->
    stk psegsAUS m' (bv_unsigned sp - 48) (bv_unsigned sp) ->
    call_postA GZFLUSH_STACK_SA sp tp L RNG LB LBL FK (GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) LBL) p g)
      lo m st' d' m' LBL' fc' B RNG'.
  Proof.
    intros L RNG RNG' m m2 m3 m' st st' d d' LB LBL LBL' FK ra sp tp fc fc' lo B p g Hpre Hrep HIH PUSH EPOST POP MI' ST'.
    destruct (gzf10_entryA L RNG m st d LB LBL FK ra sp tp fc lo B p g Hpre Hrep HIH)
      as (MI & ST & LO48 & LOA & LD & FSTK & FIMG & SB & FPA & SEP & (HP0 & HPB) & HB).
    pose proof Hpre as ((AH & _ & _ & _ & SPB & _ & _ & _ & LOP & _ & _ & _ & SZ & SW & _ & _)
                        & (Etp & SP16 & _ & _ & B47 & _)).
    pose proof Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                        & Hs & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hap & _).
    pose proof (@ATOP_lo rc) as ALO. pose proof (@GzDpostSeqAU.atop_hmA rc) as AHM.
    unfold GzCallAU.GZA_PAGE in LOP.
    assert (EK : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp - 48) by (apply gzf10_uz64; lia).
    apply (GzDpostSeqAU.gz_call_post_seqA psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS apresS sched_rep sched_fp rauxv_okA
             sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS aclientS
             AHF L3 L5 RXF SCF RTF GLF L1 SYW ERW TR MO CL CS XO
             GZFLUSH_STACK_SA (GZFLUSH_STACK_SA - 48) GzFlushPS.GZFLUSH_TICKS L RNG m st d LB LBL FK ra sp
             (Z_to_bv 64 (bv_unsigned sp + -48)) tp fc fc' lo B m2 m3 m'
             (GzOpenSAU.gz_error_xA (bmapA (DState.d_blocks d) LBL) p g) _ st' d' LBL' RNG' Hpre).
    - rewrite EK. lia.
    - rewrite EK. lia.
    - lia.
    - rewrite EK. Z.div_mod_to_equations. lia.
    - rewrite EK. exact PUSH.
    - destruct (Z.eq_dec GZERROR_DEPTH_SA (GZFLUSH_STACK_SA - 48)) as [E | NE]; [rewrite <- E; exact EPOST|].
      apply (GzDpostSeqAU.gz_call_post_depthA psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA
               sys_fpA RATPA rt_cellsS glob_shzS aclientS CL CS XO (GZFLUSH_STACK_SA - 48) GZERROR_DEPTH_SA
               (Z_to_bv 64 (bv_unsigned sp + -48)) tp L RNG RNG' LB LBL LBL' FK _ lo B m2 m3 st' d' fc').
      + exact EDPOS.
      + lia.
      + rewrite EK. Z.div_mod_to_equations. lia.
      + rewrite EK. lia.
      + rewrite EK. lia.
      + exact Etp.
      + intros _. rewrite EK.
        replace (bv_unsigned sp - 48 - (GZFLUSH_STACK_SA - 48)) with (bv_unsigned sp - GZFLUSH_STACK_SA) by lia.
        apply (GzDpostSeqAU.shok_chgA psegsAUS (bv_unsigned sp - 48) (bv_unsigned sp) m m2
                 (bv_unsigned sp - GZFLUSH_STACK_SA) (GZFLUSH_STACK_SA - 48 - GZERROR_DEPTH_SA) PUSH);
          [lia | lia | lia | lia | lia |].
        apply (GzDpostSeqAU.shok_sub psegsAUS m (bv_unsigned sp - GZFLUSH_STACK_SA) GZFLUSH_STACK_SA
                 (bv_unsigned sp - GZFLUSH_STACK_SA) (GZFLUSH_STACK_SA - 48 - GZERROR_DEPTH_SA) (conj SZ SW)); lia.
      + exact EPOST.
      + intros a Ha. rewrite EK in Ha. apply (gzf10_xwin_offshA L RNG _ m d LB LBL FK p g a AH Hs). lia.
    - rewrite EK. exact POP.
    - exact MI'.
    - rewrite EK. exact ST'.
    - intros a Ha. exact (FwPf6U.gzf6_xwin_fpA _ p g a Hap Hs Ha).
    - intros a Ha. rewrite EK in Ha. apply (gzf10_xwin_offshA L RNG _ m d LB LBL FK p g a AH Hs). lia.
  Qed.

  Lemma gzf10_whinv_chgA : forall (m m' : mem) (Lm : N -> option ablk3) p g lo sp,
    0 <= p -> p + 248 <= ATOP -> ATOP <= lo -> chg lo sp m m' ->
    whinvA m Lm p g -> whinvA m' Lm p g.
  Proof.
    intros m m' Lm p g lo sp P0 P1 LOA (WM & EQ) (W & HS).
    split; [exact W|]. intros SZ. destruct (HS SZ) as (b & s & k & Hin & Hk & HC).
    exists b, s, k. split; [exact Hin|]. split; [exact Hk|].
    apply (GzLeafKeepAU.rw_cells_agree_wkA m m' (p + 136) _ HC).
    - intros a Ha HW. exact (WM (wa a) HW).
    - intros a Ha. cbn in Ha. pose proof (@ATOP_hi rc) as AHI.
      apply EQ. rewrite wa_unsigned by lia. lia.
  Qed.

  Lemma gzf10_frame_backA : forall Dk (sp_k tp : word) L RNG RNG' LB LBL LBL' FK (Xk : Z -> Prop) lo B (m1 m' : mem)
      st' d' fc' (cs : list cell),
    call_postA Dk sp_k tp L RNG LB LBL FK Xk lo m1 st' d' m' LBL' fc' B RNG' ->
    tp = Z_to_bv 64 RATPA -> ATOP <= bv_unsigned sp_k ->
    bv_unsigned sp_k + Z.of_nat (cells_size cs) <= 2 ^ 47 ->
    (forall a, bv_unsigned sp_k <= a < bv_unsigned sp_k + Z.of_nat (cells_size cs) -> ~ Xk a) ->
    rw_cells psegsAUS m1 (bv_unsigned sp_k) cs -> rw_cells psegsAUS m' (bv_unsigned sp_k) cs.
  Proof.
    intros Dk sp_k tp L RNG RNG' LB LBL LBL' FK Xk lo B m1 m' st' d' fc' cs CP Etp HA H47 HX HC.
    assert (SAME : forall a, bv_unsigned sp_k <= a < bv_unsigned sp_k + Z.of_nat (cells_size cs) ->
              m' (wa a) = m1 (wa a) /\ (wview psegsAUS m1 (wa a) <> None -> wview psegsAUS m' (wa a) <> None)).
    { intros a Ha.
      apply (GzDpostSeqAU.gz_call_post_stk_sameA psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
               errno_addrA sys_fpA rt_cellsS glob_shzS aclientS CL C_ABOVE Dk sp_k tp L RNG RNG' LB LBL LBL' FK
               Xk lo B m1 m' st' d' fc' a CP); [lia | lia | exact (HX a Ha) |].
      intros XS. rewrite Etp in XS. pose proof (XB a XS). lia. }
    apply (GzLeafKeepAU.rw_cells_agree_wkA m1 m' (bv_unsigned sp_k) cs HC).
    - intros a Ha. exact (proj2 (SAME a Ha)).
    - intros a Ha. exact (proj1 (SAME a Ha)).
  Qed.

  Lemma gzf10_bad_flushA : forall (L : alayout) (RNG : footprint)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a1 : word) (F : bvmap 5 word) (fc : bv 32)
      (m : mem) (st : PStateA) (d : DSA) (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (flush lo B : Z)
      (d1 : DSA) (st1 : PStateA) (RNG1 : footprint) (ms1 : machine_state),
    repA m (bmapA (DState.d_blocks d) LBL) p g ->
    GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d) LBL) g LBL ->
    gz_mode g = GZ_WRITE -> gz_have g = 0 -> whinvA m (bmapA (DState.d_blocks d) LBL) p g ->
    call_preA GZFLUSH_STACK_SA GzFlushPS.GZFLUSH_TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
    bv_signed a1 = flush -> gz_s32 flush ->
    ((flush <? 0) || (GzWrite_m.ZW_FINISH <? flush)) = true ->
    (exists m2 : mem,
       munch [(bv_unsigned sp - 48, bv_unsigned sp)] m m2 /\ wmono psegsAUS m m2
       /\ rw_cells psegsAUS m2 (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
       /\ errpostA (Z_to_bv 64 (AddrAUS.f_gzflush + 176)) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp
            (Z_to_bv 64 (p + 120)) (Z_to_bv 64 p) (Z_to_bv 64 (Z.shiftr p 3 + SHB + 15)) (Z_to_bv 64 SHB) a1
            s5 s6 s7 s8 s9 s10 s11 F fc L RNG LB LBL FK lo B p g (bmapA (DState.d_blocks d) LBL) m2 d
            (gz_error_m g Z_OK None None, d1) st1 RNG1 ms1) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG1 (liftAU (fun hk => GzFlushMFacts.K1 (gz_error_m g Z_OK None None) flush hk) d1) st1
      (postK GZFLUSH_STACK_SA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d LB LBL FK lo p g m B) ms1.
  Proof.
    intros L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a1 F fc m st d LB LBL FK p g flush lo B d1 st1 RNG1
      ms1 Hrep HIH MW HV HWI Hpre Ha1 Hs32 FL (m2 & MU & WM & FR & F' & fc' & _ & POST).
    
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftSKitA.zliftS_idleA (ModelA.amallocD RESV) ModelA.afreeD RNG1 _ ZHooksD.G0 _
             (GzWrite_m.ZW_STREAM_ERROR, gz_error_m g Z_OK None None) d1 st1);
      [cbv beta; unfold GzFlushMFacts.K1; rewrite FL; reflexivity |].
    
    destruct (gzf10_entryA L RNG m st d LB LBL FK ra sp tp fc lo B p g Hpre Hrep HIH)
      as (MI & ST & LO48 & LOA & LD & FSTK & FIMG & SB & FPA & SEP & (HP0 & HPB) & HB).
    pose proof Hpre as ((AH & R1 & _ & _ & SPB & _ & _ & _ & LOP & _ & _ & _ & _ & _ & FP0 & _)
                        & (Etp & SP16 & _ & _ & B47 & _ & _ & _ & _ & _ & _ & SPT & _)).
    pose proof (@ATOP_lo rc) as ALO.
    unfold GzCallAU.GZA_PAGE in LOP.
    pose proof POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m3 & LBL'
                        & Ems1 & CP & BK & LK & Hrep3 & HIH3 & LKU).
    pose proof CP as ((FPK & MI3 & STK3 & RX3 & AH3 & R3 & AP & SC3 & EC3 & SR3 & KP3 & RT3 & GL3 & SZ3 & SW3)
                      & XP3 & ND3 & IDS3).
    assert (EK : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (apply gzf10_uz64; lia).
    
    assert (CHG : chg lo (bv_unsigned sp) m m2)
      by (apply (GzEntryKitAU.gz_chg_of_munchA m m2 lo (bv_unsigned sp) 48); [lia | lia | exact MU | exact WM]).
    assert (PUSH : chg (bv_unsigned sp - 48) (bv_unsigned sp) m m2)
      by (apply (GzEntryKitAU.gz_chg_of_munchA m m2 (bv_unsigned sp - 48) (bv_unsigned sp) 48);
          [lia | lia | exact MU | exact WM]).
    
    pose proof (AHF L RNG _ _ m m2 (bv_unsigned sp - 48) (bv_unsigned sp) AH ltac:(unfold GzCallAU.GZA_PAGE; lia)
                  ltac:(lia) PUSH) as AH2.
    assert (Hrep2 : repA m2 (bmapA (DState.d_blocks d) LBL) p g).
    { pose proof CHG as (WM0 & EQ).
      exact (GzLeafStateAU.gzrepA_stk_chg gz_defrep gz_infrep m m2 _ p g (LB ++ LBL) lo (bv_unsigned sp) FDH FIH Hrep
               (GzEntryKitAU.gz_in_heap_appA _ g LB LBL HIH) HB LOA WM0 EQ). }
    assert (HW2 : whinvA m2 (bmapA (DState.d_blocks d) LBL) p g)
      by exact (gzf10_whinv_chgA m m2 _ p g lo (bv_unsigned sp) HP0 HPB LOA CHG HWI).
    
    destruct (FwPf8U.gzf8_whandle_errA AHEAPS apresS sched_fp errno_addrA sys_fpA RATPA aclientS gz_defrep gz_infrep
                CL C_HEAP A_OFFX A_IDEQ L RNG RNG1 _ _ m2 m3 d d1 LB LBL LBL' FK _ tp p g
                Etp HP0 HPB AH2 R1 MW HV Hrep2 HIH HW2 AH3 R3 AP LK LKU Hrep3 HIH3)
      as (MW1 & _ & HV1 & HW1 & _).
    
    assert (FR3 : rw_cells psegsAUS m3 (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { rewrite <- EK.
      apply (gzf10_frame_backA GZERROR_DEPTH_SA (Z_to_bv 64 (bv_unsigned sp + -48)) tp L RNG RNG1 LB LBL LBL' FK _ lo B
               m2 m3 st1 d1 fc' _ CP Etp).
      - rewrite EK. lia.
      - rewrite EK. cbn [cells_size csize]. lia.
      - intros a Ha. rewrite EK in Ha. cbn [cells_size csize] in Ha.
        intros [Hx | [Hx | (b & _ & (b0 & k & _ & Lk & Hka))]]; [lia | lia |].
        assert (INk : In k (LB ++ LBL)) by (apply in_or_app; right; exact (LibBlkMapA.bmapA_In _ _ _ _ Lk)).
        destruct (HB k INk) as (_ & _ & HK). lia.
      - rewrite EK. exact FR. }
    
    assert (FP1 : GzCallAU.gz_fp0A AddrAUS.img_lo AddrAUS.img_hi L RNG1 lo).
    { apply (GzDpostSeqAU.gz_fp0A_fpkA AddrAUS.img_lo AddrAUS.img_hi L RNG RNG1 lo);
        [now vm_compute | now vm_compute | exact LOA | exact FPK | exact FP0]. }
    destruct FP1 as (G1 & _ & G3 & _).
    assert (FSTK1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG1 lo (bv_unsigned sp - lo))
      by (apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub RNG1 lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L - lo)); [exact G1 | lia | lia]).
    unfold gz_s32 in Hs32.
    assert (Hbad : flush < 0 \/ 4 < flush).
    { apply Bool.orb_true_iff in FL. unfold GzWrite_m.ZW_FINISH in FL. destruct FL as [E|E]; apply Z.ltb_lt in E; lia. }
    rewrite EK in STK3.
    
    rewrite Ems1.
    rewrite (ret_pc_even (AddrAUS.f_gzflush + 176) ltac:(lia) ltac:(vm_compute; reflexivity)).
    rewrite (gzf10_word_of_signed a1 flush Ha1).
    apply (GzFlushWalkSAU.gzf_bad_flushA RNG1 _ (Z_to_bv 64 (AddrAUS.f_gzflush + 176)) sp gp tp t0' t1' t2' a0' a1' a2' a3'
             a4' a5' a6' a7' s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' ra s0 s1 s2 s3 s4 F' fc' m3 lo p flush
             ltac:(lia) Hbad FR3 STK3 LO48 LOA ltac:(lia) FSTK1 G3).
    intros STK'. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    
    unfold GzFlushSpecAU.gzflush_postSAK.
    exists t0', t1', t2', a1', (Z_to_bv 64 4), a3', a4', a5', a6', a7', t3', t4', t5', t6', F', fc', m3, LBL'.
    split; [reflexivity|].
    split.
    { apply (gzf10_fold_errA L RNG RNG1 m m2 m3 m3 st st1 d d1 LB LBL LBL' FK ra sp tp fc fc' lo B p g Hpre Hrep HIH PUSH).
      - exact CP.
      - split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono_refl | intros x _; reflexivity].
      - exact MI3.
      - exact (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk_split psegsAUS m3 lo (bv_unsigned sp - 48) (bv_unsigned sp) STK' ltac:(lia))). }
    split.
    { pose proof Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                          & Hs & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hap & _).
      apply (gzf10_bkeep_wideA d d1 LBL _ _ BK). intros a Ha. exact (FwPf6U.gzf6_xwin_fpA _ p g a Hap Hs Ha). }
    split; [exact LK|].
    split; [exact Hrep3|].
    split; [exact HIH3|].
    split.
    { intros HR. rewrite MW1 in HR. unfold GZ_READ, GZ_WRITE in HR. lia. }
    intros _. split; [exact HV1 | exact HW1].
  Qed.

  Lemma gzf12_blks_errA : forall (g : gzst) (b : N),
    In b (gz_blks (gz_error_m g Z_OK None None)) -> In b (GzErrorRun.gz_blks_nomsg g).
  Proof.
    intros g b H.
    change (gz_error_m g Z_OK None None) with (gz_set_errmsg Z_OK GzNoMsg g) in H.
    apply (Permutation_in _ (GzErrorRun.blks_errmsg Z_OK GzNoMsg g)) in H. exact H.
  Qed.

  Lemma gzf12_nomsg_blksA : forall (g : gzst) (b : N),
    In b (GzErrorRun.gz_blks_nomsg g) -> In b (gz_blks g) /\ In b (gz_blks (gz_error_m g Z_OK None None)).
  Proof.
    intros g b H. split.
    - apply (Permutation_in _ (Permutation_sym (GzErrorRun.gz_blks_msg g))). apply in_or_app. right. exact H.
    - change (gz_error_m g Z_OK None None) with (gz_set_errmsg Z_OK GzNoMsg g).
      apply (Permutation_in _ (Permutation_sym (GzErrorRun.blks_errmsg Z_OK GzNoMsg g))). exact H.
  Qed.

  Lemma gzf12_nomsg_not_freedA : forall (g : gzst) (b : N),
    stdpp.base.NoDup (gz_blks g) -> In b (GzErrorRun.gz_blks_nomsg g) -> gz_msg_freed g <> Some b.
  Proof.
    intros g b ND H Hf.
    apply (proj1 (stdpp.base.NoDup_ListNoDup _)) in ND.
    apply (Permutation_NoDup (GzErrorRun.gz_blks_msg g)) in ND.
    unfold gz_msg_freed in Hf. destruct (gz_msg g) as [|bm sm] eqn:EM; [discriminate|].
    try rewrite EM in ND.
    destruct (gz_err g =? Z_MEM_ERROR); [discriminate|]. injection Hf as Ef. subst bm.
    cbn [GzErrorRun.msgblk app] in ND. inversion ND as [|x l NI _]; subst. exact (NI H).
  Qed.

  Lemma gzf12_map_keepA : forall (L : alayout) (RNG' : footprint) (s' : astateA) (m3 : mem) (d d1 : DSA)
      (LB LBL LBL' : list ablk3) (FK : list ablock) (g : gzst) (b : N) (k : ablk3),
    AHEAPS L RNG' s' (GzCallAU.gz_blocksA LB LBL' FK) m3 ->
    LibBlkMapA.lbl_relA (DState.d_blocks d) LBL -> LibBlkMapA.lbl_relA (DState.d_blocks d1) LBL' ->
    GzCallAU.gz_lkeepA d d1 LBL LBL' -> GzOpenSAU.gz_error_lookup_keepA g d d1 ->
    stdpp.base.NoDup (gz_blks g) ->
    GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d1) LBL') (gz_error_m g Z_OK None None) LBL' ->
    In b (GzErrorRun.gz_blks_nomsg g) -> bmapA (DState.d_blocks d) LBL b = Some k ->
    bmapA (DState.d_blocks d1) LBL' b = Some k.
  Proof.
    intros L RNG' s' m3 d d1 LB LBL LBL' FK g b k AH3 R1 R3 LK LKU ND HIH3 Hb Hk.
    pose proof (FwPf6U.gzf6_bmap_lookupA _ _ _ _ Hk R1) as E1.
    assert (E2 : ZHooksD.blk_lookup b (DState.d_blocks d1) = Some (fst (fst k), LibBlkMapA.ab3_size k))
      by (apply LKU; [exact E1 | exact (gzf12_nomsg_not_freedA g b ND Hb)]).
    apply (FwPf6U.gzf6_bmap_keepA AHEAPS A_IDEQ L RNG' s' LB LBL LBL' FK m3 _ _ b k AH3 R1 R3 Hk).
    - rewrite E2, E1. reflexivity.
    - exact (LK b _ k E1 E2 Hk).
    - pose proof HIH3 as (_ & HIN3 & _).
      destruct (HIN3 b (proj2 (gzf12_nomsg_blksA g b Hb))) as (k' & Hk' & _). exists k'. exact Hk'.
  Qed.

  Lemma gzf12_win_inclA : forall (L : alayout) (RNG' : footprint) (s' : astateA) (m3 : mem) (d d1 : DSA)
      (LB LBL LBL' : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (a : Z),
    AHEAPS L RNG' s' (GzCallAU.gz_blocksA LB LBL' FK) m3 ->
    LibBlkMapA.lbl_relA (DState.d_blocks d) LBL -> LibBlkMapA.lbl_relA (DState.d_blocks d1) LBL' ->
    GzCallAU.gz_lkeepA d d1 LBL LBL' -> GzOpenSAU.gz_error_lookup_keepA g d d1 ->
    GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d) LBL) g LBL ->
    GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d1) LBL') (gz_error_m g Z_OK None None) LBL' ->
    GzStateBlkA.gzfpA (bmapA (DState.d_blocks d1) LBL') p (gz_error_m g Z_OK None None) a ->
    GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) LBL) p g a.
  Proof.
    intros L RNG' s' m3 d d1 LB LBL LBL' FK p g a AH3 R1 R3 LK LKU HIH HIH3 [Hs | (b & k & Hb & Hns & Hk & Hka)];
      [left; exact Hs|].
    right. pose proof HIH as (ND & HIN & _).
    pose proof (gzf12_blks_errA g b Hb) as Hnm.
    destruct (HIN b (proj1 (gzf12_nomsg_blksA g b Hnm))) as (k0 & Hk0 & _).
    pose proof (gzf12_map_keepA L RNG' s' m3 d d1 LB LBL LBL' FK g b k0 AH3 R1 R3 LK LKU ND HIH3 Hnm Hk0) as Hk1.
    rewrite Hk1 in Hk. injection Hk as <-.
    exists b, k0. split; [exact (proj1 (gzf12_nomsg_blksA g b Hnm))|].
    split; [| split; [exact Hk0 | exact Hka]].
    intros E. apply Hns. rewrite E. reflexivity.
  Qed.

  Lemma gzf12_fp_offshA : forall (L : alayout) (RNG : footprint) (s : astateA) (m : mem) (d : DSA)
      (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (a : Z),
    AHEAPS L RNG s (GzCallAU.gz_blocksA LB LBL FK) m ->
    GzStateBlkA.blk_isA (bmapA (DState.d_blocks d) LBL) (gz_self g) p 248 -> 0 <= a < 2 ^ 47 ->
    ~ GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) LBL) p g (shadow_of a).
  Proof.
    intros L RNG s m d LB LBL FK p g a AH (kS & HkS & HaS & HnS) Ha [Hx | (b & k & _ & _ & Hk & Hka)].
    - apply (O_SH L RNG s _ m kS a AH (gzf10_in_blocksA d LB LBL FK _ kS HkS) Ha). lia.
    - apply (O_SH L RNG s _ m k a AH (gzf10_in_blocksA d LB LBL FK _ k Hk) Ha). exact Hka.
  Qed.

  Lemma gzf12_blk_offlocA : forall (L : alayout) (RNG : footprint) (s : astateA) (m : mem) (d : DSA)
      (LB LBL : list ablk3) (FK : list ablock) (b : N) (k : ablk3) (a : Z),
    AHEAPS L RNG s (GzCallAU.gz_blocksA LB LBL FK) m -> bmapA (DState.d_blocks d) LBL b = Some k ->
    LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k ->
    ~ GzipRuntimePinAU.region LOCPS (Z_to_bv 64 RATPA) a.
  Proof.
    intros L RNG s m d LB LBL FK b k a AH Hk Ha.
    exact (O_LOC L RNG s _ m (GzCallAU.to_ablockS k) a AH (gzf10_in_blocksA d LB LBL FK b k Hk) Ha).
  Qed.

  Lemma gzf12_xwin_offlocA : forall (L : alayout) (RNG : footprint) (s : astateA) (m : mem) (d : DSA)
      (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (a : Z),
    AHEAPS L RNG s (GzCallAU.gz_blocksA LB LBL FK) m ->
    GzStateBlkA.blk_isA (bmapA (DState.d_blocks d) LBL) (gz_self g) p 248 ->
    GzipRuntimePinAU.region LOCPS (Z_to_bv 64 RATPA) a -> ~ GzOpenSAU.gz_error_xA (bmapA (DState.d_blocks d) LBL) p g a.
  Proof.
    intros L RNG s m d LB LBL FK p g a AH (kS & HkS & HaS & HnS) Fa [Hx | [Hx | (b & _ & (b0 & k & _ & Lk & Hka))]].
    - exact (gzf12_blk_offlocA L RNG s m d LB LBL FK _ kS a AH HkS ltac:(lia) Fa).
    - exact (gzf12_blk_offlocA L RNG s m d LB LBL FK _ kS a AH HkS ltac:(lia) Fa).
    - exact (gzf12_blk_offlocA L RNG s m d LB LBL FK b0 k a AH Lk Hka Fa).
  Qed.

  Lemma gzf12_fp_offlocA : forall (L : alayout) (RNG : footprint) (s : astateA) (m : mem) (d : DSA)
      (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (a : Z),
    AHEAPS L RNG s (GzCallAU.gz_blocksA LB LBL FK) m ->
    GzStateBlkA.blk_isA (bmapA (DState.d_blocks d) LBL) (gz_self g) p 248 ->
    GzipRuntimePinAU.region LOCPS (Z_to_bv 64 RATPA) a -> ~ GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) LBL) p g a.
  Proof.
    intros L RNG s m d LB LBL FK p g a AH (kS & HkS & HaS & HnS) Fa [Hx | (b & k & _ & _ & Hk & Hka)].
    - exact (gzf12_blk_offlocA L RNG s m d LB LBL FK _ kS a AH HkS ltac:(lia) Fa).
    - exact (gzf12_blk_offlocA L RNG s m d LB LBL FK b k a AH Hk Hka Fa).
  Qed.

  Lemma gzf12_post_wideA : forall (D : Z) (sp tp : word) (L : alayout) (RNG RNG' : footprint) (LB LBL LBL' : list ablk3)
      (FK : list ablock) (X Y : Z -> Prop) (lo B : Z) (m m' : mem) (st' : PStateA) (d' : DSA) (fc' : bv 32),
    call_postA D sp tp L RNG LB LBL FK X lo m st' d' m' LBL' fc' B RNG' -> (forall a, X a -> Y a) ->
    call_postA D sp tp L RNG LB LBL FK Y lo m st' d' m' LBL' fc' B RNG'.
  Proof.
    intros D sp tp L RNG RNG' LB LBL LBL' FK X Y lo B m m' st' d' fc'
      ((FPK & MI2 & STK2 & RX2 & AH2 & LR2 & AP2 & SC2 & EC2 & SR2 & KP2 & RT2 & GL2 & SZ2 & SW2) & XP & ND & IDS) XY.
    split; [| exact (conj XP (conj ND IDS))].
    refine (conj FPK (conj MI2 (conj STK2 (conj RX2 (conj AH2 (conj LR2 (conj _ (conj SC2 (conj EC2 (conj SR2
             (conj _ (conj RT2 (conj GL2 (conj SZ2 SW2)))))))))))))).
    - apply (MO _ _ _ _ _ _ _ AP2 (Z.le_refl _)). intros a [Ha | Ha]; [left; exact (XY a Ha) | right; exact Ha].
    - intros k Hk. destruct (KP2 k Hk) as [H | H]; [left; exact H | right; intros a Ha; exact (XY a (H a Ha))].
  Qed.

  Lemma gzf12_err_runA : forall (L : alayout) (RNG RNG1 : footprint) (m m2 m3 : mem) (st st1 : PStateA) (d d1 : DSA)
      (LB LBL LBL' : list ablk3) (FK : list ablock) (ra sp tp s0 s1 s2 s3 s4 : word) (fc fc' : bv 32) (lo B p : Z)
      (g : gzst),
    call_preA GZFLUSH_STACK_SA GzFlushPS.GZFLUSH_TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
    repA m (bmapA (DState.d_blocks d) LBL) p g ->
    GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d) LBL) g LBL ->
    chg (bv_unsigned sp - 48) (bv_unsigned sp) m m2 ->
    call_postA GZERROR_DEPTH_SA (Z_to_bv 64 (bv_unsigned sp + -48)) tp L RNG LB LBL FK
      (GzOpenSAU.gz_error_xA (bmapA (DState.d_blocks d) LBL) p g) lo m2 st1 d1 m3 LBL' fc' B RNG1 ->
    rw_cells psegsAUS m3 (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    call_postA GZFLUSH_STACK_SA sp tp L RNG LB LBL FK (GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) LBL) p g)
      lo m st1 d1 m3 LBL' fc' B RNG1.
  Proof.
    intros L RNG RNG1 m m2 m3 st st1 d d1 LB LBL LBL' FK ra sp tp s0 s1 s2 s3 s4 fc fc' lo B p g Hpre Hrep HIH PUSH
      EPOST FR3.
    pose proof EPOST as ((_ & MI3 & _) & _).
    apply (gzf10_fold_errA L RNG RNG1 m m2 m3 m3 st st1 d d1 LB LBL LBL' FK ra sp tp fc fc' lo B p g Hpre Hrep HIH PUSH
             EPOST).
    - split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono_refl | intros x _; reflexivity].
    - exact MI3.
    - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk_of_rw_cells psegsAUS m3 _ _ FR3) as S3.
      change (Z.of_nat (cells_size [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])) with 48 in S3.
      assert (E : bv_unsigned sp + -48 + 48 = bv_unsigned sp) by lia. rewrite E in S3.
      replace (bv_unsigned sp - 48) with (bv_unsigned sp + -48) by lia. exact S3.
  Qed.

  Lemma gzf12_fpA : forall (L : alayout) (RNG : footprint) (s : astateA) (m : mem) (d : DSA) (LB LBL : list ablk3)
      (FK : list ablock) (p : Z) (g : gzst),
    AHEAPS L RNG s (GzCallAU.gz_blocksA LB LBL FK) m ->
    GzStateBlkA.blk_isA (bmapA (DState.d_blocks d) LBL) (gz_self g) p 248 -> 0 <= p -> gz_fpA RNG p.
  Proof.
    intros L RNG s m d LB LBL FK p g AH (k & Hk & Hka & Hks) P0.
    destruct (L4 _ _ _ _ _ k AH (gzf10_in_blocksA d LB LBL FK _ k Hk)) as (R1 & R2).
    rewrite Hka in R1, R2.
    assert (NL : Z.of_nat (nshz p 248) <= Z.of_nat (nshz p (LibBlkMapA.ab3_size k))).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    unfold gz_fpA. split.
    - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub RNG p (LibBlkMapA.ab3_size k) p 248 R1 (Z.le_refl p)
               ltac:(lia)).
    - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub RNG (shadow_of p) (Z.of_nat (nshz p (LibBlkMapA.ab3_size k)))
               (shadow_of p) (Z.of_nat (nshz p 248)) R2 (Z.le_refl _) ltac:(lia)).
  Qed.

  Lemma gzf12_fold_calleeA : forall (Dc TICKS : Z) (L : alayout) (RNG RNG' : footprint) (m m2 m3 m' : mem)
      (st st' : PStateA) (d d' : DSA) (LB LBL LBL' : list ablk3) (FK : list ablock) (ra sp tp : word) (fc fc' : bv 32)
      (lo B : Z) (Xk X : Z -> Prop),
    0 < Dc -> Dc + 48 <= GZFLUSH_STACK_SA -> Dc mod 8 = 0 ->
    call_preA GZFLUSH_STACK_SA TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
    chg (bv_unsigned sp - 48) (bv_unsigned sp) m m2 ->
    call_postA Dc (Z_to_bv 64 (bv_unsigned sp + -48)) tp L RNG LB LBL FK Xk lo m2 st' d' m3 LBL' fc' B RNG' ->
    chg (bv_unsigned sp - 48) (bv_unsigned sp) m3 m' -> mem_inv psegsAUS m' ->
    stk psegsAUS m' (bv_unsigned sp - 48) (bv_unsigned sp) ->
    (forall a, Xk a -> X a) -> (forall a, 0 <= a < 2 ^ 47 -> ~ Xk (shadow_of a)) ->
    call_postA GZFLUSH_STACK_SA sp tp L RNG LB LBL FK X lo m st' d' m' LBL' fc' B RNG'.
  Proof.
    intros Dc TICKS L RNG RNG' m m2 m3 m' st st' d d' LB LBL LBL' FK ra sp tp fc fc' lo B Xk X DC0 DC1 DC8 Hpre PUSH EPOST
      POP MI' ST' XX XSH.
    pose proof Hpre as ((AH & _ & _ & _ & SPB & SYP & _ & _ & LOP & _ & _ & _ & SZ & SW & _ & _)
                        & (Etp & SP16 & _ & _ & B47 & _)).
    destruct (L1 _ _ _ _ _ _ SYP) as (_ & _ & LD).
    pose proof (@ATOP_lo rc) as ALO. pose proof (@GzDpostSeqAU.atop_hmA rc) as AHM.
    unfold GzCallAU.GZA_PAGE in LOP.
    assert (EK : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp - 48) by (apply gzf10_uz64; lia).
    apply (GzDpostSeqAU.gz_call_post_seqA psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS apresS sched_rep sched_fp rauxv_okA
             sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS aclientS
             AHF L3 L5 RXF SCF RTF GLF L1 SYW ERW TR MO CL CS XO
             GZFLUSH_STACK_SA (GZFLUSH_STACK_SA - 48) TICKS L RNG m st d LB LBL FK ra sp
             (Z_to_bv 64 (bv_unsigned sp + -48)) tp fc fc' lo B m2 m3 m' Xk _ st' d' LBL' RNG' Hpre).
    - rewrite EK. lia.
    - rewrite EK. lia.
    - lia.
    - rewrite EK. Z.div_mod_to_equations. lia.
    - rewrite EK. exact PUSH.
    - destruct (Z.eq_dec Dc (GZFLUSH_STACK_SA - 48)) as [E | NE]; [rewrite <- E; exact EPOST|].
      apply (GzDpostSeqAU.gz_call_post_depthA psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA
               sys_fpA RATPA rt_cellsS glob_shzS aclientS CL CS XO (GZFLUSH_STACK_SA - 48) Dc
               (Z_to_bv 64 (bv_unsigned sp + -48)) tp L RNG RNG' LB LBL LBL' FK _ lo B m2 m3 st' d' fc').
      + exact DC0.
      + lia.
      + rewrite EK. Z.div_mod_to_equations. lia.
      + rewrite EK. lia.
      + rewrite EK. lia.
      + exact Etp.
      + intros _. rewrite EK.
        replace (bv_unsigned sp - 48 - (GZFLUSH_STACK_SA - 48)) with (bv_unsigned sp - GZFLUSH_STACK_SA) by lia.
        apply (GzDpostSeqAU.shok_chgA psegsAUS (bv_unsigned sp - 48) (bv_unsigned sp) m m2
                 (bv_unsigned sp - GZFLUSH_STACK_SA) (GZFLUSH_STACK_SA - 48 - Dc) PUSH);
          [lia | lia | lia | lia | lia |].
        apply (GzDpostSeqAU.shok_sub psegsAUS m (bv_unsigned sp - GZFLUSH_STACK_SA) GZFLUSH_STACK_SA
                 (bv_unsigned sp - GZFLUSH_STACK_SA) (GZFLUSH_STACK_SA - 48 - Dc) (conj SZ SW)); lia.
      + exact EPOST.
      + intros a Ha. rewrite EK in Ha. apply XSH. lia.
    - rewrite EK. exact POP.
    - exact MI'.
    - rewrite EK. exact ST'.
    - exact XX.
    - intros a Ha. rewrite EK in Ha. apply XSH. lia.
  Qed.

  Lemma gzf12_compA : forall (L : alayout) (RNG : footprint)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a1 : word) (F : bvmap 5 word) (fc : bv 32)
      (m : mem) (st : PStateA) (d : DSA) (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (flush lo B : Z)
      (d1 : DSA) (st1 : PStateA) (RNG1 : footprint) (ms1 : machine_state),
    0 < p ->
    repA m (bmapA (DState.d_blocks d) LBL) p g ->
    GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d) LBL) g LBL ->
    gz_mode g = GZ_WRITE -> gz_have g = 0 -> whinvA m (bmapA (DState.d_blocks d) LBL) p g ->
    call_preA GZFLUSH_STACK_SA GzFlushPS.GZFLUSH_TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
    GzipRuntimePinAU.pin psegsAUS LOCPS m tp ->
    bv_signed a1 = flush -> gz_s32 flush ->
    ((flush <? 0) || (GzWrite_m.ZW_FINISH <? flush)) = false -> gz_skip g = 0 ->
    DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
    DState.d_alloc_n d <= DState.d_alloc_n d1 -> DState.d_alloc_n d1 + TCOMP < 2 ^ 31 ->
    (exists m2 : mem,
       munch [(bv_unsigned sp - 48, bv_unsigned sp)] m m2 /\ wmono psegsAUS m m2
       /\ rw_cells psegsAUS m2 (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
       /\ errpostA (Z_to_bv 64 (AddrAUS.f_gzflush + 176)) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp
            (Z_to_bv 64 (p + 120)) (Z_to_bv 64 p) (Z_to_bv 64 (Z.shiftr p 3 + SHB + 15)) (Z_to_bv 64 SHB) a1
            s5 s6 s7 s8 s9 s10 s11 F fc L RNG LB LBL FK lo B p g (bmapA (DState.d_blocks d) LBL) m2 d
            (gz_error_m g Z_OK None None, d1) st1 RNG1 ms1) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG1 (liftAU (fun hk => GzFlushMFacts.K1 (gz_error_m g Z_OK None None) flush hk) d1) st1
      (postK GZFLUSH_STACK_SA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d LB LBL FK lo p g m B) ms1.
  Proof.
    intros L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a1 F fc m st d LB LBL FK p g flush lo B d1 st1 RNG1
      ms1 Hp Hrep HIH MW HV HWI Hpre LP Ha1 Hs32 FL SK DS1 DC1 DA1 DT1 (m2 & MU & WM & FR & F' & fc' & _ & POST).
    
    destruct (gzf10_entryA L RNG m st d LB LBL FK ra sp tp fc lo B p g Hpre Hrep HIH)
      as (MI & ST & LO48 & LOA & LD & FSTK & FIMG & SB & FPA & SEP & (HP0 & HPB) & HB).
    pose proof Hpre as ((AH & R1 & _ & _ & SPB & _ & _ & _ & LOP & _ & _ & _ & _ & _ & FP0 & _)
                        & (Etp & SP16 & RA2 & _ & B47 & _ & _ & AN0 & _ & _ & IDS0 & SPT & _)).
    pose proof Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                        & Hs & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hap & _).
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    unfold GzCallAU.GZA_PAGE in LOP.
    pose proof POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m3 & LBL'
                        & Ems1 & CP & BK & LK & Hrep3 & HIH3 & LKU).
    pose proof CP as ((FPK & MI3 & STK3 & RX3 & AH3 & R3 & AP & SC3 & EC3 & SR3 & KP3 & RT3 & GL3 & SZ3 & SW3)
                      & XP3 & ND3 & IDS3).
    assert (EK : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (apply gzf10_uz64; lia).
    assert (CHG : chg lo (bv_unsigned sp) m m2)
      by (apply (GzEntryKitAU.gz_chg_of_munchA m m2 lo (bv_unsigned sp) 48); [lia | lia | exact MU | exact WM]).
    assert (PUSH : chg (bv_unsigned sp - 48) (bv_unsigned sp) m m2)
      by (apply (GzEntryKitAU.gz_chg_of_munchA m m2 (bv_unsigned sp - 48) (bv_unsigned sp) 48);
          [lia | lia | exact MU | exact WM]).
    pose proof (AHF L RNG _ _ m m2 (bv_unsigned sp - 48) (bv_unsigned sp) AH ltac:(unfold GzCallAU.GZA_PAGE; lia)
                  ltac:(lia) PUSH) as AH2.
    assert (Hrep2 : repA m2 (bmapA (DState.d_blocks d) LBL) p g).
    { pose proof CHG as (WM0 & EQ).
      exact (GzLeafStateAU.gzrepA_stk_chg gz_defrep gz_infrep m m2 _ p g (LB ++ LBL) lo (bv_unsigned sp) FDH FIH Hrep
               (GzEntryKitAU.gz_in_heap_appA _ g LB LBL HIH) HB LOA WM0 EQ). }
    assert (HW2 : whinvA m2 (bmapA (DState.d_blocks d) LBL) p g)
      by exact (gzf10_whinv_chgA m m2 _ p g lo (bv_unsigned sp) HP0 HPB LOA CHG HWI).
    destruct (FwPf8U.gzf8_whandle_errA AHEAPS apresS sched_fp errno_addrA sys_fpA RATPA aclientS gz_defrep gz_infrep
                CL C_HEAP A_OFFX A_IDEQ L RNG RNG1 _ _ m2 m3 d d1 LB LBL LBL' FK _ tp p g
                Etp HP0 HPB AH2 R1 MW HV Hrep2 HIH HW2 AH3 R3 AP LK LKU Hrep3 HIH3)
      as (MW1 & _ & HV1 & HW1 & _).
    assert (FR3 : rw_cells psegsAUS m3 (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { rewrite <- EK.
      apply (gzf10_frame_backA GZERROR_DEPTH_SA (Z_to_bv 64 (bv_unsigned sp + -48)) tp L RNG RNG1 LB LBL LBL' FK _ lo B
               m2 m3 st1 d1 fc' _ CP Etp).
      - rewrite EK. lia.
      - rewrite EK. cbn [cells_size csize]. lia.
      - intros a Ha. rewrite EK in Ha. cbn [cells_size csize] in Ha.
        intros [Hx | [Hx | (b & _ & (b0 & k & _ & Lk & Hka))]]; [lia | lia |].
        assert (INk : In k (LB ++ LBL)) by (apply in_or_app; right; exact (LibBlkMapA.bmapA_In _ _ _ _ Lk)).
        destruct (HB k INk) as (_ & _ & HK). lia.
      - rewrite EK. exact FR. }
    
    pose proof (gzf12_err_runA L RNG RNG1 m m2 m3 st st1 d d1 LB LBL LBL' FK ra sp tp s0 s1 s2 s3 s4 fc fc' lo B p g
                  Hpre Hrep HIH PUSH CP FR3) as RUN1.
    
    assert (I0 : AddrAUS.img_lo <= AddrAUS.img_hi) by now vm_compute.
    assert (I1 : AddrAUS.img_hi <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI) by now vm_compute.
    assert (T8 : TCOMP = 8) by reflexivity.
    assert (HXL : forall a, GzipRuntimePinAU.region LOCPS tp a ->
                    ~ GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) LBL) p g a)
      by (intros a Fa; rewrite Etp in Fa; exact (gzf12_fp_offlocA L RNG _ m d LB LBL FK p g a AH Hs Fa)).
    destruct (@PinnedSequenceAU.gz_call_pre_nextA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS apresS sched_rep sched_fp
                rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS
                aresv_okS LOCPS L1 N_SYS N_ERRNO P_APRES P_XSYS Z_ERRNO I0 I1
                GZFLUSH_STACK_SA GzFlushPS.GZFLUSH_TICKS GZFLUSH_STACK_SA TCOMP L RNG RNG1 m st d LB LBL FK ra ra sp tp fc
                lo B _ st1 d1 m3 LBL' fc' Hpre LP RUN1 HXL ltac:(lia) RA2 DS1 DC1 DA1 DT1) as [PREC LP3].
    assert (PREK : call_preA CDEP TCOMP L RNG1 m3 st1 d1 LB LBL' FK (Z_to_bv 64 (AddrAUS.f_gzflush + 256))
                     (Z_to_bv 64 (bv_unsigned sp + -48)) tp fc' lo B).
    { eapply (GzDpostSeqAU.gz_call_pre_pushA psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA sys_preA
                errno_preA sys_cellsA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS HPF L1 P_SYS P_ERRNO
                GZFLUSH_STACK_SA TCOMP CDEP TCOMP L RNG1 m3 m3 st1 d1 LB LBL' FK
                ra _ sp tp fc' (bv_unsigned sp + -48) lo B PREC).
      - lia.
      - lia.
      - lia.
      - lia.
      - replace (bv_unsigned sp - (bv_unsigned sp + -48)) with 48 by lia. reflexivity.
      - lia.
      - vm_compute. reflexivity.
      - split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono_refl | intros x _; reflexivity].
      - exact MI3.
      - rewrite EK in STK3. exact STK3. }
    
    pose proof HW1 as (W1 & _).
    assert (HF : 0 <= flush <= 4).
    { apply Bool.orb_false_iff in FL. destruct FL as [E1 E2]. apply Z.ltb_ge in E1. apply Z.ltb_ge in E2.
      unfold GzWrite_m.ZW_FINISH in E2. lia. }
    assert (SKe : (gz_skip (gz_error_m g Z_OK None None) =? 0) = true) by (apply Z.eqb_eq; exact SK).
    assert (SW1 : SysState.sys_wf (ZHooksS.gs_sys (ZHooksS.gs0 d1))) by exact (SYSWF _ _ SC3).
    destruct (GzCompRunPf.comp_x_full (gz_error_m g Z_OK None None) flush W1 ltac:(lia) (ZHooksS.gs0 d1) SW1)
      as (ac & ghc & esc & Ec & Lc & Sc & Cc & EVc & Tc & Kc & _ & _ & _ & _).
    
    pose proof (gzf10_word_of_signed a1 flush Ha1) as Ea1. rewrite Ea1 in Ha1.
    rewrite Ems1.
    rewrite (ret_pc_even (AddrAUS.f_gzflush + 176) ltac:(lia) ltac:(vm_compute; reflexivity)).
    rewrite Ea1.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftDexitA.zliftS_then_dA (ModelA.amallocD RESV) ModelA.afreeD RNG1 _ _ ZHooksD.G0
              (fun hk => GzFlushMFacts.K1 (gz_error_m g Z_OK None None) flush hk)
              (fun hk => GzWrite_m.gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m (gz_error_m g Z_OK None None) []
                           flush)
              (fun pr => GzFlushMFacts.KC (fst pr) (ZHooksS.hooksS ZHooksD.G0) (snd pr))
              (fun rg : Z * gzst * list Z => let '(_, g3, _) := rg in (gz_err g3, g3)) d1 st1 _ _ _).
    - cbv beta. rewrite (GzFlushMFacts.K1_skip0 (gz_error_m g Z_OK None None) flush (ZHooksS.gs0 d1) FL SKe).
      rewrite (GzFlushMFacts.comp_tail_eq (gz_error_m g Z_OK None None) flush (ZHooksS.gs0 d1) ac ghc Ec). reflexivity.
    - intros [[r3 g3] e3] gh. reflexivity.
    - 
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftTblA.zliftS_tblA (ModelA.amallocD RESV) ModelA.afreeD RNG1 _ ZHooksD.G0
                (fun hk => GzWrite_m.gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m
                             (gz_error_m g Z_OK None None) [] flush)
                d1 ac ghc st1 _ _ Ec).
      pose proof Hrep3 as (pa3 & ma3 & ia3 & oa3 & nx3 & st3 & jk3 & hw3 & ef3 & rs3 & fn3 & ni3 & no3 & ao3 & pad13 & pad23
                           & zr13 & zr23 & Hs3 & Hc3 & _ & _ & _ & _ & _ & _ & _ & _ & _ & BLK3).
      assert (CS0 : rw_cells psegsAUS m3 (p + 112) [C8 (Z_to_bv 64 (gz_skip (gz_error_m g Z_OK None None)))])
        by exact (GzqRepCellsP.rw_cells_slice psegsAUS m3 p _ 22 1 Hc3).
      assert (SK1 : gz_skip (gz_error_m g Z_OK None None) = 0) by exact SK.
      rewrite SK1 in CS0.
      assert (FP1 : GzCallAU.gz_fp0A AddrAUS.img_lo AddrAUS.img_hi L RNG1 lo).
      { apply (GzDpostSeqAU.gz_fp0A_fpkA AddrAUS.img_lo AddrAUS.img_hi L RNG RNG1 lo);
          [now vm_compute | now vm_compute | exact LOA | exact FPK | exact FP0]. }
      destruct FP1 as (G1 & _ & G3 & _).
      assert (FSTK1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG1 lo (bv_unsigned sp - lo))
        by (apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub RNG1 lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L - lo)); [exact G1 | lia | lia]).
      apply gzf12_prefixA.
      apply (GzFlushWalkSAU.gzf_to_compA RNG1 _ (Z_to_bv 64 (AddrAUS.f_gzflush + 176)) sp gp tp t0' t1' t2' a0' a1' a2' a3'
               a4' a5' a6' a7' s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' F' fc' m3 lo p flush
               Hp ltac:(lia) HF CS0 LO48 LOA ltac:(lia) FSTK1 G3 BLK3 (gzf12_fpA L RNG1 _ m3 d1 LB LBL' FK p _ AH3 Hs3 HP0)).
      intros a2'' a3''. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      exact (HCOMP (Z_to_bv 64 (AddrAUS.f_gzflush + 256)) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0' t1' t2'
               (Z_to_bv 64 (p + 120)) (Z_to_bv 64 p) (Z_to_bv 64 p) (Z_to_bv 64 flush) a2'' a3'' a4' a5' a6' a7'
               (Z_to_bv 64 (Z.shiftr p 3 + SHB + 15)) (Z_to_bv 64 SHB) (Z_to_bv 64 flush) s5 s6 s7 s8 s9 s10 s11
               t3' t4' t5' t6' F' fc' m3 L RNG1 st1 d1 LB LBL' FK p (gz_error_m g Z_OK None None) flush [] lo B
               (gzf10_uz64 p ltac:(lia)) Ha1 ltac:(lia)
               (conj MW1 (conj Hrep3 (conj HV1 (conj (GzCallAU.gz_whinv_c_ofA psegsAUS m3 _ p _ HW1) HIH3))))
               (fun a E H => False_ind _ (gzf12_wok_gpat0 _ a (proj1 W1) E H))
               (fun _ => eq_refl)
               (gzf12_size0_areqA _ (proj1 W1)) (fun a E H => False_ind _ (gzf12_wok_gpat0 _ a (proj1 W1) E H)) LP3 PREK).
    - 
      intros [[r3 g3] e3] gc Erun d3 st3 RNG3 ms3 [HQ TB] DS3 DC3 DA3.
      destruct HQ as (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6''
                      & F'' & fc'' & m4 & LBL'' & Ems3 & CP4 & BK4 & LK4 & (WHC4 & _ & WHT & _)).
      destruct (WHT (conj MW1 (conj Hrep3 (conj HV1 (conj HW1 HIH3))))) as (MW4 & Hrep4 & HV4 & HW4 & HIH4).
      pose proof CP4 as ((FPK4 & MI4 & STK4 & RX4 & AH4 & R4 & AP4 & SC4 & EC4 & SR4 & KP4 & RT4 & GL4 & SZ4 & SW4)
                         & XP4 & ND4 & IDS4).
      
      assert (FR4 : rw_cells psegsAUS m4 (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
      { rewrite <- EK.
        apply (gzf10_frame_backA CDEP (Z_to_bv 64 (bv_unsigned sp + -48)) tp L RNG1 RNG3 LB LBL' LBL'' FK _ lo B
                 m3 m4 st3 d3 fc'' _ CP4 Etp).
        - rewrite EK. lia.
        - rewrite EK. cbn [cells_size csize]. lia.
        - intros a Ha. rewrite EK in Ha. cbn [cells_size csize] in Ha.
          intros [Hx | (b & k & _ & _ & Hk & Hka)]; [lia |].
          assert (KB : LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP)
            by exact (proj2 (proj2 (L3 _ _ _ _ _ _ AH3 (gzf10_in_blocksA d1 LB LBL' FK b k Hk)))).
          lia.
        - rewrite EK. exact FR3. }
      
      assert (FP3 : GzCallAU.gz_fp0A AddrAUS.img_lo AddrAUS.img_hi L RNG3 lo).
      { apply (GzDpostSeqAU.gz_fp0A_fpkA AddrAUS.img_lo AddrAUS.img_hi L RNG1 RNG3 lo);
          [now vm_compute | now vm_compute | exact LOA | exact FPK4 |].
        apply (GzDpostSeqAU.gz_fp0A_fpkA AddrAUS.img_lo AddrAUS.img_hi L RNG RNG1 lo);
          [now vm_compute | now vm_compute | exact LOA | exact FPK | exact FP0]. }
      destruct FP3 as (H1 & _ & H3 & _).
      assert (FSTK3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG3 lo (bv_unsigned sp - lo))
        by (apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub RNG3 lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L - lo)); [exact H1 | lia | lia]).
      pose proof Hrep4 as (pa4 & ma4 & ia4 & oa4 & nx4 & st4 & jk4 & hw4 & ef4 & rs4 & fn4 & ni4 & no4 & ao4 & pad14 & pad24
                           & zr14 & zr24 & Hs4 & Hc4 & _ & _ & _ & _ & Hrg4 & _ & _ & _ & _ & BLK4).
      assert (CE4 : rw_cells psegsAUS m4 (p + 120) [C4 (Z_to_bv 64 (gz_err g3))])
        by exact (GzqRepCellsP.rw_cells_slice psegsAUS m4 p _ 23 1 Hc4).
      assert (ES4 : - 2 ^ 31 <= gz_err g3 < 2 ^ 31) by (unfold gz_ranges, gz_s32 in Hrg4; tauto).
      rewrite EK in STK4.
      rewrite Ems3.
      rewrite (ret_pc_even (AddrAUS.f_gzflush + 256) ltac:(lia) ltac:(vm_compute; reflexivity)).
      apply (GzFlushWalkSAU.gzf_tailA RNG3 _ (Z_to_bv 64 (AddrAUS.f_gzflush + 256)) sp gp tp t0'' t1'' t2'' (Z_to_bv 64 r3)
               a1'' a2'' a3'' a4'' a5'' a6'' a7'' s5 s6 s7 s8 s9 s10 s11 t3'' t4'' t5'' t6'' (Z_to_bv 64 flush)
               ra s0 s1 s2 s3 s4 F'' fc'' m4 lo p (gz_err g3)
               Hp ltac:(lia) ES4 CE4 FR4 STK4 LO48 LOA ltac:(lia) FSTK3 H3 BLK4
               (gzf12_fpA L RNG3 _ m4 d3 LB LBL'' FK p _ AH4 Hs4 HP0)).
      intros STK'. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      
      unfold GzFlushSpecAU.gzflush_postSAK.
      exists t0'', t1'', t2'', a1'', a2'', a3'', a4'', a5'', a6'', a7'', t3'', t4'', t5'', t6'', F'', fc'', m4, LBL''.
      split; [reflexivity|].
      pose proof Hrep3 as (pa3 & ma3 & ia3 & oa3 & nx3 & st3' & jk3 & hw3 & ef3 & rs3 & fn3 & ni3 & no3 & ao3 & pad13 & pad23
                           & zr13 & zr23 & Hs3 & _).
      
      assert (RUN2 : call_postA GZFLUSH_STACK_SA sp tp L RNG1 LB LBL' FK (GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) LBL) p g)
                       lo m3 st3 d3 m4 LBL'' fc'' B RNG3).
      { apply (gzf12_fold_calleeA CDEP TCOMP L RNG1 RNG3 m3 m3 m4 m4 st1 st3 d1 d3 LB LBL' LBL'' FK ra sp tp fc' fc'' lo B
                 (GzStateBlkA.gzfpA (bmapA (DState.d_blocks d1) LBL') p (gz_error_m g Z_OK None None)) _
                 (proj1 CDFIT) (proj1 (proj2 CDFIT)) (proj2 (proj2 CDFIT)) PREC).
        - split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono_refl | intros x _; reflexivity].
        - exact CP4.
        - split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono_refl | intros x _; reflexivity].
        - exact MI4.
        - exact (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk_split psegsAUS m4 lo (bv_unsigned sp - 48) (bv_unsigned sp) STK' ltac:(lia))).
        - intros a Ha. exact (gzf12_win_inclA L RNG1 _ m3 d d1 LB LBL LBL' FK p g a AH3 R1 R3 LK LKU HIH HIH3 Ha).
        - intros a Ha. exact (gzf12_fp_offshA L RNG1 _ m3 d1 LB LBL' FK p _ a AH3 Hs3 Ha). }
      split.
      { apply (gzf12_post_wideA GZFLUSH_STACK_SA sp tp L RNG RNG3 LB LBL LBL'' FK _ _ lo B m m4 st3 d3 fc''
                 (@GzDpostSeqAU.gz_call_post_transA rc psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
                    errno_addrA sys_fpA rt_cellsS glob_shzS TR MO A_LIST GZFLUSH_STACK_SA sp tp L RNG RNG1 RNG3
                    LB LBL LBL' LBL'' FK _ _ lo B m m3 m4 st1 st3 d1 d3 fc' fc'' RUN1 RUN2)).
        intros a [Ha | Ha]; exact Ha. }
      split.
      { apply (GzKeepTransAU.gz_bkeep_transA d d1 d3 LBL LBL' _ _ _ BK BK4 KP3).
        - intros a Ha. exact (FwPf6U.gzf6_xwin_fpA _ p g a Hap Hs Ha).
        - intros a Ha. exact (gzf12_win_inclA L RNG1 _ m3 d d1 LB LBL LBL' FK p g a AH3 R1 R3 LK LKU HIH HIH3 Ha). }
      split.
      { apply (GzKeepTransAU.gz_lkeep_transA AHEAPS A_IDEQ d d1 d3 LBL LBL' LBL'' LB FK L RNG1 _ m3 LK LK4 R1 R3 AH3).
        apply (GzKeepTransAU.gz_mid_lookupA d d1 d3 (ZHooksS.gs_log ghc) (DState.d_alloc_n d) (DState.d_alloc_n d1)
                 (DState.d_alloc_n d1 + 8) IDS0 DA1 ND3 TB).
        intros x req HZ. rewrite Lc in HZ. cbn [ZHooksS.gs_log ZHooksS.gs0 app] in HZ. rewrite app_nil_r in HZ.
        apply (proj2 (in_rev esc (ZHooksD.ZA x req))) in HZ.
        pose proof (FwPf11M.fa_in_granted esc x req HZ) as HG.
        cbn [ZHooksS.gs_tick ZHooksS.gs0] in EVc.
        split.
        - exact (GzFlushMFacts.fl_granted_ge esc (DState.d_alloc_n d1) [] (gz_blks (gz_error_m g Z_OK None None)) x
                   ltac:(lia) ltac:(lia) EVc HG).
        - pose proof (FwPf11M.fa_granted_lt esc (DState.d_alloc_n d1) [] (gz_blks (gz_error_m g Z_OK None None)) x
                        ltac:(lia) ltac:(lia) EVc HG). lia. }
      split; [exact Hrep4|].
      split; [exact HIH4|].
      split.
      { intros HR. rewrite MW4 in HR. unfold GZ_READ, GZ_WRITE in HR. lia. }
      intros _. split; [exact HV4 | exact HW4].
  Qed.

  Lemma gzf13_comp_restA : forall (L : alayout) (RNG RNGk : footprint)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc fck : bv 32)
      (m mk : mem) (st sk : PStateA) (d dk : DSA) (LB LBL LBLk : list ablk3) (FK : list ablock) (p : Z) (g gk : gzst)
      (flush lo B : Z) (t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 : word) (Fk : bvmap 5 word) (ms : machine_state),
    0 < p ->
    repA m (bmapA (DState.d_blocks d) LBL) p g ->
    GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d) LBL) g LBL ->
    call_preA GZFLUSH_STACK_SA GzFlushPS.GZFLUSH_TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
    GzipRuntimePinAU.pin psegsAUS LOCPS m tp ->
    call_postA GZFLUSH_STACK_SA sp tp L RNG LB LBL FK (GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) LBL) p g)
      lo m sk dk mk LBLk fck B RNGk ->
    rw_cells psegsAUS mk (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    gz_mode gk = GZ_WRITE -> repA mk (bmapA (DState.d_blocks dk) LBLk) p gk -> gz_have gk = 0 ->
    whinvA mk (bmapA (DState.d_blocks dk) LBLk) p gk ->
    GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks dk) LBLk) gk LBLk ->
    GzCallAU.gz_bkeepA d dk LBL (GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) LBL) p g) ->
    GzCallAU.gz_lkeepA d dk LBL LBLk ->
    gz_self gk = gz_self g ->
    (forall b, In b (gz_blks gk) -> In b (gz_blks g) \/ DState.d_alloc_n d <= Z.of_N b) ->
    DState.d_sched32 dk = DState.d_sched32 d -> DState.d_cfg dk = DState.d_cfg d ->
    DState.d_alloc_n d <= DState.d_alloc_n dk -> DState.d_alloc_n dk + TCOMP < 2 ^ 31 ->
    0 <= flush <= 4 -> bv_signed (Z_to_bv 64 flush) = flush ->
    (forall Q, (forall a2' a3' : word,
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAUS RNGk Q
         (MS (mkR (Z_to_bv 64 (AddrAUS.f_gzflush + 256)) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2
                  (Z_to_bv 64 (p + 120)) (Z_to_bv 64 p) (Z_to_bv 64 p) (Z_to_bv 64 flush) a2' a3' a4 a5 a6 a7
                  (Z_to_bv 64 (Z.shiftr p 3 + SHB + 15)) (Z_to_bv 64 SHB) (Z_to_bv 64 flush)
                  s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             Fk (Z_to_bv 64 AddrAUS.f_gz_comp) fck None mk (seg_rom psegsAUS))) ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAUS RNGk Q ms) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNGk
      (liftAU (fun hk => ZIface.sbind (GzWrite_m.gz_comp_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m gk flush)
                          (fun p3 => let '(_, g3) := p3 in ZIface.sret (gz_err g3, g3))) dk) sk
      (postK GZFLUSH_STACK_SA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d LB LBL FK lo p g m B) ms.
  Proof.
    intros L RNG RNGk ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc fck m mk st sk d dk LB LBL LBLk FK p g gk flush
      lo B t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 Fk ms Hp Hrep HIH Hpre LP RUNk FRk MWk Hrepk HVk HWk HIHk BKk LKk SELFk
      NEWk DSk DCk DAk DTk HF HSF WALK.
    destruct (gzf10_entryA L RNG m st d LB LBL FK ra sp tp fc lo B p g Hpre Hrep HIH)
      as (MI & ST & LO48 & LOA & LD & FSTK & FIMG & SB & FPA & SEP & (HP0 & HPB) & HB).
    pose proof Hpre as ((AH & R1 & ND0 & _ & SPB & _ & _ & _ & LOP & _ & _ & _ & _ & _ & FP0 & _)
                        & (Etp & SP16 & RA2 & _ & B47 & _ & _ & AN0 & _ & _ & IDS0 & SPT & _)).
    pose proof Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                        & Hs & _).
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    unfold GzCallAU.GZA_PAGE in LOP.
    pose proof RUNk as ((FPKk & MIk & STKk & RXk & AHk & Rk & APk & SCk & ECk & SRk & KPk & RTk & GLk & SZk & SWk)
                        & XPk & NDk & IDSk).
    pose proof Hrepk as (pak & mak & iak & oak & nxk & stk0 & jkk & hwk & efk & rsk & fnk & nik & nok & aok & pad1k & pad2k
                         & zr1k & zr2k & Hsk & _).
    assert (EK : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (apply gzf10_uz64; lia).
    assert (T8 : TCOMP = 8) by reflexivity.
    
    assert (I0 : AddrAUS.img_lo <= AddrAUS.img_hi) by now vm_compute.
    assert (I1 : AddrAUS.img_hi <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI) by now vm_compute.
    assert (HXL : forall a, GzipRuntimePinAU.region LOCPS tp a ->
                    ~ GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) LBL) p g a)
      by (intros a Fa; rewrite Etp in Fa; exact (gzf12_fp_offlocA L RNG _ m d LB LBL FK p g a AH Hs Fa)).
    destruct (@PinnedSequenceAU.gz_call_pre_nextA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS apresS sched_rep sched_fp
                rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS
                aresv_okS LOCPS L1 N_SYS N_ERRNO P_APRES P_XSYS Z_ERRNO I0 I1
                GZFLUSH_STACK_SA GzFlushPS.GZFLUSH_TICKS GZFLUSH_STACK_SA TCOMP L RNG RNGk m st d LB LBL FK ra ra sp tp fc
                lo B _ sk dk mk LBLk fck Hpre LP RUNk HXL ltac:(lia) RA2 DSk DCk DAk DTk) as [PREC LPk].
    assert (PREK : call_preA CDEP TCOMP L RNGk mk sk dk LB LBLk FK (Z_to_bv 64 (AddrAUS.f_gzflush + 256))
                     (Z_to_bv 64 (bv_unsigned sp + -48)) tp fck lo B).
    { eapply (GzDpostSeqAU.gz_call_pre_pushA psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA sys_preA
                errno_preA sys_cellsA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS HPF L1 P_SYS P_ERRNO
                GZFLUSH_STACK_SA TCOMP CDEP TCOMP L RNGk mk mk sk dk LB LBLk FK
                ra _ sp tp fck (bv_unsigned sp + -48) lo B PREC).
      - lia.
      - lia.
      - lia.
      - lia.
      - replace (bv_unsigned sp - (bv_unsigned sp + -48)) with 48 by lia. reflexivity.
      - lia.
      - vm_compute. reflexivity.
      - split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono_refl | intros x _; reflexivity].
      - exact MIk.
      - replace (bv_unsigned sp + -48) with (bv_unsigned sp - 48) by lia.
        exact (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk_split psegsAUS mk lo (bv_unsigned sp - 48) (bv_unsigned sp) STKk ltac:(lia))). }
    
    assert (WP : forall a, GzStateBlkA.gzfpA (bmapA (DState.d_blocks dk) LBLk) p gk a ->
                   GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) LBL) p g a
                   \/ ~ aclientS (GzCallAU.gz_blocksA LB LBL FK) (bv_unsigned sp) a).
    { intros a Ha.
      exact (@GzPostFoldAU.gz_win_premiseA rc AHEAPS aclientS A_FPK A_FRESH A_FKAP L3 L L RNG RNGk _ _ d dk LB LBL LBLk FK
               m mk p g gk (GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) LBL) p g)
               (GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) LBL) p g) (bv_unsigned sp)
               AH AHk R1 ND0 Rk NDk KPk BKk IDS0 SELFk NEWk (fun a H => H) (fun a H => H) ltac:(lia) a Ha). }
    
    pose proof HWk as (W1 & _).
    assert (SW1 : SysState.sys_wf (ZHooksS.gs_sys (ZHooksS.gs0 dk))) by exact (SYSWF _ _ SCk).
    destruct (GzCompRunPf.comp_x_full gk flush W1 ltac:(lia) (ZHooksS.gs0 dk) SW1)
      as (ac & ghc & esc & Ec & Lc & Sc & Cc & EVc & Tc & Kc & _ & _ & _ & _).
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftDexitA.zliftS_then_dA (ModelA.amallocD RESV) ModelA.afreeD RNGk _ _ ZHooksD.G0
              (fun hk => ZIface.sbind (GzWrite_m.gz_comp_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m gk flush)
                           (fun p3 => let '(_, g3) := p3 in ZIface.sret (gz_err g3, g3)))
              (fun hk => GzWrite_m.gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m gk [] flush)
              (fun pr => GzFlushMFacts.KC (fst pr) (ZHooksS.hooksS ZHooksD.G0) (snd pr))
              (fun rg : Z * gzst * list Z => let '(_, g3, _) := rg in (gz_err g3, g3)) dk sk _ _ _).
    - cbv beta.
      rewrite (GzFlushMFacts.comp_tail_eq gk flush (ZHooksS.gs0 dk) ac ghc Ec). reflexivity.
    - intros [[r3 g3] e3] gh. reflexivity.
    - 
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftTblA.zliftS_tblA (ModelA.amallocD RESV) ModelA.afreeD RNGk _ ZHooksD.G0
                (fun hk => GzWrite_m.gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m gk [] flush)
                dk ac ghc sk _ _ Ec).
      apply gzf12_prefixA.
      apply WALK.
      intros a2'' a3''. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      exact (HCOMP (Z_to_bv 64 (AddrAUS.f_gzflush + 256)) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2
               (Z_to_bv 64 (p + 120)) (Z_to_bv 64 p) (Z_to_bv 64 p) (Z_to_bv 64 flush) a2'' a3'' a4 a5 a6 a7
               (Z_to_bv 64 (Z.shiftr p 3 + SHB + 15)) (Z_to_bv 64 SHB) (Z_to_bv 64 flush) s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6 Fk fck mk L RNGk sk dk LB LBLk FK p gk flush [] lo B
               (gzf10_uz64 p ltac:(lia)) HSF ltac:(lia)
               (conj MWk (conj Hrepk (conj HVk (conj (GzCallAU.gz_whinv_c_ofA psegsAUS mk _ p _ HWk) HIHk))))
               (fun a E H => False_ind _ (gzf12_wok_gpat0 _ a (proj1 W1) E H))
               (fun _ => eq_refl)
               (gzf12_size0_areqA _ (proj1 W1)) (fun a E H => False_ind _ (gzf12_wok_gpat0 _ a (proj1 W1) E H)) LPk PREK).
    - 
      intros [[r3 g3] e3] gc Erun d3 st3 RNG3 ms3 [HQ TB] DS3 DC3 DA3.
      destruct HQ as (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6''
                      & F'' & fc3 & m4 & LBL'' & Ems3 & CP4 & BK4 & LK4 & (WHC4 & _ & WHT & _)).
      destruct (WHT (conj MWk (conj Hrepk (conj HVk (conj HWk HIHk))))) as (MW4 & Hrep4 & HV4 & HW4 & HIH4).
      pose proof CP4 as ((FPK4 & MI4 & STK4 & RX4 & AH4 & R4 & AP4 & SC4 & EC4 & SR4 & KP4 & RT4 & GL4 & SZ4 & SW4)
                         & XP4 & ND4 & IDS4).
      
      assert (FR4 : rw_cells psegsAUS m4 (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
      { rewrite <- EK.
        apply (gzf10_frame_backA CDEP (Z_to_bv 64 (bv_unsigned sp + -48)) tp L RNGk RNG3 LB LBLk LBL'' FK _ lo B
                 mk m4 st3 d3 fc3 _ CP4 Etp).
        - rewrite EK. lia.
        - rewrite EK. cbn [cells_size csize]. lia.
        - intros a Ha. rewrite EK in Ha. cbn [cells_size csize] in Ha.
          intros [Hx | (b & k & _ & _ & Hk & Hka)]; [lia |].
          assert (KB : LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP)
            by exact (proj2 (proj2 (L3 _ _ _ _ _ _ AHk (gzf10_in_blocksA dk LB LBLk FK b k Hk)))).
          lia.
        - rewrite EK. exact FRk. }
      
      assert (FP3 : GzCallAU.gz_fp0A AddrAUS.img_lo AddrAUS.img_hi L RNG3 lo).
      { apply (GzDpostSeqAU.gz_fp0A_fpkA AddrAUS.img_lo AddrAUS.img_hi L RNGk RNG3 lo);
          [now vm_compute | now vm_compute | exact LOA | exact FPK4 |].
        apply (GzDpostSeqAU.gz_fp0A_fpkA AddrAUS.img_lo AddrAUS.img_hi L RNG RNGk lo);
          [now vm_compute | now vm_compute | exact LOA | exact FPKk | exact FP0]. }
      destruct FP3 as (H1 & _ & H3 & _).
      assert (FSTK3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG3 lo (bv_unsigned sp - lo))
        by (apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub RNG3 lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L - lo)); [exact H1 | lia | lia]).
      pose proof Hrep4 as (pa4 & ma4 & ia4 & oa4 & nx4 & st4 & jk4 & hw4 & ef4 & rs4 & fn4 & ni4 & no4 & ao4 & pad14 & pad24
                           & zr14 & zr24 & Hs4 & Hc4 & _ & _ & _ & _ & Hrg4 & _ & _ & _ & _ & BLK4).
      assert (CE4 : rw_cells psegsAUS m4 (p + 120) [C4 (Z_to_bv 64 (gz_err g3))])
        by exact (GzqRepCellsP.rw_cells_slice psegsAUS m4 p _ 23 1 Hc4).
      assert (ES4 : - 2 ^ 31 <= gz_err g3 < 2 ^ 31) by (unfold gz_ranges, gz_s32 in Hrg4; tauto).
      rewrite EK in STK4.
      rewrite Ems3.
      rewrite (ret_pc_even (AddrAUS.f_gzflush + 256) ltac:(lia) ltac:(vm_compute; reflexivity)).
      apply (GzFlushWalkSAU.gzf_tailA RNG3 _ (Z_to_bv 64 (AddrAUS.f_gzflush + 256)) sp gp tp t0'' t1'' t2'' (Z_to_bv 64 r3)
               a1'' a2'' a3'' a4'' a5'' a6'' a7'' s5 s6 s7 s8 s9 s10 s11 t3'' t4'' t5'' t6'' (Z_to_bv 64 flush)
               ra s0 s1 s2 s3 s4 F'' fc3 m4 lo p (gz_err g3)
               Hp ltac:(lia) ES4 CE4 FR4 STK4 LO48 LOA ltac:(lia) FSTK3 H3 BLK4
               (gzf12_fpA L RNG3 _ m4 d3 LB LBL'' FK p _ AH4 Hs4 HP0)).
      intros STK'. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      
      unfold GzFlushSpecAU.gzflush_postSAK.
      exists t0'', t1'', t2'', a1'', a2'', a3'', a4'', a5'', a6'', a7'', t3'', t4'', t5'', t6'', F'', fc3, m4, LBL''.
      split; [reflexivity|].
      
      assert (RUN2 : call_postA GZFLUSH_STACK_SA sp tp L RNGk LB LBLk FK
                       (fun a => GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) LBL) p g a
                                 \/ GzStateBlkA.gzfpA (bmapA (DState.d_blocks dk) LBLk) p gk a)
                       lo mk st3 d3 m4 LBL'' fc3 B RNG3).
      { apply (gzf12_fold_calleeA CDEP TCOMP L RNGk RNG3 mk mk m4 m4 sk st3 dk d3 LB LBLk LBL'' FK ra sp tp fck fc3 lo B
                 (GzStateBlkA.gzfpA (bmapA (DState.d_blocks dk) LBLk) p gk) _
                 (proj1 CDFIT) (proj1 (proj2 CDFIT)) (proj2 (proj2 CDFIT)) PREC).
        - split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono_refl | intros x _; reflexivity].
        - exact CP4.
        - split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono_refl | intros x _; reflexivity].
        - exact MI4.
        - exact (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk_split psegsAUS m4 lo (bv_unsigned sp - 48) (bv_unsigned sp) STK' ltac:(lia))).
        - intros a Ha. right. exact Ha.
        - intros a Ha. exact (gzf12_fp_offshA L RNGk _ mk dk LB LBLk FK p gk a AHk Hsk Ha). }
      split.
      { apply (@GzPostFoldAU.gz_call_post_foldA rc psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
                 errno_addrA sys_fpA rt_cellsS glob_shzS aclientS A_NONCL C_HEAP GZFLUSH_STACK_SA sp tp L RNG LB LBL FK
                 (GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) LBL) p g)
                 (fun a => GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) LBL) p g a
                           \/ GzStateBlkA.gzfpA (bmapA (DState.d_blocks dk) LBLk) p gk a)
                 lo m st3 d3 m4 LBL'' fc3 B RNG3
                 (@GzDpostSeqAU.gz_call_post_transA rc psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
                    errno_addrA sys_fpA rt_cellsS glob_shzS TR MO A_LIST GZFLUSH_STACK_SA sp tp L RNG RNGk RNG3
                    LB LBL LBLk LBL'' FK _ _ lo B m mk m4 sk st3 dk d3 fck fc3 RUNk RUN2)).
        intros a [Ha | Ha]; [left; exact Ha | exact (WP a Ha)]. }
      split.
      { apply (GzPostFoldAU.gz_bkeep_foldA aclientS C_HEAP d d3 LB LBL FK
                 (GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) LBL) p g)
                 (GzStateBlkA.gzfpA (bmapA (DState.d_blocks dk) LBLk) p gk) (bv_unsigned sp)).
        - apply (GzKeepTransAU.gz_bkeep_transA d dk d3 LBL LBLk _ _ _ BKk BK4 KPk).
          + intros a Ha. left. exact Ha.
          + intros a Ha. right. exact Ha.
        - exact WP. }
      split.
      { apply (GzKeepTransAU.gz_lkeep_transA AHEAPS A_IDEQ d dk d3 LBL LBLk LBL'' LB FK L RNGk _ mk LKk LK4 R1 Rk AHk).
        apply (GzKeepTransAU.gz_mid_lookupA d dk d3 (ZHooksS.gs_log ghc) (DState.d_alloc_n d) (DState.d_alloc_n dk)
                 (DState.d_alloc_n dk + 8) IDS0 DAk NDk TB).
        intros x req HZ. rewrite Lc in HZ. cbn [ZHooksS.gs_log ZHooksS.gs0 app] in HZ. rewrite app_nil_r in HZ.
        apply (proj2 (in_rev esc (ZHooksD.ZA x req))) in HZ.
        pose proof (FwPf11M.fa_in_granted esc x req HZ) as HG.
        cbn [ZHooksS.gs_tick ZHooksS.gs0] in EVc.
        split.
        - exact (GzFlushMFacts.fl_granted_ge esc (DState.d_alloc_n dk) [] (gz_blks gk) x ltac:(lia) ltac:(lia) EVc HG).
        - pose proof (FwPf11M.fa_granted_lt esc (DState.d_alloc_n dk) [] (gz_blks gk) x ltac:(lia) ltac:(lia) EVc HG).
          lia. }
      split; [exact Hrep4|].
      split; [exact HIH4|].
      split.
      { intros HR. rewrite MW4 in HR. unfold GZ_READ, GZ_WRITE in HR. lia. }
      intros _. split; [exact HV4 | exact HW4].
  Qed.

  Lemma gzf13_zeroA : forall (L : alayout) (RNG : footprint)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a1 : word) (F : bvmap 5 word) (fc : bv 32)
      (m : mem) (st : PStateA) (d : DSA) (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (flush lo B : Z)
      (d1 : DSA) (st1 : PStateA) (RNG1 : footprint) (ms1 : machine_state),
    0 < p ->
    repA m (bmapA (DState.d_blocks d) LBL) p g ->
    GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d) LBL) g LBL ->
    gz_mode g = GZ_WRITE -> gz_have g = 0 -> whinvA m (bmapA (DState.d_blocks d) LBL) p g ->
    call_preA GZFLUSH_STACK_SA GzFlushPS.GZFLUSH_TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
    GzipRuntimePinAU.pin psegsAUS LOCPS m tp ->
    bv_signed a1 = flush -> gz_s32 flush ->
    ((flush <? 0) || (GzWrite_m.ZW_FINISH <? flush)) = false -> gz_skip g <> 0 ->
    DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
    DState.d_alloc_n d <= DState.d_alloc_n d1 -> DState.d_alloc_n d1 + TZERO < 2 ^ 31 ->
    (exists m2 : mem,
       munch [(bv_unsigned sp - 48, bv_unsigned sp)] m m2 /\ wmono psegsAUS m m2
       /\ rw_cells psegsAUS m2 (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
       /\ errpostA (Z_to_bv 64 (AddrAUS.f_gzflush + 176)) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp
            (Z_to_bv 64 (p + 120)) (Z_to_bv 64 p) (Z_to_bv 64 (Z.shiftr p 3 + SHB + 15)) (Z_to_bv 64 SHB) a1
            s5 s6 s7 s8 s9 s10 s11 F fc L RNG LB LBL FK lo B p g (bmapA (DState.d_blocks d) LBL) m2 d
            (gz_error_m g Z_OK None None, d1) st1 RNG1 ms1) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG1 (liftAU (fun hk => GzFlushMFacts.K1 (gz_error_m g Z_OK None None) flush hk) d1) st1
      (postK GZFLUSH_STACK_SA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d LB LBL FK lo p g m B) ms1.
  Proof.
    intros L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a1 F fc m st d LB LBL FK p g flush lo B d1 st1 RNG1
      ms1 Hp Hrep HIH MW HV HWI Hpre LP Ha1 Hs32 FL SK DS1 DC1 DA1 DT1 (m2 & MU & WM & FR & F' & fc' & _ & POST).
    
    destruct (gzf10_entryA L RNG m st d LB LBL FK ra sp tp fc lo B p g Hpre Hrep HIH)
      as (MI & ST & LO48 & LOA & LD & FSTK & FIMG & SB & FPA & SEP & (HP0 & HPB) & HB).
    pose proof Hpre as ((AH & R1 & ND0 & _ & SPB & _ & _ & _ & LOP & _ & _ & _ & _ & _ & FP0 & _)
                        & (Etp & SP16 & RA2 & _ & B47 & _ & _ & AN0 & _ & _ & IDS0 & SPT & _)).
    pose proof Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                        & Hs & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hap & _).
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    unfold GzCallAU.GZA_PAGE in LOP.
    pose proof POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m3 & LBL'
                        & Ems1 & CP & BK & LK & Hrep3 & HIH3 & LKU).
    pose proof CP as ((FPK & MI3 & STK3 & RX3 & AH3 & R3 & AP & SC3 & EC3 & SR3 & KP3 & RT3 & GL3 & SZ3 & SW3)
                      & XP3 & ND3 & IDS3).
    assert (EK : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (apply gzf10_uz64; lia).
    assert (CHG : chg lo (bv_unsigned sp) m m2)
      by (apply (GzEntryKitAU.gz_chg_of_munchA m m2 lo (bv_unsigned sp) 48); [lia | lia | exact MU | exact WM]).
    assert (PUSH : chg (bv_unsigned sp - 48) (bv_unsigned sp) m m2)
      by (apply (GzEntryKitAU.gz_chg_of_munchA m m2 (bv_unsigned sp - 48) (bv_unsigned sp) 48);
          [lia | lia | exact MU | exact WM]).
    pose proof (AHF L RNG _ _ m m2 (bv_unsigned sp - 48) (bv_unsigned sp) AH ltac:(unfold GzCallAU.GZA_PAGE; lia)
                  ltac:(lia) PUSH) as AH2.
    assert (Hrep2 : repA m2 (bmapA (DState.d_blocks d) LBL) p g).
    { pose proof CHG as (WM0 & EQ).
      exact (GzLeafStateAU.gzrepA_stk_chg gz_defrep gz_infrep m m2 _ p g (LB ++ LBL) lo (bv_unsigned sp) FDH FIH Hrep
               (GzEntryKitAU.gz_in_heap_appA _ g LB LBL HIH) HB LOA WM0 EQ). }
    assert (HW2 : whinvA m2 (bmapA (DState.d_blocks d) LBL) p g)
      by exact (gzf10_whinv_chgA m m2 _ p g lo (bv_unsigned sp) HP0 HPB LOA CHG HWI).
    destruct (FwPf8U.gzf8_whandle_errA AHEAPS apresS sched_fp errno_addrA sys_fpA RATPA aclientS gz_defrep gz_infrep
                CL C_HEAP A_OFFX A_IDEQ L RNG RNG1 _ _ m2 m3 d d1 LB LBL LBL' FK _ tp p g
                Etp HP0 HPB AH2 R1 MW HV Hrep2 HIH HW2 AH3 R3 AP LK LKU Hrep3 HIH3)
      as (MW1 & _ & HV1 & HW1 & _).
    assert (FR3 : rw_cells psegsAUS m3 (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { rewrite <- EK.
      apply (gzf10_frame_backA GZERROR_DEPTH_SA (Z_to_bv 64 (bv_unsigned sp + -48)) tp L RNG RNG1 LB LBL LBL' FK _ lo B
               m2 m3 st1 d1 fc' _ CP Etp).
      - rewrite EK. lia.
      - rewrite EK. cbn [cells_size csize]. lia.
      - intros a Ha. rewrite EK in Ha. cbn [cells_size csize] in Ha.
        intros [Hx | [Hx | (b & _ & (b0 & k & _ & Lk & Hka))]]; [lia | lia |].
        assert (INk : In k (LB ++ LBL)) by (apply in_or_app; right; exact (LibBlkMapA.bmapA_In _ _ _ _ Lk)).
        destruct (HB k INk) as (_ & _ & HK). lia.
      - rewrite EK. exact FR. }
    pose proof (gzf12_err_runA L RNG RNG1 m m2 m3 st st1 d d1 LB LBL LBL' FK ra sp tp s0 s1 s2 s3 s4 fc fc' lo B p g
                  Hpre Hrep HIH PUSH CP FR3) as RUN1.
    pose proof Hrep3 as (pa3 & ma3 & ia3 & oa3 & nx3 & st3 & jk3 & hw3 & ef3 & rs3 & fn3 & ni3 & no3 & ao3 & pad13 & pad23
                         & zr13 & zr23 & Hs3 & Hc3 & _ & _ & _ & _ & Hrg3 & _ & _ & _ & _ & BLK3).
    
    assert (FP1 : GzCallAU.gz_fp0A AddrAUS.img_lo AddrAUS.img_hi L RNG1 lo).
    { apply (GzDpostSeqAU.gz_fp0A_fpkA AddrAUS.img_lo AddrAUS.img_hi L RNG RNG1 lo);
        [now vm_compute | now vm_compute | exact LOA | exact FPK | exact FP0]. }
    pose proof FP1 as (G1 & _ & G3 & _).
    assert (FSTK1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG1 lo (bv_unsigned sp - lo))
      by (apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub RNG1 lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L - lo)); [exact G1 | lia | lia]).
    
    assert (I0 : AddrAUS.img_lo <= AddrAUS.img_hi) by now vm_compute.
    assert (I1 : AddrAUS.img_hi <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI) by now vm_compute.
    assert (T8 : TCOMP = 8) by reflexivity.
    assert (T16 : TZERO = 16) by reflexivity.
    assert (HXL : forall a, GzipRuntimePinAU.region LOCPS tp a ->
                    ~ GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) LBL) p g a)
      by (intros a Fa; rewrite Etp in Fa; exact (gzf12_fp_offlocA L RNG _ m d LB LBL FK p g a AH Hs Fa)).
    destruct (@PinnedSequenceAU.gz_call_pre_nextA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS apresS sched_rep sched_fp
                rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS
                aresv_okS LOCPS L1 N_SYS N_ERRNO P_APRES P_XSYS Z_ERRNO I0 I1
                GZFLUSH_STACK_SA GzFlushPS.GZFLUSH_TICKS GZFLUSH_STACK_SA TZERO L RNG RNG1 m st d LB LBL FK ra ra sp tp fc
                lo B _ st1 d1 m3 LBL' fc' Hpre LP RUN1 HXL ltac:(lia) RA2 DS1 DC1 DA1 DT1) as [PREZn LP3].
    assert (PREZ : call_preA ZDEP TZERO L RNG1 m3 st1 d1 LB LBL' FK (Z_to_bv 64 (AddrAUS.f_gzflush + 232))
                     (Z_to_bv 64 (bv_unsigned sp + -48)) tp fc' lo B).
    { eapply (GzDpostSeqAU.gz_call_pre_pushA psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA sys_preA
                errno_preA sys_cellsA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS HPF L1 P_SYS P_ERRNO
                GZFLUSH_STACK_SA TZERO ZDEP TZERO L RNG1 m3 m3 st1 d1 LB LBL' FK
                ra _ sp tp fc' (bv_unsigned sp + -48) lo B PREZn).
      - lia.
      - lia.
      - lia.
      - lia.
      - replace (bv_unsigned sp - (bv_unsigned sp + -48)) with 48 by lia. reflexivity.
      - lia.
      - vm_compute. reflexivity.
      - split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono_refl | intros x _; reflexivity].
      - exact MI3.
      - rewrite EK in STK3. exact STK3. }
    
    pose proof HW1 as (W1 & _).
    assert (HF : 0 <= flush <= 4).
    { apply Bool.orb_false_iff in FL. destruct FL as [E1 E2]. apply Z.ltb_ge in E1. apply Z.ltb_ge in E2.
      unfold GzWrite_m.ZW_FINISH in E2. lia. }
    assert (ESK : gz_skip (gz_error_m g Z_OK None None) = gz_skip g) by reflexivity.
    assert (SKf : (gz_skip (gz_error_m g Z_OK None None) =? 0) = false) by (apply Z.eqb_neq; rewrite ESK; exact SK).
    assert (SKp : 0 < gz_skip (gz_error_m g Z_OK None None)).
    { pose proof (proj1 W1) as (_ & _ & _ & _ & S0 & _). lia. }
    assert (SKr : 0 < gz_skip (gz_error_m g Z_OK None None) < 2 ^ 63)
      by (unfold gz_ranges, gz_s64 in Hrg3; split; [exact SKp | tauto]).
    assert (SW1 : SysState.sys_wf (ZHooksS.gs_sys (ZHooksS.gs0 d1))) by exact (SYSWF _ _ SC3).
    destruct (GzCompRunPf.gz_zero_run_fine (gz_error_m g Z_OK None None) W1 SKp (ZHooksS.gs0 d1) SW1)
      as ([r g2] & ghz & esz & Ez & Lz & Sz & Cz & EVz & Tz & Nz & _ & _ & SWz & WRz).
    pose proof (GzFlushMFacts.zero_m_res (gz_error_m g Z_OK None None) (ZHooksS.gs0 d1) r g2 ghz Ez) as RES.
    cbv beta in Nz. pose proof (GzFlushMFacts.n_zero_le (r, g2)) as N8'.
    assert (N8 : Z.of_nat (GzRunS.gz_ntick esz) <= 8) by lia.
    destruct WRz as (W2 & PERM & ESELF & _). cbn [fst snd] in W2, PERM, ESELF.
    destruct ghz as [tz scz cfz sz ez lz].
    cbn [ZHooksS.gs_tick ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_sys ZHooksS.gs_log ZHooksS.gs0] in Sz, Cz, SWz, Tz, Lz, EVz.
    subst scz cfz.
    destruct (GzFlushMFacts.KZ_run flush (r, g2) (ZHooksS.mkGS tz (DState.d_sched32 d1) (DState.d_cfg d1) sz ez [])
                ltac:(lia) W2 SWz) as (bk & ghk & Ek & Sk & Ck).
    destruct ghk as [tk sck cfk sk' ek lk]. cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg] in Sk, Ck. subst sck cfk.
    
    pose proof (gzf10_word_of_signed a1 flush Ha1) as Ea1. rewrite Ea1 in Ha1.
    rewrite Ems1.
    rewrite (ret_pc_even (AddrAUS.f_gzflush + 176) ltac:(lia) ltac:(vm_compute; reflexivity)).
    rewrite Ea1.
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftTblA.zliftS_eqrunA (ModelA.amallocD RESV) ModelA.afreeD RNG1 _ ZHooksD.G0
             (fun hk => ZIface.sbind (GzWrite_m.gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m
                                        (gz_error_m g Z_OK None None))
                          (fun a => GzFlushMFacts.KZ flush a hk)) _ d1 st1 _ _).
    { cbv beta. rewrite (GzFlushMFacts.K1_zero (gz_error_m g Z_OK None None) flush (ZHooksS.gs0 d1) FL SKf). reflexivity. }
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftSKitA.zliftS_seqA (ModelA.amallocD RESV) ModelA.afreeD RNG1 _ _ ZHooksD.G0
              (fun hk => GzWrite_m.gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m (gz_error_m g Z_OK None None))
              (fun a hk => GzFlushMFacts.KZ flush a hk) d1 (r, g2) tz sz ez lz bk tk sk' ek lk st1 _ _ _).
    - exact Ez.
    - intros l.
      pose proof (GzFlushMFacts.KZ_lfr flush (r, g2) (ZHooksS.mkGS tz (DState.d_sched32 d1) (DState.d_cfg d1) sz ez []) bk _
                    Ek l) as E3.
      cbn [GzRunFacts.gs_app ZHooksS.gs_with ZHooksS.gs_tick ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_sys
           ZHooksS.gs_errno ZHooksS.gs_log app] in E3.
      exact E3.
    - 
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftDexitA.zliftS_dexitA (ModelA.amallocD RESV) ModelA.afreeD RNG1 _ ZHooksD.G0
                (fun hk => GzWrite_m.gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m (gz_error_m g Z_OK None None))
                d1 (r, g2) _ st1 _ _ Ez).
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftTblA.zliftS_tblA (ModelA.amallocD RESV) ModelA.afreeD RNG1 _ ZHooksD.G0
                (fun hk => GzWrite_m.gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m (gz_error_m g Z_OK None None))
                d1 (r, g2) _ st1 _ _ Ez).
      assert (CS0 : rw_cells psegsAUS m3 (p + 112) [C8 (Z_to_bv 64 (gz_skip (gz_error_m g Z_OK None None)))])
        by exact (GzqRepCellsP.rw_cells_slice psegsAUS m3 p _ 22 1 Hc3).
      apply gzf12_prefixA.
      apply (GzFlushWalkSAU.gzf_to_zeroA RNG1 _ (Z_to_bv 64 (AddrAUS.f_gzflush + 176)) sp gp tp t0' t1' t2' a0' a1' a2' a3'
               a4' a5' a6' a7' s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' F' fc' m3 lo p flush
               (gz_skip (gz_error_m g Z_OK None None))
               Hp ltac:(lia) HF SKr CS0 LO48 LOA ltac:(lia) FSTK1 G3 BLK3
               (gzf12_fpA L RNG1 _ m3 d1 LB LBL' FK p _ AH3 Hs3 HP0)).
      intros a2'' a3''. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      exact (HZERO (Z_to_bv 64 (AddrAUS.f_gzflush + 232)) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0' t1' t2'
               (Z_to_bv 64 (p + 120)) (Z_to_bv 64 p) (Z_to_bv 64 p) (Z_to_bv 64 flush) a2'' a3'' a4' a5' a6' a7'
               (Z_to_bv 64 (Z.shiftr p 3 + SHB + 15)) (Z_to_bv 64 SHB) (Z_to_bv 64 flush) s5 s6 s7 s8 s9 s10 s11
               t3' t4' t5' t6' F' fc' m3 L RNG1 st1 d1 LB LBL' FK p (gz_error_m g Z_OK None None) lo B
               (gzf10_uz64 p ltac:(lia))
               (conj MW1 (conj Hrep3 (conj HV1 (conj HW1 HIH3))))
               SKp ltac:(unfold gz_ranges,gz_posbound in Hrg3;tauto) (gzf12_size0_areqA _ (proj1 W1)) LP3 PREZ).
    - 
      intros d2 st2 RNG2 ms2 [[HQz TBz] (_ & DS2 & DC2 & DA2)].
      cbn [fst snd ZHooksS.gs_tick] in DS2, DC2, DA2.
      destruct HQz as (u0 & u1 & u2 & ua1 & ua2 & ua3 & ua4 & ua5 & ua6 & ua7 & u3 & u4 & u5 & u6 & Fz & fcz & m4 & LBL2
                       & Ems2 & CPz & BKz & LKz & (MW2 & Hrep2z & HV2 & HW2z & HIH2)).
      pose proof CPz as ((FPKz & MIz & STKz & RXz & AHz & Rz & APz & SCz & ECz & SRz & KPz & RTz & GLz & SZz & SWz2)
                         & XPz & NDz & IDSz).
      
      assert (FR4 : rw_cells psegsAUS m4 (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
      { rewrite <- EK.
        apply (gzf10_frame_backA ZDEP (Z_to_bv 64 (bv_unsigned sp + -48)) tp L RNG1 RNG2 LB LBL' LBL2 FK _ lo B
                 m3 m4 st2 d2 fcz _ CPz Etp).
        - rewrite EK. lia.
        - rewrite EK. cbn [cells_size csize]. lia.
        - intros a Ha. rewrite EK in Ha. cbn [cells_size csize] in Ha.
          intros [Hx | (b & k & _ & _ & Hk & Hka)]; [lia |].
          assert (KB : LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP)
            by exact (proj2 (proj2 (L3 _ _ _ _ _ _ AH3 (gzf10_in_blocksA d1 LB LBL' FK b k Hk)))).
          lia.
        - rewrite EK. exact FR3. }
      
      assert (RUNz : call_postA GZFLUSH_STACK_SA sp tp L RNG1 LB LBL' FK
                       (GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) LBL) p g) lo m3 st2 d2 m4 LBL2 fcz B RNG2).
      { apply (gzf12_fold_calleeA ZDEP TZERO L RNG1 RNG2 m3 m3 m4 m4 st1 st2 d1 d2 LB LBL' LBL2 FK ra sp tp fc' fcz lo B
                 (GzStateBlkA.gzfpA (bmapA (DState.d_blocks d1) LBL') p (gz_error_m g Z_OK None None)) _
                 (proj1 ZDFIT) (proj1 (proj2 ZDFIT)) (proj2 (proj2 ZDFIT)) PREZn).
        - split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono_refl | intros x _; reflexivity].
        - exact CPz.
        - split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono_refl | intros x _; reflexivity].
        - exact MIz.
        - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk_of_rw_cells psegsAUS m4 _ _ FR4) as S4.
          change (Z.of_nat (cells_size [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])) with 48 in S4.
          assert (E : bv_unsigned sp + -48 + 48 = bv_unsigned sp) by lia. rewrite E in S4.
          replace (bv_unsigned sp - 48) with (bv_unsigned sp + -48) by lia. exact S4.
        - intros a Ha. exact (gzf12_win_inclA L RNG1 _ m3 d d1 LB LBL LBL' FK p g a AH3 R1 R3 LK LKU HIH HIH3 Ha).
        - intros a Ha. exact (gzf12_fp_offshA L RNG1 _ m3 d1 LB LBL' FK p _ a AH3 Hs3 Ha). }
      assert (RUN2 : call_postA GZFLUSH_STACK_SA sp tp L RNG LB LBL FK
                       (GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) LBL) p g) lo m st2 d2 m4 LBL2 fcz B RNG2).
      { apply (gzf12_post_wideA GZFLUSH_STACK_SA sp tp L RNG RNG2 LB LBL LBL2 FK _ _ lo B m m4 st2 d2 fcz
                 (@GzDpostSeqAU.gz_call_post_transA rc psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
                    errno_addrA sys_fpA rt_cellsS glob_shzS TR MO A_LIST GZFLUSH_STACK_SA sp tp L RNG RNG1 RNG2
                    LB LBL LBL' LBL2 FK _ _ lo B m m3 m4 st1 st2 d1 d2 fc' fcz RUN1 RUNz)).
        intros a [Ha | Ha]; exact Ha. }
      
      assert (BK2 : GzCallAU.gz_bkeepA d d2 LBL (GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) LBL) p g)).
      { apply (GzKeepTransAU.gz_bkeep_transA d d1 d2 LBL LBL' _ _ _ BK BKz KP3).
        - intros a Ha. exact (FwPf6U.gzf6_xwin_fpA _ p g a Hap Hs Ha).
        - intros a Ha. exact (gzf12_win_inclA L RNG1 _ m3 d d1 LB LBL LBL' FK p g a AH3 R1 R3 LK LKU HIH HIH3 Ha). }
      assert (LK2 : GzCallAU.gz_lkeepA d d2 LBL LBL2).
      { apply (GzKeepTransAU.gz_lkeep_transA AHEAPS A_IDEQ d d1 d2 LBL LBL' LBL2 LB FK L RNG1 _ m3 LK LKz R1 R3 AH3).
        apply (GzKeepTransAU.gz_mid_lookupA d d1 d2 _ (DState.d_alloc_n d) (DState.d_alloc_n d1)
                 (DState.d_alloc_n d1 + 8) IDS0 DA1 ND3 TBz).
        intros x req HZ. cbn [ZHooksS.gs_log] in HZ. rewrite Lz in HZ. rewrite app_nil_r in HZ.
        apply (proj2 (in_rev esz (ZHooksD.ZA x req))) in HZ.
        pose proof (FwPf11M.fa_in_granted esz x req HZ) as HG.
        split.
        - exact (GzFlushMFacts.fl_granted_ge esz (DState.d_alloc_n d1) [] (gz_blks (gz_error_m g Z_OK None None)) x
                   ltac:(lia) ltac:(lia) EVz HG).
        - pose proof (FwPf11M.fa_granted_lt esz (DState.d_alloc_n d1) [] (gz_blks (gz_error_m g Z_OK None None)) x
                        ltac:(lia) ltac:(lia) EVz HG). lia. }
      
      assert (SELF2 : gz_self g2 = gz_self g) by (rewrite ESELF; reflexivity).
      assert (NEW2 : forall b, In b (gz_blks g2) -> In b (gz_blks g) \/ DState.d_alloc_n d <= Z.of_N b).
      { intros b Hb. apply (Permutation_in _ PERM) in Hb.
        destruct (GzRunFacts.gz_kept_incl esz (gz_blks (gz_error_m g Z_OK None None)) b Hb) as [Hin | Hin].
        - left. exact (proj1 (gzf12_nomsg_blksA g b (gzf12_blks_errA g b Hin))).
        - right.
          pose proof (GzFlushMFacts.fl_granted_ge esz (DState.d_alloc_n d1) [] (gz_blks (gz_error_m g Z_OK None None)) b
                        ltac:(lia) ltac:(lia) EVz Hin). lia. }
      
      assert (TZ2 : DState.d_alloc_n d2 = DState.d_alloc_n d1 + Z.of_nat (GzRunS.gz_ntick esz)).
      { rewrite DA2. rewrite Tz. unfold GzRunFacts.gz_tick_end.
        rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq (GzRunS.gz_ntick esz) (DState.d_alloc_n d1)
                   ltac:(lia) ltac:(lia)). reflexivity. }
      
      assert (FP2 : GzCallAU.gz_fp0A AddrAUS.img_lo AddrAUS.img_hi L RNG2 lo).
      { apply (GzDpostSeqAU.gz_fp0A_fpkA AddrAUS.img_lo AddrAUS.img_hi L RNG1 RNG2 lo);
          [now vm_compute | now vm_compute | exact LOA | exact FPKz | exact FP1]. }
      destruct FP2 as (J1 & _ & J3 & _).
      assert (FSTK2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG2 lo (bv_unsigned sp - lo))
        by (apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub RNG2 lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L - lo)); [exact J1 | lia | lia]).
      rewrite EK in STKz.
      destruct RES as [E0 | Em1]; subst r.
      + 
        apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftTblA.zliftS_eqrunA (ModelA.amallocD RESV) ModelA.afreeD RNG2 _ ZHooksD.G0
                 (fun hk => ZIface.sbind (GzWrite_m.gz_comp_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g2 flush)
                              (fun p3 => let '(_, g3) := p3 in ZIface.sret (gz_err g3, g3))) _ d2 st2 _ _).
        { reflexivity. }
        rewrite Ems2.
        rewrite (ret_pc_even (AddrAUS.f_gzflush + 232) ltac:(lia) ltac:(vm_compute; reflexivity)).
        apply (gzf13_comp_restA L RNG RNG2 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc fcz m m4 st st2 d d2
                 LB LBL LBL2 FK p g g2 flush lo B u0 u1 u2 ua4 ua5 ua6 ua7 u3 u4 u5 u6 Fz _
                 Hp Hrep HIH Hpre LP RUN2 FR4 MW2 Hrep2z HV2 HW2z HIH2 BK2 LK2 SELF2 NEW2
                 ltac:(lia) ltac:(congruence) ltac:(lia) ltac:(lia) HF Ha1).
        intros Q K.
        apply (GzFlushWalkSAU.gzf_zero_okA RNG2 Q (Z_to_bv 64 (AddrAUS.f_gzflush + 232)) sp gp tp u0 u1 u2 ua1 ua2 ua3
                 ua4 ua5 ua6 ua7 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 Fz fcz m4 lo p flush 0
                 ltac:(lia) ltac:(lia) LO48 LOA ltac:(lia) FSTK2 J3).
        exact (K (Z_to_bv 64 0) (Z_to_bv 64 (-1))).
      + 
        apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftSKitA.zliftS_idleA (ModelA.amallocD RESV) ModelA.afreeD RNG2 _ ZHooksD.G0 _
                 (gz_err g2, g2) d2 st2); [reflexivity |].
        pose proof Hrep2z as (pa2 & ma2 & ia2 & oa2 & nx2 & st2' & jk2 & hw2 & ef2 & rs2 & fn2 & ni2 & no2 & ao2 & pad12
                              & pad22 & zr12 & zr22 & Hs2 & Hc2 & _ & _ & _ & _ & Hrg2 & _ & _ & _ & _ & BLK2).
        assert (CE2 : rw_cells psegsAUS m4 (p + 120) [C4 (Z_to_bv 64 (gz_err g2))])
          by exact (GzqRepCellsP.rw_cells_slice psegsAUS m4 p _ 23 1 Hc2).
        assert (ES2 : - 2 ^ 31 <= gz_err g2 < 2 ^ 31) by (unfold gz_ranges, gz_s32 in Hrg2; tauto).
        rewrite Ems2.
        rewrite (ret_pc_even (AddrAUS.f_gzflush + 232) ltac:(lia) ltac:(vm_compute; reflexivity)).
        apply (GzFlushWalkSAU.gzf_zero_failA RNG2 _ (Z_to_bv 64 (AddrAUS.f_gzflush + 232)) sp gp tp u0 u1 u2 ua1 ua2 ua3
                 ua4 ua5 ua6 ua7 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 Fz fcz m4 lo p flush
                 LO48 LOA ltac:(lia) FSTK2 J3).
        apply (GzFlushWalkSAU.gzf_tailA RNG2 _ (Z_to_bv 64 (AddrAUS.f_gzflush + 232)) sp gp tp u0 u1 u2 (Z_to_bv 64 p)
                 (Z_to_bv 64 flush) (Z_to_bv 64 (-1)) (Z_to_bv 64 (-1)) ua4 ua5 ua6 ua7 s5 s6 s7 s8 s9 s10 s11
                 u3 u4 u5 u6 (Z_to_bv 64 flush) ra s0 s1 s2 s3 s4 Fz fcz m4 lo p (gz_err g2)
                 Hp ltac:(lia) ES2 CE2 FR4 STKz LO48 LOA ltac:(lia) FSTK2 J3 BLK2
                 (gzf12_fpA L RNG2 _ m4 d2 LB LBL2 FK p _ AHz Hs2 HP0)).
        intros STK'. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
        unfold GzFlushSpecAU.gzflush_postSAK.
        exists u0, u1, u2, (Z_to_bv 64 flush), (Z_to_bv 64 (-1)), (Z_to_bv 64 (-1)), ua4, ua5, ua6, ua7, u3, u4, u5, u6,
          Fz, fcz, m4, LBL2.
        split; [reflexivity|].
        split; [exact RUN2|].
        split; [exact BK2|].
        split; [exact LK2|].
        split; [exact Hrep2z|].
        split; [exact HIH2|].
        split.
        { intros HR. rewrite MW2 in HR. unfold GZ_READ, GZ_WRITE in HR. lia. }
        intros _. split; [exact HV2 | exact HW2z].
  Qed.

  Lemma gzf13_topA : forall (L : alayout) (RNG : footprint)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PStateA) (d : DSA) (LB LBL : list ablk3) (FK : list ablock)
      (p : Z) (g : gzst) (flush lo B : Z),
    bv_signed a1 = flush -> gz_s32 flush ->
    GzipRuntimePinAU.pin psegsAUS LOCPS m tp ->
    @GzSeekSAU.gz_seek_preA rc AHEAPS sched_rep rauxv_okA sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS
      atraces_okS aresv_okS gz_defrep gz_infrep GZFLUSH_STACK_SA GzFlushPS.GZFLUSH_TICKS a0 ra L RNG m st d LB LBL FK p g
      sp tp fc lo B ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG (liftAU (fun hk => GzFlushM.gzflush_m hk g flush) d) st
      (postK GZFLUSH_STACK_SA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d LB LBL FK lo p g m B)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gzflush) fc None m (seg_rom psegsAUS)).
  Proof.
    intros L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m st d LB LBL FK p g flush lo B Ha1 Hs32 LP (Ha0 & Hp & Hrep & HIH & HRH & HWH & Hpre).
    assert (T8 : TCOMP = 8) by reflexivity.
    assert (T16 : TZERO = 16) by reflexivity.
    assert (TF : GzFlushPS.GZFLUSH_TICKS = 16) by reflexivity.
    pose proof Hpre as ((_ & _ & _ & _ & _ & SYP & _) & (_ & _ & _ & _ & _ & _ & _ & AN0 & ANT & _)).
    destruct ((negb (gz_mode g =? GZ_WRITE) || (negb (gz_err g =? Z_OK) && (gz_again g =? 0)))) eqn:BAD.
    - 
      eapply FwPf1U.gzflush_refuse_routeA; eassumption.
    - 
      pose proof BAD as BAD0.
      apply Bool.orb_false_iff in BAD. destruct BAD as [B1 B2].
      apply Bool.negb_false_iff in B1. apply Z.eqb_eq in B1. rename B1 into MW.
      assert (OK : gz_err g = 0 \/ gz_again g <> 0).
      { apply Bool.andb_false_iff in B2. destruct B2 as [B3 | B3].
        - left. apply Bool.negb_false_iff in B3. apply Z.eqb_eq in B3. exact B3.
        - right. apply Z.eqb_neq in B3. exact B3. }
      destruct (HWH MW) as (HV & HWI).
      pose proof HWI as (W & _).
      destruct (L1 _ _ _ _ _ _ SYP) as (SC0 & _ & _).
      pose proof (SYSWF _ _ SC0) as SW.
      pose proof W as (_ & HA & _).
      destruct (GzErrorRun.gz_error_none_runL ZHooksD.G0 g Z_OK (gz_blks g) HA (Permutation_refl _) (ZHooksS.gs0 d) SW)
        as (a1e & gh1 & es1 & E1 & _ & S1 & C1 & _ & T1 & N1 & _ & _ & SW1 & (_ & Ea1e)).
      subst a1e.
      
      assert (HEAD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG (GzOpenSAU.gz_error_zA RESV g Z_OK None d) st
                       (fun r st' RNG' ms' => exists m2 : mem,
                          munch [(bv_unsigned sp - 48, bv_unsigned sp)] m m2 /\ wmono psegsAUS m m2
                          /\ rw_cells psegsAUS m2 (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
                          /\ errpostA (Z_to_bv 64 (AddrAUS.f_gzflush + 176)) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp
                               (Z_to_bv 64 (p + 120)) (Z_to_bv 64 p) (Z_to_bv 64 (Z.shiftr p 3 + SHB + 15)) (Z_to_bv 64 SHB) a1
                               s5 s6 s7 s8 s9 s10 s11 F fc L RNG LB LBL FK lo B p g (bmapA (DState.d_blocks d) LBL) m2 d r st'
                               RNG' ms')
                       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                           F (Z_to_bv 64 AddrAUS.f_gzflush) fc None m (seg_rom psegsAUS))).
      { eapply FlushErrorHeadAU.gzflush_go_headA; eassumption. }
      eapply (FwPf5U.gzf5_splitA RESV RNG d g flush st _ _ _ BAD0 SW W).
      + 
        eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftDexitA.zliftS_dexitA (ModelA.amallocD RESV) ModelA.afreeD RNG _ ZHooksD.G0
                  (fun hk => GzErrorS.gz_error_h hk g Z_OK None) d (gz_error_m g Z_OK None None) gh1 st _ _ E1).
        exact HEAD.
      + 
        intros d1 st1 RNG1 ms1 [Hh (_ & DS1 & DC1 & DA1)].
        cbn [fst snd] in DS1, DC1, DA1.
        assert (TA : DState.d_alloc_n d1 = DState.d_alloc_n d).
        { rewrite DA1, T1. cbn [ZHooksS.gs_tick ZHooksS.gs0]. unfold GzRunFacts.gz_tick_end.
          rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq (GzRunS.gz_ntick es1) (DState.d_alloc_n d)
                     ltac:(lia) ltac:(lia)).
          lia. }
        destruct ((flush <? 0) || (GzWrite_m.ZW_FINISH <? flush)) eqn:FL.
        * exact (gzf10_bad_flushA L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a1 F fc m st d LB LBL FK p g flush
                   lo B d1 st1 RNG1 ms1 Hrep HIH MW HV HWI Hpre Ha1 Hs32 FL Hh).
        * destruct (Z.eq_dec (gz_skip g) 0) as [SK0 | SKn].
          -- exact (gzf12_compA L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a1 F fc m st d LB LBL FK p g flush
                      lo B d1 st1 RNG1 ms1 Hp Hrep HIH MW HV HWI Hpre LP Ha1 Hs32 FL SK0 DS1 DC1 ltac:(lia) ltac:(lia) Hh).
          -- exact (gzf13_zeroA L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a1 F fc m st d LB LBL FK p g flush
                      lo B d1 st1 RNG1 ms1 Hp Hrep HIH MW HV HWI Hpre LP Ha1 Hs32 FL SKn DS1 DC1 ltac:(lia) ltac:(lia) Hh).
  Qed.

End FwPf10.
